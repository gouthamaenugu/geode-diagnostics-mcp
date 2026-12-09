import json
import os
import shutil
import sys

import anyio
import pytest
from mcp.client.session import ClientSession
from mcp.client.stdio import StdioServerParameters, stdio_client

TOOLS = {
    "get_region_redundancy",
    "get_member_health",
    "get_gateway_sender_backlog",
    "get_disk_store_status",
}


@pytest.fixture
def command():
    if installed := os.getenv("GEODE_DIAGNOSTICS_INSTALLED"):
        return [installed]
    if installed := shutil.which("geode-diagnostics-mcp"):
        return [installed]
    return [sys.executable, "-m", "geode_diagnostics_mcp"]


@pytest.fixture
def env(command):
    return {
        "PYTHONDONTWRITEBYTECODE": "1",
        "PYTHONPATH": os.environ.get("PYTHONPATH", "") if "-m" in command else "",
        "GEODE_DIAGNOSTICS_CONFIG": "",
    }


def test_stdio_sdk_lists_and_calls_tools(command, env):
    async def exercise():
        params = StdioServerParameters(
            command=command[0], args=[*command[1:], "serve"], env=env,
        )
        with anyio.fail_after(12):
            async with (
                stdio_client(params) as (read, write),
                ClientSession(read, write) as session,
            ):
                initialized = await session.initialize()
                assert initialized.server_info.name == "geode-diagnostics-mcp"
                tools = (await session.list_tools()).tools
                assert {tool.name for tool in tools} == TOOLS
                for tool in tools:
                    assert tool.annotations is not None
                    assert tool.annotations.title
                    assert tool.annotations.read_only_hint is True
                    assert tool.annotations.destructive_hint is False
                    assert tool.annotations.idempotent_hint is True
                    assert tool.annotations.open_world_hint is False
                    wire = tool.annotations.model_dump(by_alias=True, exclude_none=True)
                    assert {
                        "readOnlyHint": True,
                        "destructiveHint": False,
                        "idempotentHint": True,
                        "openWorldHint": False,
                    }.items() <= wire.items()
                result = await session.call_tool("get_region_redundancy", {
                    "cluster_alias": "demo", "region_path": "/partData",
                })
                assert not result.is_error
                assert result.structured_content["verdict"] == "HEALTHY"
                result = await session.call_tool("get_region_redundancy", {
                    "cluster_alias": "demo", "region_path": "/missing",
                })
                assert result.is_error
                assert result.structured_content["verdict"] == "INVALID_REQUEST"
                result = await session.call_tool("get_gateway_sender_backlog", {"cluster_alias": "demo"})
                assert result.structured_content == {"state": "not_configured", "senders": []}
                result = await session.call_tool("get_member_health", {"cluster_alias": "demo"})
                assert result.structured_content["members"][0]["status"] == "online"
                result = await session.call_tool("get_disk_store_status", {"cluster_alias": "demo"})
                assert result.structured_content == {"state": "not_configured", "disk_stores": []}

    anyio.run(exercise)


def test_stdio_legacy_framing_noisy_gfsh_and_clean_eof(command, env, tmp_path):
    fake_gfsh = tmp_path / "fake-gfsh"
    fake_gfsh.write_text(
        "#!/bin/sh\n"
        "printf '%s\\n' 'NOISY CHILD STDOUT'\n"
        "printf '%s\\n' 'NOISY CHILD STDERR' >&2\n"
        "case \"$4\" in\n"
        "  'list members') printf '%s\\n' 'Member Count : 1' 'Name | Id' '--- | ---' 'member | member-id';;\n"
        "  *) exit 1;;\n"
        "esac\n",
        encoding="utf-8",
    )
    fake_gfsh.chmod(0o755)
    config = tmp_path / "config.json"
    config.write_text(json.dumps({
        "clusters": {"test": {
            "adapter": {"type": "gfsh", "gfsh": str(fake_gfsh), "locator": "localhost[10334]"},
            "regions": {"/test": {
                "region_type": "REPLICATE", "expected_hosting_members": ["member"],
            }},
        }},
    }), encoding="utf-8")

    async def exercise():
        with anyio.fail_after(12):
            process = await anyio.open_process(
                [*command, "serve", "--config", str(config)], env=os.environ | env,
            )
            async with process:
                buffer = b""

                async def send(method, params=None, request_id=None):
                    message = {"jsonrpc": "2.0", "method": method}
                    if params is not None:
                        message["params"] = params
                    if request_id is not None:
                        message["id"] = request_id
                    await process.stdin.send(json.dumps(message).encode() + b"\n")

                async def receive(request_id):
                    nonlocal buffer
                    while b"\n" not in buffer:
                        buffer += await process.stdout.receive()
                    line, buffer = buffer.split(b"\n", 1)
                    message = json.loads(line)
                    assert message["id"] == request_id
                    return message["result"]

                await send("initialize", {
                    "protocolVersion": "2025-11-25",
                    "capabilities": {},
                    "clientInfo": {"name": "test", "version": "1"},
                }, 1)
                hello = await receive(1)
                assert hello["protocolVersion"] == "2025-11-25"
                await send("notifications/initialized")
                await send("tools/list", {}, 2)
                assert {tool["name"] for tool in (await receive(2))["tools"]} == TOOLS
                await send("tools/call", {
                    "name": "get_member_health", "arguments": {"cluster_alias": "test"},
                }, 3)
                observed = await receive(3)
                assert not observed.get("isError", False)
                assert observed["structuredContent"]["members"][0]["member_id"] == "member-id"
                await send("tools/call", {
                    "name": "get_member_health", "arguments": {"cluster_alias": "unknown"},
                }, 4)
                assert (await receive(4))["isError"] is True
                await process.stdin.aclose()
                assert await process.wait() == 0
                assert buffer == b""
                with pytest.raises(anyio.EndOfStream):
                    await process.stdout.receive()

    anyio.run(exercise)
