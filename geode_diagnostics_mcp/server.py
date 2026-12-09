"""Read-only MCP tools bound to the server's cluster registry."""

from collections.abc import Mapping

from mcp.server.mcpserver import MCPServer
from mcp_types import CallToolResult, TextContent, ToolAnnotations

from .adapters import DiagnosticsAdapter
from .registry import ClusterRegistry, InvalidRequest
from .verifier import canonical_json, verify_redundancy

READ_ONLY = ToolAnnotations(
    readOnlyHint=True,
    destructiveHint=False,
    idempotentHint=True,
    openWorldHint=False,
)


class Diagnostics:
    def __init__(self, registry: ClusterRegistry, adapters: Mapping[str, DiagnosticsAdapter]):
        if set(registry.aliases()) != adapters.keys():
            raise ValueError("Each allowlisted cluster must have exactly one adapter")
        self.registry = registry
        self._adapters = dict(adapters)

    def adapter(self, alias: str) -> DiagnosticsAdapter:
        self.registry.regions(alias)
        return self._adapters[alias]

    def redundancy(self, cluster_alias: str, region_path: str) -> dict:
        try:
            region = self.registry.region(cluster_alias, region_path)
        except InvalidRequest:
            return verify_redundancy(cluster_alias, region_path, None)
        adapter = self.adapter(cluster_alias)
        return verify_redundancy(
            cluster_alias, region_path, region, adapter.collect_region(region_path, region),
            evidence_source=type(adapter).__name__,
        )


def _result(report: dict, *, error: bool = False) -> CallToolResult:
    return CallToolResult(
        structured_content=report,
        content=[TextContent(type="text", text=canonical_json(report).decode("utf-8"))],
        is_error=error,
    )


def create_server(diagnostics: Diagnostics) -> MCPServer:
    server = MCPServer("geode-diagnostics-mcp", version="0.1.0")

    @server.tool(
        annotations=ToolAnnotations(
            title="Get Region Redundancy",
            readOnlyHint=True,
            destructiveHint=False,
            idempotentHint=True,
            openWorldHint=False,
        )
    )
    def get_region_redundancy(cluster_alias: str, region_path: str) -> CallToolResult:
        """Check region redundancy against the registered data-store members."""
        report = diagnostics.redundancy(cluster_alias, region_path)
        return _result(report, error=report["verdict"] == "INVALID_REQUEST")

    def cluster_tool(cluster_alias: str, read) -> CallToolResult:
        try:
            adapter = diagnostics.adapter(cluster_alias)
        except InvalidRequest as exc:
            return _result({"state": "invalid_request", "reason": str(exc)}, error=True)
        return _result(read(adapter))

    @server.tool(
        annotations=ToolAnnotations(
            title="Get Member Health",
            readOnlyHint=True,
            destructiveHint=False,
            idempotentHint=True,
            openWorldHint=False,
        )
    )
    def get_member_health(cluster_alias: str) -> CallToolResult:
        """List members observed online at the time of the read."""
        return cluster_tool(cluster_alias, lambda adapter: adapter.member_health())

    @server.tool(
        annotations=ToolAnnotations(
            title="Get Gateway Sender Backlog",
            readOnlyHint=True,
            destructiveHint=False,
            idempotentHint=True,
            openWorldHint=False,
        )
    )
    def get_gateway_sender_backlog(cluster_alias: str) -> CallToolResult:
        """Read gateway sender queue sizes and report missing measurements."""
        return cluster_tool(cluster_alias, lambda adapter: adapter.gateway_sender_backlog())

    @server.tool(
        annotations=ToolAnnotations(
            title="Get Disk Store Status",
            readOnlyHint=True,
            destructiveHint=False,
            idempotentHint=True,
            openWorldHint=False,
        )
    )
    def get_disk_store_status(cluster_alias: str) -> CallToolResult:
        """List observed disk stores and the status available for each store."""
        return cluster_tool(cluster_alias, lambda adapter: adapter.disk_store_status())

    return server
