"""Command-line entry points for stdio diagnostics and offline parity."""

import argparse
import json
import logging
import os
import subprocess
import sys
from pathlib import Path

from .adapters import (
    FaultInjectingSimulatorAdapter,
    GfshReadOnlyAdapter,
    JolokiaMBeanAdapter,
)
from .models import MemberCollection, MemberObservation, RegionType
from .registry import ClusterRegistry, RegionRegistration
from .server import Diagnostics, create_server
from .verifier import canonical_json, compare_parity, evaluate_lean_input


def _demo() -> Diagnostics:
    region = RegionRegistration(RegionType.PARTITION, ("server1",), expected_configured_redundancy=1)
    sample = MemberObservation(
        "server1", RegionType.PARTITION, configured_redundancy=1, actual_redundancy=1,
        num_buckets_without_redundancy=0, bucket_count=2,
    )
    collection = MemberCollection(("server1",), ("server1",), (sample,))
    return Diagnostics(
        ClusterRegistry({"demo": {"/partData": region}}),
        {"demo": FaultInjectingSimulatorAdapter(collections={"/partData": collection})},
    )


def _load(path: str) -> object:
    if path == "-":
        return json.load(sys.stdin)
    return json.loads(Path(path).read_text(encoding="utf-8"))


def _diagnostics(config_path: str | None) -> Diagnostics:
    if config_path is None:
        return _demo()
    config = _load(config_path)
    if not isinstance(config, dict) or not isinstance(config.get("clusters"), dict):
        raise TypeError("Configuration requires a clusters object")
    regions, adapters = {}, {}
    for alias, cluster in config["clusters"].items():
        regions[alias] = {
            path: RegionRegistration(**registration)
            for path, registration in cluster["regions"].items()
        }
        adapter = cluster["adapter"]
        timeout = adapter.get("timeout", 10)
        if adapter["type"] == "gfsh":
            adapters[alias] = GfshReadOnlyAdapter(
                gfsh=adapter.get("gfsh", "gfsh"), locator=adapter["locator"], timeout=timeout,
            )
        elif adapter["type"] == "jolokia":
            adapters[alias] = JolokiaMBeanAdapter(adapter["url"], timeout=timeout)
        else:
            raise ValueError(f"Unknown adapter type for {alias!r}")
    return Diagnostics(ClusterRegistry(regions), adapters)


def _write(report: dict) -> None:
    print(canonical_json(report).decode("utf-8"))


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="geode-diagnostics-mcp")
    subcommands = parser.add_subparsers(dest="command", required=True)
    serve = subcommands.add_parser("serve", help="serve MCP over stdio")
    check = subcommands.add_parser("check-redundancy", help="emit a redundancy receipt")
    for subcommand in (serve, check):
        subcommand.add_argument("--config", default=os.getenv("GEODE_DIAGNOSTICS_CONFIG") or None)
    check.add_argument("cluster_alias", nargs="?")
    check.add_argument("region_path", nargs="?")
    check.add_argument("--input", help="evaluate a normalized JSON input file or '-' for stdin")
    parity = subcommands.add_parser("compare-parity", help="compare normalized JSON with native Lean")
    parity.add_argument("input", help="normalized JSON input file or '-' for stdin")
    parity.add_argument("--lean-bin", required=True)
    args = parser.parse_args(argv)
    logging.basicConfig(level=logging.INFO, stream=sys.stderr)
    try:
        if args.command == "serve":
            create_server(_diagnostics(args.config)).run(transport="stdio")
            return 0
        if args.command == "compare-parity":
            comparison = compare_parity(_load(args.input), args.lean_bin)
            _write(comparison)
            return 0 if comparison["parity"] else 1
        if args.input:
            if args.cluster_alias or args.region_path:
                parser.error("--input cannot be combined with a cluster alias or region path")
            report = evaluate_lean_input(_load(args.input))
        else:
            if args.cluster_alias is None or args.region_path is None:
                parser.error("check-redundancy requires a cluster alias and region path or --input")
            report = _diagnostics(args.config).redundancy(args.cluster_alias, args.region_path)
        _write(report)
        return report["exit_code"]
    except (AttributeError, KeyError, OSError, TypeError, ValueError, subprocess.TimeoutExpired) as exc:
        parser.exit(3, f"{parser.prog}: {exc}\n")
