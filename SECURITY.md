# Security Policy

## Supported Versions

Security fixes are applied to `main` and published as new PyPI / Official MCP Registry releases.

## Reporting a Vulnerability

If you discover a way for a read-only tool to invoke a mutating `gfsh` verb, escape the cluster/region allowlist, corrupt MCP `stdio` framing, or misreport partial coverage as `HEALTHY`:

1. Open a private GitHub Security Advisory at https://github.com/gouthamaenugu/geode-diagnostics-mcp/security/advisories/new or email `goutham.aenugu@gmail.com`.
2. Include a minimal reproducer (config, adapter input/capture, and observed vs. expected receipt).
