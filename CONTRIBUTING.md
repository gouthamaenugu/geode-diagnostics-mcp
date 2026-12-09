# Contributing to `geode-diagnostics-mcp`

Contributions—including real Apache Geode `gfsh` / Jolokia captures, edge-case coverage scenarios, and Lean 4 parity fixtures—are welcome!

## Local Verification

```sh
python3 -m pip install -e . 'mcp==2.3.0' pytest ruff
ruff check .
cd lean && lake build && lake env lean -DwarningAsError=true GeodeDiagnostics/AxiomCheck.lean && cd ..
GEODE_DIAGNOSTICS_INSTALLED="$(command -v geode-diagnostics-mcp)" \
  GEODE_DIAG_LEAN_BIN="$PWD/lean/.lake/build/bin/geode_diag_lean" \
  python3 -m pytest -q tests
```

Ensure all Lean theorems remain free of `sorry` and unapproved axioms before opening a Pull Request.
