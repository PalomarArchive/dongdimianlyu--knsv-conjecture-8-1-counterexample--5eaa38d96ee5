#!/bin/sh
# Build and replay the exact compared declarations with Lean and NanoDa.
set -eu
cd "$(dirname "$0")/.."
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
lake build
targets='KNSV.parity_counterexample KNSV.tutte_even_eq_odd KNSV.spinGraph_contract
propext Classical.choice Quot.sound Quot Quot.mk Quot.lift Quot.ind
Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam'
for module in Challenge Solution; do
  # The target names above are intentionally split as separate arguments.
  lake env leanexport "$module" -- $targets > "$scratch/$module.ndjson"
done
python3 - "$scratch/comparator.json" <<'PY'
import json
import sys
from pathlib import Path

config = json.loads(Path("comparator.json").read_text())
config["enable_nanoda"] = True
Path(sys.argv[1]).write_text(json.dumps(config), encoding="utf-8")
PY
# The sources and exports above are local and trusted. On macOS the Linux
# namespace wrapper is unavailable. The public preflight uses its own sandbox.
set --
if [ "$(uname -s)" = Darwin ]; then set -- --inadvisably-no-sandbox; fi
lake env lake comparator "$@" --config "$scratch/comparator.json" \
  --challenge-from-export "$scratch/Challenge.ndjson" \
  --solution-from-export "$scratch/Solution.ndjson"
