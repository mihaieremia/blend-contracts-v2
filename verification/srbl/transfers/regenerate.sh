#!/usr/bin/env bash
set -euo pipefail

# The suite runs this driver with its source snapshot as the working directory.
repo=$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)
shim=$(realpath "$repo/../soroban-lean/aeneas-bridge/rust/soroban-sdk-aeneas-shim")
base=verification/srbl/transfers
if [[ ! "$PWD" -ef "$repo" ]]; then
  python3 - "$base/audit/Cargo.toml" "$shim" <<'PY'
import json
from pathlib import Path
import sys

manifest = Path(sys.argv[1])
relative = json.dumps("../../../../../soroban-lean/aeneas-bridge/rust/soroban-sdk-aeneas-shim")
text = manifest.read_text()
assert text.count(relative) == 1, "unexpected audit SDK dependency"
manifest.write_text(text.replace(relative, json.dumps(sys.argv[2])))
PY
fi

"${SRBL_BIN:-srbl}" extract --manifest srbl.transfers.json --out .srbl/token-transfer-extraction
python3 - <<'PY'
import json
from pathlib import Path
import re

extraction = Path(".srbl/token-transfer-extraction")
destination = Path("verification/srbl/transfers/lean/BlendTokenMoves")
# The generated projection's Cargo artifact directory includes a checkout-dependent hash.
# Give that source a stable name in both the generated Lean comments and the Rust inventory.
projection = re.compile(r"[^'\n]*target/[^'\n]*/out/submit_projection\.rs")
stable = "audit-generated/submit_projection.rs"
sdk_prefix = re.compile(r"[^'\n]*/aeneas-bridge/")

def normalize_path(path):
    return sdk_prefix.sub("<aeneas-bridge>/", projection.sub(stable, path))

for name in ("Funs.lean", "Types.lean"):
    raw = (extraction / "BlendTokenMoves" / name).read_text()
    normalized = re.sub(
        r"(Source: ')([^']+)(')",
        lambda match: match[1] + normalize_path(match[2]) + match[3],
        raw,
    )
    (destination / name).write_text(normalized)

llbc = extraction / "contract.llbc"
data = json.loads(llbc.read_text())
assert sum(
    bool(item and item["name"].get("Local") and projection.fullmatch(item["name"]["Local"]))
    for item in data["translated"]["files"]
) == 1, "expected exactly one projected Rust source in the inventory"
for item in data["translated"]["files"]:
    if item and item["name"].get("Local"):
        item["name"]["Local"] = normalize_path(item["name"]["Local"])
llbc.write_text(json.dumps(data))
PY
