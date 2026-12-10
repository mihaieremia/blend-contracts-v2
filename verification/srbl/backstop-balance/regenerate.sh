#!/usr/bin/env bash
set -euo pipefail

# srbl suite invokes this driver with the scratch copy as its working directory.
source_repo=$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)
sdk_shim="$source_repo/../soroban-lean/aeneas-bridge/rust/soroban-sdk-aeneas-shim"
base=verification/srbl/backstop-balance
python3 "$base/source_slice.py"
python3 - "$base/audit/Cargo.toml" "$sdk_shim" <<'PY'
import json
from pathlib import Path
import sys

manifest, sdk_shim = map(Path, sys.argv[1:])
relative = "../../../../../soroban-lean/aeneas-bridge/rust/soroban-sdk-aeneas-shim"
text = manifest.read_text()
assert text.count(json.dumps(relative)) == 1, "unexpected audit SDK dependency"
manifest.write_text(text.replace(json.dumps(relative), json.dumps(str(sdk_shim.resolve()))))
PY
"${SRBL_BIN:-srbl}" extract --manifest srbl.backstop-balance.json --out .srbl/backstop-extraction
for file in Funs.lean Types.lean; do
  cp ".srbl/backstop-extraction/BackstopBalance/$file" "$base/lean/BackstopBalance/$file"
done
