#!/usr/bin/env bash
set -euo pipefail

# srbl suite invokes this driver with the scratch copy as its working directory.
source_repo=$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)
sdk_shim="$source_repo/../soroban-lean/aeneas-bridge/rust/soroban-sdk-aeneas-shim"
base=verification/srbl/backstop-draw
python3 "$base/source_ports.py"
python3 - "$sdk_shim" "$base/audit/Cargo.toml" "$base/ports/Cargo.toml" <<'PY'
import json
from pathlib import Path
import sys

sdk_shim, *manifests = map(Path, sys.argv[1:])
relative = "../../../../../soroban-lean/aeneas-bridge/rust/soroban-sdk-aeneas-shim"
for manifest in manifests:
    text = manifest.read_text()
    assert text.count(json.dumps(relative)) == 1, f"unexpected SDK path in {manifest}"
    manifest.write_text(text.replace(json.dumps(relative), json.dumps(str(sdk_shim.resolve()))))
PY
"${SRBL_BIN:-srbl}" extract --manifest srbl.backstop-draw.json --out .srbl/backstop-draw-extraction
for file in Funs.lean Types.lean; do
  cp ".srbl/backstop-draw-extraction/BlendBackstopDraw/$file" "$base/lean/BlendBackstopDraw/$file"
done
