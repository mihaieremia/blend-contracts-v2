"""Extract the unchanged production settlement helper from the checked-out Rust file."""

import re
from pathlib import Path

BASE = Path(__file__).resolve().parent
ROOT = BASE.parents[2]
source = ROOT / "pool/src/auctions/user_liquidation_auction.rs"
text = source.read_text()
match = re.search(r"^pub fn fill_user_liq_auction\(\n.*?^\}\n", text, re.M | re.S)
if not match or text.count("pub fn fill_user_liq_auction(") != 1:
    raise SystemExit("Cannot locate the exact production settlement function.")
start = text.count("\n", 0, match.start()) + 1
target = BASE / "audit/production_fill.rs"
target.write_text(
    "// Automatically copied by prepare.py. Do not edit.\n"
    f"// Source: {source.relative_to(ROOT)}:{start}\n"
    + match.group()
)
