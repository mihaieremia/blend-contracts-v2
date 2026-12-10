"""Regenerate the production ordinary Supply request slice."""

import re
from pathlib import Path

BASE = Path(__file__).resolve().parent
ROOT = BASE.parents[2] / "pool/src"


def block(source, pattern):
    start, = re.finditer(pattern, source, flags=re.MULTILINE)
    opening = source.index("{", start.start())
    depth = 1
    end = opening + 1
    while depth:
        depth += (source[end] == "{") - (source[end] == "}")
        end += 1
    return source[start.start():end]


def replace(source, old, new):
    assert source.count(old) == 1, old
    return source.replace(old, new)


actions = (ROOT / "pool/actions.rs").read_text()
pool = (ROOT / "pool/pool.rs").read_text()
reserve = (ROOT / "pool/reserve.rs").read_text()
user = (ROOT / "pool/user.rs").read_text()
storage = (ROOT / "storage.rs").read_text()
dispatcher = block(actions, r"^pub fn build_actions_from_request\(")
first_other = dispatcher.index("            RequestType::Withdraw =>")
end = dispatcher.index("\n        }\n    }\n\n    actions", first_other)
dispatcher = (
    dispatcher[:first_other]
    + '            _ => panic!("request outside the ordinary Supply projection"),'
    + dispatcher[end:]
)
load_reserve = replace(
    block(pool, r"^    pub fn load_reserve\("),
    "Reserve::load(e, &self.config, asset)",
    """if self.loaded_reserve.asset != *asset {
                panic_with_error!(e, PoolError::InternalReserveNotFound);
            }
            self.loaded_reserve.clone()""",
)
parts = [
    "#[derive(Clone)]\n" + block(actions, r"^pub struct Request \{"),
    "#[derive(Clone, PartialEq)]\n#[repr(u32)]\n" + block(actions, r"^pub enum RequestType \{"),
    block(actions, r"^impl RequestType \{"),
    block(actions, r"^pub struct Actions \{"),
    "impl Actions {\n"
    + "\n".join(
        block(actions, rf"^    pub fn {name}\(")
        for name in ("new", "add_for_spender_transfer")
    ) + "\n}",
    "#[derive(Clone)]\n" + block(user, r"^pub struct Positions \{"),
    block(user, r"^pub struct User \{"),
    "impl User {\n"
    + "\n".join(
        block(user, rf"^    (?:pub )?fn {name}\(")
        for name in ("get_collateral", "get_supply", "get_total_supply", "update_b_emissions", "add_supply")
    ) + "\n}",
    "#[derive(Clone)]\n" + block(storage, r"^pub struct ReserveData \{"),
    "impl Reserve {\n"
    + "\n".join(
        block(reserve, rf"^    pub fn {name}\(")
        for name in ("require_action_allowed", "to_b_token_down", "total_supply", "to_asset_from_b_token")
    ) + "\n}",
    "impl Pool {\n" + load_reserve + "\n"
    + block(pool, r"^    pub fn cache_reserve\(") + "\n"
    + block(pool, r"^    pub fn require_action_allowed\(") + "\n}",
    block(actions, r"^fn apply_supply\("),
    dispatcher,
]
(BASE / "audit/source_slice.rs").write_text(
    "// Automatically copied by source_slice.py. Do not edit.\n\n" + "\n\n".join(parts) + "\n"
)
