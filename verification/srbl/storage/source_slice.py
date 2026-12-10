"""Regenerate the production commit/read slice using a state-threading SDK projection."""

import re
from pathlib import Path


ROOT = Path(__file__).resolve().parents[3]
AUDIT = Path(__file__).resolve().with_name("audit")


def read(path):
    return (ROOT / "pool/src" / path).read_text()


def block(source, pattern):
    starts = list(re.finditer(pattern, source, flags=re.MULTILINE))
    assert len(starts) == 1, f"source selector matched {len(starts)} times: {pattern}"
    start = starts[0].start()
    opening = source.index("{", start)
    depth = 1
    end = opening + 1
    while depth:
        depth += (source[end] == "{") - (source[end] == "}")
        end += 1
    return source[start:end]


def replace(source, old, new, count=1):
    assert source.count(old) == count, f"unexpected source shape for {old!r}"
    return source.replace(old, new)


def mutable(source):
    return replace(source, "e: &Env", "e: &mut Env")


storage = read("storage.rs")
user = read("pool/user.rs")
pool = read("pool/pool.rs")
reserve = read("pool/reserve.rs")
contract = block(read("contract.rs"), r"^impl Pool for PoolContract \{")

constants = [
    re.search(rf"^const {name}: u32 = .*?;", storage, re.MULTILINE)[0]
    for name in (
        "ONE_DAY_LEDGERS",
        "LEDGER_THRESHOLD_SHARED",
        "LEDGER_BUMP_SHARED",
        "LEDGER_THRESHOLD_USER",
        "LEDGER_BUMP_USER",
    )
]
types = [
    "#[derive(Clone)]\n" + block(user, r"^pub struct Positions \{"),
    "#[derive(Clone)]\n" + block(storage, r"^pub struct ReserveData \{"),
]
keys = block(storage, r"^pub enum PoolDataKey \{")
selected_keys = ["    Positions(Address),", "    ResData(Address),"]
assert all(keys.count(key) == 1 for key in selected_keys)
types.append("#[derive(Clone)]\npub enum PoolDataKey {\n" + "\n".join(selected_keys) + "\n}")

empty = block(user, r"^    pub fn env_default\(e: &Env\) -> Self")
empty = replace(empty, "Map::new(e)", "Map::new(&e.sdk)", count=3)
user_load = mutable(block(user, r"^    pub fn load\(e: &Env, address: &Address\)"))
user_store = mutable(block(user, r"^    pub fn store\(&self, e: &Env\)"))
reserve_store = mutable(block(reserve, r"^    pub fn store\(&self, e: &Env\)"))
cache_store = mutable(block(pool, r"^    pub fn store_cached_reserves\("))
cache_store = replace(
    cache_store,
    "let reserve = self\n                .reserves\n                .get(address)\n                .unwrap_or_else(|| panic_with_error!(e, PoolError::InternalReserveNotFound));",
    """let reserve = match self.reserves.get(address) {
                Some(reserve) => reserve,
                None => panic_with_error!(e, PoolError::InternalReserveNotFound),
            };""",
)

get_default = block(storage, r"^fn get_persistent_default<")
get_default_body = replace(
    get_default[get_default.index("{"):],
    "e.storage().persistent().get::<K, V>(key)",
    "e.get_positions(key)",
)
get_default_body = replace(
    get_default_body,
    "e.storage()\n            .persistent()\n            .extend_ttl(key, bump_threshold, bump_amount);",
    "e.extend_ttl(key, bump_threshold, bump_amount);",
)
get_default_body = replace(get_default_body, "default()", "Positions::env_default(e)")
get_default = (
    "fn get_persistent_default(e: &mut Env, key: &PoolDataKey, bump_threshold: u32, "
    "bump_amount: u32) -> Positions " + get_default_body
)
get_user = mutable(block(storage, r"^pub fn get_user_positions\("))
get_user = replace(get_user, "        || Positions::env_default(e),\n", "")

set_user = mutable(block(storage, r"^pub fn set_user_positions\("))
set_user = replace(
    set_user, "e.storage()\n        .persistent()\n        .set::<PoolDataKey, Positions>(&key, positions);",
    "e.set_positions(&key, positions);",
)
set_reserve = mutable(block(storage, r"^pub fn set_res_data\("))
set_reserve = replace(
    set_reserve, "e.storage()\n        .persistent()\n        .set::<PoolDataKey, ReserveData>(&key, data);",
    "e.set_reserve_data(&key, data);",
)
ttl_call = "e.storage()\n        .persistent()\n        .extend_ttl"
set_user, set_reserve = [replace(fn, ttl_call, "e.extend_ttl") for fn in (set_user, set_reserve)]
get_reserve = mutable(block(storage, r"^pub fn get_res_data\("))
get_reserve = replace(get_reserve, ttl_call, "e.extend_ttl")
get_reserve = replace(
    get_reserve,
    "e.storage()\n        .persistent()\n        .get::<PoolDataKey, ReserveData>(&key)\n        .unwrap_optimized()",
    "match e.get_reserve_data(&key) {\n        Some(data) => data,\n        None => panic!(\"missing reserve data\"),\n    }",
)

getter = block(contract, r"^    fn get_positions\(e: Env, address: Address\) -> Positions \{").lstrip()
getter = replace(getter, "fn get_positions(e: Env", "pub fn get_positions(e: &mut Env")
getter = replace(getter, "storage::get_user_positions(&e, &address)", "storage::get_user_positions(e, &address)")
submit = mutable(block(read("pool/submit.rs"), r"^pub fn execute_submit\("))
submit = replace(submit, "requests: Vec<Request>", "requests: PreparedActions")

def endpoint(name, allowance):
    wrapper = block(
        contract,
        rf"^    fn {name}\(\n        e: Env,\n        from: Address,",
    )
    wrapper = replace(wrapper, f"    fn {name}(", f"pub fn {name}(")
    wrapper = replace(wrapper, "e: Env,", "e: &mut Env,")
    wrapper = replace(wrapper, "requests: Vec<Request>", "requests: PreparedActions")
    wrapper = replace(wrapper, "spender.require_auth();", "require_auth(e, &spender);")
    wrapper = replace(wrapper, "from.require_auth();", "require_auth(e, &from);")
    wrapper = replace(wrapper, "storage::extend_instance(&e);", "extend_instance(e);")
    wrapper = replace(
        wrapper,
        f"pool::execute_submit(&e, &from, &spender, &to, requests, {allowance})",
        f"execute_submit(e, &from, &spender, &to, requests, {allowance})",
    )
    return wrapper

submit_direct = endpoint("submit", "false")
submit_allowance = endpoint("submit_with_allowance", "true")

sections = [
    "// Generated using ../source_slice.py from the Blend V2 pool source.",
    "\n".join(constants),
    "\n\n".join(types),
    f"impl Positions {{\n{empty}\n}}",
    f"impl User {{\n{user_load}\n\n{user_store}\n}}",
    f"impl Reserve {{\n{reserve_store}\n}}",
    f"impl Pool {{\n{cache_store}\n}}",
    "pub mod storage {\n    use super::*;\n\n" + "\n\n".join([get_default, get_user, set_user, get_reserve, set_reserve]) + "\n}",
    getter,
    submit,
    submit_direct,
    submit_allowance,
]
(AUDIT / "source_slice.rs").write_text("\n\n".join(sections) + "\n")
