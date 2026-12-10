// Generated using ../source_slice.py from the Blend V2 pool source.

const ONE_DAY_LEDGERS: u32 = 17280;
const LEDGER_THRESHOLD_SHARED: u32 = ONE_DAY_LEDGERS * 45;
const LEDGER_BUMP_SHARED: u32 = LEDGER_THRESHOLD_SHARED + ONE_DAY_LEDGERS;
const LEDGER_THRESHOLD_USER: u32 = ONE_DAY_LEDGERS * 100;
const LEDGER_BUMP_USER: u32 = LEDGER_THRESHOLD_USER + 20 * ONE_DAY_LEDGERS;

#[derive(Clone)]
pub struct Positions {
    pub liabilities: Map<u32, i128>, // Map of Reserve Index to liability share balance
    pub collateral: Map<u32, i128>,  // Map of Reserve Index to collateral supply share balance
    pub supply: Map<u32, i128>,      // Map of Reserve Index to non-collateral supply share balance
}

#[derive(Clone)]
pub struct ReserveData {
    pub d_rate: i128,   // the conversion rate from dToken to underlying with 12 decimals
    pub b_rate: i128,   // the conversion rate from bToken to underlying with 12 decimals
    pub ir_mod: i128,   // the interest rate curve modifier with 7 decimals
    pub b_supply: i128, // the total supply of b tokens, in the underlying token's decimals
    pub d_supply: i128, // the total supply of d tokens, in the underlying token's decimals
    pub backstop_credit: i128, // the amount of underlying tokens currently owed to the backstop
    pub last_time: u64, // the last block the data was updated
}

#[derive(Clone)]
pub enum PoolDataKey {
    Positions(Address),
    ResData(Address),
}

impl Positions {
    pub fn env_default(e: &Env) -> Self {
        Positions {
            liabilities: Map::new(&e.sdk),
            collateral: Map::new(&e.sdk),
            supply: Map::new(&e.sdk),
        }
    }
}

impl User {
    pub fn load(e: &mut Env, address: &Address) -> Self {
        User {
            address: address.clone(),
            positions: storage::get_user_positions(e, address),
        }
    }

    pub fn store(&self, e: &mut Env) {
        storage::set_user_positions(e, &self.address, &self.positions);
    }
}

impl Reserve {
    pub fn store(&self, e: &mut Env) {
        storage::set_res_data(e, &self.asset, &self.data);
    }
}

impl Pool {
    pub fn store_cached_reserves(&self, e: &mut Env) {
        for address in self.reserves_to_store.iter() {
            let reserve = match self.reserves.get(address) {
                Some(reserve) => reserve,
                None => panic_with_error!(e, PoolError::InternalReserveNotFound),
            };
            reserve.store(e);
        }
    }
}

pub mod storage {
    use super::*;

fn get_persistent_default(e: &mut Env, key: &PoolDataKey, bump_threshold: u32, bump_amount: u32) -> Positions {
    if let Some(result) = e.get_positions(key) {
        e.extend_ttl(key, bump_threshold, bump_amount);
        result
    } else {
        Positions::env_default(e)
    }
}

pub fn get_user_positions(e: &mut Env, user: &Address) -> Positions {
    let key = PoolDataKey::Positions(user.clone());
    get_persistent_default(
        e,
        &key,
        LEDGER_THRESHOLD_USER,
        LEDGER_BUMP_USER,
    )
}

pub fn set_user_positions(e: &mut Env, user: &Address, positions: &Positions) {
    let key = PoolDataKey::Positions(user.clone());
    e.set_positions(&key, positions);
    e.extend_ttl(&key, LEDGER_THRESHOLD_USER, LEDGER_BUMP_USER);
}

pub fn get_res_data(e: &mut Env, asset: &Address) -> ReserveData {
    let key = PoolDataKey::ResData(asset.clone());
    e.extend_ttl(&key, LEDGER_THRESHOLD_SHARED, LEDGER_BUMP_SHARED);
    match e.get_reserve_data(&key) {
        Some(data) => data,
        None => panic!("missing reserve data"),
    }
}

pub fn set_res_data(e: &mut Env, asset: &Address, data: &ReserveData) {
    let key = PoolDataKey::ResData(asset.clone());
    e.set_reserve_data(&key, data);
    e.extend_ttl(&key, LEDGER_THRESHOLD_SHARED, LEDGER_BUMP_SHARED);
}
}

pub fn get_positions(e: &mut Env, address: Address) -> Positions {
        storage::get_user_positions(e, &address)
    }

pub fn execute_submit(
    e: &mut Env,
    from: &Address,
    spender: &Address,
    to: &Address,
    requests: PreparedActions,
    use_allowance: bool,
) -> Positions {
    if from == &e.current_contract_address()
        || spender == &e.current_contract_address()
        || to == &e.current_contract_address()
    {
        panic_with_error!(e, &PoolError::BadRequest);
    }
    let mut pool = Pool::load(e);
    let mut from_state = User::load(e, from);

    let prev_positions_count = from_state.positions.effective_count();

    let actions = build_actions_from_request(e, &mut pool, &mut from_state, requests);

    validate_submit(
        e,
        &mut pool,
        &from_state,
        prev_positions_count,
        actions.check_health,
        &actions.check_max_util,
    );

    if use_allowance {
        handle_transfer_with_allowance(e, &actions, spender, to);
    } else {
        handle_transfers(e, &actions, spender, to);
    }

    // store updated info to ledger
    pool.store_cached_reserves(e);
    from_state.store(e);

    from_state.positions
}

pub fn submit(
        e: &mut Env,
        from: Address,
        spender: Address,
        to: Address,
        requests: PreparedActions,
    ) -> Positions {
        extend_instance(e);
        require_auth(e, &spender);
        if from != spender {
            require_auth(e, &from);
        }

        execute_submit(e, &from, &spender, &to, requests, false)
    }

pub fn submit_with_allowance(
        e: &mut Env,
        from: Address,
        spender: Address,
        to: Address,
        requests: PreparedActions,
    ) -> Positions {
        extend_instance(e);
        require_auth(e, &spender);
        if from != spender {
            require_auth(e, &from);
        }

        execute_submit(e, &from, &spender, &to, requests, true)
    }
