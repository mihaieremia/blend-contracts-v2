// Automatically copied by source_slice.py. Do not edit.

#[derive(Clone)]
pub struct Request {
    pub request_type: u32,
    pub address: Address, // asset address or liquidatee
    pub amount: i128,
}

#[derive(Clone, PartialEq)]
#[repr(u32)]
pub enum RequestType {
    Supply = 0,
    Withdraw = 1,
    SupplyCollateral = 2,
    WithdrawCollateral = 3,
    Borrow = 4,
    Repay = 5,
    FillUserLiquidationAuction = 6,
    FillBadDebtAuction = 7,
    FillInterestAuction = 8,
    DeleteLiquidationAuction = 9,
}

impl RequestType {
    /// Convert a u32 to a RequestType
    ///
    /// ### Panics
    /// If the value is not a valid RequestType
    pub fn from_u32(e: &Env, value: u32) -> Self {
        match value {
            0 => RequestType::Supply,
            1 => RequestType::Withdraw,
            2 => RequestType::SupplyCollateral,
            3 => RequestType::WithdrawCollateral,
            4 => RequestType::Borrow,
            5 => RequestType::Repay,
            6 => RequestType::FillUserLiquidationAuction,
            7 => RequestType::FillBadDebtAuction,
            8 => RequestType::FillInterestAuction,
            9 => RequestType::DeleteLiquidationAuction,
            _ => panic_with_error!(e, PoolError::BadRequest),
        }
    }
}

pub struct Actions {
    pub spender_transfer: Map<Address, i128>,
    pub pool_transfer: Map<Address, i128>,
    pub check_health: bool,
    pub check_max_util: Vec<Address>,
}

impl Actions {
    pub fn new(e: &Env) -> Self {
        Actions {
            spender_transfer: Map::new(e),
            pool_transfer: Map::new(e),
            check_health: false,
            check_max_util: Vec::new(e),
        }
    }
    pub fn add_for_spender_transfer(&mut self, asset: &Address, amount: i128) {
        self.spender_transfer.set(
            asset.clone(),
            amount + self.spender_transfer.get(asset.clone()).unwrap_or(0),
        );
    }
}

#[derive(Clone)]
pub struct Positions {
    pub liabilities: Map<u32, i128>, // Map of Reserve Index to liability share balance
    pub collateral: Map<u32, i128>,  // Map of Reserve Index to collateral supply share balance
    pub supply: Map<u32, i128>,      // Map of Reserve Index to non-collateral supply share balance
}

pub struct User {
    pub address: Address,
    pub positions: Positions,
}

impl User {
    pub fn get_collateral(&self, reserve_index: u32) -> i128 {
        self.positions.collateral.get(reserve_index).unwrap_or(0)
    }
    pub fn get_supply(&self, reserve_index: u32) -> i128 {
        self.positions.supply.get(reserve_index).unwrap_or(0)
    }
    pub fn get_total_supply(&self, reserve_index: u32) -> i128 {
        self.get_collateral(reserve_index) + self.get_supply(reserve_index)
    }
    fn update_b_emissions(&self, e: &Env, reserve: &Reserve, amount: i128) {
        emissions::update_emissions(
            e,
            reserve.config.index * 2 + 1,
            reserve.data.b_supply,
            reserve.scalar,
            &self.address,
            amount,
        );
    }
    pub fn add_supply(&mut self, e: &Env, reserve: &mut Reserve, amount: i128) {
        if amount <= 0 {
            panic_with_error!(e, PoolError::InvalidBTokenMintAmount)
        }
        let balance = self.get_supply(reserve.config.index);
        self.update_b_emissions(e, reserve, self.get_total_supply(reserve.config.index));
        self.positions
            .supply
            .set(reserve.config.index, balance + amount);
        reserve.data.b_supply += amount;
    }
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

impl Reserve {
    pub fn require_action_allowed(&self, e: &Env, action_type: u32) {
        // disable borrowing or auction cancellation for any non-active pool and disable supplying for any frozen pool
        if !self.config.enabled {
            if action_type == RequestType::Supply as u32
                || action_type == RequestType::SupplyCollateral as u32
                || action_type == RequestType::Borrow as u32
            {
                panic_with_error!(e, PoolError::ReserveDisabled);
            }
        }
    }
    pub fn to_b_token_down(&self, e: &Env, amount: i128) -> i128 {
        amount.fixed_div_floor(e, &self.data.b_rate, &SCALAR_12)
    }
    pub fn total_supply(&self, e: &Env) -> i128 {
        self.to_asset_from_b_token(e, self.data.b_supply)
    }
    pub fn to_asset_from_b_token(&self, e: &Env, b_tokens: i128) -> i128 {
        b_tokens.fixed_mul_floor(e, &self.data.b_rate, &SCALAR_12)
    }
}

impl Pool {
    pub fn load_reserve(&mut self, e: &Env, asset: &Address, store: bool) -> Reserve {
        if store && !self.reserves_to_store.contains(asset) {
            self.reserves_to_store.push_back(asset.clone());
        }

        if let Some(reserve) = self.reserves.get(asset.clone()) {
            return reserve;
        } else {
            if self.loaded_reserve.asset != *asset {
                panic_with_error!(e, PoolError::InternalReserveNotFound);
            }
            self.loaded_reserve.clone()
        }
    }
    pub fn cache_reserve(&mut self, reserve: Reserve) {
        self.reserves.set(reserve.asset.clone(), reserve);
    }
    pub fn require_action_allowed(&self, e: &Env, action_type: u32) {
        // disable borrowing or auction cancellation for any non-active pool and disable supplying for any frozen pool
        if (self.config.status > 1 && (action_type == 4 || action_type == 9))
            || (self.config.status > 3 && (action_type == 2 || action_type == 0))
        {
            panic_with_error!(e, PoolError::InvalidPoolStatus);
        }
    }
}

fn apply_supply(
    e: &Env,
    actions: &mut Actions,
    pool: &mut Pool,
    user: &mut User,
    request: &Request,
) -> i128 {
    let mut reserve = pool.load_reserve(e, &request.address, true);
    reserve.require_action_allowed(e, request.request_type);
    let b_tokens_minted = reserve.to_b_token_down(e, request.amount);
    user.add_supply(e, &mut reserve, b_tokens_minted);
    actions.add_for_spender_transfer(&reserve.asset, request.amount);
    if reserve.total_supply(e) > reserve.config.supply_cap {
        panic_with_error!(e, PoolError::ExceededSupplyCap);
    }
    pool.cache_reserve(reserve);
    b_tokens_minted
}

pub fn build_actions_from_request(
    e: &Env,
    pool: &mut Pool,
    from_state: &mut User,
    requests: Vec<Request>,
) -> Actions {
    let mut actions = Actions::new(e);
    for request in requests.iter() {
        // verify the request is allowed
        require_nonnegative(e, &request.amount);
        pool.require_action_allowed(e, request.request_type);
        match RequestType::from_u32(e, request.request_type) {
            RequestType::Supply => {
                let b_tokens_minted = apply_supply(e, &mut actions, pool, from_state, &request);
                PoolEvents::supply(
                    e,
                    request.address.clone(),
                    from_state.address.clone(),
                    request.amount,
                    b_tokens_minted,
                );
            }
            _ => panic!("request outside the ordinary Supply projection"),
        }
    }

    actions
}
