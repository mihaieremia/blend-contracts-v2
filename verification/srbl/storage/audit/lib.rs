#![no_std]

use soroban_sdk::{panic_with_error, Map, Vec};

#[path = "../../../../pool/src/errors.rs"]
pub mod errors;
use errors::PoolError;

pub type Address = u32;

/// Audit-only projection of the persistent values touched during commit.
pub struct Env {
    pub sdk: soroban_sdk::Env,
    pub contract: Address,
    pub positions: Map<Address, Positions>,
    pub reserve_data: Map<Address, ReserveData>,
}

impl Env {
    pub fn current_contract_address(&self) -> Address {
        self.contract
    }

    pub fn set_positions(&mut self, key: &PoolDataKey, value: &Positions) {
        match key {
            PoolDataKey::Positions(user) => self.positions.set(*user, value.clone()),
            PoolDataKey::ResData(_) => panic!("positions write with reserve key"),
        }
    }

    pub fn get_positions(&self, key: &PoolDataKey) -> Option<Positions> {
        match key {
            PoolDataKey::Positions(user) => self.positions.get(*user),
            PoolDataKey::ResData(_) => panic!("positions read with reserve key"),
        }
    }

    pub fn set_reserve_data(&mut self, key: &PoolDataKey, value: &ReserveData) {
        match key {
            PoolDataKey::ResData(asset) => self.reserve_data.set(*asset, value.clone()),
            PoolDataKey::Positions(_) => panic!("reserve write with positions key"),
        }
    }

    pub fn get_reserve_data(&self, key: &PoolDataKey) -> Option<ReserveData> {
        match key {
            PoolDataKey::ResData(asset) => self.reserve_data.get(*asset),
            PoolDataKey::Positions(_) => panic!("reserve read with positions key"),
        }
    }

    // Assume the TTL call succeeded. It does not change the stored value.
    pub fn extend_ttl(&mut self, _: &PoolDataKey, _: u32, _: u32) {}
}

pub struct User {
    pub address: Address,
    pub positions: Positions,
}

#[derive(Clone)]
pub struct Reserve {
    pub asset: Address,
    pub data: ReserveData,
}

pub struct Pool {
    pub reserves: Map<Address, Reserve>,
    pub reserves_to_store: Vec<Address>,
}

/// State at the end of action construction on a successful submission.
pub struct PreparedActions {
    pub positions: Positions,
    pub reserves: Map<Address, Reserve>,
    pub reserves_to_store: Vec<Address>,
}

pub struct Actions {
    check_health: bool,
    check_max_util: Vec<Address>,
}

impl Positions {
    pub fn effective_count(&self) -> u32 {
        // The check is an external boundary; its outcome is assumed successful.
        0
    }
}

impl Pool {
    pub fn load(e: &Env) -> Self {
        // Empty initial cache; the actual request path supplies the final cache.
        // SDK Map::new and Vec::new only require some valid environment handle.
        Pool {
            reserves: Map::new(&e.sdk),
            reserves_to_store: Vec::new(&e.sdk),
        }
    }
}

pub fn build_actions_from_request(
    e: &Env,
    pool: &mut Pool,
    user: &mut User,
    prepared: PreparedActions,
) -> Actions {
    pool.reserves = prepared.reserves;
    pool.reserves_to_store = prepared.reserves_to_store;
    user.positions = prepared.positions;
    Actions {
        check_health: false,
        check_max_util: Vec::new(&e.sdk),
    }
}

pub fn validate_submit(_: &Env, _: &mut Pool, _: &User, _: u32, _: bool, _: &Vec<Address>) {}
pub fn handle_transfer_with_allowance(_: &Env, _: &Actions, _: &Address, _: &Address) {}
pub fn handle_transfers(_: &Env, _: &Actions, _: &Address, _: &Address) {}

pub fn extend_instance(_: &mut Env) {}
pub fn require_auth(_: &Env, _: &Address) {}

include!("source_slice.rs");
