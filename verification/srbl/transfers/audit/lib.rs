#![no_std]

use soroban_sdk::{panic_with_error, Address, Env as SdkEnv, Map, Vec};

#[path = "../../../../pool/src/errors.rs"]
pub mod errors;
use errors::PoolError;

pub enum TokenCall {
    Direct(Address, Address, Address, i128),
    WithAllowance(Address, Address, Address, Address, i128),
}

struct TokenClient {
    token: Address,
}

impl TokenClient {
    fn new(_: &Env, token: &Address) -> Self {
        Self {
            token: token.clone(),
        }
    }

    fn transfer(&self, journal: &mut Vec<TokenCall>, from: &Address, to: &Address, amount: &i128) {
        journal.push_back(TokenCall::Direct(
            self.token.clone(),
            from.clone(),
            to.clone(),
            *amount,
        ));
    }

    fn transfer_from(
        &self,
        journal: &mut Vec<TokenCall>,
        spender: &Address,
        from: &Address,
        to: &Address,
        amount: &i128,
    ) {
        journal.push_back(TokenCall::WithAllowance(
            self.token.clone(),
            spender.clone(),
            from.clone(),
            to.clone(),
            *amount,
        ));
    }
}

#[derive(Clone)]
pub struct Actions {
    spender_transfer: Map<Address, i128>,
    pool_transfer: Map<Address, i128>,
    check_health: bool,
    check_max_util: Vec<Address>,
}

// The transfer projection receives the other phases' outcomes and prepared batch.
// The bodies under test select and schedule token calls using that batch.
pub struct Env {
    sdk: SdkEnv,
    pool: Address,
    batch: Actions,
    positions_count_before: u32,
    positions_count_after: u32,
    ttl_ok: bool,
    validation_ok: bool,
    storage_ok: bool,
}

impl Env {
    fn current_contract_address(&self) -> Address {
        self.pool.clone()
    }
}

pub struct Request;
pub struct Positions(u32);

impl Positions {
    fn effective_count(&self) -> u32 {
        self.0
    }
}

struct Pool;
struct User {
    positions: Positions,
}

impl Pool {
    fn load(_: &Env) -> Self {
        Self
    }

    fn store_cached_reserves(&self, e: &Env) {
        assert!(e.storage_ok);
    }
}

impl User {
    fn load(e: &Env, _: &Address) -> Self {
        Self {
            positions: Positions(e.positions_count_before),
        }
    }

    fn store(&self, e: &Env) {
        assert!(e.storage_ok);
    }
}

fn build_actions_from_request(e: &Env, _: &mut Pool, user: &mut User, _: Vec<Request>) -> Actions {
    user.positions = Positions(e.positions_count_after);
    e.batch.clone()
}

fn validate_submit(e: &Env, _: &mut Pool, _: &User, _: u32, _: bool, _: &Vec<Address>) {
    assert!(e.validation_ok);
}

mod storage {
    pub fn extend_instance(e: &super::Env) {
        assert!(e.ttl_ok);
    }
}

mod pool {
    pub use super::execute_submit;
}

include!(concat!(env!("OUT_DIR"), "/submit_projection.rs"));
