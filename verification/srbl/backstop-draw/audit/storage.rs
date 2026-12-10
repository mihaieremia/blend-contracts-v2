use super::PoolBalance;
use soroban_sdk::{Address, Env};

pub(crate) fn get_pool_balance(env: &Env, pool: &Address) -> PoolBalance {
    let (shares, tokens, q4w) = blend_draw_ports::get_balance(env, pool);
    PoolBalance { shares, tokens, q4w }
}

pub(crate) fn set_pool_balance(env: &mut Env, pool: &Address, balance: &PoolBalance) {
    blend_draw_ports::set_balance(env, pool, (balance.shares, balance.tokens, balance.q4w));
}
