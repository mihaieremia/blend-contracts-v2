use blend_shares_audit::{Reserve, ReserveConfig, ReserveData, SCALAR_12};
use soroban_sdk::{Address, Env, String};

fn reserve(env: &Env, rate: i128) -> Reserve {
    let asset = Address::from_string(&String::from_str(
        env,
        "GAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAWHF",
    ));
    Reserve {
        asset,
        config: ReserveConfig {
            index: 0,
            decimals: 7,
            c_factor: 0,
            l_factor: 0,
            util: 0,
            max_util: 0,
            r_base: 0,
            r_one: 0,
            r_two: 0,
            r_three: 0,
            reactivity: 0,
            supply_cap: i128::MAX,
            enabled: true,
        },
        data: ReserveData {
            d_rate: rate,
            b_rate: rate,
            ir_mod: 0,
            b_supply: 0,
            d_supply: 0,
            backstop_credit: 0,
            last_time: 0,
        },
        scalar: 10_000_000,
    }
}

#[test]
fn directional_rounding_and_same_rate_round_trips() {
    let env = Env::default();
    let reserve = reserve(&env, SCALAR_12 + SCALAR_12 / 2);
    let assets = 5;

    let supply_floor = reserve.to_b_token_down(&env, assets);
    assert_eq!(supply_floor, 3);
    assert_eq!(reserve.to_b_token_up(&env, assets), 4);
    assert_eq!(reserve.to_asset_from_b_token(&env, supply_floor), 4);

    let debt_ceil = reserve.to_d_token_up(&env, assets);
    assert_eq!(debt_ceil, 4);
    assert_eq!(reserve.to_d_token_down(&env, assets), 3);
    assert_eq!(reserve.to_asset_from_d_token(&env, 3), 5);
    assert_eq!(reserve.to_asset_from_d_token(&env, debt_ceil), 6);
}

#[test]
fn proportional_conversion_survives_intermediate_i128_overflow() {
    let env = Env::default();
    let reserve = reserve(&env, SCALAR_12);
    let value = i128::MAX;
    assert!(value.checked_mul(SCALAR_12).is_none());

    assert_eq!(reserve.to_asset_from_b_token(&env, value), value);
    assert_eq!(reserve.to_asset_from_d_token(&env, value), value);
    assert_eq!(reserve.to_b_token_down(&env, value), value);
    assert_eq!(reserve.to_b_token_up(&env, value), value);
    assert_eq!(reserve.to_d_token_down(&env, value), value);
    assert_eq!(reserve.to_d_token_up(&env, value), value);
}
