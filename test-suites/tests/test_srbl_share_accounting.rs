use pool::{Positions, Request, RequestType};
use soroban_sdk::{testutils::Address as _, vec, Address};
use test_suites::{create_fixture_with_data, test_fixture::TokenIndex};

fn balances(positions: &Positions, index: u32) -> (i128, i128, i128) {
    (
        positions.supply.get(index).unwrap_or(0),
        positions.collateral.get(index).unwrap_or(0),
        positions.liabilities.get(index).unwrap_or(0),
    )
}

#[test]
fn wasm_reserve_totals_reconcile_with_user_shares() {
    reserve_totals_reconcile_with_user_shares(true);
}

#[test]
fn native_reserve_totals_reconcile_with_user_shares() {
    reserve_totals_reconcile_with_user_shares(false);
}

fn reserve_totals_reconcile_with_user_shares(wasm: bool) {
    let fixture = create_fixture_with_data(wasm);
    let pool_fixture = &fixture.pools[0];
    let pool = &pool_fixture.pool;
    let whale = &fixture.users[0];
    let user = Address::generate(&fixture.env);
    let asset = &fixture.tokens[TokenIndex::WETH];
    let index = pool_fixture.reserves[&TokenIndex::WETH];
    let unit = 10i128.pow(asset.decimals());
    asset.mint(&user, &(10 * unit));

    let actions = [
        (RequestType::Supply, unit, true, 0, true),
        (RequestType::Supply, unit / 2, false, 0, true),
        (RequestType::SupplyCollateral, 2 * unit, true, 1, true),
        (RequestType::Borrow, unit / 10, false, 2, true),
        (RequestType::Repay, unit / 20, true, 2, false),
        (RequestType::Repay, unit / 40, false, 2, false),
        (RequestType::WithdrawCollateral, unit / 5, false, 1, false),
        (RequestType::Withdraw, unit / 5, false, 0, false),
    ];

    let mut previous_position = balances(&pool.get_positions(&user), index);
    let mut previous_totals = pool.get_reserve(&asset.address).data;
    for (action, amount, allowance, position_field, increases) in actions {
        let before = balances(&pool.get_positions(&user), index);
        let before_reserve = pool.get_reserve(&asset.address).data;
        assert_eq!(before, previous_position);
        assert_eq!(before_reserve.b_supply, previous_totals.b_supply);
        assert_eq!(before_reserve.d_supply, previous_totals.d_supply);
        let requests = vec![
            &fixture.env,
            Request {
                request_type: action as u32,
                address: asset.address.clone(),
                amount,
            },
        ];
        let result = if allowance {
            asset.approve(
                &user,
                &pool.address,
                &amount,
                &fixture.env.ledger().sequence(),
            );
            pool.submit_with_allowance(&user, &user, &user, &requests)
        } else {
            pool.submit(&user, &user, &user, &requests)
        };

        let after = balances(&pool.get_positions(&user), index);
        assert_eq!(after, balances(&result, index));
        let deltas = [after.0 - before.0, after.1 - before.1, after.2 - before.2];
        for (field, delta) in deltas.iter().enumerate() {
            if field == position_field {
                assert!(if increases { *delta > 0 } else { *delta < 0 });
            } else {
                assert_eq!(*delta, 0);
            }
        }

        let after_reserve = pool.get_reserve(&asset.address).data;
        assert_eq!(
            after_reserve.b_supply - before_reserve.b_supply,
            deltas[0] + deltas[1]
        );
        assert_eq!(after_reserve.d_supply - before_reserve.d_supply, deltas[2]);
        let whale_after = balances(&pool.get_positions(whale), index);
        assert_eq!(
            after_reserve.b_supply,
            after.0 + after.1 + whale_after.0 + whale_after.1
        );
        assert_eq!(after_reserve.d_supply, after.2 + whale_after.2);
        previous_position = after;
        previous_totals = after_reserve;
    }
}
