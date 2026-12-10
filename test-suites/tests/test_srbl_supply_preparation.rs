use pool::{PoolDataKey, Request, RequestType};
use soroban_sdk::{testutils::Address as _, vec, Address};
use test_suites::{create_fixture_with_data, test_fixture::TokenIndex};

#[test]
fn wasm_single_supply_uses_amount_and_rounds_shares_down() {
    let fixture = create_fixture_with_data(true);
    let pool_fixture = &fixture.pools[0];
    let pool = &pool_fixture.pool;
    let user = Address::generate(&fixture.env);
    let token = &fixture.tokens[TokenIndex::WETH];
    let index = pool_fixture.reserves[&TokenIndex::WETH];

    let selected_rate = 1_500_000_000_000;
    let mut baseline = fixture.read_reserve_data(0, TokenIndex::WETH);
    baseline.b_rate = selected_rate;
    baseline.last_time = fixture.env.ledger().timestamp();
    fixture.env.as_contract(&pool.address, || {
        fixture
            .env
            .storage()
            .persistent()
            .set(&PoolDataKey::ResData(token.address.clone()), &baseline);
    });
    token.mint(&user, &25);

    for (allowance, amount, minted) in [(false, 11, 7), (true, 14, 9)] {
        let before = pool.get_positions(&user);
        let reserve_before = fixture.read_reserve_data(0, TokenIndex::WETH);
        let user_cash = token.balance(&user);
        let pool_cash = token.balance(&pool.address);
        let request = vec![
            &fixture.env,
            Request {
                request_type: RequestType::Supply as u32,
                address: token.address.clone(),
                amount,
            },
        ];
        let returned = if allowance {
            token.approve(
                &user,
                &pool.address,
                &amount,
                &fixture.env.ledger().sequence(),
            );
            pool.submit_with_allowance(&user, &user, &user, &request)
        } else {
            pool.submit(&user, &user, &user, &request)
        };

        let expected = before.supply.get(index).unwrap_or(0) + minted;
        let stored = pool.get_positions(&user);
        assert_eq!(returned.supply.get(index), Some(expected));
        assert_eq!(stored.supply.get(index), Some(expected));
        assert_eq!(stored.collateral, before.collateral);
        assert_eq!(stored.liabilities, before.liabilities);
        let reserve_after = fixture.read_reserve_data(0, TokenIndex::WETH);
        assert_eq!(reserve_after.b_supply, reserve_before.b_supply + minted);
        assert_eq!(reserve_after.d_supply, reserve_before.d_supply);
        assert_eq!(reserve_after.b_rate, selected_rate);
        assert_eq!(token.balance(&user), user_cash - amount);
        assert_eq!(token.balance(&pool.address), pool_cash + amount);
    }

    let positions = pool.get_positions(&user);
    let reserve = fixture.read_reserve_data(0, TokenIndex::WETH);
    let pool_cash = token.balance(&pool.address);
    let assert_prestate = |user_cash| {
        let after = pool.get_positions(&user);
        assert_eq!(after.supply, positions.supply);
        assert_eq!(after.collateral, positions.collateral);
        assert_eq!(after.liabilities, positions.liabilities);
        let reserve_after = fixture.read_reserve_data(0, TokenIndex::WETH);
        assert_eq!(reserve_after.b_supply, reserve.b_supply);
        assert_eq!(reserve_after.d_supply, reserve.d_supply);
        assert_eq!(token.balance(&user), user_cash);
        assert_eq!(token.balance(&pool.address), pool_cash);
        assert_eq!(token.allowance(&user, &pool.address), 0);
    };
    // This request can prepare shares, but its source account cannot fund settlement.
    let request = vec![
        &fixture.env,
        Request {
            request_type: RequestType::Supply as u32,
            address: token.address.clone(),
            amount: 11,
        },
    ];
    assert!(pool.try_submit(&user, &user, &user, &request).is_err());
    assert_prestate(0);
    token.mint(&user, &11);
    assert!(pool
        .try_submit_with_allowance(&user, &user, &user, &request)
        .is_err());
    assert_prestate(11);
}
