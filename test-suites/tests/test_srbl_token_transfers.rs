use pool::{Request, RequestType};
use soroban_sdk::{testutils::Address as _, vec, Address};
use test_suites::{create_fixture_with_data, test_fixture::TokenIndex};

#[test]
fn wasm_direct_and_allowance_batches_settle_exact_token_deltas() {
    let fixture = create_fixture_with_data(true);
    let pool = &fixture.pools[0].pool;
    let token = &fixture.tokens[TokenIndex::WETH];
    let unit = 10i128.pow(token.decimals());
    let owner = Address::generate(&fixture.env);
    let spender = Address::generate(&fixture.env);
    let recipient = Address::generate(&fixture.env);
    token.mint(&spender, &(30 * unit));

    let combined = |incoming, outgoing| {
        vec![
            &fixture.env,
            Request {
                request_type: RequestType::Supply as u32,
                address: token.address.clone(),
                amount: incoming,
            },
            Request {
                request_type: RequestType::Withdraw as u32,
                address: token.address.clone(),
                amount: outgoing,
            },
        ]
    };
    let before_pool = token.balance(&pool.address);
    let before_spender = token.balance(&spender);
    let before_recipient = token.balance(&recipient);

    pool.submit(&owner, &spender, &recipient, &combined(10 * unit, 4 * unit));
    assert_eq!(token.balance(&spender), before_spender - 10 * unit);
    assert_eq!(token.balance(&recipient), before_recipient + 4 * unit);
    assert_eq!(token.balance(&pool.address), before_pool + 6 * unit);

    // In allowance mode only the net debit is approved, below the gross supply.
    token.approve(
        &spender,
        &pool.address,
        &(6 * unit),
        &fixture.env.ledger().sequence(),
    );
    pool.submit_with_allowance(&owner, &spender, &recipient, &combined(10 * unit, 4 * unit));
    assert_eq!(token.balance(&spender), before_spender - 16 * unit);
    assert_eq!(token.balance(&recipient), before_recipient + 4 * unit);
    assert_eq!(token.balance(&pool.address), before_pool + 12 * unit);
    assert_eq!(token.allowance(&spender, &pool.address), 0);

    pool.submit_with_allowance(&owner, &spender, &recipient, &combined(2 * unit, 4 * unit));
    assert_eq!(token.balance(&spender), before_spender - 16 * unit);
    assert_eq!(token.balance(&recipient), before_recipient + 6 * unit);
    assert_eq!(token.balance(&pool.address), before_pool + 10 * unit);

    pool.submit_with_allowance(&owner, &spender, &recipient, &combined(2 * unit, 2 * unit));
    assert_eq!(token.balance(&spender), before_spender - 16 * unit);
    assert_eq!(token.balance(&recipient), before_recipient + 6 * unit);
    assert_eq!(token.balance(&pool.address), before_pool + 10 * unit);
}

#[test]
fn wasm_failed_batches_preserve_balances_positions_and_allowance() {
    let fixture = create_fixture_with_data(true);
    let pool = &fixture.pools[0].pool;
    let user = Address::generate(&fixture.env);
    let token_a = &fixture.tokens[TokenIndex::WETH];
    let token_b = &fixture.tokens[TokenIndex::XLM];
    let (first, second) = if token_a.address < token_b.address {
        (token_a, token_b)
    } else {
        (token_b, token_a)
    };
    let first_amount = 10i128.pow(first.decimals());
    let second_amount = 10i128.pow(second.decimals());
    first.mint(&user, &first_amount);
    second.mint(&user, &second_amount);
    first.approve(
        &user,
        &pool.address,
        &first_amount,
        &fixture.env.ledger().sequence(),
    );

    let before_positions = pool.get_positions(&user);
    let before_first_supply = pool.get_reserve(&first.address).data.b_supply;
    let before_second_supply = pool.get_reserve(&second.address).data.b_supply;
    let before_first_pool = first.balance(&pool.address);
    let before_second_pool = second.balance(&pool.address);

    let requests = vec![
        &fixture.env,
        Request {
            request_type: RequestType::Supply as u32,
            address: first.address.clone(),
            amount: first_amount,
        },
        Request {
            request_type: RequestType::Supply as u32,
            address: second.address.clone(),
            amount: second_amount,
        },
    ];
    assert!(pool
        .try_submit_with_allowance(&user, &user, &user, &requests)
        .is_err());

    let assert_original = || {
        assert_eq!(first.balance(&user), first_amount);
        assert_eq!(second.balance(&user), second_amount);
        assert_eq!(first.balance(&pool.address), before_first_pool);
        assert_eq!(second.balance(&pool.address), before_second_pool);
        assert_eq!(first.allowance(&user, &pool.address), first_amount);
        assert_eq!(second.allowance(&user, &pool.address), 0);
        assert_eq!(
            pool.get_reserve(&first.address).data.b_supply,
            before_first_supply
        );
        assert_eq!(
            pool.get_reserve(&second.address).data.b_supply,
            before_second_supply
        );
        let after_positions = pool.get_positions(&user);
        assert_eq!(after_positions.supply, before_positions.supply);
        assert_eq!(after_positions.collateral, before_positions.collateral);
        assert_eq!(after_positions.liabilities, before_positions.liabilities);
    };
    assert_original();

    // The gross direct path also fails atomically if its second leg cannot be funded.
    let mut insufficient = requests;
    insufficient.set(
        1,
        Request {
            request_type: RequestType::Supply as u32,
            address: second.address.clone(),
            amount: second_amount + 1,
        },
    );
    assert!(pool.try_submit(&user, &user, &user, &insufficient).is_err());
    assert_original();
}
