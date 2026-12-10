use pool::{Request, RequestType};
use soroban_sdk::{vec, Error, String};
use test_suites::test_fixture::{TestFixture, TokenIndex};

#[test]
fn wasm_pool_rejects_negative_request_amounts() {
    let mut fixture = TestFixture::create(true);
    fixture.create_pool(
        String::from_str(&fixture.env, "AmountGuard"),
        1_000_000,
        6,
        0,
    );
    let pool = &fixture.pools[0].pool;
    let user = &fixture.bombadil;
    let asset = &fixture.tokens[TokenIndex::USDC].address;
    let expected_error = Some(Ok(Error::from_contract_error(8)));

    for amount in [-1, i128::MIN] {
        let requests = vec![
            &fixture.env,
            Request {
                request_type: RequestType::Supply as u32,
                address: asset.clone(),
                amount,
            },
        ];
        assert_eq!(
            pool.try_submit(user, user, user, &requests).err(),
            expected_error
        );
        assert_eq!(
            pool.try_submit_with_allowance(user, user, user, &requests)
                .err(),
            expected_error
        );
    }
}
