# Blend V2 liquidation guards

Blend production source is pinned to commit `0bf9b74d22affa230554c0422d29936011c61e75`. The audit crate imports `pool/src/auctions/auction.rs`, `pool/src/constants.rs`, and `pool/src/errors.rs` directly. Checkout `soroban-lean` at `811e606` next to the Blend V2 checkout and use the Charon and Aeneas release pinned by `srbl doctor`.

## Checked in Lean

- The auction-type decoder maps 0, 1, and 2 to user liquidation, bad debt, and interest. Every other unsigned 32-bit discriminator fails.
- The scaler rejects 0 and percentages greater than 100. A successful scaler result requires a percentage from 1 through 100 after the caller converts it to `u64`.
- The fill helper rejects an auction user whose modeled address equals the filler's address before loading the stored auction.

The audit models address equality as equality on address identifiers. Unmodeled storage, fixed-point math, map updates, and position transfer ports are explicit failures in this extraction. These proofs use the guard paths before those effects. They do not establish quote pricing, partial-fill conservation, health-factor handling, reserve or position changes, backstop settlement, or transaction rollback.

The live Codex run filled the normalized range proof's arithmetic step with `omega`, which `srbl prove` accepted on its first attempt.

## Pool ABI and Wasm regressions

The `srbl discover` inventory found 27 exports. The table links the exported names to the imported helpers by following the production Rust call sites. The audit crate imports helpers, so its static inventory does not include the exported wrappers.

| Wasm export | Evidence |
| --- | --- |
| `new_auction` | Calls the decoded auction type branch. Wasm tests create user liquidations, bad-debt and interest auctions, and check error 1200 for an unknown type. |
| `submit`, `submit_with_allowance` | Route fill requests to `auctions::fill`. Wasm tests check error 1200 for 0 and 101, and `submit` checks error 1211 for self-fill and an unchanged stored quote. The liquidation scenario also exercises successful partial and full fills and observes resulting positions. |
| `flash_loan` | Calls the same fill helper while processing requests. Wasm checks the rejection of 0 and 101 and observes that the filler positions stay unchanged. |
| `get_auction`, `del_auction` | Separate Wasm test checks that an auction is readable after deletion is rejected at age 499 and becomes unavailable after deletion at age 500. |
| `bad_debt` | Present in the ABI. Direct bad-debt execution remains outside the guard proofs. |

## Reproduce

From the repository root, set `AENEAS_HOME` to the pinned release first.

```bash
srbl extract --manifest srbl.liquidation.json --out .srbl/liquidation-reextract
srbl statements --manifest srbl.liquidation.json --out .srbl/liquidation-review
cmp verification/srbl/liquidation/theorems.lock.json .srbl/liquidation-review/theorems.lock.json

make
srbl discover --wasm target/wasm32-unknown-unknown/release/pool.wasm \
  --rust-inventory .srbl/liquidation-reextract/rust-inventory.json
cargo test --locked -p test-suites --test test_liquidation
```

The generated Lean files keep relative Blend source spans and normalize absolute SDK source prefixes to `<aeneas-bridge>/`, matching the comparison performed by `srbl verify`. The standalone `verify` command expects the Wasm regression in the pool package, while Blend keeps this regression in the separate `test-suites` package. The commands above check extraction, theorems, and Wasm tests separately.
