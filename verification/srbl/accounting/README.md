# Blend V2 pool share accounting

The audit crate imports Blend V2's original `pool/src/pool/user.rs` at revision `0bf9b74d22affa230554c0422d29936011c61e75`. In the production request path, `submit` and `submit_with_allowance` enter `build_actions_from_request`, which calls the six methods below for supply, collateral and liabilities.

| Methods | Equal change checked in Lean |
| --- | --- |
| `add_supply`, `remove_supply` | User supply shares and reserve `b_supply` |
| `add_collateral`, `remove_collateral` | User collateral shares and reserve `b_supply` |
| `add_liabilities`, `remove_liabilities` | User liability shares and reserve `d_supply` |

For each action that succeeds in the model, both values move by the exact share amount passed to the Rust method. A seventh theorem checks that a successful supply mint preserves the difference between `b_supply` and that user's supply shares. After the two extracted deltas were available, `srbl prove --provider codex` supplied `omega` and passed Lean's checks on attempt 1.

The audit crate projects the reserve structure onto fields used by these methods. Its Lean bindings model SDK map reads, writes and removals using a list. The emissions call is modeled as a successful return and carries no ledger effects. The in-memory results leave persistence, the reserve cache, the SDK implementation, token transfers and share-to-asset rounding outside their scope.

The local-Wasm regression uses Blend's own fixture to supply, supply collateral, borrow, repay, withdraw collateral and withdraw on one reserve. It exercises both public submission methods and queries the stored positions and totals after every action. In that scenario, the reserve totals match the sum of the two participants' relevant shares.

## Reproduce

Use the pinned Charon and Aeneas bundle in `AENEAS_HOME` and put Soroban Lean at revision `811e606` beside the Blend checkout. From the Blend root, run these checks with Rust `1.81.0`.

```bash
export RUSTUP_TOOLCHAIN=1.81.0
make
srbl extract --manifest srbl.accounting.json --out .srbl/accounting-extract
for file in Funs.lean Types.lean; do
  cmp "verification/srbl/accounting/lean/BlendAccounting/$file" ".srbl/accounting-extract/BlendAccounting/$file"
done
srbl statements --manifest srbl.accounting.json --out .srbl/accounting-review
cmp verification/srbl/accounting/theorems.lock.json .srbl/accounting-review/theorems.lock.json
cargo test --locked -p test-suites --test test_srbl_share_accounting
```

The theorem checks and Wasm regression run separately because Blend keeps its Wasm tests in the `test-suites` package and the single-contract `srbl verify` command expects them in the contract package.
