# Blend ordinary Supply request preparation

Source revision `0bf9b74d22affa230554c0422d29936011c61e75`. The extracted slice retains the production request loop, decoder, ordinary `Supply` arm, status gates, floor conversions, position mutation, cap check, and reserve cache and gross transfer construction. One raw request with kind 0 and the selected reserve's identifier replaces the externally prepared action input for this lane.

## Lean results

For a successful supply, the selected reserve must be enabled and the pool status at most 3. Let `a` denote the requested underlying amount and `r` the positive bToken index. The checked floor quote issues `(a * 10^12) / r` shares. The theorem constructs a complete success result when the arithmetic fits, the share issue is positive, and the final underlying supply stays within the cap.

The output credits the same shares to the selected user position and the reserve's `b_supply`. It marks the selected reserve for a write, preserves the user's collateral and debt positions and the reserve's `d_supply`, and schedules gross incoming tokens equal to the full input amount with no outgoing tokens. No prepared position, reserve delta, or transfer amount is supplied by the caller.

Cache miss loads a given selected reserve snapshot with the same asset identifier. That snapshot represents an already-accrued reserve. The projection uses a list model for SDK maps and vectors and the checked i128/i256 rounding model. Emissions and event calls return successfully in the Lean model. Other request kinds fail inside the audit slice. Accrual, broader request batches, endpoint validation after preparation, token execution, and transaction commit are separate obligations.

## Wasm evidence

The compiled pool fixture seeds a rate of 1.5 and the current ledger timestamp in the selected reserve. The direct public call transfers 11 units and issues 7 shares. The allowance call transfers 14 units and issues 9 shares. The fixture checks the user and pool token balances, returned and stored positions, exact raw reserve share total changes, and unchanged debt supply.

## Reproduce

Use the pinned extractor from `srbl doctor` and the sibling `soroban-lean` checkout at revision `811e606`. Start in the Blend checkout root with fresh output directories.

```bash
python3 verification/srbl/request-preparation/source_slice.py
srbl extract --manifest srbl.request-preparation.json --out .srbl/prep-fresh
for file in Funs.lean Types.lean; do
  sed -E "s#(Source: ')[^']*/aeneas-bridge/#\\1<aeneas-bridge>/#" \
    ".srbl/prep-fresh/BlendPreparation/$file" | \
    diff -u "verification/srbl/request-preparation/lean/BlendPreparation/$file" -
done
srbl statements --manifest srbl.request-preparation.json --out .srbl/prep-statements
cmp verification/srbl/request-preparation/theorems.lock.json .srbl/prep-statements/theorems.lock.json

RUSTUP_TOOLCHAIN=1.81.0 make
RUSTUP_TOOLCHAIN=1.81.0 cargo test --locked -p test-suites --test test_srbl_supply_preparation
```
