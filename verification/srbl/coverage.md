# Blend V2 verification coverage

Source revision `0bf9b74d22affa230554c0422d29936011c61e75`. `srbl discover` read 27 pool, 17 backstop, and 3 pool factory entrypoints from Wasm. Endpoint names identify callers and regression coverage. The Lean statements attach to specific extracted helpers and their stated model assumptions.

| Area | Lean evidence | Runtime evidence |
| --- | --- | --- |
| Amount validation | The extracted helper succeeds exactly for nonnegative `i128` amounts. | Wasm `submit` and `submit_with_allowance` return error 8 on the tested negative inputs. |
| Pool share accounting | Six supply, collateral and liability mutations change the selected user shares and the reserve share total by the same amount. Supply mint preserves the modeled reconciliation gap. | The two submission methods exercise six request types. Both users' persisted positions reconcile with the queried reserve totals after every tested call. |
| Reserve conversions | The six nominal bToken and dToken conversion helpers use the checked floor/ceiling formulas. Successful up/down quotes differ by at most one unit. Same-rate supply and debt quote round trips obey their respective bounds. | Eight upstream native conversion tests and two audit-native tests. |
| Backstop accounting | Seven local balance theorems check deltas, sufficient covered amounts, unqueued shares and a complete local reconciliation cycle. | `srbl suite` rebuilds all three Wasm artifacts and passes two deposit, queue, dequeue, requeue and withdrawal cycles. It checks the public pool totals and LP token balances. |
| Liquidations | Five helper theorems check auction type dispatch, invalid types, the accepted fill percentage range, and rejection before a self-fill reads auction state. | Six tests passed, including two using the deployed local Wasm. Cases cover partial/full fills, guard rejections, and stale deletion at the 499/500-ledger boundary. |

## Remaining endpoint proofs

The pool's storage adapters, token transfers, batched request composition, flash-loan callback, accrual and index updates, `gulp`, emissions and claims still need end-to-end proofs. Liquidation pricing, health-factor handling, partial-fill conservation, and settlement do too. Reserve conversion proofs use the existing i128/i256 rounding models. The pool accounting lane uses an SDK map model and assumes successful emissions calls. The test fixtures provide local host state and test authorizations.

[Amount guard](README.md) · [Pool accounting](accounting/README.md) · [Conversions](shares/README.md) · [Backstop](backstop-balance/README.md) · [Liquidation](liquidation/README.md)
