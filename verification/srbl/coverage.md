# Blend V2 verification coverage

Source revision `0bf9b74d22affa230554c0422d29936011c61e75`. `srbl discover` read 27 pool, 17 backstop, and 3 pool factory entrypoints from Wasm. Endpoint names identify callers and regression coverage. The Lean statements attach to specific extracted helpers and their stated model assumptions.

| Area | Lean evidence | Runtime evidence |
| --- | --- | --- |
| Amount validation | The extracted helper succeeds exactly for nonnegative `i128` amounts. | Wasm `submit` and `submit_with_allowance` return error 8 on the tested negative inputs. |
| Pool share accounting | Six supply, collateral and liability mutations change the selected user shares and the reserve share total by the same amount. Supply mint preserves the modeled reconciliation gap. | The two submission methods exercise six request types. Both users' persisted positions reconcile with the queried reserve totals after every tested call. |
| Reserve conversions | The six nominal bToken and dToken conversion helpers use the checked floor/ceiling formulas. Successful up/down quotes differ by at most one unit. Same-rate supply and debt quote round trips obey their respective bounds. | Eight upstream native conversion tests and two audit-native tests. |
| Backstop accounting | Seven local balance theorems check deltas, sufficient covered amounts, unqueued shares and a complete local reconciliation cycle. | `srbl suite` rebuilds all three Wasm artifacts and passes two deposit, queue, dequeue, requeue and withdrawal cycles. It checks the public pool totals and LP token balances. |
| Liquidations | Five helper theorems check auction type dispatch, invalid types, the accepted fill percentage range, and rejection before a self-fill reads auction state. | Six tests passed, including two using the deployed local Wasm. Cases cover partial/full fills, guard rejections, and stale deletion at the 499/500-ledger boundary. |

## Endpoint connections

| Path | Checked property | Scope |
| --- | --- | --- |
| [Submission storage](storage/README.md) | The projected `submit` and `submit_with_allowance` wrappers commit the exact prepared user position and marked reserve data. The next load reads those values. Two consecutive calls expose their commits in order. | Typed storage and prepared action results under successful modeled host calls. Native and Wasm regressions check repeated supply and repayment. The reserve theorem reads raw data before public reserve accrual. |
| [Submission token transfers](transfers/README.md) | The projected public wrappers emit the exact direct gross journal or compute outgoing minus incoming for each token, schedule the corresponding allowance debit or payment, and omit zero amounts. The modeled SAC replay conserves each token over closed sets of contract addresses and rolls back a failed replay. | The fixture checks direct and allowance settlement against fresh Wasm, including net incoming, outgoing and zero amounts. A failed later leg leaves observed token balances, allowances, reserve supply and positions unchanged. |
| [Backstop `draw`](backstop-draw/README.md) | The projected public wrapper commits the selected pool debit, matching LP-token transfer, and draw event. A transfer shortfall preserves the prior state. | Typed storage, explicit authorization predicate, modeled Comet LP transfer, and a success-only commit rule. `srbl suite` rebuilds and tests the actual Wasm for two draws and an overdraw rejection. |
| [Partial liquidation settlement](liquidation-settlement/README.md) | For a modeled singleton bid and lot on one selected cached reserve, the extracted settlement connects all four position updates, preserves both reserve share totals, and checks the borrower write. | The Wasm fixture checks committed positions and reserve totals across three reserves, exact auction remainder after a partial fill, and auction deletion in the full-fill case. Pricing, persistence correspondence, and full-fill bad-debt semantics remain outside the Lean theorem. |

## Unified ordinary Supply

[The unified submission suite](submit-endpoint/README.md) runs both projected public entrypoints from raw request preparation through authorization, modeled SAC replay, typed reserve and position writes, and atomic commit on one `EnvState`. It freezes four statements covering the full trace and readback, conservation from entry to commit, rollback on failure, and a late position write that fails after token settlement and the staged reserve write. The successful scope is one ordinary Supply on an already-current reserve without a supply emissions entry. The fresh Wasm test covers both routes at a non-unit share rate, repeated readback, and failed settlement.

## Remaining endpoint proofs

The common host proof still needs other request kinds, batched requests, accrual and emissions. The flash-loan callback, `gulp`, and claims still need endpoint proofs. Liquidation pricing, health-factor handling, partial-fill conservation, and settlement do too. Reserve conversion proofs use the existing i128/i256 rounding models. The pool accounting lane uses an SDK map model and assumes successful emissions calls. The test fixtures provide local host state and test authorizations.

[Amount guard](README.md) · [Pool accounting](accounting/README.md) · [Conversions](shares/README.md) · [Backstop](backstop-balance/README.md) · [Liquidation](liquidation/README.md)
