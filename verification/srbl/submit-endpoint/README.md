# One host model for Blend submissions

This audit follows the production `submit` and `submit_with_allowance` wrappers and `execute_submit` in the same `SorobanLeanAeneas.EnvState`. It covers a single ordinary `Supply` request on an already-current reserve with no configured supply emissions entry. Other requests are outside this projection.

The call reads the pool config, reserve config, user positions and raw reserve state from the modeled ledger. It runs the extracted request dispatcher and checked share math, emits the supply event, checks the active-auction and position gates, and runs the extracted transfer route against the modeled SAC. The reserve write and the user write use the same ledger as authorization and settlement. Neither entrypoint accepts prepared actions as input.

Lean checks the raw request through successful preparation, transfer replay, storage readback and transaction commit. It also checks conservation from the initial ledger to the committed ledger for a closed set of contract addresses and a modeled token distinct from the pool. The rollback theorem covers every modeled failure. A separate theorem covers a read-only final position slot after successful token replay and a staged reserve write.

The projection uses contract addresses, canonical position maps, the existing checked fixed-point semantics, and the Soroban Lean host model for storage, authorization, tokens and transaction commit. It explicitly requires the reserve timestamp to match the ledger. Runtime correspondence, batched and other request kinds, interest accrual, active emissions, custom tokens, and oracle-based health checks remain outside this proof. The Wasm fixture supplies test authorizations and checks the actual production contracts with a seeded non-unit rate. It checks success and actual rejected settlement through both modes. The read-only storage failure is checked in Lean's host model.

After `make` prepares Blend's upstream test fixture artifacts, run from the fork root using pinned `srbl` and Aeneas:

```bash
export RUSTUP_TOOLCHAIN=1.81.0
srbl suite --workspace . --manifest srbl.submit-endpoint-suite.json --out .srbl/submit-endpoint
```

The suite snapshots the source, regenerates the source-derived endpoint, preparation and transfer Lean, builds fresh production Wasm, runs the test with those exact artifacts, and verifies the reviewed statement lock.
