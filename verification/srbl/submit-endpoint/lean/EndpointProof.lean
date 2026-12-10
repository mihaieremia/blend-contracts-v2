import BlendSubmitEndpoint
import SorobanLean.ProofAudit

open Aeneas Aeneas.Std Result
open SorobanLean.Host SorobanLeanAeneas
open SorobanLeanAeneas.ResultLemmas SorobanLeanAeneas.SacConservation
open BlendHostStorage BlendSubmitHost

namespace BlendSubmitEndpointProof

noncomputable section

def entry (allowance : Bool) (env : EnvState) (owner spender receiver : Party)
    (requests : List Request) : Result (Position × EnvState) :=
  if allowance then blend_submit_endpoint_audit.submit_with_allowance env owner spender receiver requests
  else blend_submit_endpoint_audit.submit env owner spender receiver requests

def run (allowance : Bool) (env : EnvState) (owner spender receiver : Party)
    (requests : List Request) : Result Position × EnvState :=
  HostBridge.runAtomic (fun before inputs => entry allowance before owner spender receiver inputs) env requests

private theorem execute_success {allowance : Bool} {entered after : EnvState}
    {owner spender receiver : Party} {requests : List Request} {position : Position}
    (done : blend_submit_endpoint_audit.execute_submit entered owner spender receiver requests allowance =
      ok (position, after)) :
    ∃ plan ready settled,
      prepare entered owner requests = ok (plan, ready) ∧
      validate ready owner plan = ok () ∧
      BlendTokenMovesProof.settlePrepared ready plan.actions spender receiver allowance = ok settled ∧
      commit settled (.contract owner) (.contract plan.asset) plan.nextPositions plan.nextReserve = ok after ∧
      position = plan.nextPositions := by
  unfold blend_submit_endpoint_audit.execute_submit at done
  simp only [blend_submit_ports.current_contract_address,
    soroban_sdk_aeneas_shim.Address.Insts.CoreCmpPartialEqAddress.eq, bind_ok] at done
  obtain ⟨_, _, tail⟩ := bind_eq_ok done
  obtain ⟨_, _, tail⟩ := bind_eq_ok tail
  obtain ⟨_, _, tail⟩ := bind_eq_ok tail
  obtain ⟨⟨plan, ready⟩, prepared, tail⟩ := bind_eq_ok tail
  obtain ⟨passed, checked, tail⟩ := bind_eq_ok tail
  obtain ⟨settled, transferred, tail⟩ := bind_eq_ok tail
  obtain ⟨staged, wroteReserve, tail⟩ := bind_eq_ok tail
  obtain ⟨committed, wrotePosition, returned⟩ := bind_eq_ok tail
  have transfer : BlendTokenMovesProof.settlePrepared ready plan.actions spender receiver allowance = ok settled := by
    cases allowance <;> simpa [blend_submit_ports.settle_direct, blend_submit_ports.settle_allowance] using transferred
  cases passed
  simp only [blend_submit_ports.positions, bind_ok, ok.injEq, Prod.mk.injEq] at returned
  obtain ⟨result, state⟩ := returned
  refine ⟨plan, ready, settled, prepared, checked, transfer, ?_, result.symm⟩
  change commitReserve settled (.contract plan.asset) plan.nextReserve = ok staged at wroteReserve
  change commitPosition staged (.contract owner) plan.nextPositions = ok committed at wrotePosition
  rw [commit, wroteReserve, bind_ok, wrotePosition, state]

private theorem entry_success {allowance : Bool} {env after : EnvState}
    {owner spender receiver : Party} {requests : List Request} {position : Position}
    (done : entry allowance env owner spender receiver requests = ok (position, after)) :
    ∃ entered, blend_submit_endpoint_audit.execute_submit entered owner spender receiver requests allowance =
      ok (position, after) := by
  cases allowance <;> simp only [entry, ite_false, ite_true, Bool.false_eq_true,
    blend_submit_endpoint_audit.submit, blend_submit_endpoint_audit.submit_with_allowance] at done
  all_goals
    obtain ⟨_, _, tail⟩ := bind_eq_ok done
    obtain ⟨_, _, tail⟩ := bind_eq_ok tail
    obtain ⟨_, _, tail⟩ := bind_eq_ok tail
    obtain ⟨entered, _, final⟩ := bind_eq_ok tail
    exact ⟨entered, final⟩

private theorem run_success {allowance : Bool} {env after : EnvState}
    {owner spender receiver : Party} {requests : List Request} {position : Position}
    (done : run allowance env owner spender receiver requests = (ok position, after)) :
    entry allowance env owner spender receiver requests = ok (position, after) := by
  unfold run HostBridge.runAtomic at done
  cases got : (entry allowance env owner spender receiver requests).match with
  | ok pair =>
    obtain ⟨p, next⟩ := pair
    rw [got] at done
    obtain ⟨returned, state⟩ := Prod.mk.inj done
    have same := Result.ok_injective returned
    rwa [← same, ← state, ← Result.match.isOk]
  | vis event _ =>
    cases event
    simp [got] at done
  | div => simp [got] at done

/-- The successful plan is computed from a single raw Supply and values loaded from
this ledger. No prepared actions, balances, or minted amount are supplied to the call. -/
theorem prepare_reads_actual_request {env ready : EnvState} {owner : Party}
    {requests : List Request} {plan : Plan} (done : prepare env owner requests = ok (plan, ready)) :
    ∃ request settings configured loaded prior priorReserve actions pool user minted,
      requests = [request] ∧ request.kind = 0#u32 ∧
      loadSettings env request.asset = ok (settings, configured) ∧
      loadAccounting configured owner request.asset = ok (prior, priorReserve, loaded) ∧
      checkPreparationScope loaded settings priorReserve = ok () ∧
      BlendPreparationProof.prepare settings.status (projectReserve settings priorReserve)
        (projectUser prior) ⟨request.kind, 1#u32, request.amount⟩ = ok (actions, pool, user) ∧
      BlendPreparationProof.quoteSupply request.amount priorReserve.b_rate = ok minted ∧
      plan.asset = request.asset ∧ plan.amount = request.amount ∧ plan.minted = minted ∧
      HostBridge.emitEvent loaded [symbol "supply", assetAddress request.asset, assetAddress owner]
        (.vector [StellarAsset.intValue request.amount.val, StellarAsset.intValue minted.val]) = ok ready := by
  cases requests with
  | nil => simp [prepare] at done
  | cons request tail =>
    cases tail with
    | cons _ _ => simp [prepare] at done
    | nil =>
      unfold prepare prepareOne at done
      obtain ⟨tag, checkedKind, steps⟩ := bind_eq_ok done
      obtain ⟨⟨settings, configured⟩, config, steps⟩ := bind_eq_ok steps
      obtain ⟨⟨prior, priorReserve, loaded⟩, state, steps⟩ := bind_eq_ok steps
      obtain ⟨scope, covered, steps⟩ := bind_eq_ok steps
      obtain ⟨⟨actions, pool, user⟩, prepared, steps⟩ := bind_eq_ok steps
      obtain ⟨_, _, steps⟩ := bind_eq_ok steps
      obtain ⟨_, _, steps⟩ := bind_eq_ok steps
      obtain ⟨_, _, steps⟩ := bind_eq_ok steps
      obtain ⟨_, _, steps⟩ := bind_eq_ok steps
      obtain ⟨minted, mintedOk, steps⟩ := bind_eq_ok steps
      obtain ⟨_, _, steps⟩ := bind_eq_ok steps
      obtain ⟨emitted, observed, result⟩ := bind_eq_ok steps
      cases tag
      cases scope
      have planEq := congrArg Prod.fst (Result.ok_injective result)
      have eventEq : emitted = ready := congrArg Prod.snd (Result.ok_injective result)
      dsimp only at planEq
      refine ⟨request, settings, configured, loaded, prior, priorReserve, actions, pool, user,
        minted, rfl, massert_eq_ok checkedKind, config, state, covered, prepared, mintedOk,
        ?_, ?_, ?_, eventEq ▸ observed⟩
      · rw [← planEq]
      · rw [← planEq]
      · rw [← planEq]

/-- The two projected entrypoints commit the exact positions and reserve data derived
by request preparation. The token journal executes on the same ledger before both writes. -/
theorem success_reads_committed {allowance : Bool} {env after : EnvState}
    {owner spender receiver : Party} {requests : List Request} {position : Position}
    (done : run allowance env owner spender receiver requests = (ok position, after)) :
    ∃ entered plan ready settled calls,
      prepare entered owner requests = ok (plan, ready) ∧
      validate ready owner plan = ok () ∧
      BlendTokenMovesProof.buildJournal ready.ctx.contractId plan.actions spender receiver allowance = ok calls ∧
      BlendTokenMovesProof.replay ready.ctx calls ready.state = .ok settled.state ∧
      commit settled (.contract owner) (.contract plan.asset) plan.nextPositions plan.nextReserve = ok after ∧
      readPosition after (.contract owner) = ok (some position) ∧
      readReserve after (.contract plan.asset) = ok (some plan.nextReserve) := by
  obtain ⟨entered, executed⟩ := entry_success (run_success done)
  obtain ⟨plan, ready, settled, prepared, checked, transferred, committed, returned⟩ := execute_success executed
  obtain ⟨calls, journal, replayed, _⟩ := BlendTokenMovesProof.settlePrepared_success transferred
  obtain ⟨userRead, reserveRead⟩ := commit_readback committed
  exact ⟨entered, plan, ready, settled, calls, prepared, checked, journal, replayed,
    committed, returned.symm ▸ userRead, reserveRead⟩

/-- A successful atomic submission has one raw Supply request and a continuous path from
its ledger reads through extracted preparation, token replay, commit and readback. -/
theorem raw_supply_settles_and_commits {allowance : Bool} {env after : EnvState}
    {owner spender receiver : Party} {requests : List Request} {position : Position}
    (done : run allowance env owner spender receiver requests = (ok position, after)) :
    ∃ request entered settings configured prior data loaded actions pool user plan ready settled calls,
      requests = [request] ∧ request.kind = 0#u32 ∧
      loadSettings entered request.asset = ok (settings, configured) ∧
      loadAccounting configured owner request.asset = ok (prior, data, loaded) ∧
      BlendPreparationProof.prepare settings.status (projectReserve settings data)
        (projectUser prior) ⟨request.kind, 1#u32, request.amount⟩ = ok (actions, pool, user) ∧
      prepare entered owner requests = ok (plan, ready) ∧ plan.asset = request.asset ∧
      BlendTokenMovesProof.buildJournal ready.ctx.contractId plan.actions spender receiver allowance = ok calls ∧
      BlendTokenMovesProof.replay ready.ctx calls ready.state = .ok settled.state ∧
      commit settled (.contract owner) (.contract request.asset) plan.nextPositions plan.nextReserve = ok after ∧
      readPosition after (.contract owner) = ok (some position) ∧
      readReserve after (.contract request.asset) = ok (some plan.nextReserve) := by
  obtain ⟨entered, plan, ready, settled, calls, prepared, _, journal, replayed,
    committed, positionRead, reserveRead⟩ := success_reads_committed done
  obtain ⟨request, settings, configured, loaded, prior, data, actions, pool, user, _,
    singleton, kind, config, accounting, _, derived, _, asset, _, _, _⟩ := prepare_reads_actual_request prepared
  exact ⟨request, entered, settings, configured, prior, data, loaded, actions, pool, user,
    plan, ready, settled, calls, singleton, kind, config, accounting, derived, prepared, asset,
    journal, replayed, asset ▸ committed, positionRead, asset ▸ reserveRead⟩

/-- The final commit does not change modeled token balances outside the pool.
Consequently a closed set of participants conserves token amounts across settlement and commit. -/
theorem settlement_and_commit_conserve {allowance : Bool} {env after : EnvState}
    {owner spender receiver : Party} {requests : List Request} {position : Position}
    (done : run allowance env owner spender receiver requests = (ok position, after))
    (token : Party) (parties : List Party) (distinct : parties.Nodup)
    (hasSpender : spender ∈ parties) (hasReceiver : receiver ∈ parties) :
    ∃ entered plan ready settled,
      prepare entered owner requests = ok (plan, ready) ∧
      BlendTokenMovesProof.settlePrepared ready plan.actions spender receiver allowance = ok settled ∧
      commit settled (.contract owner) (.contract plan.asset) plan.nextPositions plan.nextReserve = ok after ∧
      (ready.ctx.contractId ∈ parties → token ≠ ready.ctx.contractId →
        sumBalances token after.state.store parties = sumBalances token ready.state.store parties) := by
  obtain ⟨entered, executed⟩ := entry_success (run_success done)
  obtain ⟨plan, ready, settled, prepared, _, transferred, committed, _⟩ := execute_success executed
  refine ⟨entered, plan, ready, settled, prepared, transferred, committed, ?_⟩
  intro poolIncluded distinctToken
  obtain ⟨_, _, _, ctx⟩ := BlendTokenMovesProof.settlePrepared_success transferred
  have nonPool : token ≠ settled.ctx.contractId := by simpa [ctx] using distinctToken
  have frame : sumBalances token after.state.store parties = sumBalances token settled.state.store parties := by
    apply sumBalances_congr
    intro account _
    apply sacBalOf_eq_of_slot_eq
    apply commit_frame committed
    · intro equal
      apply nonPool
      exact congrArg Storage.Slot.contract equal
    · intro equal
      apply nonPool
      exact congrArg Storage.Slot.contract equal
  exact frame.trans (BlendTokenMovesProof.settlePrepared_conserves_parties token distinct
    poolIncluded hasSpender hasReceiver transferred)

/-- Every failing projected submission returns the original common host state. -/
theorem failure_restores_ledger {allowance : Bool} {env : EnvState}
    {owner spender receiver : Party} {requests : List Request} {err : Error}
    (failed : entry allowance env owner spender receiver requests = fail err) :
    run allowance env owner spender receiver requests = (fail err, env) :=
  HostBridge.runAtomic_fail_rolls_back failed

def authorize (env : EnvState) (owner spender : Party) : Result EnvState := do
  let bumped ← blend_submit_ports.extend_instance env
  let paid ← blend_submit_ports.require_auth bumped spender
  if owner = spender then ok paid else blend_submit_ports.require_auth paid owner

private theorem entry_after_authorize (allowance : Bool) (env : EnvState)
    (owner spender receiver : Party) (requests : List Request) :
    entry allowance env owner spender receiver requests = (do
      let entered ← authorize env owner spender
      blend_submit_endpoint_audit.execute_submit entered owner spender receiver requests allowance) := by
  cases allowance <;> by_cases same : owner = spender <;>
    simp [entry, authorize, blend_submit_endpoint_audit.submit,
      blend_submit_endpoint_audit.submit_with_allowance, core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default, soroban_sdk_aeneas_shim.Address.Insts.CoreCmpPartialEqAddress.eq,
      same, bind_ok]

/-- When the actual modeled final position slot is read-only, successful replay and a
successful staged reserve write still cannot commit any effects of either submission. -/
theorem late_position_write_failure_rolls_back {allowance : Bool}
    {env entered ready settled staged : EnvState} {owner spender receiver : Party}
    {requests : List Request} {plan : Plan}
    (authorized : authorize env owner spender = ok entered)
    (ownerOk : owner ≠ entered.ctx.contractId)
    (spenderOk : spender ≠ entered.ctx.contractId)
    (receiverOk : receiver ≠ entered.ctx.contractId)
    (prepared : prepare entered owner requests = ok (plan, ready))
    (validated : validate ready owner plan = ok ())
    (transferred : BlendTokenMovesProof.settlePrepared ready plan.actions spender receiver allowance = ok settled)
    (wroteReserve : commitReserve settled (.contract plan.asset) plan.nextReserve = ok staged)
    (readOnly : staged.ctx.storage.footprint (positionSlot staged (.contract owner)) = some .readOnly) :
    run allowance env owner spender receiver requests = (fail .panic, env) := by
  apply failure_restores_ledger
  rw [entry_after_authorize, authorized, bind_ok]
  have denied := commitPosition_readonly_fails staged (.contract owner) plan.nextPositions readOnly
  cases allowance <;>
    simp [blend_submit_endpoint_audit.execute_submit,
      blend_submit_ports.current_contract_address,
      soroban_sdk_aeneas_shim.Address.Insts.CoreCmpPartialEqAddress.eq,
      ownerOk, spenderOk, receiverOk, blend_submit_ports.prepare, blend_submit_ports.validate,
      prepared, validated, blend_submit_ports.settle_direct, blend_submit_ports.settle_allowance,
      transferred, blend_submit_ports.commit_reserve, wroteReserve, blend_submit_ports.commit_positions,
      denied, bind_ok, bind_fail]

private def BalanceFrame (before after : EnvState) : Prop :=
  after.ctx = before.ctx ∧ ∀ token holder,
    sacBalOf token after.state.store holder = sacBalOf token before.state.store holder

private theorem frame_trans {a b c : EnvState} (first : BalanceFrame a b) (second : BalanceFrame b c) :
    BalanceFrame a c :=
  ⟨second.1.trans first.1, fun token holder => (second.2 token holder).trans (first.2 token holder)⟩

private theorem extendKey_frame {α β γ : Type} {env next : EnvState} {dur : Storage.Durability}
    {codec : SorobanLean.SDK.Storage.Codec α RuntimeVal β RuntimeVal γ} {key : α}
    {threshold target : UInt32} (bump : HostBridge.extendTtl env dur codec key threshold target = ok next) :
    BalanceFrame env next := by
  refine ⟨HostBridge.extendTtl_preserves_ctx bump, ?_⟩
  intro token holder
  unfold sacBalOf
  rw [HostBridge.extendTtl_preserves_values bump]

private theorem instanceTtl_preserves_ordinary_slot {env next : EnvState} {threshold target : UInt32}
    (slot : Storage.Slot Auth.ContractId RuntimeVal) (ordinary : LedgerState.refOfSlot slot = none)
    (success : HostBridge.extendInstanceTtl env threshold target = ok next) :
    next.state.store slot = env.state.store slot := by
  unfold HostBridge.extendInstanceTtl at success
  obtain ⟨st, executed, rfl⟩ := HostBridge.liftHost_env_ok success
  unfold LedgerState.extendInstanceTtl at executed
  cases ttl : ContractTtl.extendBoth env.ctx.ttlContext
      (LedgerState.effectiveReferences env.state.store env.state.contractTtl)
      env.ctx.time env.ctx.contractId threshold target with
  | error => simp [ttl, Except.mapError, Bind.bind, Except.bind] at executed
  | ok _ =>
    simp [ttl, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
    subst st
    simp [LedgerState.projectStorage, ordinary]

private theorem instance_frame {env next : EnvState} {threshold target : UInt32}
    (bump : HostBridge.extendInstanceTtl env threshold target = ok next) : BalanceFrame env next := by
  refine ⟨HostBridge.extendInstanceTtl_preserves_ctx bump, ?_⟩
  intro token holder
  apply sacBalOf_eq_of_slot_eq
  exact instanceTtl_preserves_ordinary_slot _ (by simp [LedgerState.refOfSlot, SacContractBalance.key]) bump

private theorem require_frame {env next : EnvState} {who : StellarAsset.Address}
    (auth : HostBridge.requireAuth env who = ok next) : BalanceFrame env next :=
  ⟨HostBridge.requireAuth_preserves_ctx auth, requireAuth_preserves_sacBal auth⟩

private theorem authorize_frame {env entered : EnvState} {owner spender : Party}
    (auth : authorize env owner spender = ok entered) : BalanceFrame env entered := by
  unfold authorize at auth
  obtain ⟨_, bumped, steps⟩ := bind_eq_ok auth
  obtain ⟨paid, spenderAuthorized, branch⟩ := bind_eq_ok steps
  have head := frame_trans (instance_frame bumped) (require_frame spenderAuthorized)
  by_cases same : owner = spender
  · simp only [same, ite_true, ok.injEq] at branch
    exact branch ▸ head
  · simp only [same, ite_false] at branch
    exact frame_trans head (require_frame branch)

private theorem settings_frame {env after : EnvState} {asset : Party} {settings : Settings}
    (loaded : loadSettings env asset = ok (settings, after)) : BalanceFrame env after := by
  unfold loadSettings at loaded
  obtain ⟨_, _, steps⟩ := bind_eq_ok loaded
  obtain ⟨_, _, steps⟩ := bind_eq_ok steps
  obtain ⟨_, _, steps⟩ := bind_eq_ok steps
  obtain ⟨_, _, steps⟩ := bind_eq_ok steps
  obtain ⟨next, extended, steps⟩ := bind_eq_ok steps
  obtain ⟨_, _, steps⟩ := bind_eq_ok steps
  obtain ⟨_, _, steps⟩ := bind_eq_ok steps
  obtain ⟨_, _, steps⟩ := bind_eq_ok steps
  obtain ⟨_, _, steps⟩ := bind_eq_ok steps
  obtain ⟨_, _, steps⟩ := bind_eq_ok steps
  obtain ⟨_, _, steps⟩ := bind_eq_ok steps
  obtain ⟨_, _, steps⟩ := bind_eq_ok steps
  obtain ⟨_, _, result⟩ := bind_eq_ok steps
  have state : next = after := congrArg Prod.snd (Result.ok_injective result)
  exact state ▸ extendKey_frame extended

private theorem accounting_frame {env after : EnvState} {owner asset : Party}
    {position : Position} {reserve : ReserveData}
    (loaded : loadAccounting env owner asset = ok (position, reserve, after)) : BalanceFrame env after := by
  unfold loadAccounting at loaded
  obtain ⟨user, _, steps⟩ := bind_eq_ok loaded
  obtain ⟨⟨_, fromTtl⟩, userBranch, steps⟩ := bind_eq_ok steps
  obtain ⟨reserveTtl, extended, steps⟩ := bind_eq_ok steps
  obtain ⟨_, _, steps⟩ := bind_eq_ok steps
  obtain ⟨_, _, result⟩ := bind_eq_ok steps
  have same : reserveTtl = after := congrArg (fun p => p.2.2) (Result.ok_injective result)
  have userFrame : BalanceFrame env fromTtl := by
    cases user with
    | none =>
      have noTtl : env = fromTtl := congrArg Prod.snd (Result.ok_injective userBranch)
      exact noTtl ▸ ⟨rfl, fun _ _ => rfl⟩
    | some _ =>
      obtain ⟨next, touched, ret⟩ := bind_eq_ok userBranch
      have state : next = fromTtl := congrArg Prod.snd (Result.ok_injective ret)
      exact state ▸ extendKey_frame touched
  exact same ▸ frame_trans userFrame (extendKey_frame extended)

private theorem prepare_frame {env next : EnvState} {owner : Party} {requests : List Request} {plan : Plan}
    (prepared : prepare env owner requests = ok (plan, next)) : BalanceFrame env next := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, settings, accounting, _, _, _, _, _, _, event⟩ :=
    prepare_reads_actual_request prepared
  obtain ⟨ctx, store⟩ := HostBridge.emitEvent_preserves_ctx_and_store event
  exact frame_trans (frame_trans (settings_frame settings) (accounting_frame accounting))
    ⟨ctx, fun token holder => by rw [store]⟩

/-- Conservation from the entry host state through authorization, preparation,
SAC settlement and final storage commit, for a closed set of contract addresses. -/
theorem raw_supply_conserves_sac {allowance : Bool} {env after : EnvState}
    {owner spender receiver : Party} {requests : List Request} {position : Position}
    (done : run allowance env owner spender receiver requests = (ok position, after))
    (token : Party) (differentToken : token ≠ env.ctx.contractId)
    (parties : List Party) (distinct : parties.Nodup) (poolIncluded : env.ctx.contractId ∈ parties)
    (spenderIncluded : spender ∈ parties) (receiverIncluded : receiver ∈ parties) :
    sumBalances token after.state.store parties = sumBalances token env.state.store parties := by
  have complete := run_success done
  rw [entry_after_authorize] at complete
  obtain ⟨entered, auth, executed⟩ := bind_eq_ok complete
  obtain ⟨_, ready, settled, prepared, _, transferred, committed, _⟩ := execute_success executed
  have beforeReplay := frame_trans (authorize_frame auth) (prepare_frame prepared)
  obtain ⟨_, _, _, ctx⟩ := BlendTokenMovesProof.settlePrepared_success transferred
  have poolReady : ready.ctx.contractId ∈ parties := by simpa [beforeReplay.1] using poolIncluded
  have nonPool : token ≠ settled.ctx.contractId := by simpa [ctx, beforeReplay.1] using differentToken
  calc
    _ = sumBalances token settled.state.store parties := by
      apply sumBalances_congr
      intro holder _
      apply sacBalOf_eq_of_slot_eq
      apply commit_frame committed
      · intro same
        exact nonPool (congrArg Storage.Slot.contract same)
      · intro same
        exact nonPool (congrArg Storage.Slot.contract same)
    _ = sumBalances token ready.state.store parties :=
      BlendTokenMovesProof.settlePrepared_conserves_parties token distinct poolReady spenderIncluded
        receiverIncluded transferred
    _ = _ := sumBalances_congr fun holder _ => beforeReplay.2 token holder

#assert_module_standard_axioms

end
end BlendSubmitEndpointProof
