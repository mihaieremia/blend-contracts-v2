import BlendTokenMoves
import SorobanLean.ProofAudit
import SorobanLeanAeneas.CrossContract
import SorobanLeanAeneas.ResultLemmas

open Aeneas Aeneas.Std Result ControlFlow
open SorobanLean.Host SorobanLeanAeneas
open SorobanLeanAeneas.SacConservation
open blend_token_moves_audit

namespace BlendTokenMovesProof

noncomputable section

abbrev Party := Auth.ContractId

/-- Only fields relevant to replay are included. Sender and receiver are contract addresses. -/
def callParties : TokenCall → Party × Party
  | .Direct _ sender receiver _ => (sender, receiver)
  | .WithAllowance _ _ owner receiver _ => (owner, receiver)

def Closed (parties : List Party) (calls : List TokenCall) : Prop :=
  ∀ c ∈ calls, (callParties c).1 ∈ parties ∧ (callParties c).2 ∈ parties

private def nestedCall (ctx : LedgerState.Context) : TokenCall →
    ExceptT HostError (StateM LedgerState.State) Unit
  | .Direct token sender receiver amount =>
    CrossContract.nestedSacTransfer ctx token (.contract sender) (.contract receiver) amount.val
  | .WithAllowance token spender owner receiver amount =>
    CrossContract.nestedSacTransferFrom ctx token (.contract spender) (.contract owner)
      (.contract receiver) amount.val

def runCall (ctx : LedgerState.Context) (call : TokenCall) (st : LedgerState.State) :
    Except HostError LedgerState.State :=
  match (nestedCall ctx call).run st with
  | (.ok (), next) => .ok next
  | (.error err, _) => .error err

def replay (ctx : LedgerState.Context) : List TokenCall → LedgerState.State →
    Except HostError LedgerState.State
  | [], st => .ok st
  | head :: tail, st => do
    let next ← runCall ctx head st
    replay ctx tail next

private theorem runCall_elim {ctx : LedgerState.Context} {call : TokenCall}
    {st next : LedgerState.State} (h : runCall ctx call st = .ok next) :
    (nestedCall ctx call).run st = (.ok (), next) := by
  cases hcall : (nestedCall ctx call).run st with
  | mk outcome state =>
    cases outcome with
    | error err => simp [runCall, hcall] at h
    | ok value =>
      cases value
      have hs : state = next := by simpa [runCall, hcall] using h
      simp [hs]

private theorem runCall_conserves {ctx : LedgerState.Context} {call : TokenCall}
    {st next : LedgerState.State} {parties : List Party} (observed : Party)
    (distinct : parties.Nodup) (closed : Closed parties [call])
    (h : runCall ctx call st = .ok next) :
    sumBalances observed next.store parties = sumBalances observed st.store parties := by
  have hc := closed call (by simp)
  have he := runCall_elim h
  cases call with
  | Direct token sender receiver amount =>
    change sender ∈ parties ∧ receiver ∈ parties at hc
    change (CrossContract.nestedSacTransfer ctx token (.contract sender)
      (.contract receiver) amount.val).run st = (.ok (), next) at he
    by_cases same : observed = token
    · subst observed
      exact CrossContract.nestedSacTransfer_conserves_sum distinct hc.1 hc.2 he
    · exact sumBalances_congr fun p _ =>
        CrossContract.nestedSacTransfer_preserves_other_token same he p
  | WithAllowance token spender owner receiver amount =>
    change owner ∈ parties ∧ receiver ∈ parties at hc
    change (CrossContract.nestedSacTransferFrom ctx token (.contract spender)
      (.contract owner) (.contract receiver) amount.val).run st = (.ok (), next) at he
    by_cases same : observed = token
    · subst observed
      exact CrossContract.nestedSacTransferFrom_conserves_sum distinct hc.1 hc.2 he
    · exact sumBalances_congr fun p _ =>
        CrossContract.nestedSacTransferFrom_preserves_other_token same he p

/-- Successful replay conserves the sum of any token across a closed set of contract addresses. -/
theorem replay_conserves {ctx : LedgerState.Context} {calls : List TokenCall}
    {st next : LedgerState.State} {parties : List Party} (token : Party)
    (distinct : parties.Nodup) (closed : Closed parties calls)
    (h : replay ctx calls st = .ok next) :
    sumBalances token next.store parties = sumBalances token st.store parties := by
  induction calls generalizing st with
  | nil =>
    cases h
    rfl
  | cons head tail ih =>
    cases run : runCall ctx head st with
    | error err =>
      rw [replay, run] at h
      change Except.error err = Except.ok next at h
      contradiction
    | ok middle =>
      have tailClosed : Closed parties tail := fun c hc => closed c (by simp [hc])
      have headClosed : Closed parties [head] := by
        intro c membership
        have eq : c = head := by simpa using membership
        subst c
        exact closed head (by simp)
      have rest : replay ctx tail middle = .ok next := by
        rw [replay, run] at h
        exact h
      exact (ih tailClosed rest).trans (runCall_conserves token distinct headClosed run)

def settle (entry : Result (Positions × List TokenCall)) (env : EnvState) :
    Result (Positions × EnvState) := do
  let (positions, calls) ← entry
  let next ← HostBridge.liftHost (replay env.ctx calls env.state)
  ok (positions, { env with state := next })

def settleDirect (env : EnvState) (p : Env) (owner spender receiver : Party)
    (requests : List Request) : Result (Positions × EnvState) :=
  settle (blend_token_moves_audit.submit [] p owner spender receiver requests) env

def settleAllowance (env : EnvState) (p : Env) (owner spender receiver : Party)
    (requests : List Request) : Result (Positions × EnvState) :=
  settle (blend_token_moves_audit.submit_with_allowance [] p owner spender receiver requests) env

private theorem settle_conserves {entry : Result (Positions × List TokenCall)}
    {env next : EnvState} {positions : Positions} {parties : List Party} (token : Party)
    (distinct : parties.Nodup)
    (closed : ∀ p calls, entry = ok (p, calls) → Closed parties calls)
    (h : settle entry env = ok (positions, next)) :
    sumBalances token next.state.store parties = sumBalances token env.state.store parties := by
  unfold settle at h
  obtain ⟨⟨p, calls⟩, hp, hreplay⟩ := ResultLemmas.bind_eq_ok h
  obtain ⟨st, hs, result⟩ := ResultLemmas.bind_eq_ok hreplay
  have final : ({ env with state := st } : EnvState) = next :=
    congrArg Prod.snd (Result.ok_injective result)
  subst next
  exact replay_conserves token distinct (closed p calls hp) (HostBridge.liftHost_ok_iff.mp hs)

/-- The modeled execution of a projected direct submit conserves each token. -/
theorem submit_conserves {env next : EnvState} {p : Env} {owner spender receiver token : Party}
    {requests : List Request} {positions : Positions} {parties : List Party}
    (distinct : parties.Nodup)
    (closed : ∀ position calls,
      blend_token_moves_audit.submit [] p owner spender receiver requests = ok (position, calls) →
        Closed parties calls)
    (h : settleDirect env p owner spender receiver requests = ok (positions, next)) :
    sumBalances token next.state.store parties = sumBalances token env.state.store parties :=
  settle_conserves token distinct closed h

/-- The modeled execution of a projected allowance submit conserves each token. -/
theorem submit_allowance_conserves {env next : EnvState} {p : Env}
    {owner spender receiver token : Party} {requests : List Request}
    {positions : Positions} {parties : List Party}
    (distinct : parties.Nodup)
    (closed : ∀ position calls,
      blend_token_moves_audit.submit_with_allowance [] p owner spender receiver requests =
        ok (position, calls) → Closed parties calls)
    (h : settleAllowance env p owner spender receiver requests = ok (positions, next)) :
    sumBalances token next.state.store parties = sumBalances token env.state.store parties :=
  settle_conserves token distinct closed h

/-- The ledger model commits neither partial transfer effects nor authorization consumption. -/
theorem submit_failure_is_atomic (env : EnvState) (p : Env) (owner spender receiver : Party)
    (requests : List Request) (error : Error)
    (h : settleDirect env p owner spender receiver requests = fail error) :
    HostBridge.runAtomic (fun start (_ : Unit) => settleDirect start p owner spender receiver requests)
      env () = (fail error, env) :=
  HostBridge.runAtomic_fail_rolls_back h

theorem submit_allowance_failure_is_atomic (env : EnvState) (p : Env)
    (owner spender receiver : Party) (requests : List Request) (error : Error)
    (h : settleAllowance env p owner spender receiver requests = fail error) :
    HostBridge.runAtomic (fun start (_ : Unit) => settleAllowance start p owner spender receiver requests)
      env () = (fail error, env) :=
  HostBridge.runAtomic_fail_rolls_back h

private theorem transfer_in_eq (entries : List (Party × Std.I128))
    (journal : List TokenCall) (p : Env) (spender : Party) :
    handle_transfers_loop0 entries journal p spender =
      ok (journal ++ entries.map (fun entry => TokenCall.Direct entry.1 spender p.pool entry.2)) := by
  induction entries generalizing journal with
  | nil =>
    unfold handle_transfers_loop0
    rw [loop]
    simp [handle_transfers_loop0.body, soroban_sdk_aeneas_shim.VecIter.Insts.CoreIterTraitsIteratorIterator.next]
  | cons entry tail ih =>
    obtain ⟨token, amount⟩ := entry
    have one : handle_transfers_loop0.body p spender ((token, amount) :: tail) journal =
        ok (cont (tail, journal ++ [TokenCall.Direct token spender p.pool amount])) := by
      simp [handle_transfers_loop0.body,
        soroban_sdk_aeneas_shim.VecIter.Insts.CoreIterTraitsIteratorIterator.next,
        TokenClient.new, Env.current_contract_address, TokenClient.transfer,
        soroban_sdk_aeneas_shim.Address.Insts.CoreCloneClone.clone, soroban_sdk_aeneas_shim.Vec.push_back]
    unfold handle_transfers_loop0
    rw [loop]
    simp only [one, bind_ok]
    change handle_transfers_loop0 tail _ p spender = _
    rw [ih]
    simp [List.append_assoc]

private theorem transfer_out_eq (entries : List (Party × Std.I128))
    (journal : List TokenCall) (p : Env) (receiver : Party) :
    handle_transfers_loop1 entries journal p receiver =
      ok (journal ++ entries.map (fun entry => TokenCall.Direct entry.1 p.pool receiver entry.2)) := by
  induction entries generalizing journal with
  | nil =>
    unfold handle_transfers_loop1
    rw [loop]
    simp [handle_transfers_loop1.body, soroban_sdk_aeneas_shim.VecIter.Insts.CoreIterTraitsIteratorIterator.next]
  | cons entry tail ih =>
    obtain ⟨token, amount⟩ := entry
    have one : handle_transfers_loop1.body p receiver ((token, amount) :: tail) journal =
        ok (cont (tail, journal ++ [TokenCall.Direct token p.pool receiver amount])) := by
      simp [handle_transfers_loop1.body,
        soroban_sdk_aeneas_shim.VecIter.Insts.CoreIterTraitsIteratorIterator.next,
        TokenClient.new, Env.current_contract_address, TokenClient.transfer,
        soroban_sdk_aeneas_shim.Address.Insts.CoreCloneClone.clone, soroban_sdk_aeneas_shim.Vec.push_back]
    unfold handle_transfers_loop1
    rw [loop]
    simp only [one, bind_ok]
    change handle_transfers_loop1 tail _ p receiver = _
    rw [ih]
    simp [List.append_assoc]

theorem direct_journal_exact (journal : List TokenCall) (p : Env) (batch : Actions)
    (spender receiver : Party) :
    handle_transfers journal p batch spender receiver =
      ok (journal ++
        batch.spender_transfer.map (fun entry => TokenCall.Direct entry.1 spender p.pool entry.2) ++
        batch.pool_transfer.map (fun entry => TokenCall.Direct entry.1 p.pool receiver entry.2)) := by
  simp [handle_transfers, soroban_sdk_aeneas_shim.Map.iter, transfer_in_eq, transfer_out_eq]

private theorem dispatch (journal : List TokenCall) (p : Env)
    (owner spender receiver : Party) (requests : List Request) (allowance : Bool)
    (distinctOwner : owner ≠ p.pool) (distinctSpender : spender ≠ p.pool)
    (distinctReceiver : receiver ≠ p.pool) (valid : p.validation_ok = true)
    (canStore : p.storage_ok = true) :
    execute_submit journal p owner spender receiver requests allowance = (do
      let plan ← if allowance then handle_transfer_with_allowance journal p p.batch spender receiver
        else handle_transfers journal p p.batch spender receiver
      ok (p.positions_count_after, plan)) := by
  simp [execute_submit, Env.current_contract_address, soroban_sdk_aeneas_shim.Address.Insts.CoreCloneClone.clone,
    soroban_sdk_aeneas_shim.Address.Insts.CoreCmpPartialEqAddress.eq, distinctOwner, distinctSpender,
    distinctReceiver, massert, Pool.load, User.load, Positions.effective_count,
    build_actions_from_request, Actions.Insts.CoreCloneClone.clone,
    soroban_sdk_aeneas_shim.Map.Insts.CoreCloneClone.clone, soroban_sdk_aeneas_shim.Vec.Insts.CoreCloneClone.clone,
    core.clone.impls.CloneBool.clone, lift, validate_submit, valid, Pool.store_cached_reserves, User.store, canStore]

/-- With the projected non-token phases successful, the direct endpoint selects both gross legs. -/
theorem submit_journal_exact (p : Env) (owner spender receiver : Party) (requests : List Request)
    (ownerOutside : owner ≠ p.pool) (spenderOutside : spender ≠ p.pool)
    (receiverOutside : receiver ≠ p.pool) (ttl : p.ttl_ok = true)
    (valid : p.validation_ok = true) (canStore : p.storage_ok = true) :
    submit [] p owner spender receiver requests =
      ok (p.positions_count_after,
        p.batch.spender_transfer.map (fun entry => TokenCall.Direct entry.1 spender p.pool entry.2) ++
        p.batch.pool_transfer.map (fun entry => TokenCall.Direct entry.1 p.pool receiver entry.2)) := by
  have he : submit [] p owner spender receiver requests =
      execute_submit [] p owner spender receiver requests false := by
    by_cases same : owner = spender <;>
      simp [submit, storage.extend_instance, massert, ttl, soroban_sdk_aeneas_shim.Address.require_auth,
        core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        soroban_sdk_aeneas_shim.Address.Insts.CoreCmpPartialEqAddress.eq,
        same]
  rw [he, dispatch _ _ _ _ _ _ _ ownerOutside spenderOutside receiverOutside valid canStore]
  simp [direct_journal_exact]

/-- With the projected non-token phases successful, the allowance endpoint selects the netting helper. -/
theorem submit_allowance_dispatch (p : Env) (owner spender receiver : Party) (requests : List Request)
    (ownerOutside : owner ≠ p.pool) (spenderOutside : spender ≠ p.pool)
    (receiverOutside : receiver ≠ p.pool) (ttl : p.ttl_ok = true)
    (valid : p.validation_ok = true) (canStore : p.storage_ok = true) :
    submit_with_allowance [] p owner spender receiver requests = (do
      let plan ← handle_transfer_with_allowance [] p p.batch spender receiver
      ok (p.positions_count_after, plan)) := by
  have he : submit_with_allowance [] p owner spender receiver requests =
      execute_submit [] p owner spender receiver requests true := by
    by_cases same : owner = spender <;>
      simp [submit_with_allowance, storage.extend_instance, massert, ttl, soroban_sdk_aeneas_shim.Address.require_auth,
        core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        soroban_sdk_aeneas_shim.Address.Insts.CoreCmpPartialEqAddress.eq,
        same]
  rw [he, dispatch _ _ _ _ _ _ _ ownerOutside spenderOutside receiverOutside valid canStore]
  rfl

#assert_module_standard_axioms

end
end BlendTokenMovesProof
