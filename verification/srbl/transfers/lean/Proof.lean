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

abbrev AmountMap := List (Party × Std.I128)

def amountAt (entries : AmountMap) (token : Party) : Std.I128 :=
  (soroban_sdk_aeneas_shim.Map.lookup entries token).getD 0#i128

private def putAmount (entries : AmountMap) (token : Party) (value : Std.I128) : AmountMap :=
  (token, value) :: entries.filter (fun entry => decide (entry.1 ≠ token))

private theorem lookup_erase_other (entries : AmountMap) (token query : Party)
    (different : query ≠ token) :
    soroban_sdk_aeneas_shim.Map.lookup (entries.filter (fun entry => decide (entry.1 ≠ token))) query =
      soroban_sdk_aeneas_shim.Map.lookup entries query := by
  induction entries with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨key, value⟩ := head
    by_cases sameToken : key = token
    · subst key
      have flipped : token ≠ query := Ne.symm different
      simpa [soroban_sdk_aeneas_shim.Map.lookup, flipped] using ih
    · by_cases sameQuery : key = query
      · subst key
        simp [soroban_sdk_aeneas_shim.Map.lookup, different]
      · simpa [soroban_sdk_aeneas_shim.Map.lookup, sameToken, sameQuery] using ih

private theorem read_put (entries : AmountMap) (token query : Party) (value : Std.I128) :
    amountAt (putAmount entries token value) query = if query = token then value else amountAt entries query := by
  by_cases same : query = token
  · subst query
    simp [amountAt, putAmount, soroban_sdk_aeneas_shim.Map.lookup]
  · have flipped : token ≠ query := Ne.symm same
    have lookup := congrArg (fun entry : Option Std.I128 => entry.getD 0#i128)
      (lookup_erase_other entries token query same)
    simpa [amountAt, putAmount, soroban_sdk_aeneas_shim.Map.lookup, same, flipped] using lookup

def totalFor (query : Party) (entries : AmountMap) : Int :=
  (entries.map (fun entry => if query = entry.1 then entry.2.val else 0)).sum

private theorem subtractStep (entries net : AmountMap) (token : Party) (value : Std.I128) :
    handle_transfer_with_allowance_loop0 ((token, value) :: entries) net = (do
      let updated ← amountAt net token - value
      handle_transfer_with_allowance_loop0 entries (putAmount net token updated)) := by
  have one : handle_transfer_with_allowance_loop0.body ((token, value) :: entries) net = (do
      let updated ← amountAt net token - value
      ok (cont (entries, putAmount net token updated))) := by
    cases hg : soroban_sdk_aeneas_shim.Map.lookup net token <;>
      simp [handle_transfer_with_allowance_loop0.body,
        soroban_sdk_aeneas_shim.VecIter.Insts.CoreIterTraitsIteratorIterator.next,
        soroban_sdk_aeneas_shim.Address.Insts.CoreCloneClone.clone, soroban_sdk_aeneas_shim.Map.get,
        hg, core.option.Option.unwrap_or_default,
        soroban_sdk_aeneas_shim.Map.set, putAmount, amountAt]; rfl
  unfold handle_transfer_with_allowance_loop0
  rw [loop]
  simp only [one, Std.bind_assoc, bind_ok]

private theorem addStep (entries net : AmountMap) (token : Party) (value : Std.I128) :
    handle_transfer_with_allowance_loop1 ((token, value) :: entries) net = (do
      let updated ← amountAt net token + value
      handle_transfer_with_allowance_loop1 entries (putAmount net token updated)) := by
  have one : handle_transfer_with_allowance_loop1.body ((token, value) :: entries) net = (do
      let updated ← amountAt net token + value
      ok (cont (entries, putAmount net token updated))) := by
    cases hg : soroban_sdk_aeneas_shim.Map.lookup net token <;>
      simp [handle_transfer_with_allowance_loop1.body,
        soroban_sdk_aeneas_shim.VecIter.Insts.CoreIterTraitsIteratorIterator.next,
        soroban_sdk_aeneas_shim.Address.Insts.CoreCloneClone.clone, soroban_sdk_aeneas_shim.Map.get,
        hg, core.option.Option.unwrap_or_default,
        soroban_sdk_aeneas_shim.Map.set, putAmount, amountAt]; rfl
  unfold handle_transfer_with_allowance_loop1
  rw [loop]
  simp only [one, Std.bind_assoc, bind_ok]

private theorem net_subtract {entries net result : AmountMap} (query : Party)
    (h : handle_transfer_with_allowance_loop0 entries net = ok result) :
    (amountAt result query).val = (amountAt net query).val - totalFor query entries := by
  induction entries generalizing net with
  | nil =>
    unfold handle_transfer_with_allowance_loop0 at h
    rw [loop] at h
    simp [handle_transfer_with_allowance_loop0.body,
      soroban_sdk_aeneas_shim.VecIter.Insts.CoreIterTraitsIteratorIterator.next] at h
    subst result
    simp [totalFor]
  | cons head tail ih =>
    obtain ⟨token, value⟩ := head
    rw [subtractStep] at h
    obtain ⟨updated, hs, rest⟩ := ResultLemmas.bind_eq_ok h
    rw [ih rest, read_put]
    by_cases same : query = token
    · subst query
      have arithmetic := ResultLemmas.i128_sub_eq_ok hs
      simp [totalFor]
      omega
    · simp [totalFor, same]

private theorem net_add {entries net result : AmountMap} (query : Party)
    (h : handle_transfer_with_allowance_loop1 entries net = ok result) :
    (amountAt result query).val = (amountAt net query).val + totalFor query entries := by
  induction entries generalizing net with
  | nil =>
    unfold handle_transfer_with_allowance_loop1 at h
    rw [loop] at h
    simp [handle_transfer_with_allowance_loop1.body,
      soroban_sdk_aeneas_shim.VecIter.Insts.CoreIterTraitsIteratorIterator.next] at h
    subst result
    simp [totalFor]
  | cons head tail ih =>
    obtain ⟨token, value⟩ := head
    rw [addStep] at h
    obtain ⟨updated, hs, rest⟩ := ResultLemmas.bind_eq_ok h
    rw [ih rest, read_put]
    by_cases same : query = token
    · subst query
      have arithmetic := ResultLemmas.i128_add_eq_ok hs
      simp [totalFor]
      omega
    · simp [totalFor, same]

/-- Successful allowance netting computes exact outgoing minus incoming for each token. -/
theorem allowance_net_exact {actions : Actions} {debits net : AmountMap} (token : Party)
    (hDebits : handle_transfer_with_allowance_loop0 actions.spender_transfer [] = ok debits)
    (hNet : handle_transfer_with_allowance_loop1 actions.pool_transfer debits = ok net) :
    (amountAt net token).val = totalFor token actions.pool_transfer - totalFor token actions.spender_transfer := by
  rw [net_add token hNet, net_subtract token hDebits]
  simp [amountAt, soroban_sdk_aeneas_shim.Map.lookup]
  omega

private def callForNet (pool spender receiver : Party) (entry : Party × Std.I128) :
    Result (List TokenCall) :=
  if entry.2 < 0#i128 then do
    let amount ← core.num.I128.abs entry.2
    ok [TokenCall.WithAllowance entry.1 pool spender pool amount]
  else if entry.2 > 0#i128 then
    ok [TokenCall.Direct entry.1 pool receiver entry.2]
  else
    ok []

/-- A negative net schedules an allowance debit, positive schedules a pool payment,
and zero schedules neither. The journal only contains transitions for successful arithmetic. -/
def callsForNet (pool spender receiver : Party) : AmountMap → Result (List TokenCall)
  | [] => ok []
  | first :: rest => do
    let head ← callForNet pool spender receiver first
    let tail ← callsForNet pool spender receiver rest
    ok (head ++ tail)

private theorem allowance_emission_exact (entries : AmountMap) (journal : List TokenCall)
    (p : Env) (spender receiver : Party) :
    handle_transfer_with_allowance_loop2 entries journal p.sdk p.pool p.batch
      p.positions_count_before p.positions_count_after p.ttl_ok p.validation_ok p.storage_ok spender receiver =
      (do let calls ← callsForNet p.pool spender receiver entries; ok (journal ++ calls)) := by
  induction entries generalizing journal with
  | nil =>
    unfold handle_transfer_with_allowance_loop2
    rw [loop]
    simp [handle_transfer_with_allowance_loop2.body, callsForNet,
      soroban_sdk_aeneas_shim.VecIter.Insts.CoreIterTraitsIteratorIterator.next]
  | cons entry tail ih =>
    obtain ⟨token, amount⟩ := entry
    have one : handle_transfer_with_allowance_loop2.body p.sdk p.pool p.batch
        p.positions_count_before p.positions_count_after p.ttl_ok p.validation_ok p.storage_ok
        spender receiver ((token, amount) :: tail) journal = (do
          let calls ← callForNet p.pool spender receiver (token, amount)
          ok (cont (tail, journal ++ calls))) := by
      by_cases neg : amount.val < 0
      · simp [handle_transfer_with_allowance_loop2.body, callForNet, neg,
          soroban_sdk_aeneas_shim.VecIter.Insts.CoreIterTraitsIteratorIterator.next,
          TokenClient.new, Env.current_contract_address, TokenClient.transfer_from,
          soroban_sdk_aeneas_shim.Address.Insts.CoreCloneClone.clone, soroban_sdk_aeneas_shim.Vec.push_back]
      · by_cases pos : 0 < amount.val <;> simp [handle_transfer_with_allowance_loop2.body,
          callForNet, neg, pos, soroban_sdk_aeneas_shim.VecIter.Insts.CoreIterTraitsIteratorIterator.next,
          TokenClient.new, Env.current_contract_address, TokenClient.transfer,
          soroban_sdk_aeneas_shim.Address.Insts.CoreCloneClone.clone, soroban_sdk_aeneas_shim.Vec.push_back]
    unfold handle_transfer_with_allowance_loop2
    rw [loop]
    simp only [one, Std.bind_assoc, bind_ok]
    change (do
        let calls ← callForNet p.pool spender receiver (token, amount)
        handle_transfer_with_allowance_loop2 tail (journal ++ calls) p.sdk p.pool p.batch
          p.positions_count_before p.positions_count_after p.ttl_ok p.validation_ok p.storage_ok
          spender receiver) = _
    simp [ih, callsForNet, List.append_assoc]; rfl

/-- Every successful projected allowance journal comes from the exact per-token net amounts. -/
theorem submit_allowance_journal_exact {p : Env} {owner spender receiver : Party}
    {requests : List Request} {positions : Positions} {calls : List TokenCall}
    (ownerOutside : owner ≠ p.pool) (spenderOutside : spender ≠ p.pool)
    (receiverOutside : receiver ≠ p.pool) (ttl : p.ttl_ok = true)
    (valid : p.validation_ok = true) (canStore : p.storage_ok = true)
    (h : submit_with_allowance [] p owner spender receiver requests = ok (positions, calls)) :
    ∃ net, (∀ token, (amountAt net token).val =
        totalFor token p.batch.pool_transfer - totalFor token p.batch.spender_transfer) ∧
      callsForNet p.pool spender receiver net = ok calls := by
  rw [submit_allowance_dispatch _ _ _ _ _ ownerOutside spenderOutside receiverOutside ttl valid canStore] at h
  obtain ⟨plan, hp, hpair⟩ := ResultLemmas.bind_eq_ok h
  have eq : plan = calls := congrArg Prod.snd (Result.ok_injective hpair)
  subst plan
  unfold handle_transfer_with_allowance at hp
  simp only [soroban_sdk_aeneas_shim.Map.new, soroban_sdk_aeneas_shim.Map.iter, bind_ok] at hp
  obtain ⟨debits, hd, rest⟩ := ResultLemmas.bind_eq_ok hp
  obtain ⟨net, hn, emission⟩ := ResultLemmas.bind_eq_ok rest
  refine ⟨net, fun token => allowance_net_exact token hd hn, ?_⟩
  rw [allowance_emission_exact] at emission
  simpa [List.nil_append, Std.bind_pure] using emission

/-- Only fields read by the extracted transfer helpers are relevant to journal creation. -/
private def journalInput (pool : Party) (actions : Actions) : Env where
  sdk := ()
  pool := pool
  batch := actions
  positions_count_before := 0#u32
  positions_count_after := 0#u32
  ttl_ok := false
  validation_ok := false
  storage_ok := false

/-- Invoke the extracted transfer helper on the already prepared action batch.
The caller supplies the dispatch flag and parties, independent of the legacy endpoint projection. -/
def buildJournal (pool : Party) (actions : Actions) (spender receiver : Party)
    (allowance : Bool) : Result (List TokenCall) :=
  if allowance then handle_transfer_with_allowance [] (journalInput pool actions) actions spender receiver
  else handle_transfers [] (journalInput pool actions) actions spender receiver

theorem prepared_direct_journal (pool : Party) (actions : Actions) (spender receiver : Party) :
    buildJournal pool actions spender receiver false =
      ok (actions.spender_transfer.map (fun entry => TokenCall.Direct entry.1 spender pool entry.2) ++
          actions.pool_transfer.map (fun entry => TokenCall.Direct entry.1 pool receiver entry.2)) := by
  simp [buildJournal, direct_journal_exact, journalInput]

/-- The selected allowance helper depends on the token maps, contract identity, and parties. -/
theorem allowance_journal_from_actions (journal : List TokenCall) (p : Env) (actions : Actions)
    (spender receiver : Party) :
    handle_transfer_with_allowance journal p actions spender receiver = (do
      let debits ← handle_transfer_with_allowance_loop0 actions.spender_transfer []
      let net ← handle_transfer_with_allowance_loop1 actions.pool_transfer debits
      let calls ← callsForNet p.pool spender receiver net
      ok (journal ++ calls)) := by
  simp [handle_transfer_with_allowance, soroban_sdk_aeneas_shim.Map.new,
    soroban_sdk_aeneas_shim.Map.iter, allowance_emission_exact]

/-- The extracted allowance emitter consumes the exact checked net produced by the source loops. -/
theorem prepared_allowance_journal (pool : Party) (actions : Actions) (spender receiver : Party) :
    buildJournal pool actions spender receiver true = (do
      let debits ← handle_transfer_with_allowance_loop0 actions.spender_transfer []
      let net ← handle_transfer_with_allowance_loop1 actions.pool_transfer debits
      callsForNet pool spender receiver net) := by
  simp [buildJournal, allowance_journal_from_actions, journalInput, Std.bind_pure]

/-- When preparation and endpoint prechecks succeed, the extracted direct wrapper uses the
journal produced from the prepared gross actions. -/
theorem submit_matches_prepared_journal (p : Env) (owner spender receiver : Party)
    (requests : List Request) (ownerOutside : owner ≠ p.pool) (spenderOutside : spender ≠ p.pool)
    (receiverOutside : receiver ≠ p.pool) (ttl : p.ttl_ok = true) (valid : p.validation_ok = true)
    (canStore : p.storage_ok = true) :
    submit [] p owner spender receiver requests = (do
      let calls ← buildJournal p.pool p.batch spender receiver false
      ok (p.positions_count_after, calls)) := by
  rw [submit_journal_exact _ _ _ _ _ ownerOutside spenderOutside receiverOutside ttl valid canStore]
  simp [prepared_direct_journal]

/-- Under the same source prechecks, the allowance wrapper uses the prepared net journal. -/
theorem submit_allowance_matches_prepared_journal (p : Env) (owner spender receiver : Party)
    (requests : List Request) (ownerOutside : owner ≠ p.pool) (spenderOutside : spender ≠ p.pool)
    (receiverOutside : receiver ≠ p.pool) (ttl : p.ttl_ok = true) (valid : p.validation_ok = true)
    (canStore : p.storage_ok = true) :
    submit_with_allowance [] p owner spender receiver requests = (do
      let calls ← buildJournal p.pool p.batch spender receiver true
      ok (p.positions_count_after, calls)) := by
  rw [submit_allowance_dispatch _ _ _ _ _ ownerOutside spenderOutside receiverOutside ttl valid canStore]
  simp [allowance_journal_from_actions, prepared_allowance_journal, Std.bind_pure, Std.bind_assoc]

/-- Run the extracted dispatch and the SAC replay against the caller's common ledger state. -/
def settlePrepared (env : EnvState) (actions : Actions) (spender receiver : Party)
    (allowance : Bool) : Result EnvState := do
  let calls ← buildJournal env.ctx.contractId actions spender receiver allowance
  let next ← HostBridge.liftHost (replay env.ctx calls env.state)
  ok { env with state := next }

theorem settlePrepared_success {env next : EnvState} {actions : Actions} {spender receiver : Party}
    {allowance : Bool} (success : settlePrepared env actions spender receiver allowance = ok next) :
    ∃ calls, buildJournal env.ctx.contractId actions spender receiver allowance = ok calls ∧
      replay env.ctx calls env.state = .ok next.state ∧ next.ctx = env.ctx := by
  unfold settlePrepared at success
  obtain ⟨calls, hj, hs⟩ := ResultLemmas.bind_eq_ok success
  obtain ⟨state, hr, hnext⟩ := ResultLemmas.bind_eq_ok hs
  have heq := Result.ok_injective hnext
  subst next
  exact ⟨calls, hj, HostBridge.liftHost_ok_iff.mp hr, rfl⟩

theorem settlePrepared_conserves {env next : EnvState} {actions : Actions} {spender receiver : Party}
    {allowance : Bool} {parties : List Party} (token : Party) (distinct : parties.Nodup)
    (closed : ∀ calls, buildJournal env.ctx.contractId actions spender receiver allowance = ok calls →
      Closed parties calls)
    (success : settlePrepared env actions spender receiver allowance = ok next) :
    sumBalances token next.state.store parties = sumBalances token env.state.store parties := by
  obtain ⟨calls, hj, hr, _⟩ := settlePrepared_success success
  exact replay_conserves token distinct (closed calls hj) hr

/-- The token contract addressed by a transfer journal entry. -/
def tokenOf : TokenCall → Party
  | .Direct token _ _ _ => token
  | .WithAllowance token _ _ _ _ => token

abbrev LedgerSlot := Storage.Slot Auth.ContractId RuntimeVal

/-- A non-temporary slot disjoint from the persistent balance keys the journal can access. -/
def JournalDisjoint (slot : LedgerSlot) (calls : List TokenCall) : Prop :=
  ∀ call ∈ calls, ∀ owner, slot ≠ ⟨tokenOf call, .persistent, SacContractBalance.key owner⟩

private theorem runCall_frame {ctx : LedgerState.Context} {call : TokenCall}
    {st next : LedgerState.State} (slot : LedgerSlot) (notTemporary : slot.durability ≠ .temporary)
    (disjoint : ∀ owner, slot ≠ ⟨tokenOf call, .persistent, SacContractBalance.key owner⟩)
    (success : runCall ctx call st = .ok next) : next.store slot = st.store slot := by
  have run := runCall_elim success
  cases call with
  | Direct token sender receiver amount =>
    exact CrossContract.nestedSacTransfer_preserves_non_sac_slots run slot notTemporary disjoint
  | WithAllowance token spender owner receiver amount =>
    exact CrossContract.nestedSacTransferFrom_preserves_non_sac_slots run slot notTemporary disjoint

/-- Successful SAC journal replay does not change a disjoint non-temporary ledger slot. -/
theorem replay_frame {ctx : LedgerState.Context} {calls : List TokenCall}
    {st next : LedgerState.State} (slot : LedgerSlot) (notTemporary : slot.durability ≠ .temporary)
    (disjoint : JournalDisjoint slot calls) (success : replay ctx calls st = .ok next) :
    next.store slot = st.store slot := by
  induction calls generalizing st with
  | nil =>
    cases success
    rfl
  | cons head tail ih =>
    cases one : runCall ctx head st with
    | error err =>
      rw [replay, one] at success
      change Except.error err = Except.ok next at success
      contradiction
    | ok middle =>
      have rest : replay ctx tail middle = .ok next := by
        rw [replay, one] at success
        exact success
      exact (ih (fun call mem => disjoint call (by simp [mem])) rest).trans
        (runCall_frame slot notTemporary (disjoint head (by simp)) one)

/-- The framed contract does not occur as an asset key in either prepared action map. -/
def ActionsAwayFrom (actions : Actions) (otherContract : Party) : Prop :=
  (∀ entry ∈ actions.spender_transfer, entry.1 ≠ otherContract) ∧
  (∀ entry ∈ actions.pool_transfer, entry.1 ≠ otherContract)

private def MapAwayFrom (entries : AmountMap) (otherContract : Party) : Prop :=
  ∀ entry ∈ entries, entry.1 ≠ otherContract

private theorem putAmount_away {entries : AmountMap} {token otherContract : Party}
    (value : Std.I128) (away : MapAwayFrom entries otherContract) (different : token ≠ otherContract) :
    MapAwayFrom (putAmount entries token value) otherContract := by
  intro entry mem
  simp only [putAmount, List.mem_cons, List.mem_filter] at mem
  rcases mem with rfl | ⟨present, _⟩
  · exact different
  · exact away entry present

private theorem netDebits_away {entries initial output : AmountMap} {otherContract : Party}
    (entriesAway : MapAwayFrom entries otherContract) (initialAway : MapAwayFrom initial otherContract)
    (success : handle_transfer_with_allowance_loop0 entries initial = ok output) :
    MapAwayFrom output otherContract := by
  induction entries generalizing initial with
  | nil =>
    unfold handle_transfer_with_allowance_loop0 at success
    rw [loop] at success
    simp [handle_transfer_with_allowance_loop0.body,
      soroban_sdk_aeneas_shim.VecIter.Insts.CoreIterTraitsIteratorIterator.next] at success
    subst output
    exact initialAway
  | cons head tail ih =>
    obtain ⟨token, value⟩ := head
    rw [subtractStep] at success
    obtain ⟨updated, _, rest⟩ := ResultLemmas.bind_eq_ok success
    exact ih (fun entry mem => entriesAway entry (by simp [mem]))
      (putAmount_away updated initialAway (entriesAway (token, value) (by simp))) rest

private theorem netCredits_away {entries initial output : AmountMap} {otherContract : Party}
    (entriesAway : MapAwayFrom entries otherContract) (initialAway : MapAwayFrom initial otherContract)
    (success : handle_transfer_with_allowance_loop1 entries initial = ok output) :
    MapAwayFrom output otherContract := by
  induction entries generalizing initial with
  | nil =>
    unfold handle_transfer_with_allowance_loop1 at success
    rw [loop] at success
    simp [handle_transfer_with_allowance_loop1.body,
      soroban_sdk_aeneas_shim.VecIter.Insts.CoreIterTraitsIteratorIterator.next] at success
    subst output
    exact initialAway
  | cons head tail ih =>
    obtain ⟨token, value⟩ := head
    rw [addStep] at success
    obtain ⟨updated, _, rest⟩ := ResultLemmas.bind_eq_ok success
    exact ih (fun entry mem => entriesAway entry (by simp [mem]))
      (putAmount_away updated initialAway (entriesAway (token, value) (by simp))) rest

private theorem callForNet_away {entry : Party × Std.I128} {otherContract : Party}
    {calls : List TokenCall} (pool spender receiver : Party) (away : entry.1 ≠ otherContract)
    (success : callForNet pool spender receiver entry = ok calls) :
    ∀ call ∈ calls, tokenOf call ≠ otherContract := by
  unfold callForNet at success
  split at success
  · obtain ⟨amount, _, heq⟩ := ResultLemmas.bind_eq_ok success
    have equality := Result.ok_injective heq
    subst calls
    intro call membership
    have equality : call = TokenCall.WithAllowance entry.1 pool spender pool amount := by
      simpa using membership
    subst call
    exact away
  · split at success
    · have equality := Result.ok_injective success
      subst calls
      intro call membership
      have equality : call = TokenCall.Direct entry.1 pool receiver entry.2 := by
        simpa using membership
      subst call
      exact away
    · have equality := Result.ok_injective success
      subst calls
      simp

private theorem callsForNet_away {entries : AmountMap} {otherContract : Party}
    {calls : List TokenCall} (pool spender receiver : Party) (away : MapAwayFrom entries otherContract)
    (success : callsForNet pool spender receiver entries = ok calls) :
    ∀ call ∈ calls, tokenOf call ≠ otherContract := by
  induction entries generalizing calls with
  | nil =>
    simp [callsForNet] at success
    subst calls
    simp
  | cons first tail ih =>
    rw [callsForNet] at success
    obtain ⟨head, headRun, rest⟩ := ResultLemmas.bind_eq_ok success
    obtain ⟨last, tailRun, joined⟩ := ResultLemmas.bind_eq_ok rest
    have equality := Result.ok_injective joined
    subst calls
    intro call mem
    rcases List.mem_append.mp mem with inHead | inTail
    · exact callForNet_away pool spender receiver (away first (by simp)) headRun call inHead
    · exact ih (fun entry mem => away entry (by simp [mem])) tailRun call inTail

/-- Neither projected route invents a token contract outside the prepared action maps. -/
theorem buildJournal_away {pool spender receiver otherContract : Party} {actions : Actions}
    {allowance : Bool} {calls : List TokenCall} (away : ActionsAwayFrom actions otherContract)
    (success : buildJournal pool actions spender receiver allowance = ok calls) :
    ∀ call ∈ calls, tokenOf call ≠ otherContract := by
  cases allowance with
  | false =>
    rw [prepared_direct_journal] at success
    have equality := Result.ok_injective success
    subst calls
    intro call mem
    rcases List.mem_append.mp mem with inSpend | inPool
    · obtain ⟨entry, present, rfl⟩ := List.mem_map.mp inSpend
      exact away.1 entry present
    · obtain ⟨entry, present, rfl⟩ := List.mem_map.mp inPool
      exact away.2 entry present
  | true =>
    rw [prepared_allowance_journal] at success
    obtain ⟨debits, debitsRun, rest⟩ := ResultLemmas.bind_eq_ok success
    obtain ⟨net, netRun, callRun⟩ := ResultLemmas.bind_eq_ok rest
    have debitsAway := netDebits_away away.1 (by simp [MapAwayFrom]) debitsRun
    have netAway := netCredits_away away.2 debitsAway netRun
    exact callsForNet_away pool spender receiver netAway callRun

/-- Prepared settlement preserves the framed contract's non-temporary slot when that
contract is excluded from the prepared token maps. The real HostBridge context is unchanged. -/
theorem settlePrepared_frame {env next : EnvState} {actions : Actions}
    {spender receiver : Party} {allowance : Bool} (slot : LedgerSlot)
    (notTemporary : slot.durability ≠ .temporary) (away : ActionsAwayFrom actions slot.contract)
    (success : settlePrepared env actions spender receiver allowance = ok next) :
    next.state.store slot = env.state.store slot := by
  obtain ⟨calls, journal, replayRun, _⟩ := settlePrepared_success success
  apply replay_frame slot notTemporary _ replayRun
  intro call present owner equal
  exact buildJournal_away away journal call present (congrArg Storage.Slot.contract equal).symm

/-- Pool storage frame for the unified submission run, including persistent positions and reserves. -/
theorem settlePrepared_own_frame {env next : EnvState} {actions : Actions}
    {spender receiver : Party} {allowance : Bool}
    (slot : LedgerSlot) (otherContract : slot.contract = env.ctx.contractId)
    (notTemporary : slot.durability ≠ .temporary) (away : ActionsAwayFrom actions env.ctx.contractId)
    (success : settlePrepared env actions spender receiver allowance = ok next) :
    next.state.store slot = env.state.store slot :=
  settlePrepared_frame slot notTemporary (otherContract.symm ▸ away) success

/-- For the projected successful checks, the source direct endpoint and the reusable
transfer step run the same journal against the same ledger. -/
theorem settleDirect_matches_prepared (env : EnvState) (p : Env) (owner spender receiver : Party)
    (requests : List Request) (samePool : p.pool = env.ctx.contractId)
    (ownerOutside : owner ≠ p.pool) (spenderOutside : spender ≠ p.pool)
    (receiverOutside : receiver ≠ p.pool) (ttl : p.ttl_ok = true) (valid : p.validation_ok = true)
    (canStore : p.storage_ok = true) :
    settleDirect env p owner spender receiver requests = (do
      let next ← settlePrepared env p.batch spender receiver false
      ok (p.positions_count_after, next)) := by
  unfold settleDirect settle settlePrepared
  rw [submit_matches_prepared_journal _ _ _ _ _ ownerOutside spenderOutside receiverOutside ttl valid canStore]
  simp [samePool, Std.bind_assoc]

/-- The allowance endpoint uses the reusable allowance transfer step under the same checks. -/
theorem settleAllowance_matches_prepared (env : EnvState) (p : Env) (owner spender receiver : Party)
    (requests : List Request) (samePool : p.pool = env.ctx.contractId)
    (ownerOutside : owner ≠ p.pool) (spenderOutside : spender ≠ p.pool)
    (receiverOutside : receiver ≠ p.pool) (ttl : p.ttl_ok = true) (valid : p.validation_ok = true)
    (canStore : p.storage_ok = true) :
    settleAllowance env p owner spender receiver requests = (do
      let next ← settlePrepared env p.batch spender receiver true
      ok (p.positions_count_after, next)) := by
  unfold settleAllowance settle settlePrepared
  rw [submit_allowance_matches_prepared_journal _ _ _ _ _ ownerOutside spenderOutside receiverOutside ttl valid canStore]
  simp [samePool, Std.bind_assoc]

private theorem callForNet_closed {entry : Party × Std.I128}
    {calls : List TokenCall} {pool spender receiver : Party} {parties : List Party}
    (containsPool : pool ∈ parties) (containsSpender : spender ∈ parties)
    (containsReceiver : receiver ∈ parties)
    (success : callForNet pool spender receiver entry = ok calls) :
    Closed parties calls := by
  unfold callForNet at success
  split at success
  · obtain ⟨amount, _, heq⟩ := ResultLemmas.bind_eq_ok success
    have equality := Result.ok_injective heq
    subst calls
    intro call membership
    have equality : call = TokenCall.WithAllowance entry.1 pool spender pool amount := by
      simpa using membership
    subst call
    exact ⟨containsSpender, containsPool⟩
  · split at success
    · have equality := Result.ok_injective success
      subst calls
      intro call membership
      have equality : call = TokenCall.Direct entry.1 pool receiver entry.2 := by
        simpa using membership
      subst call
      exact ⟨containsPool, containsReceiver⟩
    · have equality := Result.ok_injective success
      subst calls
      simp [Closed]

private theorem callsForNet_closed {entries : AmountMap}
    {calls : List TokenCall} {pool spender receiver : Party} {parties : List Party}
    (containsPool : pool ∈ parties) (containsSpender : spender ∈ parties)
    (containsReceiver : receiver ∈ parties)
    (success : callsForNet pool spender receiver entries = ok calls) :
    Closed parties calls := by
  induction entries generalizing calls with
  | nil =>
    simp [callsForNet] at success
    subst calls
    simp [Closed]
  | cons first tail ih =>
    rw [callsForNet] at success
    obtain ⟨head, headRun, rest⟩ := ResultLemmas.bind_eq_ok success
    obtain ⟨last, tailRun, joined⟩ := ResultLemmas.bind_eq_ok rest
    have equality := Result.ok_injective joined
    subst calls
    intro call mem
    rcases List.mem_append.mp mem with inHead | inTail
    · exact callForNet_closed containsPool containsSpender containsReceiver headRun call inHead
    · exact ih tailRun call inTail

/-- All debit and credit endpoints in a prepared journal are among the pool, spender and receiver. -/
theorem buildJournal_closed {pool spender receiver : Party} {actions : Actions}
    {allowance : Bool} {calls : List TokenCall} {parties : List Party}
    (containsPool : pool ∈ parties) (containsSpender : spender ∈ parties)
    (containsReceiver : receiver ∈ parties)
    (success : buildJournal pool actions spender receiver allowance = ok calls) :
    Closed parties calls := by
  cases allowance with
  | false =>
    rw [prepared_direct_journal] at success
    have equality := Result.ok_injective success
    subst calls
    intro call mem
    rcases List.mem_append.mp mem with inSpend | inPool
    · obtain ⟨entry, _, rfl⟩ := List.mem_map.mp inSpend
      exact ⟨containsSpender, containsPool⟩
    · obtain ⟨entry, _, rfl⟩ := List.mem_map.mp inPool
      exact ⟨containsPool, containsReceiver⟩
  | true =>
    rw [prepared_allowance_journal] at success
    obtain ⟨debits, _, rest⟩ := ResultLemmas.bind_eq_ok success
    obtain ⟨net, _, callRun⟩ := ResultLemmas.bind_eq_ok rest
    exact callsForNet_closed containsPool containsSpender containsReceiver callRun

/-- Successful prepared settlement conserves balances over any duplicate-free set that
contains the three participants in the source transfer route. -/
theorem settlePrepared_conserves_parties {env next : EnvState} {actions : Actions}
    {spender receiver : Party} {allowance : Bool} {parties : List Party}
    (token : Party) (distinct : parties.Nodup)
    (containsPool : env.ctx.contractId ∈ parties) (containsSpender : spender ∈ parties)
    (containsReceiver : receiver ∈ parties)
    (success : settlePrepared env actions spender receiver allowance = ok next) :
    sumBalances token next.state.store parties = sumBalances token env.state.store parties :=
  settlePrepared_conserves token distinct
    (fun _ => buildJournal_closed containsPool containsSpender containsReceiver) success

#assert_module_standard_axioms

end
end BlendTokenMovesProof
