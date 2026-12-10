import BlendStorage
import SorobanLean.ProofAudit

open Aeneas Aeneas.Std Result
open blend_storage_audit
open soroban_sdk_aeneas_shim (Map)

namespace BlendStorageProof

noncomputable section

def withPositions (env : Env) (user : U32) (positions : Positions) : Env :=
  { env with positions := Map.insert env.positions user positions }

def withReserve (env : Env) (asset : U32) (data : ReserveData) : Env :=
  { env with reserve_data := Map.insert env.reserve_data asset data }

private theorem ttlUser : LEDGER_THRESHOLD_USER = ok 1728000#u32 := by
  unfold LEDGER_THRESHOLD_USER ONE_DAY_LEDGERS
  rfl

private theorem bumpUser : LEDGER_BUMP_USER = ok 2073600#u32 := by
  simp only [LEDGER_BUMP_USER, ttlUser]
  have diff : 20#u32 * ONE_DAY_LEDGERS = ok 345600#u32 := by
    unfold ONE_DAY_LEDGERS
    rfl
  rw [diff]
  simp only [bind_ok]
  rfl

private theorem ttlShared : LEDGER_THRESHOLD_SHARED = ok 777600#u32 := by
  unfold LEDGER_THRESHOLD_SHARED ONE_DAY_LEDGERS
  rfl

private theorem bumpShared : LEDGER_BUMP_SHARED = ok 794880#u32 := by
  simp only [LEDGER_BUMP_SHARED, ttlShared, ONE_DAY_LEDGERS, bind_ok]
  rfl

theorem set_user_positions_commits (env : Env) (user : U32) (positions : Positions) :
    storage.set_user_positions env user positions = ok (withPositions env user positions) := by
  cases positions
  simp [storage.set_user_positions, Env.set_positions, Env.extend_ttl,
    Positions.Insts.CoreCloneClone.clone, Map.Insts.CoreCloneClone.clone, Map.set,
    ttlUser, bumpUser, withPositions, lift, core.clone.impls.CloneU32.clone]

theorem set_reserve_data_commits (env : Env) (asset : U32) (data : ReserveData) :
    storage.set_res_data env asset data = ok (withReserve env asset data) := by
  cases data
  simp [storage.set_res_data, Env.set_reserve_data, Env.extend_ttl,
    ReserveData.Insts.CoreCloneClone.clone, Map.set, ttlShared, bumpShared,
    withReserve, lift, core.clone.impls.CloneU32.clone,
    core.clone.impls.CloneU64.clone, core.clone.impls.CloneI128.clone]

theorem get_positions_reads_slot (env : Env) (user : U32) (positions : Positions)
    (found : Map.lookup env.positions user = some positions) :
    get_positions env user = ok (positions, env) := by
  simp [get_positions, storage.get_user_positions, storage.get_persistent_default,
    Env.get_positions, Env.extend_ttl, Map.get, ttlUser, bumpUser, lift,
    core.clone.impls.CloneU32.clone, found]

theorem get_reserve_data_reads_slot (env : Env) (asset : U32) (data : ReserveData)
    (found : Map.lookup env.reserve_data asset = some data) :
    storage.get_res_data env asset = ok (data, env) := by
  simp [storage.get_res_data, Env.get_reserve_data, Env.extend_ttl, Map.get,
    ttlShared, bumpShared, lift, core.clone.impls.CloneU32.clone, found]

abbrev ReserveCache := Map U32 Reserve

/-- The state transition performed by the requested cached reserve writes. -/
def commitReserves (cache : ReserveCache) : List U32 → Env → Option Env
  | [], env => some env
  | address :: addresses, env => do
    let reserve ← Map.lookup cache address
    commitReserves cache addresses (withReserve env reserve.asset reserve.data)

theorem commit_cache_loop (cache : ReserveCache) (addresses : List U32) (env : Env) :
    Pool.store_cached_reserves_loop addresses cache env =
      Result.ofOption (commitReserves cache addresses env) .panic := by
  induction addresses generalizing env with
  | nil =>
    unfold Pool.store_cached_reserves_loop
    rw [loop.eq_1]
    simp [Pool.store_cached_reserves_loop.body,
      soroban_sdk_aeneas_shim.VecIter.Insts.CoreIterTraitsIteratorIterator.next, commitReserves]
  | cons address addresses ih =>
    unfold Pool.store_cached_reserves_loop
    rw [loop.eq_1]
    cases hit : Map.lookup cache address with
    | none =>
      simp [Pool.store_cached_reserves_loop.body,
        soroban_sdk_aeneas_shim.VecIter.Insts.CoreIterTraitsIteratorIterator.next,
        Map.get, commitReserves, hit]
    | some reserve =>
      have step := ih (withReserve env reserve.asset reserve.data)
      unfold Pool.store_cached_reserves_loop at step
      simpa [Pool.store_cached_reserves_loop.body,
        soroban_sdk_aeneas_shim.VecIter.Insts.CoreIterTraitsIteratorIterator.next,
        Map.get, commitReserves, Reserve.store, set_reserve_data_commits, hit] using step

theorem commit_cache (pool : Pool) (env : Env) :
    pool.store_cached_reserves env =
      Result.ofOption (commitReserves pool.reserves pool.reserves_to_store env) .panic := by
  simp [Pool.store_cached_reserves, soroban_sdk_aeneas_shim.Vec.iter, commit_cache_loop]

private theorem get_user_positions_eq (env : Env) (user : U32) :
    storage.get_user_positions env user =
      ok ((Map.lookup env.positions user).getD ⟨[], [], []⟩, env) := by
  cases found : Map.lookup env.positions user <;>
    simp [storage.get_user_positions, storage.get_persistent_default,
      Env.get_positions, Env.extend_ttl, Positions.env_default,
      Map.get, Map.new, ttlUser, bumpUser, lift, core.clone.impls.CloneU32.clone, found]

/-- Observable state at the end of the successful commit phase. -/
def commit (env : Env) (user : U32) (prepared : PreparedActions) : Result (Positions × Env) :=
  match commitReserves prepared.reserves prepared.reserves_to_store env with
  | none => fail .panic
  | some reserveEnv => ok (prepared.positions, withPositions reserveEnv user prepared.positions)

theorem execute_submit_commits (env : Env) (user spender receiver : U32)
    (prepared : PreparedActions) (allowance : Bool)
    (validUser : user ≠ env.contract) (validSpender : spender ≠ env.contract)
    (validReceiver : receiver ≠ env.contract) :
    execute_submit env user spender receiver prepared allowance = commit env user prepared := by
  have userNe : user.val ≠ env.contract.val := fun h => validUser (UScalar.eq_of_val_eq h)
  have spenderNe : spender.val ≠ env.contract.val := fun h => validSpender (UScalar.eq_of_val_eq h)
  have receiverNe : receiver.val ≠ env.contract.val := fun h => validReceiver (UScalar.eq_of_val_eq h)
  cases h : commitReserves prepared.reserves prepared.reserves_to_store env <;>
    simp [execute_submit, Env.current_contract_address,
      core.cmp.impls.PartialEqU32.eq, lift, userNe, spenderNe, receiverNe,
      Pool.load, User.load, core.clone.impls.CloneU32.clone, get_user_positions_eq,
      Positions.effective_count, build_actions_from_request, validate_submit,
      soroban_sdk_aeneas_shim.Vec.new, Map.new,
      handle_transfer_with_allowance, handle_transfers, commit_cache, h, commit,
      User.store, set_user_positions_commits]

/-- The modeled body reached from the production direct-transfer entry point commits the plan. -/
theorem submit_commits (env : Env) (user spender receiver : U32) (prepared : PreparedActions)
    (validUser : user ≠ env.contract) (validSpender : spender ≠ env.contract)
    (validReceiver : receiver ≠ env.contract) :
    submit env user spender receiver prepared = commit env user prepared := by
  simp [submit, extend_instance, require_auth,
    execute_submit_commits env user spender receiver prepared false validUser validSpender validReceiver]

/-- The production allowance entry point has the same commit phase in the model. -/
theorem allowance_submit_commits (env : Env) (user spender receiver : U32) (prepared : PreparedActions)
    (validUser : user ≠ env.contract) (validSpender : spender ≠ env.contract)
    (validReceiver : receiver ≠ env.contract) :
    submit_with_allowance env user spender receiver prepared = commit env user prepared := by
  simp [submit_with_allowance, extend_instance, require_auth,
    execute_submit_commits env user spender receiver prepared true validUser validSpender validReceiver]

private theorem reserve_write_read (cache : ReserveCache) (addresses : List U32)
    (before after : Env) (asset : U32)
    (keyed : ∀ address ∈ addresses, ∀ reserve,
      Map.lookup cache address = some reserve → reserve.asset = address)
    (written : commitReserves cache addresses before = some after) :
    Map.lookup after.reserve_data asset =
      if asset ∈ addresses then (Map.lookup cache asset).map Reserve.data
      else Map.lookup before.reserve_data asset := by
  induction addresses generalizing before with
  | nil =>
    have same : before = after := Option.some.inj written
    subst after
    simp
  | cons address addresses ih =>
    cases hit : Map.lookup cache address with
    | none => simp [commitReserves, hit] at written
    | some reserve =>
      have key := keyed address (by simp) reserve hit
      simp only [commitReserves, hit] at written
      have tail := ih (withReserve before reserve.asset reserve.data)
        (fun addr member => keyed addr (by simp [member])) written
      by_cases member : asset ∈ addresses
      · simpa [member] using tail
      · by_cases same : address = asset
        · subst asset
          simpa [member, withReserve, key, hit, Map.lookup_insert_same] using tail
        · simpa [member, same, Ne.symm same, withReserve, key, Map.lookup_insert_other] using tail

theorem commit_reads_positions (env : Env) (user : U32) (prepared : PreparedActions)
    (positions : Positions) (after : Env) (written : commit env user prepared = ok (positions, after)) :
    get_positions after user = ok (prepared.positions, after) := by
  cases h : commitReserves prepared.reserves prepared.reserves_to_store env with
  | none => simp [commit, h] at written
  | some staged =>
    simp [commit, h] at written
    obtain ⟨rfl, rfl⟩ := written
    apply get_positions_reads_slot
    simp [withPositions, Map.lookup_insert_same]

theorem commit_reads_reserve (env : Env) (user asset : U32) (prepared : PreparedActions)
    (positions : Positions) (after : Env) (reserve : Reserve)
    (member : asset ∈ prepared.reserves_to_store)
    (found : Map.lookup prepared.reserves asset = some reserve)
    (keyed : ∀ key ∈ prepared.reserves_to_store, ∀ item,
      Map.lookup prepared.reserves key = some item → item.asset = key)
    (written : commit env user prepared = ok (positions, after)) :
    storage.get_res_data after asset = ok (reserve.data, after) := by
  cases h : commitReserves prepared.reserves prepared.reserves_to_store env with
  | none => simp [commit, h] at written
  | some staged =>
    simp [commit, h] at written
    obtain ⟨rfl, rfl⟩ := written
    apply get_reserve_data_reads_slot
    simpa [member, withPositions, found] using
      reserve_write_read prepared.reserves prepared.reserves_to_store env staged asset keyed h

/-- Switch between the two extracted production submission bodies. -/
def submitBy (allowance : Bool) (env : Env) (user spender receiver : U32)
    (prepared : PreparedActions) : Result (Positions × Env) :=
  if allowance then submit_with_allowance env user spender receiver prepared
  else submit env user spender receiver prepared

def ValidAddresses (env : Env) (user spender receiver : U32) : Prop :=
  user ≠ env.contract ∧ spender ≠ env.contract ∧ receiver ≠ env.contract

def KeyedReserves (prepared : PreparedActions) : Prop :=
  ∀ key ∈ prepared.reserves_to_store, ∀ reserve,
    Map.lookup prepared.reserves key = some reserve → reserve.asset = key

private theorem submitBy_eq_commit (allowance : Bool) (env : Env) (user spender receiver : U32)
    (prepared : PreparedActions) (valid : ValidAddresses env user spender receiver) :
    submitBy allowance env user spender receiver prepared = commit env user prepared := by
  cases allowance <;> simp [submitBy,
    submit_commits env user spender receiver prepared valid.1 valid.2.1 valid.2.2,
    allowance_submit_commits env user spender receiver prepared valid.1 valid.2.1 valid.2.2]

private theorem cache_loop_has_result (cache : ReserveCache) (addresses : List U32) (env : Env)
    (present : ∀ address ∈ addresses, ∃ reserve, Map.lookup cache address = some reserve) :
    ∃ after, commitReserves cache addresses env = some after := by
  induction addresses generalizing env with
  | nil => exact ⟨env, rfl⟩
  | cons address addresses ih =>
    obtain ⟨reserve, found⟩ := present address (by simp)
    obtain ⟨after, tail⟩ := ih (withReserve env reserve.asset reserve.data)
      (fun other marked => present other (by simp [marked]))
    exact ⟨after, by simpa [commitReserves, found] using tail⟩

/-- A complete prepared cache can actually reach the successful commit in this projection. -/
theorem submit_prepared_succeeds (allowance : Bool) (env : Env) (user spender receiver : U32)
    (prepared : PreparedActions) (valid : ValidAddresses env user spender receiver)
    (present : ∀ address ∈ prepared.reserves_to_store,
      ∃ reserve, Map.lookup prepared.reserves address = some reserve) :
    ∃ after, submitBy allowance env user spender receiver prepared = ok (prepared.positions, after) := by
  obtain ⟨after, writes⟩ := cache_loop_has_result prepared.reserves prepared.reserves_to_store env present
  exact ⟨withPositions after user prepared.positions,
    by simp [submitBy_eq_commit allowance env user spender receiver prepared valid, commit, writes]⟩

/-- Unmarked reserves retain their raw persisted values after a successful submission. -/
theorem unmarked_reserve_value_preserved (allowance : Bool) (env : Env) (user spender receiver asset : U32)
    (prepared : PreparedActions) (positions : Positions) (after : Env)
    (valid : ValidAddresses env user spender receiver) (keyed : KeyedReserves prepared)
    (unmarked : asset ∉ prepared.reserves_to_store)
    (submitted : submitBy allowance env user spender receiver prepared = ok (positions, after)) :
    Map.lookup after.reserve_data asset = Map.lookup env.reserve_data asset := by
  rw [submitBy_eq_commit allowance env user spender receiver prepared valid] at submitted
  cases h : commitReserves prepared.reserves prepared.reserves_to_store env with
  | none => simp [commit, h] at submitted
  | some staged =>
    simp [commit, h] at submitted
    obtain ⟨rfl, rfl⟩ := submitted
    simpa [unmarked, withPositions] using
      reserve_write_read prepared.reserves prepared.reserves_to_store env staged asset keyed h

/-- The load of the next call sees the preceding successful submission's committed positions
and a raw reserve read sees the cached reserve data committed for that asset. -/
theorem next_submission_reads_commit (allowance : Bool) (env : Env) (user spender receiver asset : U32)
    (prepared : PreparedActions) (positions : Positions) (after : Env) (reserve : Reserve)
    (valid : ValidAddresses env user spender receiver) (keyed : KeyedReserves prepared)
    (marked : asset ∈ prepared.reserves_to_store)
    (found : Map.lookup prepared.reserves asset = some reserve)
    (submitted : submitBy allowance env user spender receiver prepared = ok (positions, after)) :
    User.load after user = ok (⟨user, prepared.positions⟩, after) ∧
    storage.get_res_data after asset = ok (reserve.data, after) := by
  rw [submitBy_eq_commit allowance env user spender receiver prepared valid] at submitted
  have positionsRead := commit_reads_positions env user prepared positions after submitted
  change storage.get_user_positions after user = ok (prepared.positions, after) at positionsRead
  constructor
  · simp [User.load, lift, core.clone.impls.CloneU32.clone, positionsRead]
  · exact commit_reads_reserve env user asset prepared positions after reserve marked found keyed submitted

/-- Two successful calls each make their own position and reserve write visible, in order. -/
theorem consecutive_submission_reads (firstAllowance secondAllowance : Bool)
    (initial interim final : Env) (user spender receiver asset : U32)
    (first second : PreparedActions) (firstReturned secondReturned : Positions)
    (firstReserve secondReserve : Reserve)
    (firstValid : ValidAddresses initial user spender receiver)
    (secondValid : ValidAddresses interim user spender receiver)
    (firstKeyed : KeyedReserves first) (secondKeyed : KeyedReserves second)
    (firstMarked : asset ∈ first.reserves_to_store) (secondMarked : asset ∈ second.reserves_to_store)
    (firstFound : Map.lookup first.reserves asset = some firstReserve)
    (secondFound : Map.lookup second.reserves asset = some secondReserve)
    (firstCall : submitBy firstAllowance initial user spender receiver first = ok (firstReturned, interim))
    (secondCall : submitBy secondAllowance interim user spender receiver second = ok (secondReturned, final)) :
    (User.load interim user = ok (⟨user, first.positions⟩, interim) ∧
      storage.get_res_data interim asset = ok (firstReserve.data, interim)) ∧
    (User.load final user = ok (⟨user, second.positions⟩, final) ∧
      storage.get_res_data final asset = ok (secondReserve.data, final)) := by
  constructor
  · exact next_submission_reads_commit firstAllowance initial user spender receiver asset first
      firstReturned interim firstReserve firstValid firstKeyed firstMarked firstFound firstCall
  · exact next_submission_reads_commit secondAllowance interim user spender receiver asset second
      secondReturned final secondReserve secondValid secondKeyed secondMarked secondFound secondCall

#assert_module_standard_axioms

end

end BlendStorageProof
