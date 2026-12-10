import SorobanLean.SDK.StorageCodecs
import SorobanLeanAeneas.HostBridge

open Aeneas Aeneas.Std Result
open SorobanLean.Host
open SorobanLean.SDK
open SorobanLeanAeneas

namespace BlendHostStorage

abbrev Address := StellarAsset.Address
structure Position where
  liabilities : List (U32 × I128)
  collateral : List (U32 × I128)
  supply : List (U32 × I128)
  deriving DecidableEq

structure ReserveData where
  d_rate : I128
  b_rate : I128
  ir_mod : I128
  b_supply : I128
  d_supply : I128
  backstop_credit : I128
  last_time : U64
  deriving DecidableEq

abbrev Slot := Storage.Slot Auth.ContractId RuntimeVal

/-- Real SDK maps have distinct keys in ascending order. The list codec preserves order. -/
def CanonicalPosition (p : Position) : Prop :=
  p.liabilities.Pairwise (fun left right => left.1.val < right.1.val) ∧
  p.collateral.Pairwise (fun left right => left.1.val < right.1.val) ∧
  p.supply.Pairwise (fun left right => left.1.val < right.1.val)

private def field (label : String) (value : RuntimeVal) : RuntimeVal × RuntimeVal :=
  (.symbol label.toUTF8, value)

private def encodeShare (entry : U32 × I128) : RuntimeVal × RuntimeVal :=
  (.u32 entry.1.bv, .int128 .signed entry.2.bv)

private def decodeShares : List (RuntimeVal × RuntimeVal) → Except HostError (List (U32 × I128))
  | [] => .ok []
  | (.u32 index, .int128 .signed balance) :: rest => do
    let entries ← decodeShares rest
    return (⟨index⟩, ⟨balance⟩) :: entries
  | _ => .error .unexpectedType

private theorem shares_roundtrip (entries : List (U32 × I128)) :
    decodeShares (entries.map encodeShare) = .ok entries := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨index, value⟩ := entry
    simp [encodeShare, decodeShares, ih, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- Symbol field names in the lexical order used by Blend's contracttype SDK macro. -/
def encodePosition (p : Position) : RuntimeVal :=
  .map [field "collateral" (.map (p.collateral.map encodeShare)),
        field "liabilities" (.map (p.liabilities.map encodeShare)),
        field "supply" (.map (p.supply.map encodeShare))]

def decodePosition : RuntimeVal → Except HostError Position
  | .map [(.symbol c, .map collateral), (.symbol l, .map liabilities),
          (.symbol s, .map supply)] =>
    if [c, l, s] = ["collateral".toUTF8, "liabilities".toUTF8, "supply".toUTF8] then do
      let c ← decodeShares collateral
      let l ← decodeShares liabilities
      let s ← decodeShares supply
      return { collateral := c, liabilities := l, supply := s }
    else .error .unexpectedType
  | _ => .error .unexpectedType

theorem position_codec_roundtrip (p : Position) : decodePosition (encodePosition p) = .ok p := by
  cases p
  simp [decodePosition, encodePosition, field, shares_roundtrip,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

def encodeReserve (data : ReserveData) : RuntimeVal :=
  .map [field "b_rate" (.int128 .signed data.b_rate.bv),
        field "b_supply" (.int128 .signed data.b_supply.bv),
        field "backstop_credit" (.int128 .signed data.backstop_credit.bv),
        field "d_rate" (.int128 .signed data.d_rate.bv),
        field "d_supply" (.int128 .signed data.d_supply.bv),
        field "ir_mod" (.int128 .signed data.ir_mod.bv),
        field "last_time" (.u64 data.last_time.bv)]

def decodeReserve : RuntimeVal → Except HostError ReserveData
  | .map [(.symbol kBr, .int128 .signed br), (.symbol kBs, .int128 .signed bs),
          (.symbol kBc, .int128 .signed bc),
          (.symbol kDr, .int128 .signed dr), (.symbol kDs, .int128 .signed ds),
          (.symbol kIm, .int128 .signed im), (.symbol kLt, .u64 lt)] =>
    if [kBr, kBs, kBc, kDr, kDs, kIm, kLt] =
        ["b_rate".toUTF8, "b_supply".toUTF8, "backstop_credit".toUTF8,
         "d_rate".toUTF8, "d_supply".toUTF8, "ir_mod".toUTF8, "last_time".toUTF8] then
      .ok { b_rate := ⟨br⟩, b_supply := ⟨bs⟩, backstop_credit := ⟨bc⟩,
            d_rate := ⟨dr⟩, d_supply := ⟨ds⟩, ir_mod := ⟨im⟩, last_time := ⟨lt⟩ }
    else .error .unexpectedType
  | _ => .error .unexpectedType

theorem reserve_codec_roundtrip (data : ReserveData) : decodeReserve (encodeReserve data) = .ok data := by
  cases data
  simp [decodeReserve, encodeReserve, field]

/-- `PoolDataKey::Positions(Address)` in Blend V2. -/
def positionCodec : SorobanLean.SDK.Storage.Codec Address RuntimeVal Position RuntimeVal HostError where
  encodeKey := (StorageCodecs.KeyCodec.tagged1 "Positions" StorageCodecs.KeyCodec.address).encode
  encodeValue := encodePosition
  decodeValue := decodePosition

/-- `PoolDataKey::ResData(Address)` in Blend V2. -/
def reserveCodec : SorobanLean.SDK.Storage.Codec Address RuntimeVal ReserveData RuntimeVal HostError where
  encodeKey := (StorageCodecs.KeyCodec.tagged1 "ResData" StorageCodecs.KeyCodec.address).encode
  encodeValue := encodeReserve
  decodeValue := decodeReserve

def positionSlot (env : EnvState) (user : Address) : Slot :=
  env.ctx.storage.slot .persistent (positionCodec.encodeKey user)

def reserveSlot (env : EnvState) (asset : Address) : Slot :=
  env.ctx.storage.slot .persistent (reserveCodec.encodeKey asset)

def readPosition (env : EnvState) (user : Address) : Result (Option Position) :=
  HostBridge.storageGet env .persistent positionCodec user

def readReserve (env : EnvState) (asset : Address) : Result (Option ReserveData) :=
  HostBridge.storageGet env .persistent reserveCodec asset

private def writeThenBump {Value : Type}
    (codec : SorobanLean.SDK.Storage.Codec Address RuntimeVal Value RuntimeVal HostError)
    (env : EnvState) (key : Address) (value : Value) (threshold extendTo : UInt32) :
    Result EnvState := do
  let next ← HostBridge.storageSet env .persistent codec key value
  HostBridge.extendTtl next .persistent codec key threshold extendTo

/-- Persistent set followed by the user TTL bump from Blend's `set_user_positions`. -/
def commitPosition (env : EnvState) (user : Address) (positions : Position) : Result EnvState :=
  writeThenBump positionCodec env user positions 1728000 2073600

/-- Persistent set followed by the shared TTL bump from Blend's `set_res_data`. -/
def commitReserve (env : EnvState) (asset : Address) (data : ReserveData) : Result EnvState :=
  writeThenBump reserveCodec env asset data 777600 794880

/-- One-reserve specialization of Blend's reserve-before-positions commit phase. -/
def commit (env : EnvState) (user asset : Address) (positions : Position) (data : ReserveData) :
    Result EnvState := do
  let storedReserve ← commitReserve env asset data
  commitPosition storedReserve user positions

private theorem bind_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : x >>= f = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x using Result.cases
  case ret a => exact ⟨a, rfl, by simpa using h⟩
  case vis => simp at h
  case div => simp at h

private abbrev Codec (Value : Type) :=
  SorobanLean.SDK.Storage.Codec Address RuntimeVal Value RuntimeVal HostError

private theorem write_parts {Value : Type} {codec : Codec Value} {env after : EnvState}
    {key : Address} {value : Value} {threshold extendTo : UInt32}
    (written : writeThenBump codec env key value threshold extendTo = ok after) :
    ∃ stored, HostBridge.storageSet env .persistent codec key value = ok stored ∧
      HostBridge.extendTtl stored .persistent codec key threshold extendTo = ok after := by
  unfold writeThenBump at written
  exact bind_ok_inv written

private theorem read_after_ttl {Value : Type} {codec : Codec Value} {env after : EnvState}
    {key : Address} {threshold extendTo : UInt32}
    (bumped : HostBridge.extendTtl env .persistent codec key threshold extendTo = ok after) :
    HostBridge.storageGet after .persistent codec key =
      HostBridge.storageGet env .persistent codec key := by
  have ctx := congrArg LedgerState.Context.storage (HostBridge.extendTtl_preserves_ctx bumped)
  have value := HostBridge.extendTtl_preserves_values bumped
    (env.ctx.storage.slot .persistent (codec.encodeKey key))
  simp only [HostBridge.storageGet, SorobanLean.SDK.Storage.get, SorobanLean.SDK.Storage.has,
    Storage.has_contract_data_spec, Storage.get_contract_data_spec, ctx, value]

private theorem write_readback {Value : Type} {codec : Codec Value} {env after : EnvState}
    {key : Address} {value : Value} {threshold extendTo : UInt32}
    (written : writeThenBump codec env key value threshold extendTo = ok after)
    (roundtrip : codec.decodeValue (codec.encodeValue value) = .ok value) :
    HostBridge.storageGet after .persistent codec key = ok (some value) := by
  obtain ⟨_, stored, bumped⟩ := write_parts written
  rw [read_after_ttl bumped]
  exact HostBridge.storageGet_after_set stored roundtrip

private theorem write_ctx {Value : Type} {codec : Codec Value} {env after : EnvState}
    {key : Address} {value : Value} {threshold extendTo : UInt32}
    (written : writeThenBump codec env key value threshold extendTo = ok after) :
    after.ctx = env.ctx := by
  obtain ⟨_, stored, bumped⟩ := write_parts written
  exact (HostBridge.extendTtl_preserves_ctx bumped).trans (HostBridge.storageSet_preserves_ctx stored)

private theorem write_frame {Value : Type} {codec : Codec Value} {env after : EnvState}
    {key : Address} {value : Value} {threshold extendTo : UInt32}
    (written : writeThenBump codec env key value threshold extendTo = ok after)
    (other : Slot) (distinct : other ≠ env.ctx.storage.slot .persistent (codec.encodeKey key)) :
    after.state.store other = env.state.store other := by
  obtain ⟨stored, setOk, bumpOk⟩ := write_parts written
  have context := HostBridge.storageSet_preserves_ctx setOk
  obtain ⟨store, ttlOk, rfl⟩ := HostBridge.liftStorageError_env_ok bumpOk
  have preserve := Storage.extend_contract_data_ttl_other_slot
    stored.ctx.storage stored.state.store store stored.ctx.time .persistent
    (codec.encodeKey key) threshold extendTo ttlOk other (by simpa [context] using distinct)
  exact preserve.trans (HostBridge.storageSet_preserves_other_slots setOk other distinct)

theorem commitPosition_readback {env after : EnvState} {user : Address} {value : Position}
    (written : commitPosition env user value = ok after) :
    readPosition after user = ok (some value) :=
  write_readback written (position_codec_roundtrip value)

theorem commitReserve_readback {env after : EnvState} {asset : Address} {data : ReserveData}
    (written : commitReserve env asset data = ok after) :
    readReserve after asset = ok (some data) :=
  write_readback written (reserve_codec_roundtrip data)

theorem commitPosition_ctx {env after : EnvState} {user : Address} {value : Position}
    (written : commitPosition env user value = ok after) :
    after.ctx = env.ctx :=
  write_ctx written

theorem commitReserve_ctx {env after : EnvState} {asset : Address} {data : ReserveData}
    (written : commitReserve env asset data = ok after) :
    after.ctx = env.ctx :=
  write_ctx written

theorem commitPosition_frame {env after : EnvState} {user : Address} {value : Position}
    (written : commitPosition env user value = ok after)
    (other : Slot) (distinct : other ≠ positionSlot env user) :
    after.state.store other = env.state.store other :=
  write_frame written other distinct

theorem commitReserve_frame {env after : EnvState} {asset : Address} {data : ReserveData}
    (written : commitReserve env asset data = ok after)
    (other : Slot) (distinct : other ≠ reserveSlot env asset) :
    after.state.store other = env.state.store other :=
  write_frame written other distinct

theorem position_reserve_slots_ne (env : EnvState) (user asset : Address) :
    positionSlot env user ≠ reserveSlot env asset := by
  intro same
  have key := congrArg Storage.Slot.key same
  have tags : "Positions".toUTF8 ≠ "ResData".toUTF8 := by decide
  exact StorageCodecs.tagged_ne_of_tag_ne
    [StorageCodecs.KeyCodec.address.encode user] [StorageCodecs.KeyCodec.address.encode asset] tags key

theorem commitPosition_reserve_read_frame {env after : EnvState} {user : Address} {value : Position}
    (written : commitPosition env user value = ok after) (asset : Address) :
    readReserve after asset = readReserve env asset :=
  HostBridge.storageGet_congr_slot (congrArg LedgerState.Context.storage (commitPosition_ctx written))
    (commitPosition_frame written (reserveSlot env asset) (position_reserve_slots_ne env user asset).symm)

theorem commitReserve_position_read_frame {env after : EnvState} {asset : Address} {data : ReserveData}
    (written : commitReserve env asset data = ok after) (user : Address) :
    readPosition after user = readPosition env user :=
  HostBridge.storageGet_congr_slot (congrArg LedgerState.Context.storage (commitReserve_ctx written))
    (commitReserve_frame written (positionSlot env user) (position_reserve_slots_ne env user asset))

private theorem write_only_changes_store {Value : Type} {codec : Codec Value} {env after : EnvState}
    {key : Address} {value : Value} {threshold extendTo : UInt32}
    (written : writeThenBump codec env key value threshold extendTo = ok after) :
    after.state = { env.state with store := after.state.store } := by
  obtain ⟨_, stored, bumped⟩ := write_parts written
  obtain ⟨_, _, rfl⟩ := HostBridge.liftStorageError_env_ok stored
  obtain ⟨_, _, rfl⟩ := HostBridge.liftStorageError_env_ok bumped
  rfl

theorem commit_only_changes_store {env after : EnvState} {user asset : Address} {value : Position}
    {data : ReserveData} (written : commit env user asset value data = ok after) :
    after.state = { env.state with store := after.state.store } := by
  unfold commit at written
  obtain ⟨_, wroteReserve, wrotePosition⟩ := bind_ok_inv written
  have positionStep := write_only_changes_store (by exact wrotePosition)
  have reserveStep := write_only_changes_store (by exact wroteReserve)
  rw [positionStep]
  rw [reserveStep]

/-- The selected reserve and position both read back after a successful combined commit. -/
theorem commit_readback {env after : EnvState} {user asset : Address} {value : Position}
    {data : ReserveData} (written : commit env user asset value data = ok after) :
    readPosition after user = ok (some value) ∧ readReserve after asset = ok (some data) := by
  unfold commit at written
  obtain ⟨_, wroteReserve, wrotePosition⟩ := bind_ok_inv written
  exact ⟨commitPosition_readback wrotePosition,
    (commitPosition_reserve_read_frame wrotePosition asset).trans (commitReserve_readback wroteReserve)⟩

theorem commit_ctx {env after : EnvState} {user asset : Address} {value : Position} {data : ReserveData}
    (written : commit env user asset value data = ok after) : after.ctx = env.ctx := by
  unfold commit at written
  obtain ⟨_, wroteReserve, wrotePosition⟩ := bind_ok_inv written
  exact (commitPosition_ctx wrotePosition).trans (commitReserve_ctx wroteReserve)

theorem commit_frame {env after : EnvState} {user asset : Address} {value : Position}
    {data : ReserveData} (written : commit env user asset value data = ok after)
    (other : Slot) (notUser : other ≠ positionSlot env user)
    (notReserve : other ≠ reserveSlot env asset) :
    after.state.store other = env.state.store other := by
  unfold commit at written
  obtain ⟨_, wroteReserve, wrotePosition⟩ := bind_ok_inv written
  have ctx := commitReserve_ctx wroteReserve
  exact (commitPosition_frame wrotePosition other (by simpa [positionSlot, ctx] using notUser)).trans
    (commitReserve_frame wroteReserve other notReserve)

theorem commitPosition_readonly_fails (env : EnvState) (user : Address) (value : Position)
    (readonly : env.ctx.storage.footprint (positionSlot env user) = some .readOnly) :
    commitPosition env user value = fail .panic := by
  have denied := (Storage.enforce_ledger_read_only env.ctx.storage (positionSlot env user)
    (by simp [positionSlot, Storage.Context.slot]) readonly).2
  simp [commitPosition, writeThenBump, HostBridge.storageSet,
    SorobanLean.SDK.Storage.set, Storage.put_contract_data_spec]
  rw [show Storage.enforce env.ctx.storage
    (env.ctx.storage.slot .persistent (positionCodec.encodeKey user)) .readWrite = _ from denied]
  simp [HostBridge.liftStorageError, HostBridge.liftHost, Except.map, Except.mapError]

/-- Compose successful earlier effects with the source-ordered storage commit on the same ledger. -/
def finishAfter (effects : EnvState → Result EnvState) (user asset : Address)
    (value : Position) (data : ReserveData) (env : EnvState) (_ : Unit) : Result (Position × EnvState) := do
  let afterEffects ← effects env
  let after ← commit afterEffects user asset value data
  ok (value, after)

/-- A read-only position footprint aborts the transaction even after effects and the reserve write. -/
theorem late_storage_failure_rolls_back (effects : EnvState → Result EnvState)
    (env afterEffects staged : EnvState) (user asset : Address)
    (value : Position) (data : ReserveData)
    (effectsDone : effects env = ok afterEffects)
    (reserveStaged : commitReserve afterEffects asset data = ok staged)
    (readonly : afterEffects.ctx.storage.footprint (positionSlot afterEffects user) = some .readOnly) :
    HostBridge.runAtomic (finishAfter effects user asset value data) env () = (fail .panic, env) := by
  have ctx := commitReserve_ctx reserveStaged
  have readonlyStaged : staged.ctx.storage.footprint (positionSlot staged user) = some .readOnly := by
    simpa [positionSlot, ctx] using readonly
  apply HostBridge.runAtomic_fail_rolls_back
  simp [finishAfter, effectsDone, commit, reserveStaged,
    commitPosition_readonly_fails staged user value readonlyStaged]

#assert_module_standard_axioms

end BlendHostStorage
