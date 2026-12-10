import BlendStorage.Host
import Proof
import PrepProof

open Aeneas Aeneas.Std Result
open SorobanLean.Host SorobanLeanAeneas

namespace BlendSubmitHost

noncomputable section

abbrev Party := Auth.ContractId

structure Request where
  kind : U32
  asset : Party
  amount : I128

structure Settings where
  status : U32
  maxPositions : U32
  index : U32
  enabled : Bool
  cap : I128
  scalar : I128

/-- Derived inside the modeled call from the raw request and host state. -/
structure Plan where
  asset : Party
  amount : I128
  minted : I128
  priorPositions : BlendHostStorage.Position
  nextPositions : BlendHostStorage.Position
  nextReserve : BlendHostStorage.ReserveData
  actions : blend_token_moves_audit.Actions
  maxPositions : U32

private def rawCodec : SorobanLean.SDK.Storage.Codec RuntimeVal RuntimeVal RuntimeVal RuntimeVal Unit where
  encodeKey := id
  encodeValue := id
  decodeValue := Except.ok

def symbol (text : String) : RuntimeVal := .symbol text.toUTF8

def assetAddress (asset : Party) : RuntimeVal := .contractAddress asset

def resConfigKey (asset : Party) : RuntimeVal := .vector [symbol "ResConfig", assetAddress asset]

private def auctionKey (owner : Party) : RuntimeVal :=
  .vector [symbol "Auction", .map [(symbol "auct_type", .u32 0), (symbol "user", assetAddress owner)]]

private def emissionKey (index : U32) : RuntimeVal :=
  .vector [symbol "EmisData", .u32 (BitVec.ofNat 32 (index.val * 2 + 1))]

private def field (fieldName : String) : RuntimeVal → Result RuntimeVal
  | .map entries =>
    match entries.find? (fun p => match p.1 with
      | .symbol key => key == fieldName.toUTF8
      | _ => false) with
    | some (_, value) => ok value
    | none => fail .panic
  | _ => fail .panic

private def asU32 : RuntimeVal → Result U32
  | .u32 bits => ok ⟨bits⟩
  | _ => fail .panic

private def asI128 : RuntimeVal → Result I128
  | .int128 .signed bits => ok ⟨bits⟩
  | _ => fail .panic

private def asBool : RuntimeVal → Result Bool
  | .bool b => ok b
  | _ => fail .panic

private def fromPresent {α : Type} : Option α → Result α
  | some value => ok value
  | none => fail .panic

/-- Read the production Config and ResConfig tags from the same ledger as balances. -/
def loadSettings (env : EnvState) (asset : Party) : Result (Settings × EnvState) := do
  let pool ← HostBridge.storageGet env .instance rawCodec (symbol "Config")
  let pool ← fromPresent pool
  let status ← field "status" pool >>= asU32
  let maxPositions ← field "max_positions" pool >>= asU32
  let afterTtl ← HostBridge.extendTtl env .persistent rawCodec (resConfigKey asset) 777600 794880
  let reserve ← HostBridge.storageGet afterTtl .persistent rawCodec (resConfigKey asset)
  let reserve ← fromPresent reserve
  let index ← field "index" reserve >>= asU32
  let enabled ← field "enabled" reserve >>= asBool
  let cap ← field "supply_cap" reserve >>= asI128
  let decimals ← field "decimals" reserve >>= asU32
  massert (decimals.val ≤ 38)
  let scalar ← IScalar.tryMk .I128 (10 ^ decimals.val)
  ok (⟨status, maxPositions, index, enabled, cap, scalar⟩, afterTtl)

/-- Default missing positions as Blend does; a configured reserve must exist. -/
def loadAccounting (env : EnvState) (owner asset : Party) :
    Result (BlendHostStorage.Position × BlendHostStorage.ReserveData × EnvState) := do
  let user ← BlendHostStorage.readPosition env (.contract owner)
  let (positions, fromTtl) ← match user with
    | none => ok ((⟨[], [], []⟩ : BlendHostStorage.Position), env)
    | some p => do
      let next ← HostBridge.extendTtl env .persistent BlendHostStorage.positionCodec
        (.contract owner) 1728000 2073600
      ok (p, next)
  let reserveTtl ← HostBridge.extendTtl fromTtl .persistent BlendHostStorage.reserveCodec
    (.contract asset) 777600 794880
  let data ← BlendHostStorage.readReserve reserveTtl (.contract asset)
  let data ← fromPresent data
  ok (positions, data, reserveTtl)

/-- Select the no-accrual, no-emission tranche explicitly. -/
def checkPreparationScope (env : EnvState) (settings : Settings)
    (reserve : BlendHostStorage.ReserveData) : Result Unit := do
  let now ← HostBridge.ledgerTimestamp env
  massert (reserve.last_time = now)
  massert (settings.index.val * 2 + 1 < 2 ^ 32)
  let emissions ← HostBridge.storageHas env .persistent rawCodec (emissionKey settings.index)
  massert (¬ emissions)

def projectReserve (settings : Settings) (data : BlendHostStorage.ReserveData) :
    blend_preparation_audit.Reserve :=
  ⟨1#u32, ⟨settings.index, settings.cap, settings.enabled⟩,
    ⟨data.d_rate, data.b_rate, data.ir_mod, data.b_supply, data.d_supply,
      data.backstop_credit, data.last_time⟩, settings.scalar⟩

def projectUser (positions : BlendHostStorage.Position) : blend_preparation_audit.User :=
  ⟨2#u32, ⟨positions.liabilities, positions.collateral, positions.supply⟩⟩

private def resolveTransfers (asset : Party) : List (U32 × I128) → Result (List (Party × I128))
  | [] => ok []
  | (key, amount) :: tail => do
    massert (key = 1#u32)
    let remaining ← resolveTransfers asset tail
    ok ((asset, amount) :: remaining)

def prepareOne (env : EnvState) (owner : Party) (request : Request) : Result (Plan × EnvState) := do
  massert (request.kind = 0#u32)
  let (settings, configured) ← loadSettings env request.asset
  let (positions, data, loaded) ← loadAccounting configured owner request.asset
  checkPreparationScope loaded settings data
  let (actions, pool, user) ← BlendPreparationProof.prepare settings.status
    (projectReserve settings data) (projectUser positions) ⟨request.kind, 1#u32, request.amount⟩
  massert (pool.reserves_to_store = [1#u32] ∧ actions.check_max_util = [])
  let next ← fromPresent (soroban_sdk_aeneas_shim.Map.lookup pool.reserves 1#u32)
  let incoming ← resolveTransfers request.asset actions.spender_transfer
  let outgoing ← resolveTransfers request.asset actions.pool_transfer
  let minted ← BlendPreparationProof.quoteSupply request.amount data.b_rate
  let p := user.positions
  let nextPositions : BlendHostStorage.Position := ⟨p.liabilities, p.collateral, p.supply⟩
  let r := next.data
  let nextReserve : BlendHostStorage.ReserveData :=
    ⟨r.d_rate, r.b_rate, r.ir_mod, r.b_supply, r.d_supply, r.backstop_credit, r.last_time⟩
  @massert (BlendHostStorage.CanonicalPosition nextPositions) (Classical.propDecidable _)
  -- The supply event is emitted in build_actions_from_request, before settlement or commit.
  let afterEvent ← HostBridge.emitEvent loaded
    [symbol "supply", assetAddress request.asset, assetAddress owner]
    (.vector [StellarAsset.intValue request.amount.val, StellarAsset.intValue minted.val])
  ok (⟨request.asset, request.amount, minted, positions, nextPositions, nextReserve,
    ⟨incoming, outgoing, actions.check_health, []⟩, settings.maxPositions⟩, afterEvent)

def prepare (env : EnvState) (owner : Party) (requests : List Request) : Result (Plan × EnvState) :=
  match requests with
  | [request] => prepareOne env owner request
  | _ => fail .panic

/-- The selected supply path uses the max-position and active-auction gates.
The retained production preparation cannot request utilization or health checks. -/
def validate (env : EnvState) (owner : Party) (plan : Plan) : Result Unit := do
  massert (plan.actions.check_health = false ∧ plan.actions.check_max_util = [])
  let before := plan.priorPositions.liabilities.length + plan.priorPositions.collateral.length
  let after := plan.nextPositions.liabilities.length + plan.nextPositions.collateral.length
  massert (¬ (before < after ∧ plan.maxPositions.val < after))
  let live ← HostBridge.storageHas env .temporary rawCodec (auctionKey owner)
  massert (¬ live)

end
end BlendSubmitHost
