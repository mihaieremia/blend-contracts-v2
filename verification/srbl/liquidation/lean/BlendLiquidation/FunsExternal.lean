import Aeneas
import BlendLiquidation.Types

open Aeneas Aeneas.Std Result

namespace blend_liquidation_audit

def cast.i128 {T Output : Type _} (inst : cast.From Std.I128 T Output) (value : T) : Result Output :=
  inst.cast value

def I128.Insts.CastFromU32I128.cast (value : Std.U32) : Result Std.I128 :=
  ok (value.hcast .I128)

def I128.Insts.CastFromU64I128.cast (value : Std.U64) : Result Std.I128 :=
  ok (value.hcast .I128)

def Shared0Vec.Insts.CoreIterTraitsCollectIntoIteratorTVecIter.into_iter
    {T : Type _} (items : soroban_sdk_aeneas_shim.Vec T) :
    Result (soroban_sdk_aeneas_shim.VecIter T) :=
  ok items

def soroban_sdk_aeneas_shim.ledger.Ledger.sequence
    (ledger : soroban_sdk_aeneas_shim.ledger.Ledger) : Result Std.U32 :=
  ok (ledger._opaque.cast .U32)

def soroban_sdk_aeneas_shim.Env.ledger (env : soroban_sdk_aeneas_shim.Env) :
    Result soroban_sdk_aeneas_shim.ledger.Ledger :=
  ok ⟨env.cast .U64⟩

end blend_liquidation_audit

namespace soroban_sdk_aeneas_shim

def Address.Insts.CoreCloneClone.clone (address : Address) : Result Address :=
  ok address

def Address.Insts.CoreCmpPartialEqAddress.eq (left right : Address) : Result Bool :=
  ok (decide (left = right))

def VecIter.Insts.CoreIterTraitsIteratorIterator.next {T : Type _}
    (items : VecIter T) : Result (Option T × VecIter T) :=
  match items with
  | [] => ok (none, [])
  | item :: remainder => ok (some item, remainder)

def Map.Insts.CoreCloneClone.clone {K V : Type _} (_ : core.clone.Clone K)
    (_ : core.clone.Clone V) (entries : Map K V) : Result (Map K V) :=
  ok entries

def Map.new (K V : Type _) (_ : Env) : Result (Map K V) :=
  ok []

-- The generic signatures lack an equality instance for keys. These calls
-- remain unsupported. The proved guards return before either call.
def Map.set {K V : Type _} (_ : Map K V) (_ : K) (_ : V) : Result (Map K V) :=
  fail .panic

def Map.contains_key {K V : Type _} (_ : Map K V) (_ : K) : Result Bool :=
  fail .panic

def Map.is_empty {K V : Type _} (entries : Map K V) : Result Bool :=
  ok entries.isEmpty

def Map.iter {K V : Type _} (entries : Map K V) : Result (VecIter (K × V)) :=
  ok entries

end soroban_sdk_aeneas_shim
