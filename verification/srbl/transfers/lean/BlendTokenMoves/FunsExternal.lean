import BlendTokenMoves.Types

open Aeneas Aeneas.Std Result

def core.num.I128.abs (x : Std.I128) : Result Std.I128 :=
  IScalar.tryMk .I128 (if x.val < 0 then -x.val else x.val)

def core.option.Option.unwrap_or_default {T : Type u} (i : core.default.Default T) :
    Option T → Result T
  | none => i.default
  | some value => ok value

namespace soroban_sdk_aeneas_shim

def Address.Insts.CoreCloneClone.clone (address : Address) : Result Address := ok address

/-- Entry authorization is assumed successful in the projected journal builder. -/
def Address.require_auth (_ : Address) : Result Unit := ok ()

def Address.Insts.CoreCmpPartialEqAddress.eq (a b : Address) : Result Bool :=
  ok (decide (a = b))

def Vec.Insts.CoreCloneClone.clone {T : Type u} (_ : core.clone.Clone T) (v : Vec T) :
    Result (Vec T) := ok v

def Vec.push_back {T : Type u} (entries : Vec T) (entry : T) : Result (Vec T) :=
  ok (entries ++ [entry])

def VecIter.Insts.CoreIterTraitsIteratorIterator.next {T : Type u} :
    VecIter T → Result (Option T × VecIter T)
  | [] => ok (none, [])
  | head :: tail => ok (some head, tail)

namespace Map

noncomputable section

open Classical

def Insts.CoreCloneClone.clone {K : Type u} {V : Type v}
    (_ : core.clone.Clone K) (_ : core.clone.Clone V) (entries : Map K V) : Result (Map K V) :=
  ok entries

def new (K : Type u) (V : Type v) (_ : Env) : Result (Map K V) := ok []

def lookup {K : Type u} {V : Type v} (entries : Map K V) (key : K) : Option V :=
  (entries.find? fun entry => decide (entry.1 = key)).map Prod.snd

def get {K : Type u} {V : Type v} (entries : Map K V) (key : K) : Result (Option V) :=
  ok (lookup entries key)

def set {K : Type u} {V : Type v} (entries : Map K V) (key : K) (value : V) :
    Result (Map K V) :=
  ok ((key, value) :: entries.filter (fun entry => decide (entry.1 ≠ key)))

def iter {K : Type u} {V : Type v} (entries : Map K V) : Result (VecIter (K × V)) :=
  ok entries

end
end Map
end soroban_sdk_aeneas_shim
