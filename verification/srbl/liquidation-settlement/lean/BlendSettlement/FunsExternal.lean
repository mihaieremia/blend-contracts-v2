import BlendSettlement.Types

open Aeneas Aeneas.Std Result

def core.num.I128.is_negative (amount : I128) : Result Bool :=
  ok (decide (amount.val < 0))

namespace soroban_sdk_aeneas_shim

noncomputable section

open Classical

def Address.Insts.CoreCloneClone.clone (address : Address) : Result Address := ok address

def VecIter.Insts.CoreIterTraitsIteratorIterator.next {T : Type u} :
    VecIter T → Result (Option T × VecIter T)
  | [] => ok (none, [])
  | head :: tail => ok (some head, tail)

namespace Map

def Insts.CoreCloneClone.clone {K : Type u} {V : Type v}
    (_ : core.clone.Clone K) (_ : core.clone.Clone V) (entries : Map K V) : Result (Map K V) :=
  ok entries

def new (K : Type u) (V : Type v) (_ : Env) : Result (Map K V) := ok []

def lookup {K : Type u} {V : Type v} (entries : Map K V) (key : K) : Option V :=
  (entries.find? fun entry => decide (entry.1 = key)).map Prod.snd

def get {K : Type u} {V : Type v} (entries : Map K V) (key : K) : Result (Option V) :=
  ok (lookup entries key)

def erase {K : Type u} {V : Type v} (entries : Map K V) (key : K) : Map K V :=
  entries.filter fun entry => decide (entry.1 ≠ key)

def set {K : Type u} {V : Type v} (entries : Map K V) (key : K) (value : V) :
    Result (Map K V) :=
  ok ((key, value) :: erase entries key)

def len {K : Type u} {V : Type v} (entries : Map K V) : Result U32 :=
  UScalar.tryMk .U32 entries.length

def is_empty {K : Type u} {V : Type v} (entries : Map K V) : Result Bool :=
  ok entries.isEmpty

def remove {K : Type u} {V : Type v} (entries : Map K V) (key : K) :
    Result (Option Unit × Map K V) :=
  ok ((lookup entries key).map (fun _ => ()), erase entries key)

def iter {K : Type u} {V : Type v} (entries : Map K V) : Result (VecIter (K × V)) :=
  ok entries

end Map
end
end soroban_sdk_aeneas_shim

open soroban_sdk_aeneas_shim

def soroban_sdk_aeneas_shim.Address.Insts.CoreCmpPartialEqAddress.eq
    (left right : Address) : Result Bool :=
  ok (decide (left = right))

def settlement_ports.load_positions (env : Env) (address : Address) :
    Result (Shares × Shares × Shares) := do
  massert (address = env.user)
  ok env.before

def settlement_ports.store_positions (env : Env) (address : Address)
    (liabilities collateral supply : Shares) : Result Unit :=
  massert (address = env.user ∧ (liabilities, collateral, supply) = env.expected)
