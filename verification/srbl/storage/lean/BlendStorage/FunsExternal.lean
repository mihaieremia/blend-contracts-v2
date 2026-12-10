import BlendStorage.Types

open Aeneas Aeneas.Std Result

namespace soroban_sdk_aeneas_shim

noncomputable section

open Classical

def Vec.new (T : Type u) (_ : Env) : Result (Vec T) := ok []

def Vec.iter {T : Type u} (values : Vec T) : Result (VecIter T) := ok values

def VecIter.Insts.CoreIterTraitsIteratorIterator.next {T : Type u} :
    VecIter T → Result (Option T × VecIter T)
  | [] => ok (none, [])
  | head :: tail => ok (some head, tail)

namespace Map

def Insts.CoreCloneClone.clone {K : Type u} {V : Type v}
    (_ : core.clone.Clone K) (_ : core.clone.Clone V) (entries : Map K V) : Result (Map K V) :=
  ok entries

def new (K : Type u) (V : Type v) (_ : Env) : Result (Map K V) := ok []

def lookup {K : Type u} {V : Type v} : Map K V → K → Option V
  | [], _ => none
  | (key, value) :: entries, sought =>
      if key = sought then some value else lookup entries sought

def get {K : Type u} {V : Type v} (entries : Map K V) (key : K) : Result (Option V) :=
  ok (lookup entries key)

def insert {K : Type u} {V : Type v} (entries : Map K V) (key : K) (value : V) : Map K V :=
  (key, value) :: entries.filter (fun entry => decide (entry.1 ≠ key))

def set {K : Type u} {V : Type v} (entries : Map K V) (key : K) (value : V) :
    Result (Map K V) :=
  ok (insert entries key value)

theorem lookup_insert_same {K : Type u} {V : Type v}
    (entries : Map K V) (key : K) (value : V) :
    lookup (insert entries key value) key = some value := by
  simp [lookup, insert]

theorem lookup_insert_other {K : Type u} {V : Type v}
    (entries : Map K V) (key other : K) (value : V) (distinct : key ≠ other) :
    lookup (insert entries key value) other = lookup entries other := by
  simp only [insert, lookup, distinct, ↓reduceIte]
  induction entries with
  | nil => simp [lookup]
  | cons first tail ih =>
    cases first with
    | mk firstKey firstValue =>
      by_cases h : firstKey = key <;> simp [h, distinct, lookup] at ih ⊢
      all_goals simp [ih]

end Map
end
end soroban_sdk_aeneas_shim
