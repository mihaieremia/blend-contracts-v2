import BlendPreparation.Types
import SorobanLeanAeneas.Rounding

open Aeneas Aeneas.Std Result
open SorobanLeanAeneas.Rounding

def core.num.I128.is_negative (amount : I128) : Result Bool :=
  ok (decide (amount.val < 0))

def preparation_ports.fixed_div_floor (value scale denominator : I128) : Result I128 :=
  I128FixedPoint.mul_div_floor () value scale denominator

def preparation_ports.fixed_mul_floor (value multiplier scale : I128) : Result I128 :=
  I128FixedPoint.mul_div_floor () value multiplier scale

namespace soroban_sdk_aeneas_shim

def Vec.new (T : Type u) (_ : Env) : Result (Vec T) := ok []

def Vec.iter {T : Type u} (entries : Vec T) : Result (VecIter T) := ok entries

noncomputable def Vec.contains {T : Type u} (entries : Vec T) (value : T) : Result Bool :=
  open Classical in ok (decide (value ∈ entries))

end soroban_sdk_aeneas_shim
