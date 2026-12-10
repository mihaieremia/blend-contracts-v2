import BlendShares.Types
import SorobanLeanAeneas.Rounding

open Aeneas Aeneas.Std SorobanLeanAeneas.Rounding

namespace I128.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint

def fixed_mul_floor (x : Std.I128) (e : soroban_sdk.env.Env) (y scale : Std.I128) :
    Result Std.I128 :=
  I128FixedPoint.mul_div_floor e x y scale

def fixed_mul_ceil (x : Std.I128) (e : soroban_sdk.env.Env) (y scale : Std.I128) :
    Result Std.I128 :=
  I128FixedPoint.mul_div_ceil e x y scale

def fixed_div_floor (x : Std.I128) (e : soroban_sdk.env.Env) (y scale : Std.I128) :
    Result Std.I128 :=
  I128FixedPoint.mul_div_floor e x scale y

def fixed_div_ceil (x : Std.I128) (e : soroban_sdk.env.Env) (y scale : Std.I128) :
    Result Std.I128 :=
  I128FixedPoint.mul_div_ceil e x scale y

end I128.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint
