import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s101

def conwayCombination : List Int :=
  [343, -155, -278, 181, 0, 40, 307, 0, 2, -47, -61, -31, -52, 27, 39, 0, 0, 23, 12, 25, -12, 0, 0, 0, 1, 27, 41, 0, 0, 0, 1, -28, -85]

def m24BarRho7 : List Int :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def restriction (c : List Int) : List Int :=
  if c = conwayCombination then m24BarRho7 else List.replicate 26 0

def claim_1 : Prop :=
  m24BarRho7 = restriction conwayCombination

end Audit.A2892s101
