import Mathlib

set_option autoImplicit false

namespace Audit.A2706s20

def normalizerOrder : Nat := 106483
def kramerMesnerRows : Nat := 105
def kramerMesnerColumns : Nat := 30705
def exactCoverColumnCount : Nat := 15

def claim_1 : Prop :=
  normalizerOrder = 13 * (2 ^ 13 - 1) ∧
  normalizerOrder = 106483 ∧
  kramerMesnerRows = 105 ∧
  kramerMesnerColumns = 30705 ∧
  exactCoverColumnCount = 15

end Audit.A2706s20
