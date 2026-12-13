import Mathlib

set_option autoImplicit false

namespace Audit.A2892s124

def rho2Dim : Nat := 45
def claim_1 : Prop := ∀ (R : Type) (dim : R → Nat) (containsRho2OrConj : R → Prop) (isCo1Irrep : R → Prop) (isSpinor : R → Prop) (x y : R), dim x = 313950 → isCo1Irrep x → containsRho2OrConj x → dim y = 789360 → isSpinor y → containsRho2OrConj y → (∀ r : R, dim r < 1000000 → containsRho2OrConj r → r = x ∨ r = y) ∧ rho2Dim + rho2Dim = 90 ∧ ∀ (V : Type) (totalDim : V → Nat) (restrictsToRho2PlusConj : V → Prop) (v : V), restrictsToRho2PlusConj v → totalDim v > 100000000000

end Audit.A2892s124
