import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3306s23

noncomputable def omega : ℂ :=
  (-1 + Complex.sqrt (-3)) / 2

noncomputable def omegaBar : ℂ :=
  (-1 - Complex.sqrt (-3)) / 2

def claim_1 : Prop :=
  omega = (-1 + Complex.sqrt (-3)) / 2 ∧
  omega ^ 2 = omegaBar ∧
  omegaBar = (-1 - Complex.sqrt (-3)) / 2 ∧
  omega ^ 3 = 1 ∧
  omega ≠ 1 ∧
  omegaBar ^ 3 = 1 ∧
  omegaBar ≠ 1

end Audit.A3306s23
