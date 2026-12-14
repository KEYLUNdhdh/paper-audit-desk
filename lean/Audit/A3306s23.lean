import Mathlib

set_option autoImplicit false

namespace Audit.A3306s23

noncomputable def rootOfNegativeThree : ℂ :=
  Complex.sqrt (-3)

noncomputable def omega : ℂ :=
  (-1 + rootOfNegativeThree) / 2

noncomputable def omegaSquared : ℂ :=
  omega ^ 2

noncomputable def barredOmega : ℂ :=
  (-1 - rootOfNegativeThree) / 2

def claim_1 : Prop :=
  omega = (-1 + rootOfNegativeThree) / 2 ∧
  omegaSquared = barredOmega ∧
  barredOmega = (-1 - rootOfNegativeThree) / 2 ∧
  omega ^ 3 = 1 ∧
  omega ≠ 1

end Audit.A3306s23
