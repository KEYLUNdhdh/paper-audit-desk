import Mathlib

set_option autoImplicit false

namespace Audit.A2568s15

def claim_1 : Prop :=
  ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ), IsUnit A →
    HasDerivAt (fun t : ℂ => (A + t • B).det) (A.det * Matrix.trace (A⁻¹ * B)) 0

end Audit.A2568s15
