import Mathlib

set_option autoImplicit false

namespace Audit.A2678s15

def claim_1 : Prop := ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ), IsUnit A.det → deriv (fun t : ℂ => (A + t • B).det) 0 = A.det * (A⁻¹ * B).trace

end Audit.A2678s15
