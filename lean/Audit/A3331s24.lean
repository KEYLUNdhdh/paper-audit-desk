import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3331s24

def claim_1 : Prop :=
  ∀ z : ℂ, (∀ k : ℤ, z ≠ (k : ℂ)) →
    ((Real.pi : ℂ) * z) / Complex.sin ((Real.pi : ℂ) * z) =
      ∏' (n : ℕ), (1 - z ^ 2 / (((n : ℂ) + 1) ^ 2))⁻¹

end Audit.A3331s24
