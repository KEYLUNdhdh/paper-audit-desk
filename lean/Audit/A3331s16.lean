import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3331s16

def claim_1 : Prop :=
  ∀ z : ℂ, (∀ k : ℤ, z ≠ (k : ℂ)) →
    (Complex.Gamma z * Complex.Gamma (-z) =
      (-1 / z ^ 2) *
        (∏' n : ℕ, ((1 + z / ((n : ℂ) + 1)) * Complex.exp (-z / ((n : ℂ) + 1)))⁻¹) *
        (∏' n : ℕ, ((1 - z / ((n : ℂ) + 1)) * Complex.exp (z / ((n : ℂ) + 1)))⁻¹) ∧
     Complex.Gamma z * Complex.Gamma (-z) =
      (-(Real.pi : ℂ)) / (z * Complex.sin ((Real.pi : ℂ) * z))) ∧
    (Complex.Gamma z * Complex.Gamma (1 - z) =
      Complex.Gamma z * (-z * Complex.Gamma (-z)) ∧
     Complex.Gamma z * Complex.Gamma (1 - z) =
      (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z))

end Audit.A3331s16
