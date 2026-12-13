import Mathlib

set_option autoImplicit false

namespace Audit.A2708s23

def claim_1 : Prop :=
  ∀ (n k ℓ B tΔ : ℕ) (D c p : ℝ),
    2 ≤ ℓ →
    2 ≤ B →
    0 < D →
    1 ≤ k →
    0 < (n : ℝ) →
    (k : ℝ) ≤ c →
    c ≤ (B : ℝ) * (k : ℝ) - 1 →
    c ≤ (n : ℝ) / 2 →
    (tΔ : ℝ) = (Nat.floor (D * (n : ℝ) / (k : ℝ)) : ℝ) →
    p = (1 - c / (n : ℝ)) ^ (ℓ * tΔ) →
    p > Real.exp (-2 * (ℓ : ℝ) * (tΔ : ℝ) * c / (n : ℝ)) ∧
    Real.exp (-2 * (ℓ : ℝ) * (tΔ : ℝ) * c / (n : ℝ)) ≥
      Real.exp (-2 * (ℓ : ℝ) * (B : ℝ) * D)

end Audit.A2708s23
