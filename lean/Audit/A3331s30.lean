import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3331s30

noncomputable def hankelIntegral (lam : ℝ) (s : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I / Complex.Gamma ((1 : ℂ) / (lam : ℂ))) *
    (Complex.Gamma ((1 : ℂ) / (lam : ℂ) - s) / Complex.Gamma (1 - s))

def claim_1 : Prop :=
  ∀ (lam : ℝ), 0 < lam → lam < 1 →
    ((∀ n : ℕ, n ≥ 1 → hankelIntegral lam (n : ℂ) = 0) ∧
     (∀ n : ℕ, hankelIntegral lam (-(n : ℂ)) ≠ 0))

end Audit.A3331s30
