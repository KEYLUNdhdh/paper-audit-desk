import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3408s2

def claim_1 : Prop :=
  ∀ (f : ℕ → ℂ) (g𝒥 : ℕ → ℂ) (X : ℝ) (t t₁ : ℝ) (𝒯₀ : Set ℝ) (J : ℕ) (ℐ 𝒥₂ : Finset ℕ),
    t ∈ 𝒯₀ →
    ℐ ⊆ Finset.Icc 1 J →
    (∀ n, 1 ≤ n → ‖f n‖ ≤ 1) →
    (∀ n, 1 ≤ n → ‖g𝒥 n‖ ≤ 1) →
    100 ≤ X →
    ∃ C : ℝ, 0 < C ∧
    ‖(∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
        g𝒥 n * f n * ((n : ℂ) ^ (-Complex.I * (t : ℂ)))) -
      (((X : ℂ) ^ (Complex.I * ((t : ℂ) - (t₁ : ℂ)))) /
        (1 + Complex.I * ((t : ℂ) - (t₁ : ℂ)))) *
      (∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
        g𝒥 n * f n * ((n : ℂ) ^ (-Complex.I * (t₁ : ℂ))))‖
    ≤ C * X / (Real.log X) ^ (1 / 10)

end Audit.A3408s2
