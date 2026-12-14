import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s9

open Classical
noncomputable def primeFinset5 (x : ℝ) : Finset ℕ :=
  Finset.filter Nat.Prime (Finset.range (Nat.floor x + 1))
noncomputable def claim_1 : Prop :=
  ∀ (a1 a2 : ℕ) (b1 b2 : ℤ), (a1 : ℤ) * b2 - (a2 : ℤ) * b1 ≠ 0 →
  ∀ ε : ℝ, 0 < ε → ∃ A0 : ℝ, ∀ A : ℝ, A0 ≤ A →
  ∀ x ω : ℝ, 0 < ω → ω ≤ x → A ≤ ω →
  ∀ g1 g2 : ℕ → ℂ,
    (∀ m n : ℕ, m ≠ 0 → n ≠ 0 → g1 (m * n) = g1 m * g1 n) →
    (∀ m n : ℕ, m ≠ 0 → n ≠ 0 → g2 (m * n) = g2 m * g2 n) →
    (∀ n : ℕ, ‖g1 n‖ ≤ 1) → (∀ n : ℕ, ‖g2 n‖ ≤ 1) →
    (∀ (q : ℕ) (χ : DirichletCharacter ℤ q), (q : ℝ) ≤ A →
      ∀ t : ℝ, |t| ≤ A * x → A ≤
        ∑ p ∈ primeFinset5 x,
          (1 - (g1 p * starRingEnd ℂ (χ (p : ℤ)) *
            Complex.exp (-Complex.I * t * Complex.log (p : ℂ))).re) / (p : ℝ)) →
    (∀ g1' : ℕ → ℂ,
      (∀ m n : ℕ, m ≠ 0 → n ≠ 0 → g1' (m * n) = g1' m * g1' n) →
      (∀ n : ℕ, ‖g1' n‖ = 1) →
      (∀ (q : ℕ) (χ : DirichletCharacter ℤ q), (q : ℝ) ≤ A →
        ∀ t : ℝ, |t| ≤ A * x → A ≤
          ∑ p ∈ primeFinset5 x,
            (1 - (g1' p * starRingEnd ℂ (χ (p : ℤ)) *
              Complex.exp (-Complex.I * t * Complex.log (p : ℂ))).re) / (p : ℝ)) →
      ‖∑ n ∈ Finset.filter (fun n : ℕ => x / ω < (n : ℝ) ∧ (n : ℝ) ≤ x)
          (Finset.range (Nat.floor x + 1)),
          g1' ((a1 * n : ℤ) + b1).toNat * g2 ((a2 * n : ℤ) + b2).toNat / (n : ℂ)‖ ≤
        ε * Real.log ω) →
    ‖∑ n ∈ Finset.filter (fun n : ℕ => x / ω < (n : ℝ) ∧ (n : ℝ) ≤ x)
        (Finset.range (Nat.floor x + 1)),
        g1 ((a1 * n : ℤ) + b1).toNat * g2 ((a2 * n : ℤ) + b2).toNat / (n : ℂ)‖ ≤
      ε * Real.log ω

end Audit.A3478s9
