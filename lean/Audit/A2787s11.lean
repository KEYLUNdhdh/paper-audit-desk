import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2787s11

noncomputable def denumerant (k : ℕ) (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.card {x : Fin k → ℕ // ∑ i, x i * a i.val = n}

noncomputable def sPow6 (k : ℕ) (a : ℕ → ℕ) (p : ℕ) : ℚ :=
  ∑' n : ℕ, if denumerant k a n ≤ p then (n : ℚ) ^ 6 else 0

def claim_1 : Prop :=
  ∀ (k p a₁ : ℕ) (a : ℕ → ℕ) (m : ℕ → ℕ),
    2 ≤ k →
    a₁ = a 0 →
    (∀ i, i < k → 0 < a i) →
    (∀ i, i < k → a₁ ≤ a i) →
    (∀ d : ℕ, (∀ i, i < k → d ∣ a i) → d ∣ 1) →
    (∀ i, i < a₁ →
      m i % a₁ = i ∧
      p < denumerant k a (m i) ∧
      (m i < a₁ ∨ denumerant k a (m i - a₁) ≤ p)) →
    sPow6 k a p =
      1 / (7 * (a₁ : ℚ)) * (∑ i ∈ Finset.Icc 1 (a₁ - 1), (m i : ℚ) ^ 7)
      - 1 / 2 * (∑ i ∈ Finset.Icc 1 (a₁ - 1), (m i : ℚ) ^ 6)
      + (a₁ : ℚ) / 2 * (∑ i ∈ Finset.Icc 1 (a₁ - 1), (m i : ℚ) ^ 5)
      - (a₁ : ℚ) ^ 3 / 6 * (∑ i ∈ Finset.Icc 1 (a₁ - 1), (m i : ℚ) ^ 3)
      + (a₁ : ℚ) ^ 5 / 42 * (∑ i ∈ Finset.Icc 1 (a₁ - 1), (m i : ℚ))

end Audit.A2787s11
