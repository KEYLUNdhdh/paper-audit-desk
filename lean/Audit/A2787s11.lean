import Mathlib

set_option autoImplicit false

namespace Audit.A2787s11

noncomputable def denum (k : ℕ) (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.card {x : Fin k → ℕ // ∑ i, x i * a (i.val + 1) = n}

noncomputable def sPow6 (k p : ℕ) (a : ℕ → ℕ) : ℚ :=
  ∑' n : ℕ, if denum k a n ≤ p then (n : ℚ) ^ 6 else 0

def claim_1 : Prop :=
  ∀ (k p : ℕ) (a m : ℕ → ℕ),
    2 ≤ k →
    (∀ i, 1 ≤ i → i ≤ k → 0 < a i) →
    (∀ i, 1 ≤ i → i ≤ k → a 1 ≤ a i) →
    (Finset.Icc 1 k).gcd a = 1 →
    (∀ i, i ≤ a 1 - 1 → m i % a 1 = i % a 1) →
    (∀ i, i ≤ a 1 - 1 → p < denum k a (m i)) →
    (∀ i, i ≤ a 1 - 1 → m i < a 1 ∨ ¬ p < denum k a (m i - a 1)) →
    sPow6 k p a =
      (1 / (7 * (a 1 : ℚ))) *
          (∑ i ∈ Finset.Icc 1 (a 1 - 1), (m i : ℚ) ^ 7)
        - (1 / 2) *
          (∑ i ∈ Finset.Icc 1 (a 1 - 1), (m i : ℚ) ^ 6)
        + ((a 1 : ℚ) / 2) *
          (∑ i ∈ Finset.Icc 1 (a 1 - 1), (m i : ℚ) ^ 5)
        - ((a 1 : ℚ) ^ 3 / 6) *
          (∑ i ∈ Finset.Icc 1 (a 1 - 1), (m i : ℚ) ^ 3)
        + ((a 1 : ℚ) ^ 5 / 42) *
          (∑ i ∈ Finset.Icc 1 (a 1 - 1), (m i : ℚ))

end Audit.A2787s11
