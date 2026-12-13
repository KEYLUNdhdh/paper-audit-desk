import Mathlib

set_option autoImplicit false

namespace Audit.A2812s9

noncomputable def denum (k : ℕ) (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.card {x : Fin k → ℕ // ∑ i : Fin k, x i * a (i.val + 1) = n}

noncomputable def sp6 (k p : ℕ) (a : ℕ → ℕ) : ℚ :=
  ∑' (n : {n : ℕ // denum k a n ≤ p}), ((n.val : ℚ) ^ 6)

def isPApery (k p : ℕ) (a : ℕ → ℕ) (m : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, i < a 1 →
    m i % a 1 = i ∧
    p < denum k a (m i) ∧
    (((m i : ℤ) - (a 1 : ℤ) < 0) ∨ denum k a (m i - a 1) ≤ p)

def claim_1 : Prop :=
  ∀ (k p : ℕ) (a m : ℕ → ℕ),
    2 ≤ k →
    (∀ i : ℕ, 1 ≤ i → i ≤ k → 0 < a i) →
    (Finset.Icc 1 k).gcd a = 1 →
    (∀ i : ℕ, 1 ≤ i → i ≤ k → a 1 ≤ a i) →
    isPApery k p a m →
    sp6 k p a =
      1 / (7 * (a 1 : ℚ)) * ∑ i ∈ Finset.Icc 1 (a 1 - 1), ((m i : ℚ) ^ 7)
      - 1 / 2 * ∑ i ∈ Finset.Icc 1 (a 1 - 1), ((m i : ℚ) ^ 6)
      + (a 1 : ℚ) / 2 * ∑ i ∈ Finset.Icc 1 (a 1 - 1), ((m i : ℚ) ^ 5)
      - (a 1 : ℚ) ^ 3 / 6 * ∑ i ∈ Finset.Icc 1 (a 1 - 1), ((m i : ℚ) ^ 3)
      + (a 1 : ℚ) ^ 5 / 42 * ∑ i ∈ Finset.Icc 1 (a 1 - 1), (m i : ℚ)

end Audit.A2812s9
