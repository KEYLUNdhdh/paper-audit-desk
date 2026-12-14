import Mathlib

set_option autoImplicit false

namespace Audit.A3319s9

def claim_1 : Prop :=
  ∀ n : ℕ, ∀ t : ℕ, ∀ j : ℕ → ℕ,
    ∀ S : ℕ → Set (ℝ × ℝ),
    t = Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 3) / 2) →
    (∀ r, r < t → 2 ≤ j r ∧
      j r ≤ Nat.ceil ((n : ℝ) ^ ((2 : ℝ) / 3)) + 1) →
    (∀ r s, r < t → s < t → r ≠ s →
      j r ≠ j s ∧ j r + 1 ≠ j s ∧ j s + 1 ≠ j r) →
    (∀ r, r < t → (S (j r)).Finite) →
    (∀ r, r < t → (S (j r)).ncard ≥
      Nat.ceil (2 * (n : ℝ) ^ ((2 : ℝ) / 3))) →
    (∀ r s, r < t → s < t → r ≠ s →
      Disjoint (S (j r)) (S (j s))) →
    ((⋃ r ∈ Finset.range t, S (j r)).ncard : ℝ) ≥
        (n : ℝ) ^ ((1 : ℝ) / 3) / 2 *
          (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) ∧
      (n : ℝ) ^ ((1 : ℝ) / 3) / 2 *
          (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) = (n : ℝ)

end Audit.A3319s9
