import Mathlib

set_option autoImplicit false

namespace Audit.A3319s8

def claim_1 : Prop :=
  ∀ n : ℕ, ∀ t : ℕ, ∀ S : ℕ → Set (ℝ × ℝ),
    t = Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 3) / 2) →
    (∀ r, r < t → (S r).Finite) →
    (∀ r, r < t → (S r).ncard =
      Nat.ceil (2 * (n : ℝ) ^ ((2 : ℝ) / 3))) →
    (∀ r s, r < t → s < t → r ≠ s → Disjoint (S r) (S s)) →
    ((⋃ r ∈ Finset.range t, S r).ncard : ℝ) ≥
        (n : ℝ) ^ ((1 : ℝ) / 3) / 2 *
          (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) ∧
      (n : ℝ) ^ ((1 : ℝ) / 3) / 2 *
          (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) = (n : ℝ)

end Audit.A3319s8
