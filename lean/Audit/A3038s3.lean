import Mathlib

set_option autoImplicit false

namespace Audit.A3038s3

def claim_1 : Prop :=
  ∀ (d : ℕ) (δ : ℝ) (n : ℕ) (r : ℕ) (E : Type) (X : Fin d → Set E)
    (Y : Set (Fin d → E)),
    2 ≤ d →
    0 < δ →
    δ < (2 : ℝ) ^ (-((d : ℤ) + 1)) →
    0 < n →
    0 < r →
    (∀ i : Fin d, (X i).Finite ∧ n ≤ Nat.card (X i)) →
    Y ⊆ Set.pi Set.univ X →
    δ * (Nat.card (Set.pi Set.univ X) : ℝ) ≤ (Nat.card Y : ℝ) →
    (r : ℝ) ≤ (Real.log (n : ℝ) / (5 * Real.log δ⁻¹)) ^ ((1 : ℝ) / ((d : ℝ) - 1)) →
    ∃ Z : Fin d → Set E,
      (∀ i : Fin d, Z i ⊆ X i ∧ (Z i).Finite ∧ Nat.card (Z i) = r) ∧
      Set.pi Set.univ Z ⊆ Y

end Audit.A3038s3
