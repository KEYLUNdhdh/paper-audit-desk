import Mathlib

set_option autoImplicit false

namespace Audit.A3304s5

noncomputable def IsRPivot {n : ℕ} (fam : Finset (Finset (Fin n))) (A X : Finset (Fin n)) (r : ℕ) : Prop :=
  X ⊆ A ∧ X.card = r ∧ ∃ Y B : Finset (Fin n), B ∈ fam ∧ Y ⊆ Finset.univ \ A ∧ Y.card = r ∧ B = (A \ X) ∪ Y

noncomputable def IsFlexible {n : ℕ} (fam : Finset (Finset (Fin n))) (A : Finset (Fin n)) (γ : ℝ) (r : ℕ) : Prop :=
  A ∈ fam ∧ ∃ T : Finset (Finset (Fin n)), T ⊆ A.powersetCard r ∧ (∀ X ∈ T, IsRPivot fam A X r) ∧ (1 - γ) * (Nat.choose A.card r : ℝ) ≤ (T.card : ℝ)

noncomputable def lubellMass {n : ℕ} (fam : Finset (Finset (Fin n))) : ℝ :=
  ∑ F ∈ fam, ((Nat.choose n F.card : ℝ))⁻¹

noncomputable def claim_1 : Prop :=
  ∀ (r n : ℕ) (γ : ℝ), 0 < γ ∧ γ ≤ 1 →
    ∀ fam : Finset (Finset (Fin n)),
      (∀ A ∈ fam, ¬ IsFlexible fam A γ r) →
      (∀ A ∈ fam, (A.card : ℝ) ≤ (n : ℝ) / 2) →
      lubellMass fam ≤ (r : ℝ) + 2 * (r : ℝ) ^ 2 * γ⁻¹

end Audit.A3304s5
