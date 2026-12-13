import Mathlib

set_option autoImplicit false

namespace Audit.A2974s21

noncomputable def UnionClosedFam (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

noncomputable def FamFi (F : Finset (Finset ℕ)) (i : ℕ) : Finset (Finset ℕ) :=
  F.filter fun A => i ∈ A

noncomputable def claim_1 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset ℕ)),
    2 ≤ m →
    UnionClosedFam F →
    (∀ A ∈ F, A ⊆ Finset.Icc 1 m) →
    F.biUnion id = Finset.Icc 1 m →
    m = (F.biUnion id).card →
    ∃ i ∈ Finset.Icc 1 m, ∃ j ∈ Finset.Icc 1 m,
      i ≠ j ∧
      ((FamFi F i).card : ℝ) / (F.card : ℝ) ≥ 0.38234 ∧
      ((FamFi F j).card : ℝ) / (F.card : ℝ) ≥
        1 / (1 + 2 * (1 - 0.38234) / 0.38234)

end Audit.A2974s21
