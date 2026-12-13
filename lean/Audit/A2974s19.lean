import Mathlib

set_option autoImplicit false

namespace Audit.A2974s19

noncomputable def Tval (m : ℕ) (F : Finset (Finset ℕ)) : ℕ :=
  sInf {k | 1 ≤ k ∧ k ≤ m ∧ ∃ A ∈ F, A.card = k}

noncomputable def UnionClosedFam (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

noncomputable def FamFi (F : Finset (Finset ℕ)) (i : ℕ) : Finset (Finset ℕ) :=
  F.filter fun A => i ∈ A

noncomputable def SFrankl : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset ℕ)),
    2 ≤ m →
    UnionClosedFam F →
    (∀ A ∈ F, A ⊆ Finset.Icc 1 m) →
    F.biUnion id = Finset.Icc 1 m →
    m = (F.biUnion id).card →
    Tval m F ≥ 2 →
    ∃ i ∈ Finset.Icc 1 m, ∃ j ∈ Finset.Icc 1 m,
      i ≠ j ∧
      ((FamFi F i).card : ℝ) / (F.card : ℝ) ≥ 1 / 2 ∧
      ((FamFi F j).card : ℝ) / (F.card : ℝ) ≥ 1 / 2

noncomputable def claim_1 : Prop :=
  SFrankl ↔
    ∀ (m : ℕ) (F : Finset (Finset ℕ)),
      2 ≤ m →
      UnionClosedFam F →
      (∀ A ∈ F, A ⊆ Finset.Icc 1 m) →
      F.biUnion id = Finset.Icc 1 m →
      m = (F.biUnion id).card →
      Tval m F ≥ 2 →
      ∃ i ∈ Finset.Icc 1 m, ∃ j ∈ Finset.Icc 1 m,
        i ≠ j ∧
        ((FamFi F i).card : ℝ) / (F.card : ℝ) ≥ 1 / 2 ∧
        ((FamFi F j).card : ℝ) / (F.card : ℝ) ≥ 1 / 2

end Audit.A2974s19
