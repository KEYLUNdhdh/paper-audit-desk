import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2974s19

noncomputable def minNonemptyCard (m : ℕ) (F : Finset (Finset (Fin m))) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ k ≤ m ∧ ∃ A ∈ F, A.card = k}

noncomputable def SFrankl : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset (Fin m))),
    2 ≤ m →
    (⋃ A ∈ F, (A : Set (Fin m))) = Set.univ →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    2 ≤ minNonemptyCard m F →
    ∃ i j : Fin m, i ≠ j ∧
      ((1 : ℝ) / 2) * (F.card : ℝ) ≤ ((F.filter (fun A => i ∈ A)).card : ℝ) ∧
      ((1 : ℝ) / 2) * (F.card : ℝ) ≤ ((F.filter (fun A => j ∈ A)).card : ℝ)

noncomputable def twoHalfVersion : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset (Fin m))),
    2 ≤ m →
    (⋃ A ∈ F, (A : Set (Fin m))) = Set.univ →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    2 ≤ minNonemptyCard m F →
    ∃ i j : Fin m, i ≠ j ∧
      ((1 : ℝ) / 2) * (F.card : ℝ) ≤ ((F.filter (fun A => i ∈ A)).card : ℝ) ∧
      ((1 : ℝ) / 2) * (F.card : ℝ) ≤ ((F.filter (fun A => j ∈ A)).card : ℝ)

noncomputable def claim_1 : Prop := SFrankl ↔ twoHalfVersion

end Audit.A2974s19
