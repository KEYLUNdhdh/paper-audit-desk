import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3304s4

noncomputable def lubellMass (m : ℕ) {n : ℕ} (Fam : Finset (Finset (Fin n))) : ℝ :=
  ∑ F ∈ Fam, (1 : ℝ) / (Nat.choose m F.card : ℝ)

noncomputable def lubellBA {n : ℕ} (B A : Finset (Fin n)) (Fam : Finset (Finset (Fin n))) : ℝ :=
  ∑ F ∈ Fam.filter (fun F => B ⊆ F ∧ F ⊆ A),
    (1 : ℝ) / (Nat.choose (A \ B).card (F \ B).card : ℝ)

def claim_1 : Prop :=
  ∀ (n : ℕ) (Fam : Finset (Finset (Fin n))),
    ∃ A ∈ Fam, ∃ B ∈ Fam,
      lubellMass n Fam ≤ lubellBA ∅ A Fam ∧
      lubellMass n Fam ≤ lubellBA B Finset.univ Fam

end Audit.A3304s4
