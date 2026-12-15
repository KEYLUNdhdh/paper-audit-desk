import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3458s5

noncomputable def maxNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ⨆ i, ⨆ j, ‖A i j‖

structure FusionCategoryData (n : ℕ) where
  fpdim : Fin n → ℝ
  fusionMatrix : Fin n → Matrix (Fin n) (Fin n) ℕ

def claim_1 : Prop :=
  ∀ (n : ℕ) (C : FusionCategoryData n) (a : Fin n),
    maxNorm (fun i j => (C.fusionMatrix a i j : ℂ)) ≤ C.fpdim a ∧
      C.fpdim a ≤ (n : ℝ) * maxNorm (fun i j => (C.fusionMatrix a i j : ℂ))

end Audit.A3458s5
