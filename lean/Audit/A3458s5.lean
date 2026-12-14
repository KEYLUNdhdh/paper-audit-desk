import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3458s5

noncomputable def maxNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ⨆ i : Fin n, ⨆ j : Fin n, ‖A i j‖
def claim_1 : Prop :=
  ∀ (n : ℕ) (fusionCoefficients : Fin n → Fin n → Fin n → ℕ)
    (frobeniusPerronDimension : Fin n → ℝ) (a : Fin n),
    maxNorm (fun k j => (fusionCoefficients a j k : ℂ)) ≤ frobeniusPerronDimension a ∧
    frobeniusPerronDimension a ≤ (n : ℝ) * maxNorm (fun k j => (fusionCoefficients a j k : ℂ))

end Audit.A3458s5
