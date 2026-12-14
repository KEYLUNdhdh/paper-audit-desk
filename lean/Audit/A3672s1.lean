import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s1

noncomputable def sigmaSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (i : Fin m) : ℝ :=
  if h : (A * Matrix.conjTranspose A).IsHermitian then Matrix.IsHermitian.eigenvalues h i else 0

noncomputable def sigmaVal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (i : Fin m) : ℝ :=
  Real.sqrt (sigmaSq A i)

def claim_1 : Prop :=
  ∀ (m n : ℕ), 2 ≤ m → 2 ≤ n → ∀ A : Matrix (Fin m) (Fin n) ℂ,
    ((∑ i : Fin m, (sigmaVal A i) ^ 2 : ℝ) : ℂ) = Matrix.trace (A * Matrix.conjTranspose A)

end Audit.A3672s1
