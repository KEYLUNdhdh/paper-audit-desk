import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s2

noncomputable def singSq (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℂ) (i : ℕ) : ℝ :=
  if h : i < m then
    Tuple.sort (Matrix.isHermitian_mul_conjTranspose_self A).eigenvalues ⟨m - 1 - i, by omega⟩
  else 0

noncomputable def singVal (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℂ) (i : ℕ) : ℝ :=
  Real.sqrt (singSq m n A i)

noncomputable def energyVal (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  ∑ i ∈ Finset.range n, singVal m n A i

noncomputable def traceAAVal (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  ((A * Matrix.conjTranspose A).trace).re

def claim_1 : Prop :=
  ∀ (m n : ℕ), 2 ≤ m → 2 ≤ n → ∀ A : Matrix (Fin m) (Fin n) ℂ,
    traceAAVal m n A - (singVal m n A 0) ^ 2 =
      ∑ i ∈ Finset.Icc 1 (m - 1), (singVal m n A i) ^ 2 ∧
    (∑ i ∈ Finset.Icc 1 (m - 1), (singVal m n A i) ^ 2) ≤
      singVal m n A 1 * (energyVal m n A - singVal m n A 0)

end Audit.A3672s2
