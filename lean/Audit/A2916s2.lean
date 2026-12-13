import Mathlib

set_option autoImplicit false

namespace Audit.A2916s2

def KUniform (k n : ℕ) (E : Finset (Finset (Fin n))) : Prop := ∀ e ∈ E, e.card = k
def VertexDeg (n : ℕ) (E : Finset (Finset (Fin n))) (i : Fin n) : ℕ := (E.filter (fun e => i ∈ e)).card
def LapEq (k n : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ) (x : Fin n → ℝ) : Prop := ∀ i, lam * x i ^ (k - 1) = (VertexDeg n E i : ℝ) * x i ^ (k - 1) - ∑ e ∈ E.filter (fun e => i ∈ e), ∏ s ∈ e.erase i, x s
def IsHEigenpairLap (k n : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ) (x : Fin n → ℝ) : Prop := x ≠ 0 ∧ LapEq k n E lam x
def IsHEigenvalueLap (k n : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ) : Prop := ∃ x, IsHEigenpairLap k n E lam x
def IsLargestHEigenvalueLap (k n : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ) : Prop := IsHEigenvalueLap k n E lam ∧ ∀ mu : ℝ, IsHEigenvalueLap k n E mu → mu ≤ lam
def IsMaxDegree (n : ℕ) (E : Finset (Finset (Fin n))) (d : ℕ) : Prop := (∃ i, VertexDeg n E i = d) ∧ ∀ i, VertexDeg n E i ≤ d
def claim_1 : Prop := ∀ (n k : ℕ) (E : Finset (Finset (Fin n))) (d : ℕ), 3 ≤ k → k ≤ n → E.Nonempty → KUniform k n E → IsMaxDegree n E d → 0 < d → ∀ lam : ℝ, IsLargestHEigenvalueLap k n E lam → (d : ℝ) ≤ lam

end Audit.A2916s2
