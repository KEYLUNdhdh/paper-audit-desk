import Mathlib

set_option autoImplicit false

namespace Audit.A2916s4

def KUniform (k n : ℕ) (E : Finset (Finset (Fin n))) : Prop := ∀ e ∈ E, e.card = k
def VertexDeg (n : ℕ) (E : Finset (Finset (Fin n))) (i : Fin n) : ℕ := (E.filter (fun e => i ∈ e)).card
def CoredHypergraph (n : ℕ) (E : Finset (Finset (Fin n))) : Prop := ∀ e ∈ E, ∃ i ∈ e, VertexDeg n E i = 1
def LapEq (k n : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ) (x : Fin n → ℝ) : Prop := ∀ i, lam * x i ^ (k - 1) = (VertexDeg n E i : ℝ) * x i ^ (k - 1) - ∑ e ∈ E.filter (fun e => i ∈ e), ∏ s ∈ e.erase i, x s
def IsHEigenpairLap (k n : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ) (x : Fin n → ℝ) : Prop := x ≠ 0 ∧ LapEq k n E lam x
def IsHEigenvalueLap (k n : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ) : Prop := ∃ x, IsHEigenpairLap k n E lam x
def IsLargestHEigenvalueLap (k n : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ) : Prop := IsHEigenvalueLap k n E lam ∧ ∀ mu : ℝ, IsHEigenvalueLap k n E mu → mu ≤ lam
def claim_1 : Prop := ∀ (n k : ℕ) (E : Finset (Finset (Fin n))) (x : Fin n → ℝ), 3 ≤ k → k ≤ n → E.Nonempty → KUniform k n E → CoredHypergraph n E → ∃ lam : ℝ, IsLargestHEigenvalueLap k n E lam ∧ IsHEigenpairLap k n E lam x ∧ ∃ ie : Finset (Fin n) → Fin n, (∀ e ∈ E, ie e ∈ e ∧ VertexDeg n E (ie e) = 1) ∧ (Even k → ∀ e ∈ E, ∏ s ∈ e, x s ≤ 0) ∧ (Odd k → ∀ e ∈ E, ∏ s ∈ e.erase (ie e), x s ≤ 0)

end Audit.A2916s4
