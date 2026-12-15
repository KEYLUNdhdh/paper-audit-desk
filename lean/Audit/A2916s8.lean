import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2916s8

abbrev Vertex (m : ℕ) := (Fin (m + 2) × Fin (m + 3)) ⊕ Unit

noncomputable def tensorApply (m : ℕ) {α : Type} [Fintype α] (T : (Fin (m + 3) → α) → ℝ) (x : α → ℝ) (i : α) : ℝ :=
  ∑ f : Fin (m + 3) → α, T (Function.update f 0 i) * ∏ t ∈ Finset.univ \ {0}, x (f t)

noncomputable def degreeOf {α : Type} [DecidableEq α] (E : Finset (Finset α)) (i : α) : ℝ :=
  ((E.filter fun e => i ∈ e).card : ℝ)

noncomputable def adjacencyTensor (m : ℕ) {α : Type} [DecidableEq α] [Fintype α] (E : Finset (Finset α)) : (Fin (m + 3) → α) → ℝ :=
  fun f => if Finset.image f Finset.univ ∈ E then (1 : ℝ) / ((m + 2).factorial : ℝ) else 0

noncomputable def diagonalTensor (m : ℕ) {α : Type} [DecidableEq α] (E : Finset (Finset α)) : (Fin (m + 3) → α) → ℝ :=
  fun f => if ∀ t, f t = f 0 then degreeOf E (f 0) else 0

noncomputable def laplacianTensor (m : ℕ) {α : Type} [DecidableEq α] [Fintype α] (E : Finset (Finset α)) : (Fin (m + 3) → α) → ℝ :=
  fun f => diagonalTensor m E f - adjacencyTensor m E f

def sunflowerEdges (m : ℕ) : Finset (Finset (Vertex m)) :=
  insert (insert (Sum.inr ()) (Finset.univ.image fun j : Fin (m + 2) => Sum.inl (j, (0 : Fin (m + 3)))))
    (Finset.univ.image fun j : Fin (m + 2) => Finset.univ.image fun s : Fin (m + 3) => Sum.inl (j, s))

def isHEigenvalue (m : ℕ) {α : Type} [DecidableEq α] [Fintype α] (E : Finset (Finset α)) (μ : ℝ) : Prop :=
  ∃ x : α → ℝ, x ≠ 0 ∧ ∀ i, μ * (x i) ^ (m + 2) = tensorApply m (laplacianTensor m E) x i

def isLargestHEigenvalue (m : ℕ) {α : Type} [DecidableEq α] [Fintype α] (E : Finset (Finset α)) (μ : ℝ) : Prop :=
  isHEigenvalue m E μ ∧ ∀ ν : ℝ, isHEigenvalue m E ν → ν ≤ μ

def claim_1 : Prop :=
  ∀ m : ℕ, 3 ≤ m + 3 → Odd (m + 3) → isLargestHEigenvalue m (sunflowerEdges m) 2

end Audit.A2916s8
