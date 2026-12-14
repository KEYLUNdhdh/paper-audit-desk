import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s26

open scoped Classical

noncomputable def singularVal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (k : ℕ) : ℝ :=
  if h : k < m then Real.sqrt ((Matrix.isHermitian_mul_conjTranspose_self A).eigenvalues ⟨k, h⟩) else 0

noncomputable def energy {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  ∑ i : Fin m, singularVal A i.val

noncomputable def traceAAstar {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  ((A * A.conjTranspose).trace).re

noncomputable def lowerBound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  singularVal A 0 + (traceAAstar A - singularVal A 0 ^ 2) / singularVal A 1

def NonconstantMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : Prop :=
  ∃ i : Fin m, ∃ j : Fin n, ∃ k : Fin m, ∃ l : Fin n, A i j ≠ A k l

noncomputable def graphAdjMatrix {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  G.adjMatrix ℂ

noncomputable def almostAllGraphs (P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop) : Prop :=
  Filter.Tendsto
    (fun n => ((Finset.univ.filter (fun G => P n G)).card : ℝ) / (Fintype.card (SimpleGraph (Fin n)) : ℝ))
    Filter.atTop
    (nhds 1)

def claim_1 : Prop :=
  (∀ m n : ℕ, 2 ≤ m → 2 ≤ n → ∀ A : Matrix (Fin m) (Fin n) ℂ,
      NonconstantMat A → singularVal A 1 ≠ 0 → lowerBound A ≤ energy A) ∧
  (∀ n : ℕ, 2 ≤ n → ∀ G : SimpleGraph (Fin n),
      NonconstantMat (graphAdjMatrix G) → singularVal (graphAdjMatrix G) 1 ≠ 0 →
        lowerBound (graphAdjMatrix G) ≤ energy (graphAdjMatrix G)) ∧
  (∀ ε : ℝ, 0 < ε → almostAllGraphs
    (fun n G => lowerBound (graphAdjMatrix G) ≤ energy (graphAdjMatrix G) ∧
      energy (graphAdjMatrix G) ≤ (2 + ε) * lowerBound (graphAdjMatrix G)))

end Audit.A3672s26
