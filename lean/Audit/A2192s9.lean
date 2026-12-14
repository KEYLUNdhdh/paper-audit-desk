import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2192s9

noncomputable def paperSpectralRadius {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) : ℝ :=
  sSup {r : ℝ | ∃ t : ℝ, ∃ x : V → ℝ, x ≠ 0 ∧ Matrix.mulVec M x = t • x ∧ r = |t|}

noncomputable def paperAdjMatrix {V : Type*} (G : SimpleGraph V) : Matrix V V ℝ := by
  classical
  exact Matrix.of fun i j => if G.Adj i j then (1 : ℝ) else 0

noncomputable def paperVertexDegree {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact G.degree v

noncomputable def paperDegreeMatrix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.diagonal fun v => (paperVertexDegree G v : ℝ)

noncomputable def paperAlphaMatrix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (α : ℝ) : Matrix V V ℝ :=
  α • paperDegreeMatrix G + (1 - α) • paperAdjMatrix G

noncomputable def paperMaxDegree {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Finset.sup Finset.univ fun v => paperVertexDegree G v

def paperRegular {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ u v : V, paperVertexDegree G u = paperVertexDegree G v

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (α : ℝ),
    0 ≤ α → α ≤ 1 →
      paperSpectralRadius (paperAdjMatrix G) ≤ paperSpectralRadius (paperAlphaMatrix G α) ∧
      paperSpectralRadius (paperAlphaMatrix G α) ≤ (paperMaxDegree G : ℝ) ∧
      (paperSpectralRadius (paperAlphaMatrix G α) = (paperMaxDegree G : ℝ) → α = 1 ∨ paperRegular G)

end Audit.A2192s9
