import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3522s8

noncomputable def adjMat {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.of fun i j => if G.Adj i j then (1 : ℝ) else 0

noncomputable def adjMat_isHermitian {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : (adjMat G).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, adjMat, Matrix.of_apply, star_trivial]
  by_cases h : G.Adj i j
  · have h' : G.Adj j i := h.symm
    simp [h, h']
  · have h' : ¬ G.Adj j i := fun hh => h hh.symm
    simp [h, h']

noncomputable def lambda1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ⨆ i, (adjMat_isHermitian G).eigenvalues i

def IsRNet {V : Type*} (G : SimpleGraph V) (r : ℕ) (S : Set V) : Prop :=
  ∀ v : V, ∃ u ∈ S, G.edist v u ≤ (r : ℕ∞)

def claim_1 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}, 0 < r →
    ∀ (S : Set V) [Fintype ↥Sᶜ] [DecidableEq ↥Sᶜ], IsRNet G r S →
      ∀ (H : SimpleGraph ↥Sᶜ) [DecidableRel H.Adj], Nonempty ↥Sᶜ →
        (∀ x y : ↥Sᶜ, H.Adj x y ↔ G.Adj x.1 y.1) →
          (lambda1 H) ^ (2 * r) ≤ (lambda1 G) ^ (2 * r) - 1

end Audit.A3522s8
