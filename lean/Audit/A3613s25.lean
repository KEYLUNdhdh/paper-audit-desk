import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s25

noncomputable def indSets {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (fun s => ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ G.Adj a b)
noncomputable def iNum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℝ :=
  (indSets G).card
noncomputable def edgeBoundRHS {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℝ := by
  classical
  exact ∏ e ∈ G.edgeFinset,
    (((2 : ℝ) ^ (G.degree e.out.1) + (2 : ℝ) ^ (G.degree e.out.2) - 1) ^
      ((1 : ℝ) / ((G.degree e.out.1 : ℝ) * (G.degree e.out.2 : ℝ))))
def edgeBound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  iNum G ≤ edgeBoundRHS G
def noIsolated {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ u : V, G.Adj v u
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    noIsolated G →
    (∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W),
      noIsolated H → H.Colorable 2 → edgeBound H) →
    edgeBound G

end Audit.A3613s25
