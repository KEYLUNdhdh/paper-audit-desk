import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3789s83

noncomputable def homCount {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] (adjG : V → V → Prop) (adjH : W → W → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter (fun f : V → W => ∀ u v, adjG u v → adjH (f u) (f v))).card
def completeBipartiteAdj (a b : ℕ) : (Fin a ⊕ Fin b) → (Fin a ⊕ Fin b) → Prop :=
  fun x y => (∃ i j, x = Sum.inl i ∧ y = Sum.inr j) ∨ (∃ i j, x = Sum.inr i ∧ y = Sum.inl j)
noncomputable def degOf {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) : ℕ := by
  classical
  exact G.degree u
noncomputable def edgeProdFun {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V] (G : SimpleGraph V) {W : Type*} [Fintype W] [DecidableEq W] (adjH : W → W → Prop) : ℝ := by
  classical
  exact ∏ e ∈ Finset.univ.filter (fun p : V × V => p.1 < p.2 ∧ G.Adj p.1 p.2), (homCount (completeBipartiteAdj (degOf G e.1) (degOf G e.2)) adjH : ℝ) ^ (1 / ((degOf G e.1 : ℝ) * (degOf G e.2 : ℝ)))
def triangleFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v w, G.Adj u v → G.Adj v w → G.Adj w u → False
def claim_1 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V] (G : SimpleGraph V),
    triangleFree G → ∀ {W : Type*} [Fintype W] [DecidableEq W] (adjH : W → W → Prop),
      (homCount G.Adj adjH : ℝ) ≤ edgeProdFun G adjH

end Audit.A3789s83
