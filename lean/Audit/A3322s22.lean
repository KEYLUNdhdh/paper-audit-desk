import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s22

noncomputable def distEdgeFn {V : Type*} (G : SimpleGraph V) (v : V) (e : V × V) : Nat :=
  min (G.dist v e.1) (G.dist v e.2)
def IsEdgeGenFn {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ e f : V × V, G.Adj e.1 e.2 → G.Adj f.1 f.2 → e ≠ f →
    ¬ (e.1 = f.2 ∧ e.2 = f.1) →
    ∃ s ∈ S, distEdgeFn G s e ≠ distEdgeFn G s f
noncomputable def edimFn {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Nat := by
  classical
  exact if h : ∃ k, ∃ S : Finset V, S.card = k ∧ IsEdgeGenFn G S then Nat.find h else 0
noncomputable def edgeCardFn {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Nat := by
  classical
  exact (Finset.univ.filter (fun e : Sym2 V => e ∈ G.edgeSet)).card
def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) (k D : Nat),
    G.Connected → edimFn G = k → (∀ u v : V, G.dist u v ≤ D) →
    edgeCardFn G ≤ (D + 1) ^ k

end Audit.A3322s22
