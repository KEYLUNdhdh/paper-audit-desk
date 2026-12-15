import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s2

noncomputable def distEdgeFn {V : Type*} (G : SimpleGraph V) (v : V) (e : V × V) : Nat :=
  min (G.dist v e.1) (G.dist v e.2)
def IsEdgeGenFn {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ e f : V × V, G.Adj e.1 e.2 → G.Adj f.1 f.2 → e ≠ f →
    ¬ (e.1 = f.2 ∧ e.2 = f.1) →
    ∃ s ∈ S, distEdgeFn G s e ≠ distEdgeFn G s f
noncomputable def edimFn {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Nat := by
  classical
  exact if h : ∃ k, ∃ S : Finset V, S.card = k ∧ IsEdgeGenFn G S then Nat.find h else 0
noncomputable def dimFn {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Nat := by
  classical
  exact if h : ∃ k, ∃ S : Finset V, S.card = k ∧
      (∀ x y : V, x ≠ y → ∃ s ∈ S, G.dist s x ≠ G.dist s y) then Nat.find h else 0
def completeBipartiteFn (r t : Nat) : SimpleGraph (Fin r ⊕ Fin t) :=
  SimpleGraph.fromRel (fun a b => match a, b with
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | _, _ => False)
def claim_1 : Prop :=
  ∀ r t : Nat, 1 ≤ r → 1 ≤ t → ¬ (r = 1 ∧ t = 1) →
    edimFn (completeBipartiteFn r t) = dimFn (completeBipartiteFn r t) ∧
    edimFn (completeBipartiteFn r t) = r + t - 2

end Audit.A3322s2
