import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s4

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
def pathAdjFn {n : Nat} (a b : Fin n) : Prop :=
  a.val + 1 = b.val ∨ b.val + 1 = a.val
def gridFn (r t : Nat) : SimpleGraph (Fin r × Fin t) :=
  SimpleGraph.fromRel (fun p q =>
    (p.1 = q.1 ∧ pathAdjFn p.2 q.2) ∨ (p.2 = q.2 ∧ pathAdjFn p.1 q.1))
def claim_1 : Prop :=
  ∀ r t : Nat, r ≥ t → t ≥ 2 →
    edimFn (gridFn r t) = dimFn (gridFn r t) ∧ edimFn (gridFn r t) = 2

end Audit.A3322s4
