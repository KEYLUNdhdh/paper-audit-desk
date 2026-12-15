import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s15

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
def SatisfiableFn {n : Nat} (C : Finset (Finset (Fin n × Bool))) : Prop :=
  ∃ t : Fin n → Bool, ∀ c ∈ C, ∃ lit ∈ c, t lit.1 = lit.2
def claim_1 : Prop :=
  ∀ (n : Nat) (C : Finset (Finset (Fin n × Bool))) (V : Type*) [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) (r : Nat),
    G.Connected → r = 2 * C.card + n → SatisfiableFn C → edimFn G = r

end Audit.A3322s15
