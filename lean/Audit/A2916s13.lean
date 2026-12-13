import Mathlib

set_option autoImplicit false

namespace Audit.A2916s13

def IsStarGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ c : V, ∀ v : V, v ≠ c → G.Adj c v ∧ ∀ u w : V, G.Adj u w → u = c ∨ w = c

def IsCycleGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  (∀ v : V, Nat.card (G.neighborSet v) = 2) ∧ G.Preconnected ∧ ∃ u v : V, G.Adj u v

def claim_1 : Prop :=
  ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
    (IsStarGraph G ∨ IsCycleGraph G) →
    (∃ u v : V, G.Adj u v) →
    ∀ lamL lamQ : ℕ → ℝ,
      (∀ r : ℕ, 2 ≤ r →
        3 ≤ 2 * r ∧ 2 * r ≥ 3 ∧
        lamL (2 * r) = lamQ (2 * r)) ∧
      StrictAntiOn (fun r : ℕ => lamL (2 * r)) (Set.Ici 2)

end Audit.A2916s13
