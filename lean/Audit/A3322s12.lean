import Mathlib

set_option autoImplicit false

namespace Audit.A3322s12

def IsEdgeMetricGenerator {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u1 w1 u2 w2 : V, G.Adj u1 w1 → G.Adj u2 w2 →
    ¬ ((u1 = u2 ∧ w1 = w2) ∨ (u1 = w2 ∧ w1 = u2)) →
    ∃ s ∈ S, min (G.dist s u1) (G.dist s w1) ≠ min (G.dist s u2) (G.dist s w2)

def claim_1 : Prop :=
  ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset ℕ)
    (a1 a2 b1 b2 : ℕ → V) (i : ℕ), G.Preconnected → i ∈ U →
    ∀ S : Finset V, IsEdgeMetricGenerator G S →
      a1 i ∈ S ∨ a2 i ∈ S ∨ b1 i ∈ S ∨ b2 i ∈ S

end Audit.A3322s12
