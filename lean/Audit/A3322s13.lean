import Mathlib

set_option autoImplicit false

namespace Audit.A3322s13

def IsEdgeMetricGenerator {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u1 w1 u2 w2 : V, G.Adj u1 w1 → G.Adj u2 w2 →
    ¬ ((u1 = u2 ∧ w1 = w2) ∨ (u1 = w2 ∧ w1 = u2)) →
    ∃ s ∈ S, min (G.dist s u1) (G.dist s w1) ≠ min (G.dist s u2) (G.dist s w2)

def claim_1 : Prop :=
  ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (C : Finset ℕ)
    (c6 c7 c9 c10 : ℕ → V) (j : ℕ), G.Preconnected → j ∈ C →
    ∀ S : Finset V, IsEdgeMetricGenerator G S →
      (c6 j ∈ S ∨ c7 j ∈ S) ∧ (c9 j ∈ S ∨ c10 j ∈ S)

end Audit.A3322s13
