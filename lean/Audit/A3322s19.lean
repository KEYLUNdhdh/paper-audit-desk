import Mathlib

set_option autoImplicit false

namespace Audit.A3322s19

def IsEdgeMetricGenerator {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ a b c d : V, G.Adj a b → G.Adj c d → ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
    ∃ w ∈ S, min (G.dist w a) (G.dist w b) ≠ min (G.dist w c) (G.dist w d)

noncomputable def edgeMetricDimension {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsEdgeMetricGenerator G S}

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ) (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → Fintype.card V = n →
    (∃ u v : V, u ≠ v ∧ (G.neighborSet u).ncard = n - 1 ∧ (G.neighborSet v).ncard = n - 1) →
    edgeMetricDimension G = n - 1

end Audit.A3322s19
