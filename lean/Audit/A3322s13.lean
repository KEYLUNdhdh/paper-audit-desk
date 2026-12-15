import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s13

def IsEdgeMetricGenerator {V : Type} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ u1 w1 u2 w2 : V,
    G.Adj u1 w1 →
    G.Adj u2 w2 →
    ¬ ((u1 = u2 ∧ w1 = w2) ∨ (u1 = w2 ∧ w1 = u2)) →
    ∃ s : V, s ∈ S ∧ min (G.dist s u1) (G.dist s w1) ≠ min (G.dist s u2) (G.dist s w2)

def claim_1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), Nonempty V → G.Preconnected →
    ∀ (J : Type) (C : Set J) (j : J), j ∈ C →
    ∀ (c : J → Fin 11 → V),
      (∀ a b : Fin 11, a ≠ b → c j a ≠ c j b) →
      G.Adj (c j 1) (c j 2) →
      G.Adj (c j 1) (c j 3) →
      G.Adj (c j 4) (c j 2) →
      G.Adj (c j 4) (c j 3) →
      G.Adj (c j 2) (c j 5) →
      G.Adj (c j 5) (c j 6) →
      G.Adj (c j 5) (c j 7) →
      G.Adj (c j 3) (c j 8) →
      G.Adj (c j 8) (c j 9) →
      G.Adj (c j 8) (c j 10) →
      ∀ S : Set V, IsEdgeMetricGenerator G S →
        (c j 6 ∈ S ∨ c j 7 ∈ S) ∧ (c j 9 ∈ S ∨ c j 10 ∈ S)

end Audit.A3322s13
