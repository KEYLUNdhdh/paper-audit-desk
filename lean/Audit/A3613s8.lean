import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s8

def HAdj (a b : Fin 2) : Prop :=
  a ≠ b ∨ (a = 0 ∧ b = 0)

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Nonempty
      ({ f : V → Fin 2 // ∀ u v : V, G.Adj u v → HAdj (f u) (f v) } ≃
        { S : Finset V // ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v })

end Audit.A3613s8
