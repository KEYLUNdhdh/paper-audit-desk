import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s11

structure GraphPotential where
  V : Type
  [fintypeV : Fintype V]
  [decV : DecidableEq V]
  DivG : Type
  is_q_reduced : V → DivG → Prop
  linear_system_q : V → DivG → Set DivG
  b_q : V → DivG → ℚ

def claim_1 : Prop :=
  ∀ (G : GraphPotential) (q : G.V) (D : G.DivG),
    G.is_q_reduced q D ↔
      (D ∈ G.linear_system_q q D ∧
        ∀ D' ∈ G.linear_system_q q D, D' ≠ D → G.b_q q D < G.b_q q D')

end Audit.A3560s11
