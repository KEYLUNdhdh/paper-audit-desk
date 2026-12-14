import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s10

structure GraphDivisors where
  V : Type
  [fintypeV : Fintype V]
  [decV : DecidableEq V]
  DivG : Type
  is_q_reduced : V → DivG → Prop
  equiv : DivG → DivG → Prop

def claim_1 : Prop :=
  ∀ (G : GraphDivisors) (q : G.V) (D : G.DivG),
    ∃! D' : G.DivG, G.equiv D' D ∧ G.is_q_reduced q D'

end Audit.A3560s10
