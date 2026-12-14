import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s13

structure GraphStepOne where
  V : Type
  [fintypeV : Fintype V]
  [decV : DecidableEq V]
  q : V
  D : V → ℤ
  D' : V → ℤ
  deg : V → ℤ
  step1_rel : Prop

def claim_1 : Prop :=
  ∀ (G : GraphStepOne),
    G.step1_rel →
    ∀ v : G.V, v ≠ G.q → |G.D' v| < G.deg v

end Audit.A3560s13
