import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s19

def claim_1 : Prop :=
  ∀ (k : ℕ), 1 ≤ k →
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      G.Connected ∧ Fintype.card V = k

end Audit.A3461s19
