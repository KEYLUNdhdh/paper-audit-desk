import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s19

structure GraphModel (V : Type) where
  Adj : V → V → Prop
  Connected : Prop
  Bipartite : Prop
  gamma : Nat
  gamma_t : Nat
  prism_gamma : Nat
  prism_gamma_t : Nat

def claim_1 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    ∃ G : GraphModel (Fin k),
      G.Connected

end Audit.A3461s19
