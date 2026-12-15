import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2708s9

noncomputable def compSize {n : Nat} (G : SimpleGraph (Fin n)) (v : Fin n) : Nat :=
  {u | G.Reachable v u}.ncard

noncomputable def L1 {n : Nat} (G : SimpleGraph (Fin n)) : Nat :=
  Finset.univ.sup (compSize G)

def claim_1 : Prop :=
  ∀ (n : Nat) (G : Nat → SimpleGraph (Fin n)), Monotone G →
    ∀ a b : Nat, a ≤ b → L1 (G a) ≤ L1 (G b)

end Audit.A2708s9
