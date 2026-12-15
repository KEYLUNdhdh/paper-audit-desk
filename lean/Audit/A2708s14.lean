import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2708s14

def csize {n : Nat} (c : Fin n → Fin n) (u : Fin n) : Nat :=
  (Finset.univ.filter (fun v => c v = c u)).card
def claim_1 : Prop :=
  ∀ {n : Nat} (c : Fin n → Fin n) (u : Fin n), 1 ≤ csize c u

end Audit.A2708s14
