import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2708s13

def csize {n : Nat} (c : Fin n → Fin n) (u : Fin n) : Nat :=
  (Finset.univ.filter (fun v => c v = c u)).card
def Nge {n : Nat} (k : Nat) (c : Fin n → Fin n) : Nat :=
  (Finset.univ.filter (fun u => k ≤ csize c u)).card
def claim_1 : Prop :=
  ∀ {n : Nat} (c : Fin n → Fin n) {k1 k2 : Nat}, k1 ≤ k2 → Nge k2 c ≤ Nge k1 c

end Audit.A2708s13
