import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2708s11

def csize {n : Nat} (c : Fin n → Fin n) (u : Fin n) : Nat :=
  (Finset.univ.filter (fun v => c v = c u)).card
def Nge {n : Nat} (k : Nat) (c : Fin n → Fin n) : Nat :=
  (Finset.univ.filter (fun u => k ≤ csize c u)).card
def claim_1 : Prop :=
  ∀ {n : Nat} (c1 c2 : Fin n → Fin n) (k : Nat),
    (∀ u v : Fin n, c1 u = c1 v → c2 u = c2 v) → Nge k c1 ≤ Nge k c2

end Audit.A2708s11
