import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2708s12

def csize {n : Nat} (c : Fin n → Fin n) (u : Fin n) : Nat :=
  (Finset.univ.filter (fun v => c v = c u)).card
def Nle {n : Nat} (k : Nat) (c : Fin n → Fin n) : Nat :=
  (Finset.univ.filter (fun u => csize c u ≤ k)).card
def claim_1 : Prop :=
  ∀ {n : Nat} (c1 c2 : Fin n → Fin n) (k : Nat),
    (∀ u v : Fin n, c1 u = c1 v → c2 u = c2 v) → Nle k c2 ≤ Nle k c1

end Audit.A2708s12
