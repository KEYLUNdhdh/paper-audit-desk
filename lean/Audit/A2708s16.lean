import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2708s16

def csize {n : Nat} (c : Fin n → Fin n) (u : Fin n) : Nat :=
  (Finset.univ.filter (fun v => c v = c u)).card
def Nle {n : Nat} (k : Nat) (c : Fin n → Fin n) : Nat :=
  (Finset.univ.filter (fun u => csize c u ≤ k)).card
def Nge {n : Nat} (k : Nat) (c : Fin n → Fin n) : Nat :=
  (Finset.univ.filter (fun u => k ≤ csize c u)).card
def claim_1 : Prop :=
  ∀ {n : Nat} (c : Fin n → Fin n) (k : Nat), Nle k c + Nge (k + 1) c = n

end Audit.A2708s16
