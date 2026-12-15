import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2708s15

def csize {n : Nat} (c : Fin n → Fin n) (u : Fin n) : Nat :=
  (Finset.univ.filter (fun v => c v = c u)).card
def Nk {n : Nat} (k : Nat) (c : Fin n → Fin n) : Nat :=
  (Finset.univ.filter (fun u => csize c u = k)).card
def claim_1 : Prop :=
  ∀ {n : Nat} (c : Fin n → Fin n),
    Finset.sum (Finset.Icc 1 n) (fun k => Nk k c) = n

end Audit.A2708s15
