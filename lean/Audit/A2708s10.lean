import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2708s10

def csize {n : Nat} (c : Fin n → Fin n) (u : Fin n) : Nat :=
  (Finset.univ.filter (fun v => c v = c u)).card
def L1of {n : Nat} (c : Fin n → Fin n) : Nat :=
  Finset.univ.sup (fun u => csize c u)
def claim_1 : Prop :=
  ∀ {n : Nat} (c1 c2 : Fin n → Fin n),
    (∀ u v : Fin n, c1 u = c1 v → c2 u = c2 v) → L1of c1 ≤ L1of c2

end Audit.A2708s10
