import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2708s17

def csize {n : Nat} (c : Fin n → Fin n) (u : Fin n) : Nat :=
  (Finset.univ.filter (fun v => c v = c u)).card
def L1of {n : Nat} (c : Fin n → Fin n) : Nat :=
  Finset.univ.sup (fun u => csize c u)
def Nk {n : Nat} (k : Nat) (c : Fin n → Fin n) : Nat :=
  (Finset.univ.filter (fun u => csize c u = k)).card
def Nge {n : Nat} (k : Nat) (c : Fin n → Fin n) : Nat :=
  (Finset.univ.filter (fun u => k ≤ csize c u)).card
def claim_1 : Prop :=
  ∀ (n ℓ : Nat) (c4 : Fin n → Fin n), 2 ≤ ℓ →
    (∀ u v : Fin n, (fun x : Fin n => x) u = (fun x : Fin n => x) v → c4 u = c4 v) →
    ((n : ℝ) ≤ (Nge 1 (fun x : Fin n => x) : ℝ) →
      (n : ℝ) / (ℓ : ℝ) ^ 2 ≤ (L1of c4 : ℝ)) →
    Nk 1 (fun x : Fin n => x) = n ∧ (n : ℝ) / (ℓ : ℝ) ^ 2 ≤ (L1of c4 : ℝ)

end Audit.A2708s17
