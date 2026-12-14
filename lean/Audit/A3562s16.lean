import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s16

def IsGenAP (G : Type) [AddCommGroup G] (r : Nat) (P : Set G) : Prop :=
  ∃ (M : Fin r → Nat) (v : Fin r → G) (a : G),
    P = {x : G | ∃ m : Fin r → Int,
      (∀ j : Fin r, -(M j : Rat) / 2 < (m j : Rat) ∧ (m j : Rat) < (M j : Rat) / 2) ∧
      x = a + ∑ j : Fin r, (m j) • v j}
def IsProperGenAP (G : Type) [AddCommGroup G] (r : Nat) (P : Set G) : Prop :=
  ∃ (M : Fin r → Nat) (v : Fin r → G) (a : G),
    P = {x : G | ∃ m : Fin r → Int,
      (∀ j : Fin r, -(M j : Rat) / 2 < (m j : Rat) ∧ (m j : Rat) < (M j : Rat) / 2) ∧
      x = a + ∑ j : Fin r, (m j) • v j} ∧
    ∀ m m' : Fin r → Int,
      (∀ j : Fin r, -(M j : Rat) / 2 < (m j : Rat) ∧ (m j : Rat) < (M j : Rat) / 2) →
      (∀ j : Fin r, -(M j : Rat) / 2 < (m' j : Rat) ∧ (m' j : Rat) < (M j : Rat) / 2) →
      (∑ j : Fin r, (m j) • v j) = (∑ j : Fin r, (m' j) • v j) → m = m'
def claim_1 : Prop :=
  ∃ C : Nat, ∀ r : Nat, ∀ (G : Type) [AddCommGroup G], ∀ P : Set G,
    IsGenAP G r P →
    (∀ x : G, x ≠ 0 → r ^ (C * r ^ 3) * P.ncard ≤ addOrderOf x) →
    ∃ s : Nat, ∃ Q : Set G,
      s ≤ r ∧ IsProperGenAP G s Q ∧ P ⊆ Q ∧ Q.ncard ≤ r ^ (C * r ^ 3) * P.ncard

end Audit.A3562s16
