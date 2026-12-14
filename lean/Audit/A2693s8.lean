import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2693s8

def Gstar10Edge (x y : Fin 10 → Fin 4) : Prop :=
  (∃ i : Fin 10,
    ((x i = 0 ∧ y i = 2) ∨ (x i = 2 ∧ y i = 0) ∨
      (x i = 1 ∧ y i = 3) ∨ (x i = 3 ∧ y i = 1))) ∧
    (∑ i : Fin 10, if x i = y i then 0 else 1) = 2

def claim_1 : Prop :=
  ∃ S : Finset (Fin 10 → Fin 4),
    S.card = 2 ^ 10 ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Gstar10Edge x y

end Audit.A2693s8
