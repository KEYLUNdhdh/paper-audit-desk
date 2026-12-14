import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s23

def claim_1 : Prop :=
  ∀ (Theta Delta : Type) (oTheta oDelta m : Nat),
    (∃ N : Nat, oTheta = N) →
    ∀ (Reduct : Prop) (MinimalAboveEnd : ∀ a : Nat, ((Fin a → Theta) → Theta) → Prop)
      (GeneratedWithEnd : ∀ a : Nat, ((Fin a → Theta) → Theta) → Prop),
      Reduct →
      (∀ a : Nat, ∀ f : (Fin a → Theta) → Theta, MinimalAboveEnd a f →
        ∃ b : Nat, b ≤ 2 * oTheta - 1 ∧ ∃ g : (Fin b → Theta) → Theta, GeneratedWithEnd b g) →
      oTheta ≤ oDelta ∧
      (∀ a : Nat, ∀ f : (Fin a → Theta) → Theta, MinimalAboveEnd a f →
        ∃ b : Nat, b ≤ 2 * oDelta - 1 ∧ ∃ g : (Fin b → Theta) → Theta, GeneratedWithEnd b g) ∧
      (∀ a : Nat, a ≤ 2 * oTheta - 1 → a ≤ 2 * oDelta - 1)

end Audit.A3422s23
