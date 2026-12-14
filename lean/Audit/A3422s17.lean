import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s17

def claim_1 : Prop :=
  ∀ (D : Type) (Canonical : (D → D) → Prop) (GeneratesOver : (D → D) → (D → D) → Prop),
    Canonical id →
    ∀ f : D → D, ∃ g : D → D, GeneratesOver f g ∧ Canonical g ∧ g = id

end Audit.A3422s17
