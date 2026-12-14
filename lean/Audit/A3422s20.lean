import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s20

def claim_1 : Prop :=
  ∀ (D : Type) (M N : Set (D → D))
    (MinimalAbove : Set (D → D) → Set (D → D) → Prop)
    (GeneratedBy : Set (D → D) → Set (D → D) → Prop),
    MinimalAbove M N → ∃ f : D → D, GeneratedBy (insert f M) N

end Audit.A3422s20
