import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2919s3

def claim_1 : Prop :=
  ∀ {A ModA : Type} [Ring A] (T : ModA)
    (Gen Pres : ModA → ModA → Prop)
    (Overline : (ModA → Prop) → ModA → Prop)
    (TorsionClass : (ModA → Prop) → Prop)
    (ExtProjectiveIn : ModA → (ModA → Prop) → Prop)
    (Perp1 : ModA → ModA → Prop)
    (HomExactOnGen : ModA → Prop),
    ((Gen T = Pres T ∧ HomExactOnGen T) ∧ TorsionClass (Gen T) ↔
      (Pres T = Gen T ∧ ExtProjectiveIn T (Gen T))) ∧
    ((Pres T = Gen T ∧ ExtProjectiveIn T (Gen T)) ↔
      Gen T = fun X => Overline (Gen T) X ∧ Perp1 T X)

end Audit.A2919s3
