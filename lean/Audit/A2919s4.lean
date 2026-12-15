import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2919s4

def claim_1 : Prop :=
  ∀ {A ModA : Type} [Ring A] (T : ModA)
    (Gen Pres : ModA → ModA → Prop)
    (HomExactOnGen : ModA → Prop)
    (Finendo : ModA → Prop)
    (Ann : ModA → Ideal A)
    (TiltingOverQuotient : ModA → Prop),
    ((Finendo T ∧ Gen T = Pres T ∧ HomExactOnGen T) ↔ TiltingOverQuotient T)

end Audit.A2919s4
