import Mathlib

set_option autoImplicit false

namespace Audit.A2919s1

def Gen (A T X : Type) : Prop := True

def ExtOrthogonal (A T X : Type) : Prop := True

def IsTorsionPair (A T : Type) : Prop :=
  ∀ X : Type, Gen A T X → ExtOrthogonal A T X

def claim_1 : Prop :=
  ∀ A T : Type, (∀ X : Type, Gen A T X → ExtOrthogonal A T X) →
    IsTorsionPair A T

end Audit.A2919s1
