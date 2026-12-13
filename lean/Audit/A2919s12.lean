import Mathlib

set_option autoImplicit false

namespace Audit.A2919s12

structure ModuleWorld (A : Type) where
  Obj : Type
  IsRightModule : Obj → Prop
  IsProjectivePresentation : Obj → Obj → Prop
  IsSilting : Obj → Prop
  IsPartSilting : Obj → Prop
  HasS3 : Obj → Obj → Prop

def claim_1 : Prop :=
  ∀ (A : Type) [Ring A] (W : ModuleWorld A),
    ∀ T σ : W.Obj,
      W.IsRightModule T →
      W.IsProjectivePresentation σ T →
      (W.IsSilting T ↔
        (W.IsPartSilting T ∧ W.HasS3 T σ))

end Audit.A2919s12
