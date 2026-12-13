import Mathlib

set_option autoImplicit false

namespace Audit.A2919s11

structure ModuleWorld (A : Type) where
  Obj : Type
  IsRightModule : Obj → Prop
  IsTilting : Obj → Prop
  IsSilting : Obj → Prop
  IsFaithful : Obj → Prop
  IsFinendoQuasitilting : Obj → Prop

def claim_1 : Prop :=
  ∀ (A : Type) [Ring A] (W : ModuleWorld A),
    ∀ T : W.Obj,
      W.IsRightModule T →
      (W.IsSilting T → W.IsFinendoQuasitilting T) ∧
      (W.IsTilting T ↔ W.IsFaithful T ∧ W.IsSilting T) ∧
      (W.IsTilting T ↔ W.IsFaithful T ∧ W.IsFinendoQuasitilting T)

end Audit.A2919s11
