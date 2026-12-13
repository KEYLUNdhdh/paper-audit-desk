import Mathlib

set_option autoImplicit false

namespace Audit.A2919s13

structure ModuleWorld (A : Type) where
  Obj : Type
  IsRightModule : Obj → Prop
  IsProjectivePresentation : Obj → Obj → Prop
  IsPartSilting : Obj → Prop
  IsSilting : Obj → Prop
  IsDirectSummand : Obj → Obj → Prop
  IsDirectSum : Obj → Obj → Obj → Prop
  Gen : Obj → Obj → Prop
  D : Obj → Obj → Prop

def claim_1 : Prop :=
  ∀ (A : Type) [Ring A] (W : ModuleWorld A),
    ∀ T σ : W.Obj,
      W.IsRightModule T →
      W.IsProjectivePresentation σ T →
      W.IsPartSilting T →
      ∃ barT M : W.Obj,
        W.IsDirectSum barT T M ∧
        W.IsRightModule barT ∧
        W.IsRightModule M ∧
        W.IsDirectSummand T barT ∧
        W.IsSilting barT ∧
        ∀ X : W.Obj,
          (W.Gen barT X ↔ W.D σ X)

end Audit.A2919s13
