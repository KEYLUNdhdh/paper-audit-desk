import Mathlib

set_option autoImplicit false

namespace Audit.A2919s2

structure Frame where
  ModObj : Type
  genPred : ModObj → ModObj → Prop
  ext1Zero : ModObj → ModObj → Prop
  pdLe1 : ModObj → Prop
  ext1SelfCoprodZero : ModObj → Prop
  tiltingExact : ModObj → Prop
  isTorsionClass : (ModObj → Prop) → Prop
  existsSES : ModObj → ModObj → ModObj → Prop

def IsTiltingModule (F : Frame) (T : F.ModObj) : Prop :=
  (∀ M : F.ModObj, F.genPred T M ↔ F.ext1Zero T M) ∧
  F.pdLe1 T ∧
  F.ext1SelfCoprodZero T ∧
  F.tiltingExact T

def IsTiltingTorsionClass (F : Frame) (C : F.ModObj → Prop) : Prop :=
  ∃ T : F.ModObj,
    IsTiltingModule F T ∧
    ∀ M : F.ModObj, C M ↔ F.genPred T M

def HasSpecialPreenvelope (F : Frame) (C : F.ModObj → Prop) (M : F.ModObj) : Prop :=
  ∃ B Cobj : F.ModObj,
    F.existsSES M B Cobj ∧
    C B ∧
    ∀ N : F.ModObj, C N → F.ext1Zero Cobj N

def claim_1 : Prop :=
  ∀ (A : Type) (_ : Ring A) (F : Frame) (C : F.ModObj → Prop),
    F.isTorsionClass C →
    (IsTiltingTorsionClass F C ↔
      ∀ M : F.ModObj, HasSpecialPreenvelope F C M)

end Audit.A2919s2
