import Mathlib

set_option autoImplicit false

namespace Audit.A2919s14

structure Frame where
  ModObj : Type
  DObj : Type
  H0 : DObj → ModObj
  embed : ModObj → DObj
  homD : DObj → DObj → ℤ → Prop
  homSigmaSurj : ModObj → ModObj → ModObj → Prop
  isProj : ModObj → Prop
  isDle0 : DObj → Prop
  isDge0 : DObj → Prop
  inMod : DObj → Prop
  isTwoTerm : DObj → ModObj → ModObj → Prop
  hH0embed : ∀ M, H0 (embed M) = M
  hembedInMod : ∀ M, inMod (embed M)
  hembedDle0 : ∀ M, isDle0 (embed M)

def Dsigma (F : Frame) (P1 P0 X : F.ModObj) : Prop :=
  F.homSigmaSurj P1 P0 X

def RightOrthGt (F : Frame) (s Y : F.DObj) : Prop :=
  ∀ i : ℤ, 0 < i → F.homD s Y i

def claim_1 : Prop :=
  ∀ (A : Type) (_ : Ring A) (F : Frame) (s : F.DObj) (T : F.ModObj)
    (P1 P0 : F.ModObj) (X : F.DObj),
    F.isTwoTerm s P1 P0 →
    F.isProj P1 →
    F.isProj P0 →
    F.H0 s = T →
    F.isDle0 X →
    ((RightOrthGt F s X ↔ Dsigma F P1 P0 (F.H0 X)) ∧
      (∀ M : F.ModObj,
        Dsigma F P1 P0 M ↔
          (RightOrthGt F s (F.embed M) ∧ F.inMod (F.embed M))))

end Audit.A2919s14
