import Mathlib

set_option autoImplicit false

namespace Audit.A2919s15

structure FrameData where
  R : Type
  instRing : Ring R
  DObj : Type
  MObj : Type
  sigma : DObj
  tmod : MObj
  h0 : DObj → MObj
  ge0 : DObj → Prop
  inMod : DObj → Prop
  emb : MObj → DObj
  orthLe0 : DObj → Prop
  tcirc : MObj → Prop
  twoTermFlag : Prop
  sigmaH0 : h0 sigma = tmod

def claim_1 : Prop :=
  ∀ (F : FrameData) (X : F.DObj),
    F.twoTermFlag →
    F.ge0 X →
    (F.orthLe0 X ↔ F.tcirc (F.h0 X)) ∧
    (∀ (M : F.MObj), F.tcirc M ↔ F.orthLe0 (F.emb M) ∧ F.inMod (F.emb M))

end Audit.A2919s15
