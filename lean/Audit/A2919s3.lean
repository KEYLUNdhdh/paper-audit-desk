import Mathlib

set_option autoImplicit false

namespace Audit.A2919s3

def claim_1 : Prop :=
  ∀ (M : Type*)
    (Gen : M → Set M) (Pres : M → Set M)
    (isTorsionClass : Set M → Prop) (isStar : M → Prop)
    (extProjIn : M → Set M → Prop) (ortho1 : M → Set M)
    (closureSub : Set M → Set M),
  ∀ (T : M),
    ((isStar T ∧ isTorsionClass (Gen T)) ↔
      (Pres T = Gen T ∧ extProjIn T (Gen T))) ∧
    ((Pres T = Gen T ∧ extProjIn T (Gen T)) ↔
      (Gen T = closureSub (Gen T) ∩ ortho1 T))

end Audit.A2919s3
