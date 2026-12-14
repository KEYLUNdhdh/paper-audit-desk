import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451s17

structure RightMonData (M : Type*) where
  smp : M → M → M
  R : M
  gamma : M → M → M → M
  eta : M → M
  eps : M → M

structure MonData (C : Type*) where
  ot : C → C → C
  R : C
  associator : C → C → C → C
  left_uni_inv : C → C
  right_uni : C → C

def claim_1 : Prop :=
  ∀ (M : Type*) (smp_rm : RightMonData M) (ot_md : MonData M)
    (T : M → M)
    (tet : ∀ (L X Y : M), M)
    (w : ∀ (X Y : M), M)
    (is_iso : Prop)
    (is_tet_iso : Prop),
    is_tet_iso →
    (∀ (N : M), is_iso) ∧
    (∀ (L X Y : M), is_iso) ∧
    (∀ (L X Y : M), is_iso) ∧
    (∀ (X : M), is_iso)

end Audit.A3451s17
