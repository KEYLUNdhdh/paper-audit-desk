import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451s18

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
    (tet_iso : Prop)
    (w_niso : Prop)
    (heptagon : Prop)
    (tetragon : Prop),
    (∃ (tet : ∀ (L X Y : M), M), tet_iso) ↔
      (∃ (w : ∀ (X Y : M), M), w_niso ∧ heptagon ∧ tetragon)

end Audit.A3451s18
