import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3458s1

structure FusionCategoryData where
  Pi : Type
  [fintype : Fintype Pi]
  unit : Pi
  tensor : Pi → Pi → Pi
  dual : Pi → Pi
  isomorphic : Pi → Pi → Prop
  fpDim : Pi → ℝ
  unit_spec : ∀ V : Pi, isomorphic (tensor V (dual V)) unit

def claim_1 : Prop :=
  ∀ C : FusionCategoryData, ∀ V : C.Pi,
    C.fpDim V = 1 ↔ C.isomorphic (C.tensor V (C.dual V)) C.unit

end Audit.A3458s1
