import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s7

structure TwoFoldDistanceRegularCover where
  n : ℕ
  c : ℕ
  delta : ℤ
  delta_eq : delta = (n : ℤ) - 2 * (c : ℤ) - 2
  coversCompleteGraph : Prop
  distanceRegular : Prop
  twoFold : Prop
  perfectStateTransferAt : ℝ → Prop

def claim_1 : Prop :=
  ∀ X : TwoFoldDistanceRegularCover,
    (X.delta = -2 →
      X.perfectStateTransferAt (Real.pi / Real.sqrt (X.n : ℝ))) ∧
    (X.delta = 2 →
      (X.n % 8 = 0 ↔ X.perfectStateTransferAt (Real.pi / 2)))

end Audit.A3528s7
