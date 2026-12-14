import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s7

structure DistanceRegularCover (n : Nat) (c : Int) where
  delta : Int
  delta_eq : delta = (n : Int) - 2 * c - 2
  perfectStateTransferAt : ℝ → Prop

def claim_1 : Prop :=
  ∀ (n : Nat) (c : Int) (X : DistanceRegularCover n c),
    X.delta = -2 →
      X.perfectStateTransferAt (Real.pi / Real.sqrt (n : ℝ)) ∧
    X.delta = 2 →
      (X.perfectStateTransferAt (Real.pi / 2) ↔ 8 ∣ n)

end Audit.A3528s7
