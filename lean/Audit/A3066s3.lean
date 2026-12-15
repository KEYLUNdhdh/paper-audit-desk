import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3066s3

structure CalibratedRateSetting where
  h : ℝ → ℝ
  μ : ℝ
  E : (ℝ → ℝ) → ℝ
  cfp : (ℝ → ℝ) → ℝ
  cfn : (ℝ → ℝ) → ℝ
  perfectlyCalibrated : Prop

def claim_1 : Prop :=
  ∀ s : CalibratedRateSetting,
    s.perfectlyCalibrated ∧ 0 < s.μ ∧ s.μ < 1 →
      s.cfp s.h =
        (s.E s.h - s.E (fun x => s.h x ^ 2)) / (1 - s.μ) ∧
      s.cfn s.h =
        (s.E s.h - s.E (fun x => s.h x ^ 2)) / s.μ

end Audit.A3066s3
