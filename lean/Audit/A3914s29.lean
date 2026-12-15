import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3914s29

noncomputable def sqrtTwoReal : ℝ := Real.sqrt 2

noncomputable def QsqrtTwo : Subalgebra ℚ ℝ := Algebra.adjoin ℚ {sqrtTwoReal}

def claim_1 : Prop :=
  (∀ x : QsqrtTwo,
    ∃ a b : ℚ,
      (x : ℝ) = (a : ℝ) + (b : ℝ) * sqrtTwoReal) ∧
  (∀ a b : ℚ,
    (a : ℝ) + (b : ℝ) * sqrtTwoReal = 0 →
      a = 0 ∧ b = 0)

end Audit.A3914s29
