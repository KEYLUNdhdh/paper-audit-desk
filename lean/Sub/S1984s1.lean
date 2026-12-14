import Mathlib
import Audit.A1984
import Audit.A1984s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1984s1

theorem solution : Audit.A1984.claim_1 ↔ Audit.A1984s1.claim_1 := by
  have h5 : (2 : ℝ) < Real.sqrt 5 := by
    have hs : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 5]
  have h10 : (3 : ℝ) < Real.sqrt 10 := by
    have hs : (Real.sqrt 10)^2 = 10 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 10]
  have h2 : Real.sqrt 2 < (3 : ℝ) / 2 := by
    have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  constructor
  · intro hA
    unfold Audit.A1984.claim_1 at hA
    have hval :
        Audit.A1984.reducedConstant - (16116 : ℝ) / 1000 > 1 / 2000 := by
      unfold Audit.A1984.reducedConstant
      nlinarith [h5, h10, h2]
    rcases abs_le.mp hA with ⟨hleft, hright⟩
    nlinarith
  · intro hB
    specialize hB 9 (by norm_num)
    norm_num [Audit.A1984s1.gamma25_SO_red] at hB
    nlinarith [h5, h10, h2]

end Sub.S1984s1
