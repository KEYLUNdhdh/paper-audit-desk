import Mathlib
import Audit.A2892
import Audit.A2892s85

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2892s85

theorem solution : Audit.A2892.claim_85 ↔ Audit.A2892s85.claim_1 := by
  have hA : ¬ Audit.A2892.claim_85 := by
    intro hc
    have hq : Audit.A2892.mxQhyp 2 1 := by
      refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
      show IsCoprime (1 : ℤ) 1
      exact isCoprime_one_left
    obtain ⟨-, hbnd⟩ := hc 2 1 (-39) hq (by norm_num) (by norm_num) (by norm_num)
    have ht : Audit.A2892.mxIsForm 2 1 (-39)
        (⟨2, 1, 5, 0, 0⟩ : Audit.A2892.MxT) := by
      refine ⟨by norm_num, by norm_num, ?_, by norm_num, by norm_num⟩
      norm_num [Audit.A2892.mxDisc]
    obtain ⟨A, -, -, α, β, γ, -, -, -, hr, -⟩ := hbnd _ ht
    unfold Audit.A2892.mxRange at hr
    obtain ⟨-, -, hb, -⟩ := hr
    norm_num at hb
    have hs : (3 : ℝ) < Real.sqrt 13 := by
      rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    linarith
  have hB : ¬ Audit.A2892s85.claim_1 := by
    intro hc
    obtain ⟨-, hex⟩ := hc 2 1 5 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 (by norm_num)
    obtain ⟨α, β, γ, -, -, -, -, -, hb, -⟩ := hex
    norm_num at hb
    have hs : (3 : ℝ) < Real.sqrt 13 := by
      rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    linarith
  exact iff_of_false hA hB

end Sub.S2892s85
