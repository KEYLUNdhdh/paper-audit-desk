import Mathlib
import Audit.A3308
import Audit.A3308s28

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3308s28

theorem solution : Audit.A3308.claim_28 ↔ Audit.A3308s28.claim_1 := by
  have hA : ¬ Audit.A3308.claim_28 := by
    intro h
    specialize h 1 1 (fun _ _ => (1 : ℝ)) (by intro i j; norm_num) 0 2 (by norm_num)
    have hge := h.eventually_ge_atTop (1 : ℝ)
    obtain ⟨t, htge, ht1⟩ := (hge.and (Filter.eventually_ge_atTop (1 : ℝ))).exists
    have htpos : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht1
    have hgpos : (0 : ℝ) < t ^ (t + 1 / 2 : ℝ) := Real.rpow_pos_of_pos htpos _
    have hgneq : t ^ (t + 1 / 2 : ℝ) ≠ 0 := ne_of_gt hgpos
    norm_num [Audit.A3308.printedAsymOne, Audit.A3308.repeatProduct, Audit.A3308.rowMass, Audit.A3308.colMass, Audit.A3308.totalMass, Real.rpow_two, pow_two, hgneq] at htge
  have hB : ¬ Audit.A3308s28.claim_1 := by
    intro h
    specialize h 1 1 (fun _ _ => (1 : ℝ)) (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) 2 0 (by intro a b c d; norm_num) (by intro a b; simp) (by intro a b; simp)
    have hge := h.eventually_ge_atTop (1 : ℝ)
    obtain ⟨t, htge, ht1⟩ := (hge.and (Filter.eventually_ge_atTop (1 : ℝ))).exists
    have htpos : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht1
    have hgpos : (0 : ℝ) < t ^ (t + 1 / 2 : ℝ) := Real.rpow_pos_of_pos htpos _
    have hgneq : t ^ (t + 1 / 2 : ℝ) ≠ 0 := ne_of_gt hgpos
    norm_num [Finset.prod_range_one, Finset.sum_range_one, Real.rpow_two, pow_two, hgneq] at htge
  exact ⟨fun h => (hA h).elim, fun h => (hB h).elim⟩

end Sub.S3308s28
