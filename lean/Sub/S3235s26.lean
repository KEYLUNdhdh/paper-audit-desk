import Mathlib
import Audit.A3235
import Audit.A3235s26

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3235s26

open Filter Set
theorem solution : Audit.A3235.claim_26 ↔ Audit.A3235s26.claim_1 := by
  apply iff_of_false
  · intro h
    have hspec := h 1 1 (fun _ _ => (1 : ℝ)) (by intro i j; norm_num)
    simp [Audit.A3235.productR, Audit.A3235.rowMass, Audit.A3235.colMass, Fin.prod_univ_one, Fin.sum_univ_one] at hspec
  · intro h
    specialize h 1 1 (by norm_num) (by norm_num) (fun i j => if i = 1 ∧ j = 1 then (2 : ℝ) else 0) (by
      intro i hi j hj
      simp only [Finset.mem_Icc] at hi hj
      have hi1 : i = 1 := by omega
      have hj1 : j = 1 := by omega
      subst hi1
      subst hj1
      norm_num) 2
    simp only [Finset.Icc_self, Finset.prod_singleton, Finset.sum_singleton] at h
    norm_num [Real.rpow_two] at h

end Sub.S3235s26
