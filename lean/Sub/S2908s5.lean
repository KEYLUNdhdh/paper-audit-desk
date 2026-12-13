import Mathlib
import Audit.A2908
import Audit.A2908s5

set_option autoImplicit false

namespace Sub.S2908s5

theorem solution : Audit.A2908.claim_5 ↔ Audit.A2908s5.claim_1 := by
  apply iff_of_false Audit.A2908.refute_claim_5
  intro h
  have hB : Audit.A2908s5.Bval 1 1 = 1 := by
    norm_num [Audit.A2908s5.Bval, Finset.sum_range_succ]
  have h1 := h 1 (by norm_num) (fun _ => (2 : ℚ)) (by norm_num) 1
  simp only [Finset.sum_range_one, hB] at h1
  norm_num at h1

end Sub.S2908s5
