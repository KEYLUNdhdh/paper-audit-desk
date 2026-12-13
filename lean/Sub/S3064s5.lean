import Mathlib
import Audit.A3064
import Audit.A3064s5

set_option autoImplicit false

namespace Sub.S3064s5

theorem solution : Audit.A3064.claim_5 ↔ Audit.A3064s5.claim_1 := by
  apply iff_of_false Audit.A3064.refute_claim_5
  intro h
  have hB : Audit.A3064s5.Bval 1 1 = 1 := by
    norm_num [Audit.A3064s5.Bval, Finset.sum_range_succ]
  have h1 := h 1 (by norm_num) (fun _ => (2 : ℚ)) (by norm_num) 1
  simp only [Finset.sum_range_one, hB] at h1
  norm_num at h1

end Sub.S3064s5
