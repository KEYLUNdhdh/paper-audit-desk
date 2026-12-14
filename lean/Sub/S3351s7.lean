import Mathlib
import Audit.A3351
import Audit.A3351s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3351s7

theorem solution : Audit.A3351.claim_7 ↔ Audit.A3351s7.claim_1 := by
  constructor
  · intro h
    exact absurd h Audit.A3351.refute_claim_7
  · intro h
    exfalso
    unfold Audit.A3351s7.claim_1 at h
    have h5 := congrFun h.1 ⟨5, by norm_num⟩
    have hne : Audit.A3351s7.seq1 ⟨5, by norm_num⟩ ≠ Audit.A3351s7.genSeq 1 ⟨5, by norm_num⟩ := by
      decide
    exact hne h5

end Sub.S3351s7
