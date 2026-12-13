import Mathlib
import Audit.A2924
import Audit.A2924s6

set_option autoImplicit false

namespace Sub.S2924s6

theorem solution : Audit.A2924.claim_6 ↔ Audit.A2924s6.claim_1 := by
  constructor
  · intro h
    exfalso
    exact Audit.A2924.refute_claim_6 h
  · intro h
    exfalso
    have hf := h (fun x => -x) 1 2 (fun a b hxy => neg_le_neg hxy) (by norm_num)
    have hs : Finset.Icc (1 : ℤ) 2 = {1, 2} := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [hs, intervalIntegral.integral_neg, integral_id] at hf
    norm_num at hf

end Sub.S2924s6
