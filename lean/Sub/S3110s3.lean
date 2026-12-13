import Mathlib
import Audit.A3110
import Audit.A3110s3

set_option autoImplicit false

namespace Sub.S3110s3

theorem solution : Audit.A3110.claim_3 ↔ Audit.A3110s3.claim_1 := by
  constructor
  · intro h
    intro n p e hp hpos hmon
    obtain ⟨S, hS⟩ := h p n e hp hpos hmon
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro A B hA hB
      exact (hS (A + B)).mp (add_mem ((hS A).mpr hA) ((hS B).mpr hB))
    · intro A B hA hB
      exact (hS (A * B)).mp (mul_mem ((hS A).mpr hA) ((hS B).mpr hB))
    · exact (hS 0).mp (zero_mem S)
    · exact (hS 1).mp (one_mem S)
    · intro A hA
      exact (hS (-A)).mp (neg_mem ((hS A).mpr hA))
  · intro h
    intro p n e hp hpos hmon
    exact ⟨Audit.A3110.rpRing p e hmon, fun A => Iff.rfl⟩

end Sub.S3110s3
