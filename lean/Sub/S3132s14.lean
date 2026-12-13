import Mathlib
import Audit.A3132
import Audit.A3132s14

set_option autoImplicit false

namespace Sub.S3132s14

theorem solution : Audit.A3132.claim_14 ↔ Audit.A3132s14.claim_1 := by
  constructor
  · intro h n t ht
    obtain ⟨h1, h2, h3⟩ := h n ⟨t, ht⟩
    refine ⟨?_, ?_, ?_⟩
    · have hv := congrArg Subtype.val h1
      simpa [Audit.A3132.colorC1, Audit.A3132s14.C1] using hv
    · have hv := congrArg Subtype.val h2
      simpa [Audit.A3132.colorC2, Audit.A3132s14.C2] using hv
    · have hv := congrArg Subtype.val h3
      simpa [Audit.A3132.colorC1, Audit.A3132.colorC2, Audit.A3132s14.C1, Audit.A3132s14.C2] using hv
  · intro h n t
    obtain ⟨h1, h2, h3⟩ := h n t.1 t.2
    refine ⟨?_, ?_, ?_⟩
    · apply Subtype.ext
      simpa [Audit.A3132.colorC1, Audit.A3132s14.C1] using h1
    · apply Subtype.ext
      simpa [Audit.A3132.colorC2, Audit.A3132s14.C2] using h2
    · apply Subtype.ext
      simpa [Audit.A3132.colorC1, Audit.A3132.colorC2, Audit.A3132s14.C1, Audit.A3132s14.C2] using h3

end Sub.S3132s14
