import Mathlib
import Audit.A3034
import Audit.A3034s2

set_option autoImplicit false

namespace Sub.S3034s2

theorem solution : Audit.A3034.claim_2 ↔ Audit.A3034s2.claim_1 := by
  constructor
  · intro _ α β hαβ
    obtain ⟨-, -, h3, h4⟩ := Audit.A3034.prove_claim_2 α β hαβ.1 hαβ.2
    exact ⟨by simpa [Audit.A3034.bkernel, Complex.betaIntegral] using h3,
      by simpa [Complex.betaIntegral] using h4⟩
  · intro _
    exact Audit.A3034.prove_claim_2

end Sub.S3034s2
