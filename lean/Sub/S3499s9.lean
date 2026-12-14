import Mathlib
import Audit.A3499
import Audit.A3499s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3499s9

theorem solution : Audit.A3499.claim_9 ↔ Audit.A3499s9.claim_1 := by
  constructor
  · intro h
    have h46 := h 46 (by decide)
    omega
  · intro h
    have hc := h { file := Audit.A3499s9.TableFile.cereNoNs, uncompressedSize := 409, dictionarySize := 33, parseSize := 77, reportedPercentage := 27 } (by simp [Audit.A3499s9.table3])
    exact absurd hc.1 (by decide)

end Sub.S3499s9
