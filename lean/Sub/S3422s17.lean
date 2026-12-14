import Mathlib
import Audit.A3422
import Audit.A3422s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3422s17

set_option maxHeartbeats 30000 in
theorem solution : Audit.A3422.claim_17 ↔ Audit.A3422s17.claim_1 := by
  first
  | rfl
  | exact Iff.rfl
  | (dsimp only [Audit.A3422.claim_17, Audit.A3422s17.claim_1]; rfl)
  | (simp only [Audit.A3422.claim_17, Audit.A3422s17.claim_1]; first | rfl | tauto)
  | (dsimp only [Audit.A3422.claim_17, Audit.A3422s17.claim_1, Audit.A3422.tupleType, Audit.A3422.IsCanonicalOn, Audit.A3422.IsCanonical, Audit.A3422.IsClosedMonoid, Audit.A3422.closedMonoidGen, Audit.A3422.AutSet, Audit.A3422s17.CanonicalFun, Audit.A3422s17.GeneratesOver]; rfl)
  | (simp only [Audit.A3422.claim_17, Audit.A3422s17.claim_1, Audit.A3422.tupleType, Audit.A3422.IsCanonicalOn, Audit.A3422.IsCanonical, Audit.A3422.IsClosedMonoid, Audit.A3422.closedMonoidGen, Audit.A3422.AutSet, Audit.A3422s17.CanonicalFun, Audit.A3422s17.GeneratesOver]; first | rfl | tauto)
  | (simp [Audit.A3422.claim_17, Audit.A3422s17.claim_1, Audit.A3422.tupleType, Audit.A3422.IsCanonicalOn, Audit.A3422.IsCanonical, Audit.A3422.IsClosedMonoid, Audit.A3422.closedMonoidGen, Audit.A3422.AutSet, Audit.A3422s17.CanonicalFun, Audit.A3422s17.GeneratesOver]; first | rfl | tauto | omega | linarith | norm_num | ring)

end Sub.S3422s17
