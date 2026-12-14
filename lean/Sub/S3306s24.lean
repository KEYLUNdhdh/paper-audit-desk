import Mathlib
import Audit.A3306
import Audit.A3306s24

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3306s24

set_option maxHeartbeats 30000 in
theorem solution : Audit.A3306.claim_24 ↔ Audit.A3306s24.claim_1 := by
  first
  | rfl
  | exact Iff.rfl
  | (dsimp only [Audit.A3306.claim_24, Audit.A3306s24.claim_1]; rfl)
  | (simp only [Audit.A3306.claim_24, Audit.A3306s24.claim_1]; first | rfl | tauto)
  | (dsimp only [Audit.A3306.claim_24, Audit.A3306s24.claim_1, Audit.A3306.D3L, Audit.A3306.omegaL, Audit.A3306s24.sq3, Audit.A3306s24.omegaC]; rfl)
  | (simp only [Audit.A3306.claim_24, Audit.A3306s24.claim_1, Audit.A3306.D3L, Audit.A3306.omegaL, Audit.A3306s24.sq3, Audit.A3306s24.omegaC]; first | rfl | tauto)
  | (simp [Audit.A3306.claim_24, Audit.A3306s24.claim_1, Audit.A3306.D3L, Audit.A3306.omegaL, Audit.A3306s24.sq3, Audit.A3306s24.omegaC]; first | rfl | tauto | omega | linarith | norm_num | ring)

end Sub.S3306s24
