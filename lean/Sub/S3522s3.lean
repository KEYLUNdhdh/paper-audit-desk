import Mathlib
import Audit.A3522
import Audit.A3522s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3522s3

theorem solution : Audit.A3522.claim_3 ↔ Audit.A3522s3.claim_1 := by
  constructor
  · intro h a h0 h1
    obtain ⟨Δ, hΔ⟩ := h a h0 h1
    refine ⟨Δ, ?_⟩
    intro d N v hv1 hv2
    exact hΔ d N v ⟨fun i => hv1 i, fun i j hij => (abs_eq h0.le).mpr (hv2 i j hij)⟩
  · intro h a h0 h1
    obtain ⟨Δ, hΔ⟩ := h a h0 h1
    refine ⟨Δ, ?_⟩
    intro d N v hv
    exact hΔ d N v (fun i => hv.1 i) (fun i j hij => (abs_eq h0.le).mp (hv.2 i j hij))

end Sub.S3522s3
