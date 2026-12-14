import Mathlib
import Audit.A3526
import Audit.A3526s29

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3526s29

theorem solution : Audit.A3526.claim_29 ↔ Audit.A3526s29.claim_1 := by
  constructor
  · intro h a b k₁ k₂ ha hb hk₁ hk₂
    have ⟨heq, hle⟩ := h a b k₁ k₂ ha hb hk₁ hk₂
    exact ⟨heq, by linarith⟩
  · intro h a b k₁ k₂ ha hb hk₁ hk₂
    have ⟨heq, hle⟩ := h a b k₁ k₂ ha hb hk₁ hk₂
    exact ⟨heq, by linarith⟩

end Sub.S3526s29
