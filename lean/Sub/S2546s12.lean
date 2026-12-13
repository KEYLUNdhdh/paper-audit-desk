import Mathlib
import Audit.A2546
import Audit.A2546s12

set_option autoImplicit false

namespace Sub.S2546s12

theorem solution : Audit.A2546.claim_12 ↔ Audit.A2546s12.claim_1 := by
  unfold Audit.A2546.claim_12 Audit.A2546s12.claim_1
  constructor
  · rintro ⟨D, hD⟩
    refine ⟨D, ?_⟩
    intro m k hk hm hle
    subst hm
    exact hD k hk hle
  · rintro ⟨D, hD⟩
    refine ⟨D, ?_⟩
    intro k hk m d hle
    exact hD (4 * k) k hk rfl hle

end Sub.S2546s12
