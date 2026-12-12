import Mathlib
import Audit.A2599
import Audit.A2599s10

set_option autoImplicit false

namespace Sub.S2599s10

open MeasureTheory

theorem solution : Audit.A2599.claim_10 ↔ Audit.A2599s10.claim_1 := by
  constructor
  · intro _ Ω _ μ ρ _ hρ 𝕜 _ A a f g _ _ hae
    refine integral_nonneg_of_ae ?_
    filter_upwards [hae] with s hs
    exact mul_nonneg hs (hρ s)
  · intro _
    exact Audit.A2599.prove_claim_10

end Sub.S2599s10
