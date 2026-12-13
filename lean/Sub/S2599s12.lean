import Mathlib
import Audit.A2599
import Audit.A2599s12

set_option autoImplicit false

namespace Sub.S2599s12

theorem solution : Audit.A2599.claim_12 ↔ Audit.A2599s12.claim_1 := by
  constructor
  · intro _
    unfold Audit.A2599s12.claim_1
    intro Ω _ μ ρ _ hρ f g a A _ _ _
    constructor
    · intro hb
      apply MeasureTheory.integral_nonneg_of_ae
      filter_upwards [hb] with s hs
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hs.1)) (hρ s)
    · intro hb
      apply MeasureTheory.integral_nonneg_of_ae
      filter_upwards [hb] with s hs
      exact mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hs.1)
  · intro _
    exact Audit.A2599.prove_claim_12

end Sub.S2599s12
