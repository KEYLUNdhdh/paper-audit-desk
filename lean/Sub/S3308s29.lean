import Mathlib
import Audit.A3308
import Audit.A3308s29

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3308s29

theorem solution : Audit.A3308.claim_29 ↔ Audit.A3308s29.claim_1 := by
  constructor
  · intro h
    exfalso
    have h2 := h 1 1 (fun _ _ => (1 : ℝ))
      (by intro i j; exact zero_lt_one) 0 2 (le_refl 2)
    obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp h2) 1
    have h0 := hN N (le_refl N)
    norm_num [Audit.A3308.printedAsymTwo, Audit.A3308.repeatProduct,
      Audit.A3308.rowMass, Audit.A3308.colMass, Audit.A3308.totalMass] at h0
  · intro h
    exfalso
    have h2 := h 0 0 (fun _ _ => (1 : ℝ)) (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) 0 0
      (by intro i hi; exact absurd hi (Nat.not_lt_zero i))
      (by intro i hi; exact absurd hi (Nat.not_lt_zero i))
      (by intro j hj; exact absurd hj (Nat.not_lt_zero j))
    obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp h2) 1
    have h0 := hN N (le_refl N)
    norm_num at h0

end Sub.S3308s29
