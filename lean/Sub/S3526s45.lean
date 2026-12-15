import Mathlib
import Audit.A3526
import Audit.A3526s45

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3526s45

theorem solution : Audit.A3526.claim_45 ↔ Audit.A3526s45.claim_1 := by
  constructor
  · intro _ n k s _
    exact ⟨rfl, rfl⟩
  · intro _ n k s _ _ _
    have key : ∀ F : Finset (Finset ℕ), Audit.A3526.minDeg n 0 F = F.card := by
      intro F
      simp [Audit.A3526.minDeg, Audit.A3526.kSubsets]
    constructor
    · unfold Audit.A3526.diracMax Audit.A3526.emcMax
      exact Finset.sup_congr rfl (fun F _ => key F)
    · unfold Audit.A3526.diracFracMax Audit.A3526.emcFracMax
        Audit.A3526.diracFracMaxR Audit.A3526.emcFracMaxR
      exact Finset.sup_congr rfl (fun F _ => key F)

end Sub.S3526s45
