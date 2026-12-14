import Mathlib
import Audit.A3506
import Audit.A3506s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3506s9

theorem solution : Audit.A3506.claim_9 ↔ Audit.A3506s9.claim_1 := by
  constructor
  · intro h
    intro k l n hk hl hn V _ _ T _ hcard htree hleaves m f hpaths hdisj hpremise
    let d : ℝ := (k : ℝ) + 1
    let C : ℝ := (2 * (l : ℝ) - 2) * ((k : ℝ) + 1)
    have hd : 0 < d := by
      dsimp [d]
      positivity
    have hpre : (n : ℝ) - (m : ℝ) * d < C := by
      simpa [d, C] using hpremise
    have hlt : (n : ℝ) - C < (m : ℝ) * d := by
      linarith
    have hdiv : ((n : ℝ) - C) / d < (m : ℝ) := (div_lt_iff₀ hd).2 hlt
    simpa [d, C] using hdiv.le
  · intro h
    intro k n m U V hinj hdisj hpremise
    let d : ℝ := (k : ℝ) + 1
    have hd : 0 < d := by
      dsimp [d]
      positivity
    have hpre : (n : ℝ) - (U : ℝ) ≤ (m : ℝ) * d := by
      simpa [d] using hpremise
    have hdiv : ((n : ℝ) - (U : ℝ)) / d ≤ (m : ℝ) :=
      (div_le_iff₀ hd).2 hpre
    simpa [d] using hdiv

end Sub.S3506s9
