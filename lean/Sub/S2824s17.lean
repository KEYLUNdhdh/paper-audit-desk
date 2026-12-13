import Mathlib
import Audit.A2824
import Audit.A2824s17

set_option autoImplicit false

namespace Sub.S2824s17

theorem solution : Audit.A2824.claim_17 ↔ Audit.A2824s17.claim_1 := by
  constructor
  · intro _ α d f x y hf he z hz
    have hdelta : ∀ a b : α, d.dist a b ≤ f a + f b := hf.1
    have hlip : ∀ a b : α, |f a - f b| ≤ d.dist a b := hf.2
    have he' : f x + f y = d.dist x y := he
    have hz' : d.dist x y + d.dist y z = d.dist x z := hz
    have h1 := hdelta x z
    have h2 := hlip y z
    rw [abs_le] at h2
    have hfz : f z = f y + d.dist y z := by linarith
    refine ⟨?_, hfz⟩
    show f x + f z = d.dist x z
    linarith
  · intro _ X _ f x y hf he z hz
    have he' : f x + f y = dist x y := by simpa [Audit.A2824.edgeSet] using he
    have hz' : dist x y + dist y z = dist x z := hz
    have h1 := hf.1 x z
    have h2 := hf.2.dist_le_mul y z
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h2
    rw [abs_le] at h2
    have hfz : f z = f y + dist y z := by linarith
    constructor
    · simpa [Audit.A2824.edgeSet] using (show f x + f z = dist x z by linarith)
    · exact hfz

end Sub.S2824s17
