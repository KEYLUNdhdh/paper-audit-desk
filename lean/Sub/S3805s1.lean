import Mathlib
import Audit.A3805
import Audit.A3805s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3805s1

theorem solution : Audit.A3805.claim_1 ↔ Audit.A3805s1.claim_1 := by
  have hiter : ∀ g : ℝ → ℝ, deriv^[2] g = deriv (deriv g) := by
    intro g
    funext y
    simp [Function.iterate_succ_apply]
  constructor
  · intro h lam hlam x hx
    obtain ⟨h1, h2⟩ := h lam x hlam hx
    rw [hiter] at h1
    simp only [Audit.A3805.compK, Audit.A3805.logK2] at h1 h2
    exact ⟨h1, h2⟩
  · intro h p x hp hx
    obtain ⟨h1, h2⟩ := h p hp x hx
    rw [hiter]
    simp only [Audit.A3805.compK, Audit.A3805.logK2]
    exact ⟨h1, h2⟩

end Sub.S3805s1
