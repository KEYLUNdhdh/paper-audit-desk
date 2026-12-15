import Mathlib
import Audit.A3306
import Audit.A3306s72

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3306s72

theorem solution : Audit.A3306.claim_72 ↔ Audit.A3306s72.claim_1 := by
  have e0 : ∀ x : ℂ, Audit.A3306.deltaPL x 0 = 1 := by
    intro x
    simp only [Audit.A3306.deltaPL]
  have es : ∀ x : ℂ, ∀ k : ℕ, Audit.A3306.deltaPL x (k + 1) =
      (x + 1) * (2 * x + 1) * Audit.A3306.deltaPL (x + 1) k -
        x ^ 2 * Audit.A3306.deltaPL x k := by
    intro x k
    simp only [Audit.A3306.deltaPL]
  have h1 : ∀ x : ℂ, Audit.A3306.deltaPL x 1 = x ^ 2 + 3 * x + 1 := by
    intro x
    show Audit.A3306.deltaPL x (0 + 1) = x ^ 2 + 3 * x + 1
    rw [es, e0, e0]
    ring
  have h2 : ∀ x : ℂ, Audit.A3306.deltaPL x 2 =
      x ^ 4 + 10 * x ^ 3 + 25 * x ^ 2 + 20 * x + 5 := by
    intro x
    show Audit.A3306.deltaPL x (1 + 1) =
      x ^ 4 + 10 * x ^ 3 + 25 * x ^ 2 + 20 * x + 5
    rw [es, h1, h1]
    ring
  have h3 : ∀ x : ℂ, Audit.A3306.deltaPL x 3 =
      x ^ 6 + 21 * x ^ 5 + 140 * x ^ 4 + 385 * x ^ 3 +
        490 * x ^ 2 + 287 * x + 61 := by
    intro x
    show Audit.A3306.deltaPL x (2 + 1) =
      x ^ 6 + 21 * x ^ 5 + 140 * x ^ 4 + 385 * x ^ 3 +
        490 * x ^ 2 + 287 * x + 61
    rw [es, h2, h2]
    ring
  constructor
  · intro _
    unfold Audit.A3306s72.claim_1
    exact ⟨Audit.A3306.deltaPL, e0, es, h1, h2, h3⟩
  · intro _
    unfold Audit.A3306.claim_72
    intro x
    exact ⟨h1 x, h2 x, h3 x⟩

end Sub.S3306s72
