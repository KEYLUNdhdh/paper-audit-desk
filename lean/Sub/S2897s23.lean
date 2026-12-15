import Mathlib
import Audit.A2897
import Audit.A2897s23

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2897s23

theorem solution : Audit.A2897.claim_23 ↔ Audit.A2897s23.claim_1 := by
  constructor
  · intro _
    intro n hn V instF hcardV A Amin y din hzero hdin hA hEq
    have h1 : ((n : ℚ) - 1) * ((n : ℚ) / 2 - 1) - (n : ℚ) / 2 + 1 ≤ (Amin.ncard : ℚ) := by
      nlinarith
    have h2 : ((n : ℚ) - 1) * ((n : ℚ) / 2 - 3 / 2) < (Amin.ncard : ℚ) := by
      have hn5 : (5 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      nlinarith
    exact ⟨h1, h2⟩
  · intro _
    intro n A Am dy h1 h2 h3
    rw [h3]
    nlinarith

end Sub.S2897s23
