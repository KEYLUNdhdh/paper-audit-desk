import Mathlib
import Audit.A2660
import Audit.A2660s5

set_option autoImplicit false

namespace Sub.S2660s5

theorem solution : Audit.A2660.claim_5 ↔ Audit.A2660s5.claim_1 := by
  have hA : ¬ Audit.A2660.claim_5 := by
    intro h
    have h52 := h 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [Nat.choose] at h52
  have hB : ¬ Audit.A2660s5.claim_1 := by
    intro h
    obtain ⟨_, h2⟩ := h
    have h52 := h2 5 2 (by norm_num) (by norm_num)
    unfold Audit.A2660s5.maxTerm at h52
    norm_num [Nat.choose] at h52
  exact iff_of_false hA hB

end Sub.S2660s5
