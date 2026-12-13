import Mathlib
import Audit.A2887
import Audit.A2887s8

set_option autoImplicit false

namespace Sub.S2887s8

theorem solution : Audit.A2887.claim_8 ↔ Audit.A2887s8.claim_1 := by
  have h2 : ¬ Audit.A2887s8.claim_1 := by
    intro h
    have hspec := h 1 0 (fun _ => 0) (fun i j _ => le_refl 0) (by simp) ℂ 0 0 1
    simp at hspec
  exact iff_of_false Audit.A2887.refute_claim_8 h2

end Sub.S2887s8
