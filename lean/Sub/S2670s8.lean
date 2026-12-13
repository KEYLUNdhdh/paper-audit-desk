import Mathlib
import Audit.A2670
import Audit.A2670s8

set_option autoImplicit false

namespace Sub.S2670s8

theorem solution : Audit.A2670.claim_8 ↔ Audit.A2670s8.claim_1 := by
  have hA : ¬ Audit.A2670.claim_8 := Audit.A2670.refute_claim_8
  have hB : ¬ Audit.A2670s8.claim_1 := by
    intro h
    have hinst := h 1 1 1 (fun _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) 1 1 0 (by norm_num) (by norm_num) (by norm_num)
    have hpt := congrFun hinst ((0 : Fin 1), (0 : Fin 1), (0 : Fin 1))
    norm_num [Audit.A2670s8.softTensor3, Audit.A2670s8.softScalar] at hpt
  exact ⟨fun hh => (hA hh).elim, fun hh => (hB hh).elim⟩

end Sub.S2670s8
