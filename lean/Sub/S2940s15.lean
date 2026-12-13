import Mathlib
import Audit.A2940
import Audit.A2940s15

set_option autoImplicit false

namespace Sub.S2940s15

theorem solution : Audit.A2940.claim_15 ↔ Audit.A2940s15.claim_1 := by
  have h15 : ¬ Audit.A2940.claim_15 := Audit.A2940.refute_claim_15
  have h1 : ¬ Audit.A2940s15.claim_1 := by
    intro h
    have hb1 : Audit.A2940s15.numOnes (fun k => decide (k = 2)) 1 = 0 := by decide
    have key := h 2 (fun k => decide (k = 2)) (fun k => decide (k = 1))
      (fun i j => decide (j ≤ Audit.A2940s15.numOnes (fun k => decide (k = 2)) i))
      (by intro i j _ _; simp)
      (by decide)
      (by
        intro i hi0 hin ha
        have hi : i = 1 := by omega
        subst hi
        simp at ha)
      1 (by norm_num) (by norm_num)
    simp [hb1] at key
  exact ⟨fun x => (h15 x).elim, fun x => (h1 x).elim⟩

end Sub.S2940s15
