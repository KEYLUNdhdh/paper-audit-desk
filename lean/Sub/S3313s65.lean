import Mathlib
import Audit.A3313
import Audit.A3313s65

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3313s65

theorem solution : Audit.A3313.claim_65 ↔ Audit.A3313s65.claim_1 := by
  have h65 : ¬ Audit.A3313.claim_65 := by
    intro h
    have hg : ∀ i : Unit, Audit.A3313.sgGraph (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
      intro i
      refine ⟨fun j => by simp, fun j l => by simp, fun j l => by simp [Audit.A3313.sgEntry]⟩
    have hr : ∀ i : Unit, Audit.A3313.sgRegular (0 : Matrix (Fin 1) (Fin 1) ℝ) ((fun _ => 0) i) := by
      intro i j
      simp [Audit.A3313.sgRegular, Audit.A3313.sgDeg]
    have h2 := h Unit (fun _ => Fin 1) (fun _ => 0) (fun _ => 0) hg hr
    have h3 := h2.1
    simp [Audit.A3313.sgSize, Audit.A3313.sgDeg, Audit.A3313.sgCP] at h3
  have h1 : ¬ Audit.A3313s65.claim_1 := by
    intro h
    have h2 := h ⟨0, 1, 0, 0, -2⟩ (by norm_num)
    norm_num at h2
  exact iff_of_false h65 h1

end Sub.S3313s65
