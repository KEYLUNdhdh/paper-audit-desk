import Mathlib
import Audit.A3081
import Audit.A3081s21

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3081s21

theorem solution : Audit.A3081.claim_21 ↔ Audit.A3081s21.claim_1 := by
  constructor
  · intro h
    exfalso
    have h7 := h 7 (by decide)
    have hmem : ({1, 4, 6} : Finset ℕ) ∈
        (Audit.A3081.modelK 7).image (Audit.A3081.hmMap 3) := by
      rw [Finset.mem_image]
      exact ⟨{2, 3, 5}, by decide, by decide⟩
    rw [h7] at hmem
    exact (by decide : ({1, 4, 6} : Finset ℕ) ∉ Audit.A3081.modelK 7) hmem
  · intro h
    exfalso
    have h1 := h 7 3 (by decide) (by decide) 1 (by decide) 2 (by decide)
    have hiff : (1 : ℕ) ∈ Finset.Icc 1 3 ↔ (2 : ℕ) ∈ Finset.Icc 1 3 := by decide
    have hshift := (h1.1 hiff).2
    have hmem : ({2, 3, 5} : Finset ℕ) ∈
        Audit.A3081s21.shiftFam 1 2 (Audit.A3081s21.hFam 7 3) := by
      rw [Audit.A3081s21.shiftFam, Finset.mem_image]
      exact ⟨{1, 3, 5}, by decide, by decide⟩
    rw [hshift] at hmem
    exact (by decide :
      ({2, 3, 5} : Finset ℕ) ∉ Audit.A3081s21.hFam 7 3) hmem

end Sub.S3081s21
