import Mathlib
import Audit.A3770
import Audit.A3770s33

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3770s33

theorem solution : Audit.A3770.claim_33 ↔ Audit.A3770s33.claim_1 := by
  apply iff_of_false
  · intro h
    have h2 := h (Fin 5)
      (SimpleGraph.fromRel
        (fun a b : Fin 5 =>
          (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3)))
      (by decide) (0 : Fin 5) 1 (le_refl 1)
      (by
        constructor
        · decide
        · intro v hv
          fin_cases v
          · exact absurd rfl hv
          · decide
          · decide
          · decide
          · decide)
    norm_num [Fintype.card_fin] at h2
  · intro h
    have h2 := h 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at h2

end Sub.S3770s33
