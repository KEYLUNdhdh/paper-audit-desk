import Mathlib
import Audit.A3770
import Audit.A3770s31

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3770s31

theorem solution : Audit.A3770.claim_31 ↔ Audit.A3770s31.claim_1 := by
  constructor
  · intro h
    exfalso
    have h1 : ∀ v : Fin 5,
        (SimpleGraph.fromRel
          (fun a b : Fin 5 => (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 4))).degree v =
          if v = 0 then 0 else 1 := by
      decide
    have hex : Audit.A3770.exceptional
        (SimpleGraph.fromRel
          (fun a b : Fin 5 => (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 4))) 0 1 (1 - 1) := by
      refine ⟨h1 0, ?_⟩
      intro v hv
      rw [h1 v, if_neg hv]
    have h2 := h (Fin 5)
      (SimpleGraph.fromRel
        (fun a b : Fin 5 => (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 4)))
      (by decide) 0 1 (by norm_num) hex
    simp only [Fintype.card_fin, Nat.cast_ofNat, Nat.cast_one] at h2
    norm_num [Audit.A3770.cLow] at h2
  · intro h
    exfalso
    have h2 := h 4 1 (by norm_num) (by norm_num) (by norm_num)
    norm_num at h2

end Sub.S3770s31
