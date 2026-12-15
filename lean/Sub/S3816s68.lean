import Mathlib
import Audit.A3816
import Audit.A3816s68

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3816s68

theorem solution : Audit.A3816.claim_68 ↔ Audit.A3816s68.claim_1 := by
  apply iff_of_false
  · intro h
    have h2 := (h 2 (fun _ _ => (1 : ℝ)) (fun _ _ => rfl)).2.1
      (0 : Fin 2) 1 0 1
    have e1 : Audit.A3816.hlPrintedQuarticTensor (fun _ _ => (1 : ℝ))
        (0 : Fin 2) 1 0 1 = 1 := by
      unfold Audit.A3816.hlPrintedQuarticTensor
      rw [if_pos ⟨rfl, rfl⟩]
    have e2 : Audit.A3816.hlPrintedQuarticTensor (fun _ _ => (1 : ℝ))
        (0 : Fin 2) 0 1 1 = 0 := by
      unfold Audit.A3816.hlPrintedQuarticTensor
      rw [if_neg]
      intro hc
      exact absurd hc.1 (by decide)
    rw [e1, e2] at h2
    exact one_ne_zero h2
  · intro h
    obtain ⟨_, hsym, _⟩ := h 2 (fun _ _ => (1 : ℝ)) (fun _ _ => rfl)
    have h3 := (hsym (0 : Fin 2) 1 0 1).2.1
    have e1 : Audit.A3816s68.tensorOf (fun _ _ => (1 : ℝ))
        (0 : Fin 2) 1 0 1 = 1 := by
      unfold Audit.A3816s68.tensorOf
      rw [if_pos ⟨rfl, rfl⟩]
    have e2 : Audit.A3816s68.tensorOf (fun _ _ => (1 : ℝ))
        (0 : Fin 2) 0 1 1 = 0 := by
      unfold Audit.A3816s68.tensorOf
      rw [if_neg]
      intro hc
      exact absurd hc.1 (by decide)
    rw [e1, e2] at h3
    exact one_ne_zero h3

end Sub.S3816s68
