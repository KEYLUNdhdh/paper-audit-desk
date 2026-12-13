import Mathlib
import Audit.A2905
import Audit.A2905s3

set_option autoImplicit false

namespace Sub.S2905s3

theorem solution : Audit.A2905.claim_3 ↔ Audit.A2905s3.claim_1 := by
  constructor
  · intro h
    exact (Audit.A2905.refute_claim_3 h).elim
  · intro h
    exfalso
    have hdiff : ∀ w : ℂ, ‖w - (0 : ℂ)‖ ≤ (1 : ℝ) → DifferentiableAt ℂ (fun _ => Complex.I) w := by
      intro w _
      exact differentiableAt_const Complex.I
    have hroot : ∀ k : Fin 0, (fun _ => Complex.I) ((fun k => (0 : ℂ)) k) = 0 ∧ ‖(fun k => (0 : ℂ)) k - (0 : ℂ)‖ < (1 : ℝ) ∧ (fun k => (0 : ℝ)) k = ‖(fun k => (0 : ℂ)) k - (0 : ℂ)‖ := by
      intro k
      exact absurd k.isLt (Nat.not_lt_zero _)
    have honly : ∀ w : ℂ, ‖w - (0 : ℂ)‖ < (1 : ℝ) → (fun _ => Complex.I) w = 0 → ∃ k : Fin 0, w = (fun k => (0 : ℂ)) k := by
      intro w _ hf0
      exact (Complex.I_ne_zero hf0).elim
    have h1 := h (fun _ => Complex.I) 0 1 0 (fun k => (0 : ℂ)) (fun k => (0 : ℝ)) hdiff Complex.I_ne_zero hroot honly
    have hlogI : Complex.log Complex.I = (Real.pi / 2 : ℝ) * Complex.I := by
      rw [Complex.log_I]
      push_cast
      ring
    have hint : (∫ φ : ℝ in (0 : ℝ)..(2 * Real.pi),
        Complex.log ((fun _ => Complex.I) (0 + ((1 : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))))) =
      (2 * Real.pi) * ((Real.pi / 2 : ℝ) * Complex.I) := by
      rw [intervalIntegral.integral_const]
      simp [hlogI]
    rw [hint] at h1
    simp at h1

end Sub.S2905s3
