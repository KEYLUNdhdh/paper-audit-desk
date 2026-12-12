import Mathlib
import Audit.A2670
import Audit.A2670s6

set_option autoImplicit false

namespace Sub.S2670s6

theorem solution : Audit.A2670.claim_6 ↔ Audit.A2670s6.claim_1 := by
  constructor
  · intro _
    intro E _ _ k Ys Xseq Sseq Gseq Mseq β μ hμ hβ
    have hdpos : 0 < μ + 2 * β := by linarith
    have hdne : μ + 2 * β ≠ 0 := ne_of_gt hdpos
    have hapos : 0 < β + μ / 2 := by linarith
    have hIdGen : ∀ Γ Dd N : E, Audit.A2670s6.objN β μ Γ Dd N = Audit.A2670s6.completedObj β μ Γ Dd N + Audit.A2670s6.constTerm β μ Γ Dd := by
      intro Γ Dd N
      have e1 : ‖Dd - N‖ ^ 2 = ‖Dd‖ ^ 2 - 2 * @inner ℝ E _ Dd N + ‖N‖ ^ 2 := norm_sub_sq_real Dd N
      have e2 : ‖N - Audit.A2670s6.centerPoint β μ Dd Γ‖ ^ 2 = ‖N‖ ^ 2 - 2 * @inner ℝ E _ N (Audit.A2670s6.centerPoint β μ Dd Γ) + ‖Audit.A2670s6.centerPoint β μ Dd Γ‖ ^ 2 := norm_sub_sq_real N _
      have e3 : @inner ℝ E _ Γ (Dd - N) = @inner ℝ E _ Γ Dd - @inner ℝ E _ Γ N := inner_sub_right Γ Dd N
      have hsmul : @inner ℝ E _ N (Audit.A2670s6.centerPoint β μ Dd Γ) = (μ + 2 * β)⁻¹ * (μ * @inner ℝ E _ N Dd + @inner ℝ E _ N Γ) := by
        have esmul : ∀ (a : ℝ) (x y : E), @inner ℝ E _ x (a • y) = a * @inner ℝ E _ x y := by
          intro a x y
          simp [inner_smul_right]
        unfold Audit.A2670s6.centerPoint
        rw [esmul, inner_add_right, esmul]
      have ec : (μ + 2 * β) * @inner ℝ E _ N (Audit.A2670s6.centerPoint β μ Dd Γ) = μ * @inner ℝ E _ Dd N + @inner ℝ E _ Γ N := by
        rw [hsmul, ← mul_assoc, mul_inv_cancel₀ hdne, one_mul, real_inner_comm N Dd, real_inner_comm N Γ]
      unfold Audit.A2670s6.objN Audit.A2670s6.completedObj Audit.A2670s6.constTerm
      linear_combination (μ / 2) * e1 - (β + μ / 2) * e2 + e3 + ec
    have hcomp_nonneg : ∀ Γ Dd N : E, 0 ≤ Audit.A2670s6.completedObj β μ Γ Dd N := by
      intro Γ Dd N
      unfold Audit.A2670s6.completedObj
      exact mul_nonneg (le_of_lt hapos) (pow_nonneg (norm_nonneg _) 2)
    have hcomp_center : ∀ Γ Dd : E, Audit.A2670s6.completedObj β μ Γ Dd (Audit.A2670s6.centerPoint β μ Dd Γ) = 0 := by
      intro Γ Dd
      unfold Audit.A2670s6.completedObj
      simp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro N
      exact hIdGen _ _ N
    · intro N
      constructor
      · intro h Np
        have hh := h Np
        have e1 := hIdGen (Gseq k) (Ys - Xseq (k + 1) - Sseq (k + 1)) N
        have e2 := hIdGen (Gseq k) (Ys - Xseq (k + 1) - Sseq (k + 1)) Np
        linarith
      · intro h Np
        have hh := h Np
        have e1 := hIdGen (Gseq k) (Ys - Xseq (k + 1) - Sseq (k + 1)) N
        have e2 := hIdGen (Gseq k) (Ys - Xseq (k + 1) - Sseq (k + 1)) Np
        linarith
    · intro Np
      have e1 := hIdGen (Gseq k) (Ys - Xseq (k + 1) - Sseq (k + 1)) (Audit.A2670s6.centerPoint β μ (Ys - Xseq (k + 1) - Sseq (k + 1)) (Gseq k))
      have e2 := hIdGen (Gseq k) (Ys - Xseq (k + 1) - Sseq (k + 1)) Np
      have hc0 := hcomp_center (Gseq k) (Ys - Xseq (k + 1) - Sseq (k + 1))
      have hnn := hcomp_nonneg (Gseq k) (Ys - Xseq (k + 1) - Sseq (k + 1)) Np
      linarith
    · intro N hmin
      have hh := hmin (Audit.A2670s6.centerPoint β μ (Ys - Xseq (k + 1) - Sseq (k + 1)) (Gseq k))
      have e1 := hIdGen (Gseq k) (Ys - Xseq (k + 1) - Sseq (k + 1)) N
      have e2 := hIdGen (Gseq k) (Ys - Xseq (k + 1) - Sseq (k + 1)) (Audit.A2670s6.centerPoint β μ (Ys - Xseq (k + 1) - Sseq (k + 1)) (Gseq k))
      have hc0 := hcomp_center (Gseq k) (Ys - Xseq (k + 1) - Sseq (k + 1))
      have hnn := hcomp_nonneg (Gseq k) (Ys - Xseq (k + 1) - Sseq (k + 1)) N
      have hzero : Audit.A2670s6.completedObj β μ (Gseq k) (Ys - Xseq (k + 1) - Sseq (k + 1)) N = 0 := by linarith
      unfold Audit.A2670s6.completedObj at hzero
      have hnorm0 : ‖N - Audit.A2670s6.centerPoint β μ (Ys - Xseq (k + 1) - Sseq (k + 1)) (Gseq k)‖ ^ 2 = 0 := (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hapos)
      have hn0 : ‖N - Audit.A2670s6.centerPoint β μ (Ys - Xseq (k + 1) - Sseq (k + 1)) (Gseq k)‖ = 0 := (pow_eq_zero_iff (show (2 : ℕ) ≠ 0 by norm_num)).mp hnorm0
      have hsub : N - Audit.A2670s6.centerPoint β μ (Ys - Xseq (k + 1) - Sseq (k + 1)) (Gseq k) = 0 := norm_eq_zero.mp hn0
      exact sub_eq_zero.mp hsub
    · exact ⟨Audit.A2670s6.centerPoint β μ (Ys - Xseq (k + 1) - Sseq (k + 1)) (Mseq k), rfl⟩
  · intro _
    exact Audit.A2670.prove_claim_6

end Sub.S2670s6
