import Mathlib
import Audit.A2580
import Audit.A2580s13

set_option autoImplicit false

namespace Sub.S2580s13

theorem solution : Audit.A2580.claim_13 ↔ Audit.A2580s13.claim_1 := by
  constructor
  · intro h13 d q A lam hd hq hA hroots z hz
    have hCirc : Audit.A2580.closedCircular A := by
      rcases hA with ⟨c, r, hr, hAeq⟩ | ⟨c, u, hu, hAeq⟩
      · refine Or.inl ⟨c, r, hr, ?_⟩
        rw [hAeq]
        ext w
        simp [Metric.mem_closedBall, dist_eq_norm]
      · refine Or.inr (Or.inl ⟨u, (u * c).re, hu, ?_⟩)
        rw [hAeq]
        ext w
        simp only [Set.mem_setOf_eq]
        have e : (u * (w - c)).re = (u * w).re - (u * c).re := by
          rw [mul_sub, Complex.sub_re]
        rw [e]
        exact sub_nonpos
    have hConvA : Convex ℝ A := by
      rcases hA with ⟨c, r, hr, hAeq⟩ | ⟨c, u, hu, hAeq⟩
      · rw [hAeq]
        intro x hx y hy p qq hp hq hpq
        rw [Metric.mem_closedBall, dist_eq_norm] at hx hy ⊢
        have hc : p • c + qq • c = c := by
          rw [← add_smul, hpq, one_smul]
        have eq : p • x + qq • y - c = p • (x - c) + qq • (y - c) := by
          conv_lhs => rw [← hc]
          rw [smul_sub, smul_sub]
          abel
        calc
          ‖p • x + qq • y - c‖ = ‖p • (x - c) + qq • (y - c)‖ := by rw [eq]
          _ ≤ ‖p • (x - c)‖ + ‖qq • (y - c)‖ := norm_add_le _ _
          _ = p * ‖x - c‖ + qq * ‖y - c‖ := by
                simp [norm_smul, abs_of_nonneg hp, abs_of_nonneg hq]
          _ ≤ p * r + qq * r :=
                add_le_add (mul_le_mul_of_nonneg_left hx hp) (mul_le_mul_of_nonneg_left hy hq)
          _ = r := by rw [← add_mul, hpq, one_mul]
      · rw [hAeq]
        intro x hx y hy p qq hp hq hpq
        simp only [Set.mem_setOf_eq] at hx hy ⊢
        have habc : (p : ℂ) + (qq : ℂ) = 1 := by exact_mod_cast hpq
        have eq : u * (p • x + qq • y - c) =
            (p : ℂ) * (u * (x - c)) + (qq : ℂ) * (u * (y - c)) := by
          simp only [Complex.real_smul]
          linear_combination u * c * habc
        rw [eq]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero]
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hp hx)
          (mul_nonpos_of_nonneg_of_nonpos hq hy)
    have hz0 : q.eval z - lam * q.derivative.eval z = 0 := by
      simpa using hz
    have hzHull : z ∈ convexHull ℝ {w : ℂ | ∃ a ∈ A, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
        w = a + (t : ℂ) * q.natDegree * lam} :=
      h13 q A hq hCirc hroots lam z hz0
    have hSweep : Convex ℝ (Audit.A2580s13.SweptRegion A d lam) := by
      intro x hx y hy p qq hp hq hpq
      unfold Audit.A2580s13.SweptRegion at hx hy ⊢
      obtain ⟨ax, hax, tx, htx0, htx1, hxeq⟩ := hx
      obtain ⟨ay, hay, ty, hty0, hty1, hyeq⟩ := hy
      refine ⟨p • ax + qq • ay, hConvA hax hay hp hq hpq, p * tx + qq * ty, ?_, ?_, ?_⟩
      · exact add_nonneg (mul_nonneg hp htx0) (mul_nonneg hq hty0)
      · calc
          p * tx + qq * ty ≤ p * 1 + qq * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left htx1 hp) (mul_le_mul_of_nonneg_left hty1 hq)
          _ = 1 := by simp [hpq]
      · rw [hxeq, hyeq]
        simp only [Complex.real_smul]
        push_cast
        ring
    have hsub : {w : ℂ | ∃ a ∈ A, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
        w = a + (t : ℂ) * q.natDegree * lam} ⊆ Audit.A2580s13.SweptRegion A d lam := by
      intro w hw
      obtain ⟨a, ha, t, ht0, ht1, rfl⟩ := hw
      unfold Audit.A2580s13.SweptRegion
      exact ⟨a, ha, t, ht0, ht1, by rw [hd]; ring⟩
    exact convexHull_min hsub hSweep hzHull
  · intro _
    exact Audit.A2580.prove_claim_13

end Sub.S2580s13
