import Mathlib
import Audit.A2678
import Audit.A2678s13

set_option autoImplicit false

namespace Sub.S2678s13

theorem solution : Audit.A2678.claim_13 ↔ Audit.A2678s13.claim_1 := by
  constructor
  · intro hA
    unfold Audit.A2678.claim_13 at hA
    unfold Audit.A2678s13.claim_1
    intro d q A lam hCirc hd hroots z hz
    unfold Audit.A2678s13.IsClosedCircularRegion at hCirc
    obtain ⟨center, radius, hradius, hAeq⟩ := hCirc
    have hAconv : Convex ℝ A := by
      rw [hAeq]
      exact convex_closedBall center radius
    have hSconv : Convex ℝ (Audit.A2678s13.SweptRegion A d lam) := by
      intro x hx y hy u v hu hv huv
      unfold Audit.A2678s13.SweptRegion at hx hy
      obtain ⟨a1, ha1, t1, ht10, ht11, hxeq⟩ := hx
      obtain ⟨a2, ha2, t2, ht20, ht21, hyeq⟩ := hy
      unfold Audit.A2678s13.SweptRegion
      refine ⟨u • a1 + v • a2, hAconv ha1 ha2 hu hv huv, u * t1 + v * t2, ?_, ?_, ?_⟩
      · exact add_nonneg (mul_nonneg hu ht10) (mul_nonneg hv ht20)
      · have h1 := mul_le_mul_of_nonneg_left ht11 hu
        have h2 := mul_le_mul_of_nonneg_left ht21 hv
        linarith
      · rw [hxeq, hyeq]
        simp only [smul_add, Complex.real_smul]
        push_cast
        ring
    by_cases hq : q = 0
    · have hzA : z ∈ A := hroots z (by simp [hq])
      unfold Audit.A2678s13.SweptRegion
      refine ⟨z, hzA, 0, le_rfl, by norm_num, by simp⟩
    · have hCircA : Audit.A2678.closedCircular A := by
        unfold Audit.A2678.closedCircular
        left
        refine ⟨center, radius, hradius, ?_⟩
        ext w
        simp [hAeq, Metric.mem_closedBall, dist_eq_norm]
      have heq : q.eval z - lam * q.derivative.eval z = 0 := by
        simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] using hz
      have hhull := hA q A hq hCircA hroots lam z heq
      have hsub : {w : ℂ | ∃ a ∈ A, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ w = a + (t : ℂ) * q.natDegree * lam} ⊆ Audit.A2678s13.SweptRegion A d lam := by
        intro w hw
        obtain ⟨a, ha, t, ht0, ht1, rfl⟩ := hw
        unfold Audit.A2678s13.SweptRegion
        refine ⟨a, ha, t, ht0, ht1, ?_⟩
        rw [hd]
        ring
      exact convexHull_min hsub hSconv hhull
  · intro _
    exact Audit.A2678.prove_claim_13

end Sub.S2678s13
