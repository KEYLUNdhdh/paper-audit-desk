import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2945s3

structure TriangleLDPSetup where
  W_tilde : Type
  metric : MetricSpace W_tilde
  phi : ℝ → ℝ → ℝ
  prob_T : ℕ → ℝ → ℝ → ℝ
  W_F_star : ℝ → ℝ → Set W_tilde
  prob_dist_T : ℕ → ℝ → ℝ → ℝ → ℝ

def claim_1 : Prop :=
  ∀ (S : TriangleLDPSetup),
  letI := S.metric
  (∀ (p : ℝ), 0 < p ∧ p < 1 →
    ∀ (t : ℝ), t ≥ 0 →
      Filter.Tendsto
        (fun n : ℕ => (1 / (n : ℝ)^2) * Real.log (S.prob_T n p (t * (n : ℝ)^3)))
        Filter.atTop
        (nhds (- S.phi p t))) ∧
  (∀ (p : ℝ), 0 < p ∧ p < 1 →
    ∀ (t : ℝ), p^3 / 6 < t ∧ t < 1 / 6 →
      (S.W_F_star p t).Nonempty ∧
      IsCompact (S.W_F_star p t) ∧
      (∀ (ε : ℝ), ε > 0 →
        ∃ C : ℝ, C > 0 ∧
          ∀ (n : ℕ),
            S.prob_dist_T n p t ε ≤ Real.exp (- C * (n : ℝ)^2)))

end Audit.A2945s3
