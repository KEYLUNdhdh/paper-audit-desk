import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2945s2

structure GraphonSpace where
  W_tilde : Type
  metric : MetricSpace W_tilde
  Ip : ℝ → W_tilde → ℝ
  prob_Gnp : ℕ → ℝ → Set W_tilde → ℝ

def claim_1 : Prop :=
  ∀ (GS : GraphonSpace),
  letI := GS.metric
  ∀ (p : ℝ), 0 < p ∧ p < 1 →
  ∀ (W_F : Set GS.W_tilde), IsClosed W_F →
  (sInf (GS.Ip p '' interior W_F) = sInf (GS.Ip p '' W_F) ∧ sInf (GS.Ip p '' W_F) > 0) →
  let W_F_star := { h ∈ W_F | GS.Ip p h = sInf (GS.Ip p '' W_F) }
  W_F_star.Nonempty ∧
  IsCompact W_F_star ∧
  (∀ (ε : ℝ), ε > 0 →
    ∃ C : ℝ, C > 0 ∧
      ∀ (n : ℕ),
        let dist_set := fun (x : GS.W_tilde) => sInf ((fun y => dist x y) '' W_F_star)
        let event_dist := { x ∈ W_F | dist_set x ≥ ε }
        GS.prob_Gnp n p event_dist / GS.prob_Gnp n p W_F ≤ Real.exp (- C * (n : ℝ)^2)) ∧
  (∀ (h_star : GS.W_tilde), W_F_star = {h_star} →
    ∀ (U : Set GS.W_tilde), IsOpen U → h_star ∈ U →
      Filter.Tendsto (fun n => GS.prob_Gnp n p (U ∩ W_F) / GS.prob_Gnp n p W_F) Filter.atTop (nhds 1))

end Audit.A2945s2
