import Mathlib

set_option autoImplicit false

namespace Audit.A2781

def IsCoarselyLipschitz {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (K C : ℝ) (f : X → Y) : Prop :=
  ∀ x y : X, dist (f x) (f y) ≤ K * dist x y + C

def IsMetricallyProper {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) : Prop :=
  ∀ s : Set Y, Bornology.IsBounded s → Bornology.IsBounded (f ⁻¹' s)

def claim_1 : Prop :=
  ∀ (K : ℝ) (n : ℕ), 1 ≤ K → 1 ≤ n →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        IsCoarselyLipschitz K K f →
        IsMetricallyProper f →
        Metric.hausdorffEDist (Set.range f) Set.univ ≤ ENNReal.ofReal C

theorem refute_claim_1 : ¬ claim_1 := by
  intro hclaim
  obtain ⟨C, hC0, hC⟩ := hclaim 1 1 le_rfl le_rfl
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x => WithLp.toLp 2 (fun i => |x i|)
  have hdist_eq : ∀ u v : EuclideanSpace ℝ (Fin 1), dist u v = |u 0 - v 0| := by
    intro u v
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg, Real.dist_eq]
  have hlip : IsCoarselyLipschitz 1 1 f := by
    intro x y
    rw [hdist_eq, hdist_eq]
    have habs : |(|x 0| - |y 0|)| ≤ |x 0 - y 0| := abs_abs_sub_abs_le_abs_sub (x 0) (y 0)
    change |(|x 0| - |y 0|)| ≤ 1 * |x 0 - y 0| + 1
    linarith
  have hprop : IsMetricallyProper f := by
    intro s hs
    obtain ⟨R, hR⟩ := hs.subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := R)).subset ?_
    intro x hx
    have hfx : f x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R := hR hx
    rw [Metric.mem_closedBall, hdist_eq] at hfx ⊢
    simpa [f] using hfx
  have hhaus := hC f hlip hprop
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => -(C + 1))
  have hinf_ge : ENNReal.ofReal (C + 1) ≤ Metric.infEDist y (Set.range f) := by
    rw [Metric.le_infEDist]
    rintro z ⟨x, rfl⟩
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    rw [hdist_eq]
    have hx0 : 0 ≤ |x 0| := abs_nonneg (x 0)
    have hval : |(-(C + 1) - |x 0|)| = C + 1 + |x 0| := by
      rw [show -(C + 1) - |x 0| = -(C + 1 + |x 0|) by ring, abs_neg,
          abs_of_nonneg (by linarith)]
    change C + 1 ≤ |(-(C + 1) - |x 0|)|
    linarith
  have hle_haus : Metric.infEDist y (Set.range f) ≤ Metric.hausdorffEDist (Set.range f) Set.univ := by
    rw [Metric.hausdorffEDist_comm]
    exact Metric.infEDist_le_hausdorffEDist_of_mem (Set.mem_univ y)
  have hcontra : ENNReal.ofReal (C + 1) ≤ ENNReal.ofReal C :=
    hinf_ge.trans (hle_haus.trans hhaus)
  have hlt : C + 1 ≤ C := (ENNReal.ofReal_le_ofReal_iff hC0).mp hcontra
  linarith

end Audit.A2781
