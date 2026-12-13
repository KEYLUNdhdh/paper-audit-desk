import Mathlib

set_option autoImplicit false

namespace Audit.A2900

def IsCoarselyLipschitz {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (K C : ℝ) (f : X → Y) : Prop :=
  ∀ x y : X, dist (f x) (f y) ≤ K * dist x y + C

def claim_1 : Prop :=
  ∀ (K : ℝ) (n : ℕ), 1 ≤ K → 1 ≤ n →
    ∃ C : ℝ,
      ∀ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        IsCoarselyLipschitz K K f →
        IsProperMap f →
        Metric.hausdorffEDist (Set.range f) Set.univ ≤ ENNReal.ofReal C

theorem refute_claim_1 : ¬ claim_1 := by
  intro hclaim
  obtain ⟨C, hC⟩ := hclaim 1 1 le_rfl le_rfl
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x => WithLp.toLp 2 (fun i => |x i|)
  have hdist_eq : ∀ u v : EuclideanSpace ℝ (Fin 1), dist u v = |u 0 - v 0| := by
    intro u v
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg, Real.dist_eq]
  have hlip1 : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [hdist_eq, hdist_eq]
    simpa using abs_abs_sub_abs_le_abs_sub (x 0) (y 0)
  have hlip : IsCoarselyLipschitz 1 1 f := by
    intro x y
    have h := hlip1.dist_le_mul x y
    simp only [NNReal.coe_one, one_mul] at h ⊢
    linarith
  have hcont : Continuous f := hlip1.continuous
  have hprop : IsProperMap f := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hcont, fun s hs => ?_⟩
    obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))
    have hbdd : Bornology.IsBounded (f ⁻¹' s) :=
      (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := R)).subset fun x hx => by
        have hfx : f x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R := hR hx
        rw [Metric.mem_closedBall, hdist_eq] at hfx ⊢
        simpa [f] using hfx
    exact Metric.isCompact_of_isClosed_isBounded (hs.isClosed.preimage hcont) hbdd
  have hhaus := hC f hlip hprop
  let M : ℝ := max C 0
  have hM0 : 0 ≤ M := le_max_right C 0
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => -(M + 1))
  have hinf_ge : ENNReal.ofReal (M + 1) ≤ Metric.infEDist y (Set.range f) := by
    rw [Metric.le_infEDist]
    rintro z ⟨x, rfl⟩
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    rw [hdist_eq]
    have hx0 : 0 ≤ |x 0| := abs_nonneg (x 0)
    have hval : |(-(M + 1) - |x 0|)| = M + 1 + |x 0| := by
      rw [show -(M + 1) - |x 0| = -(M + 1 + |x 0|) by ring, abs_neg,
          abs_of_nonneg (by linarith)]
    change M + 1 ≤ |(-(M + 1) - |x 0|)|
    linarith
  have hle_haus : Metric.infEDist y (Set.range f) ≤ Metric.hausdorffEDist (Set.range f) Set.univ := by
    rw [Metric.hausdorffEDist_comm]
    exact Metric.infEDist_le_hausdorffEDist_of_mem (Set.mem_univ y)
  have hC_le_M : ENNReal.ofReal C ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (le_max_left C 0)
  have hcontra : ENNReal.ofReal (M + 1) ≤ ENNReal.ofReal M :=
    hinf_ge.trans (hle_haus.trans (hhaus.trans hC_le_M))
  have hlt : M + 1 ≤ M := (ENNReal.ofReal_le_ofReal_iff hM0).mp hcontra
  linarith

end Audit.A2900
