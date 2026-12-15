import Mathlib
import Audit.A2824
import Audit.A2824s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2824s1

theorem solution : Audit.A2824.claim_1 ↔ Audit.A2824s1.claim_1 := by
  have equiv_inj : ∀ (X : Type) [MetricSpace X],
      Audit.A2824.IsInjectiveMetric X ↔ Audit.A2824s1.InjMet X := by
    intro X _inst
    constructor
    · intro h B _b A f hf
      have hlip : LipschitzWith 1 f := by
        rw [lipschitzWith_iff_dist_le_mul]
        intro a a'
        rw [NNReal.coe_one, one_mul]
        show dist (f a) (f a') ≤ dist (a : B) (a' : B)
        exact hf a a'
      obtain ⟨g, hg_lip, hg_eq⟩ := h B A f hlip
      refine ⟨g, hg_eq, ?_⟩
      intro b b'
      have hle := hg_lip.dist_le_mul b b'
      rw [NNReal.coe_one, one_mul] at hle
      exact hle
    · intro h B _b A f hf
      have hdist : ∀ a a' : A, dist (f a) (f a') ≤ dist (a : B) (a' : B) := by
        intro a a'
        have hle := hf.dist_le_mul a a'
        rw [NNReal.coe_one, one_mul] at hle
        show dist (f a) (f a') ≤ dist a a'
        exact hle
      obtain ⟨g, hg_eq, hg_dist⟩ := h B A f hdist
      refine ⟨g, ?_, hg_eq⟩
      rw [lipschitzWith_iff_dist_le_mul]
      intro b b'
      rw [NNReal.coe_one, one_mul]
      exact hg_dist b b'
  have bound_equiv : ∀ (X : Type) [MetricSpace X] (Λ : Subgroup (X ≃ᵢ X)),
      (∀ x : X, Bornology.IsBounded {y : X | ∃ L ∈ Λ, L x = y}) ↔
      (∀ x : X, ∃ r : ℝ, ∀ L ∈ Λ, dist (L x) x ≤ r) := by
    intro X _inst Λ
    constructor
    · intro h x
      refine ⟨Metric.diam {y : X | ∃ L ∈ Λ, L x = y}, ?_⟩
      intro L hL
      have hx_mem : x ∈ {y : X | ∃ L ∈ Λ, L x = y} := by
        refine ⟨1, Λ.one_mem, ?_⟩
        simp
      have hL_mem : L x ∈ {y : X | ∃ L ∈ Λ, L x = y} := ⟨L, hL, rfl⟩
      exact Metric.dist_le_diam_of_mem (h x) hL_mem hx_mem
    · intro h x
      obtain ⟨r, hr⟩ := h x
      have hsub : {y : X | ∃ L ∈ Λ, L x = y} ⊆ Metric.closedBall x r := by
        rintro y ⟨L, hL, rfl⟩
        rw [Metric.mem_closedBall]
        exact hr L hL
      exact Metric.isBounded_closedBall.subset hsub
  constructor
  · intro h X _inst hInj Λ hBound
    have hInj' := (equiv_inj X).mpr hInj
    have hBound' := (bound_equiv X Λ).mpr hBound
    obtain ⟨hne, hinj2, hcontr⟩ := h X hInj' Λ hBound'
    refine ⟨hne, (equiv_inj _).mp hinj2, hcontr⟩
  · intro h X _inst hInj Λ hBound
    have hInj' := (equiv_inj X).mp hInj
    have hBound' := (bound_equiv X Λ).mp hBound
    obtain ⟨hne, hinj2, hcontr⟩ := h X hInj' Λ hBound'
    refine ⟨hne, (equiv_inj _).mpr hinj2, hcontr⟩

end Sub.S2824s1
