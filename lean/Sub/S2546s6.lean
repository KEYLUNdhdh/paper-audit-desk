import Mathlib
import Audit.A2546
import Audit.A2546s6

set_option autoImplicit false

namespace Sub.S2546s6

theorem aux_enough_iff_can (d q : ℕ) :
    Audit.A2546.Enough d q ↔ Audit.A2546s6.canPartitionInto d q := by
  constructor
  · intro h S hS
    obtain ⟨P, hcover, hdisj, hdiam⟩ := h S hS
    refine ⟨P, hdiam, ?_, ?_, hdisj⟩
    · intro i
      rw [hcover]
      exact Set.subset_iUnion P i
    · intro x hx
      rw [hcover] at hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact ⟨i, hi⟩
  · intro h S hS
    obtain ⟨T, hdiam, hsub, hcover, hdisj⟩ := h S hS
    refine ⟨T, ?_, hdisj, hdiam⟩
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨i, hi⟩ := hcover x hx
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    · exact Set.iUnion_subset hsub

theorem aux_exists_can_partition (d : ℕ) :
    ∃ n, Audit.A2546s6.canPartitionInto d n := by
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    isCompact_closedBall _ _
  have hcover : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆
      ⋃ x : EuclideanSpace ℝ (Fin d), Metric.ball x (1 / 4 : ℝ) := by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨y, Metric.mem_ball_self (by norm_num)⟩
  obtain ⟨F, hF⟩ := hcomp.elim_finite_subcover
    (fun x : EuclideanSpace ℝ (Fin d) => Metric.ball x (1 / 4 : ℝ))
    (fun x => Metric.isOpen_ball) hcover
  refine ⟨F.card, ?_⟩
  intro S hS
  have hne : S.Nonempty := by
    by_contra hnon
    have hempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hnon
    rw [hempty, Metric.diam_empty] at hS
    norm_num at hS
  obtain ⟨s0, hs0⟩ := hne
  have htop : Metric.ediam S ≠ ⊤ := by
    intro htopEq
    have hd0 : Metric.diam S = 0 := by
      show (Metric.ediam S).toReal = 0
      rw [htopEq]
      simp
    rw [hd0] at hS
    norm_num at hS
  have hbdd : Bornology.IsBounded S := by
    first
      | exact Bornology.isBounded_of_ediam_ne_top htop
      | exact Bornology.isBounded_iff_ediam_ne_top.mpr htop
      | exact isBounded_of_ediam_ne_top htop
      | exact isBounded_iff_ediam_ne_top.mpr htop
      | exact Metric.isBounded_iff_ediam_ne_top.mpr htop
      | exact lt_top_iff_ne_top.mpr htop
      | exact ENNReal.lt_top_iff_ne_top.mpr htop
      | exact htop
  have e : Fin F.card ≃ ↥F := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
  have hex : ∀ y : ↥S, ∃ k : Fin F.card,
      (y : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball (s0 + (e k).val) (1 / 4 : ℝ) := by
    rintro ⟨y, hyS⟩
    have hdist1 : dist y s0 ≤ 1 := by
      have h := Metric.dist_le_diam_of_mem hbdd hs0 hyS
      rw [hS, dist_comm] at h
      exact h
    have hmem : y - s0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [Metric.mem_closedBall]
      have heq : dist (y - s0) (0 : EuclideanSpace ℝ (Fin d)) = dist y s0 := by
        rw [dist_eq_norm, dist_eq_norm, sub_zero]
      rw [heq]
      exact hdist1
    have hmemF := hF hmem
    simp only [Set.mem_iUnion] at hmemF
    obtain ⟨x, hxF, hxball⟩ := hmemF
    refine ⟨e.symm ⟨x, hxF⟩, ?_⟩
    have hcenter : (e (e.symm ⟨x, hxF⟩)).val = x := by simp
    rw [hcenter, Metric.mem_ball]
    have heq2 : dist y (s0 + x) = dist (y - s0) x := by
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    rw [heq2]
    exact Metric.mem_ball.mp hxball
  choose f hf using hex
  refine ⟨fun k => {y | ∃ h : y ∈ S, f ⟨y, h⟩ = k}, ?_, ?_, ?_, ?_⟩
  · intro k
    apply lt_of_le_of_lt _ (show (1 / 2 : ℝ) < 1 by norm_num)
    apply Metric.diam_le_of_forall_dist_le (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    intro a ha b hb
    obtain ⟨haS, hfa⟩ := ha
    obtain ⟨hbS, hfb⟩ := hb
    have haBall := hf ⟨a, haS⟩
    have hbBall := hf ⟨b, hbS⟩
    rw [hfa] at haBall
    rw [hfb] at hbBall
    have haDist : dist a (s0 + (e k).val) < 1 / 4 := Metric.mem_ball.mp haBall
    have hbDist : dist b (s0 + (e k).val) < 1 / 4 := Metric.mem_ball.mp hbBall
    have hbDist' : dist (s0 + (e k).val) b < 1 / 4 := by
      rw [dist_comm]
      exact hbDist
    calc dist a b ≤ dist a (s0 + (e k).val) + dist (s0 + (e k).val) b :=
          dist_triangle _ _ _
      _ ≤ (1 / 4 : ℝ) + 1 / 4 := add_le_add haDist.le hbDist'.le
      _ = 1 / 2 := by norm_num
  · intro k y hy
    obtain ⟨hyS, _⟩ := hy
    exact hyS
  · intro x hx
    exact ⟨f ⟨x, hx⟩, ⟨hx, rfl⟩⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro y hyi hyj
    obtain ⟨h1, hf1⟩ := hyi
    obtain ⟨h2, hf2⟩ := hyj
    have hsub : (⟨y, h1⟩ : ↥S) = ⟨y, h2⟩ := rfl
    have hij2 : i = j := by
      rw [← hf1, ← hf2, hsub]
    exact hij hij2

theorem solution : Audit.A2546.claim_6 ↔ Audit.A2546s6.claim_1 := by
  constructor
  · intro h d hd
    obtain ⟨n0, hn0⟩ := aux_exists_can_partition d
    have hne : ({n | Audit.A2546s6.canPartitionInto d n} : Set ℕ).Nonempty := ⟨n0, hn0⟩
    unfold Audit.A2546s6.borsukNumber
    apply le_csInf hne
    intro q hq
    apply h d hd q
    exact (aux_enough_iff_can d q).mpr hq
  · intro h d hd q hq
    have hle := h d hd
    have hcan : Audit.A2546s6.canPartitionInto d q := (aux_enough_iff_can d q).mp hq
    have hbdd : BddBelow {n | Audit.A2546s6.canPartitionInto d n} := by
      refine ⟨0, ?_⟩
      intro n hn
      exact Nat.zero_le n
    unfold Audit.A2546s6.borsukNumber at hle
    have hle2 : sInf {n | Audit.A2546s6.canPartitionInto d n} ≤ q := csInf_le hbdd hcan
    exact le_trans hle hle2

end Sub.S2546s6
