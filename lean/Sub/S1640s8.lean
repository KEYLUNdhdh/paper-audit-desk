import Mathlib
import Audit.A1640
import Audit.A1640s8

set_option autoImplicit false

namespace Sub.S1640s8

theorem solution : Audit.A1640.claim_8 ↔ Audit.A1640s8.claim_1 := by
  classical
  have hclass : ∀ I : Finset (Fin (2 * 1)), (1 : Fin (2 * 1)) ∉ I →
      I = ∅ ∨ I = {(0 : Fin (2 * 1))} := by
    intro I hI
    by_cases h0 : (0 : Fin (2 * 1)) ∈ I
    · right
      ext y
      fin_cases y <;> simp_all
    · left
      ext y
      fin_cases y <;> simp_all
  obtain ⟨M0, hM0⟩ : ∃ M : Audit.A1640.FinMatroid (2 * 1),
      ∀ I : Finset (Fin (2 * 1)), M.indep I ↔ (1 : Fin (2 * 1)) ∉ I := by
    refine ⟨⟨fun I => (1 : Fin (2 * 1)) ∉ I, by simp, ?_, ?_⟩, fun I => Iff.rfl⟩
    · intro I J hIJ hJ h1
      exact hJ (hIJ h1)
    · intro I J hI hJ hcard
      rcases hclass J hJ with rfl | rfl
      · simp at hcard
      · have h0I : (0 : Fin (2 * 1)) ∉ I := by
          intro h0mem
          rcases hclass I hI with hI0 | hI0
          · rw [hI0] at h0mem
            simp at h0mem
          · rw [hI0] at hcard
            simp at hcard
        have hne01 : (1 : Fin (2 * 1)) ≠ 0 := by decide
        refine ⟨0, Finset.mem_sdiff.mpr ⟨by simp, h0I⟩, ?_⟩
        intro hmem
        rcases Finset.mem_insert.mp hmem with hEq | hEq
        · exact hne01 hEq
        · exact hI hEq
  have hM0basis : ∀ B : Finset (Fin (2 * 1)),
      Audit.A1640.isBasis M0 B ↔ B = {(0 : Fin (2 * 1))} := by
    intro B
    constructor
    · intro hB
      rcases hclass B ((hM0 B).mp hB.1) with rfl | rfl
      · exfalso
        have hcontra := hB.2 {(0 : Fin (2 * 1))} ((hM0 _).mpr (by simp)) (Finset.empty_subset _)
        simp at hcontra
      · rfl
    · intro hB
      subst hB
      constructor
      · exact (hM0 _).mpr (by simp)
      · intro I hI hsub
        rcases hclass I ((hM0 I).mp hI) with rfl | rfl
        · simp at hsub
        · rfl
  have hM0rank : Audit.A1640.matroidRank M0 = 1 := by
    have hbases : Audit.A1640.basesFinset M0 = {{(0 : Fin (2 * 1))}} := by
      classical
      ext B
      unfold Audit.A1640.basesFinset
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact hM0basis B
    unfold Audit.A1640.matroidRank Audit.A1640.matroidRankFun
    rw [hbases]
    simp
  have hCatBasis : Audit.A1640.isBasis (Audit.A1640.catalanMatroidStd 1)
      {(1 : Fin (2 * 1))} := by
    constructor
    · intro x
      fin_cases x <;> decide
    · intro I hI hsub
      by_contra hne
      have h1I : (1 : Fin (2 * 1)) ∈ I := Finset.singleton_subset_iff.mp hsub
      have h0I : (0 : Fin (2 * 1)) ∈ I := by
        by_contra h0not
        apply hne
        ext y
        fin_cases y <;> simp_all
      have hIuniv : I = Finset.univ := by
        ext y
        fin_cases y <;> simp_all
      have hle := hI 0
      rw [hIuniv] at hle
      revert hle
      decide
  have hp1cat : Audit.A1640.basisVec {(1 : Fin (2 * 1))} ∈
      Audit.A1640.matroidPolytope (Audit.A1640.catalanMatroidStd 1) := by
    unfold Audit.A1640.matroidPolytope
    apply subset_convexHull ℝ
    exact ⟨{(1 : Fin (2 * 1))}, hCatBasis, rfl⟩
  have hM0poly : Audit.A1640.matroidPolytope M0 =
      {Audit.A1640.basisVec {(0 : Fin (2 * 1))}} := by
    have hset : {x : Fin (2 * 1) → ℝ | ∃ B : Finset (Fin (2 * 1)),
        Audit.A1640.isBasis M0 B ∧ x = Audit.A1640.basisVec B} =
        {Audit.A1640.basisVec {(0 : Fin (2 * 1))}} := by
      ext x
      constructor
      · rintro ⟨B, hB, rfl⟩
        rw [(hM0basis B).mp hB]
        simp
      · intro hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨{(0 : Fin (2 * 1))}, (hM0basis _).mpr rfl, rfl⟩
    unfold Audit.A1640.matroidPolytope
    rw [hset, convexHull_singleton]
  have hp1M0 : Audit.A1640.basisVec {(1 : Fin (2 * 1))} ∉
      Audit.A1640.matroidPolytope M0 := by
    rw [hM0poly]
    intro hmem
    rw [Set.mem_singleton_iff] at hmem
    have hval := congrFun hmem 1
    simp [Audit.A1640.basisVec] at hval
  have hx1 : Audit.A1640.matroidIndicator (Audit.A1640.catalanMatroidStd 1)
      (Audit.A1640.basisVec {(1 : Fin (2 * 1))}) = 1 := by
    simp [Audit.A1640.matroidIndicator, Audit.A1640.setIndicator, hp1cat]
  have hy1 : Audit.A1640.matroidIndicator M0
      (Audit.A1640.basisVec {(1 : Fin (2 * 1))}) = 0 := by
    simp [Audit.A1640.matroidIndicator, Audit.A1640.setIndicator, hp1M0]
  have hyMem : Audit.A1640.matroidIndicator M0 ∈
      Audit.A1640.labeledMatroidPolytope 1 (2 * 1) := by
    unfold Audit.A1640.labeledMatroidPolytope
    apply subset_convexHull ℝ
    exact ⟨M0, hM0rank, rfl⟩
  have hbound : ∀ f ∈ Audit.A1640.labeledMatroidPolytope 1 (2 * 1),
      f (Audit.A1640.basisVec {(1 : Fin (2 * 1))}) ≤ 1 := by
    intro f hf
    have hsub : {g : (Fin (2 * 1) → ℝ) → ℝ | ∃ M : Audit.A1640.FinMatroid (2 * 1),
        Audit.A1640.matroidRank M = 1 ∧ g = Audit.A1640.matroidIndicator M} ⊆
        {g : (Fin (2 * 1) → ℝ) → ℝ |
          g (Audit.A1640.basisVec {(1 : Fin (2 * 1))}) ≤ 1} := by
      intro g hg
      obtain ⟨M, -, rfl⟩ := hg
      show Audit.A1640.matroidIndicator M
        (Audit.A1640.basisVec {(1 : Fin (2 * 1))}) ≤ 1
      unfold Audit.A1640.matroidIndicator Audit.A1640.setIndicator
      split_ifs <;> norm_num
    have hconv : Convex ℝ {g : (Fin (2 * 1) → ℝ) → ℝ |
        g (Audit.A1640.basisVec {(1 : Fin (2 * 1))}) ≤ 1} := by
      intro u hu v hv a b ha hb hab
      show (a • u + b • v) (Audit.A1640.basisVec {(1 : Fin (2 * 1))}) ≤ 1
      have hev : (a • u + b • v) (Audit.A1640.basisVec {(1 : Fin (2 * 1))}) =
          a * u (Audit.A1640.basisVec {(1 : Fin (2 * 1))}) +
          b * v (Audit.A1640.basisVec {(1 : Fin (2 * 1))}) := by simp
      rw [hev]
      calc a * u (Audit.A1640.basisVec {(1 : Fin (2 * 1))}) +
              b * v (Audit.A1640.basisVec {(1 : Fin (2 * 1))})
          ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hu ha)
              (mul_le_mul_of_nonneg_left hv hb)
        _ = 1 := by rw [mul_one, mul_one]; exact hab
    unfold Audit.A1640.labeledMatroidPolytope at hf
    exact convexHull_min hsub hconv hf
  have hnot8 : ¬ Audit.A1640.claim_8 := by
    intro h8
    obtain ⟨-, hinter⟩ := h8 1 (le_refl 1)
    obtain ⟨-, hrel⟩ := hinter
    obtain ⟨z, hzMem, θ, hθ0, hθ1, hEq⟩ :=
      hrel (Audit.A1640.matroidIndicator M0) hyMem
    have hEval := congrFun hEq (Audit.A1640.basisVec {(1 : Fin (2 * 1))})
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx1, hy1, mul_zero, add_zero] at hEval
    have hzle := hbound z hzMem
    have hleθ : θ * z (Audit.A1640.basisVec {(1 : Fin (2 * 1))}) ≤ θ := by
      have hmul := mul_le_mul_of_nonneg_left hzle (le_of_lt hθ0)
      simpa using hmul
    linarith
  have hnot1 : ¬ Audit.A1640s8.claim_1 := by
    intro hclaim
    obtain ⟨-, hinter⟩ := hclaim 1 2 (by norm_num)
    have hmem := hinter.1
    have hgen : {c : ℕ → ℝ | ∃ B : Finset (Finset (Fin 1)),
        Audit.A1640s8.IsMatroidBases (N := 1) (r := 2) B ∧
        c ∈ Audit.A1640s8.coeffSeqsFor 1 2 (Audit.A1640s8.basisPolytope B)} = ∅ := by
      ext c
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨B, hB, -⟩
      obtain ⟨hcardB, hneB, -⟩ := hB
      obtain ⟨T, hT⟩ := hneB
      have hcard := hcardB T hT
      have hle : T.card ≤ 1 := by
        calc T.card ≤ (Finset.univ : Finset (Fin 1)).card :=
              Finset.card_le_card (Finset.subset_univ T)
          _ = 1 := by simp
      omega
    have homega : Audit.A1640s8.OmegaBar 2 1 = ∅ := by
      unfold Audit.A1640s8.OmegaBar
      rw [hgen, convexHull_empty]
    rw [homega] at hmem
    simp at hmem
  exact iff_of_false hnot8 hnot1

end Sub.S1640s8
