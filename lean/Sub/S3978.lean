import Mathlib
import Audit.A3902

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3978

open scoped Matrix BigOperators

private lemma rank_eq_two_of_cols (A : Matrix (Fin 4) (Fin 4) ℂ)
    (v1 v2 : Fin 4 → ℂ)
    (hspan : ∀ j, A.col j ∈ Submodule.span ℂ ({v1, v2} : Set (Fin 4 → ℂ)))
    (hv1 : v1 ∈ Set.range A.col) (hv2 : v2 ∈ Set.range A.col)
    (hli : LinearIndependent ℂ ![v1, v2]) : A.rank = 2 := by
  rw [Matrix.rank_eq_finrank_span_cols]
  have h_eq : Submodule.span ℂ (Set.range A.col) = Submodule.span ℂ ({v1,v2} : Set (Fin 4 → ℂ)) := by
    apply Submodule.span_eq_span
    · rintro y ⟨j, rfl⟩; exact hspan j
    · intro y hy
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact Submodule.subset_span hv1
      · exact Submodule.subset_span hv2
  rw [h_eq]
  have hset : Submodule.span ℂ ({v1,v2} : Set (Fin 4 → ℂ)) = Submodule.span ℂ (Set.range ![v1, v2]) := by
    congr 1; ext y
    constructor
    · intro hy
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  rw [hset, finrank_span_eq_card hli]; simp

private lemma rank_ne_two_of_det (A : Matrix (Fin 4) (Fin 4) ℂ)
    (r c : Fin 3 → Fin 4) (hdet : (A.submatrix r c).det ≠ 0) : A.rank ≠ 2 := by
  have hr : (A.submatrix r c).rank = 3 := Matrix.rank_of_det_ne_zero hdet
  have hle : (A.submatrix r c).rank ≤ A.rank := Matrix.rank_submatrix_le A r c
  omega

theorem prove_claim_2 : Audit.A3902.claim_2 := by
  intro x y z hx hy hz
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl

  · constructor
    · intro _; simp [Complex.ext_iff]
    · intro _
      let v1 : Fin 4 → ℂ := ![0,1,1,1]
      let v2 : Fin 4 → ℂ := ![1,0,-((0:ℂ)),(0:ℂ)]
      apply rank_eq_two_of_cols (Audit.A3902.specialH (0:ℂ) (0:ℂ) (0:ℂ)) v1 v2
      · intro j
        fin_cases j
        · rw [Submodule.mem_span_pair]
          refine ⟨1, 0, ?_⟩
          ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]
        · rw [Submodule.mem_span_pair]
          refine ⟨0, 1, ?_⟩
          ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]
        · rw [Submodule.mem_span_pair]
          refine ⟨(0:ℂ), 1, ?_⟩
          ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]
        · rw [Submodule.mem_span_pair]
          refine ⟨(-((0:ℂ))), 1, ?_⟩
          ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]
      · exact ⟨0, by ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]⟩
      · exact ⟨1, by ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]⟩
      · rw [linearIndependent_fin2]
        constructor
        · norm_num [v1, v2]
        · intro a h
          have h1 := congr_fun h (1 : Fin 4)
          norm_num [Pi.smul_apply, v1, v2] at h1
  · constructor
    · intro hr
      have hne : Matrix.rank (Audit.A3902.specialH (0:ℂ) (0:ℂ) Complex.I) ≠ 2 := by
        apply rank_ne_two_of_det (Audit.A3902.specialH (0:ℂ) (0:ℂ) Complex.I) ![0,1,2] ![0,1,3]
        norm_num [Audit.A3902.specialH, Matrix.det_fin_three, Matrix.submatrix, Complex.ext_iff]
      exfalso
      exact hne hr
    · intro hr; norm_num [Complex.ext_iff] at hr
  · constructor
    · intro hr
      have hne : Matrix.rank (Audit.A3902.specialH (0:ℂ) (0:ℂ) (-Complex.I)) ≠ 2 := by
        apply rank_ne_two_of_det (Audit.A3902.specialH (0:ℂ) (0:ℂ) (-Complex.I)) ![0,1,2] ![0,1,3]
        norm_num [Audit.A3902.specialH, Matrix.det_fin_three, Matrix.submatrix, Complex.ext_iff]
      exfalso
      exact hne hr
    · intro hr; norm_num [Complex.ext_iff] at hr
  · constructor
    · intro hr
      have hne : Matrix.rank (Audit.A3902.specialH (0:ℂ) Complex.I (0:ℂ)) ≠ 2 := by
        apply rank_ne_two_of_det (Audit.A3902.specialH (0:ℂ) Complex.I (0:ℂ)) ![0,1,2] ![0,1,3]
        norm_num [Audit.A3902.specialH, Matrix.det_fin_three, Matrix.submatrix, Complex.ext_iff]
      exfalso
      exact hne hr
    · intro hr; norm_num [Complex.ext_iff] at hr
  · constructor
    · intro hr
      have hne : Matrix.rank (Audit.A3902.specialH (0:ℂ) Complex.I Complex.I) ≠ 2 := by
        apply rank_ne_two_of_det (Audit.A3902.specialH (0:ℂ) Complex.I Complex.I) ![0,1,2] ![0,1,3]
        norm_num [Audit.A3902.specialH, Matrix.det_fin_three, Matrix.submatrix, Complex.ext_iff]
      exfalso
      exact hne hr
    · intro hr; norm_num [Complex.ext_iff] at hr
  · constructor
    · intro _; simp [Complex.ext_iff]
    · intro _
      let v1 : Fin 4 → ℂ := ![0,1,1,1]
      let v2 : Fin 4 → ℂ := ![1,0,-((0:ℂ)),Complex.I]
      apply rank_eq_two_of_cols (Audit.A3902.specialH (0:ℂ) Complex.I (-Complex.I)) v1 v2
      · intro j
        fin_cases j
        · rw [Submodule.mem_span_pair]
          refine ⟨1, 0, ?_⟩
          ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]
        · rw [Submodule.mem_span_pair]
          refine ⟨0, 1, ?_⟩
          ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]
        · rw [Submodule.mem_span_pair]
          refine ⟨(0:ℂ), 1, ?_⟩
          ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]
        · rw [Submodule.mem_span_pair]
          refine ⟨(-(Complex.I)), 1, ?_⟩
          ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]
      · exact ⟨0, by ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]⟩
      · exact ⟨1, by ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]⟩
      · rw [linearIndependent_fin2]
        constructor
        · norm_num [v1, v2]
        · intro a h
          have h1 := congr_fun h (1 : Fin 4)
          norm_num [Pi.smul_apply, v1, v2] at h1
  · constructor
    · intro hr
      have hne : Matrix.rank (Audit.A3902.specialH (0:ℂ) (-Complex.I) (0:ℂ)) ≠ 2 := by
        apply rank_ne_two_of_det (Audit.A3902.specialH (0:ℂ) (-Complex.I) (0:ℂ)) ![0,1,2] ![0,1,3]
        norm_num [Audit.A3902.specialH, Matrix.det_fin_three, Matrix.submatrix, Complex.ext_iff]
      exfalso
      exact hne hr
    · intro hr; norm_num [Complex.ext_iff] at hr
  · constructor
    · intro _; simp [Complex.ext_iff]
    · intro _
      let v1 : Fin 4 → ℂ := ![0,1,1,1]
      let v2 : Fin 4 → ℂ := ![1,0,-((0:ℂ)),(-Complex.I)]
      apply rank_eq_two_of_cols (Audit.A3902.specialH (0:ℂ) (-Complex.I) Complex.I) v1 v2
      · intro j
        fin_cases j
        · rw [Submodule.mem_span_pair]
          refine ⟨1, 0, ?_⟩
          ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]
        · rw [Submodule.mem_span_pair]
          refine ⟨0, 1, ?_⟩
          ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]
        · rw [Submodule.mem_span_pair]
          refine ⟨(0:ℂ), 1, ?_⟩
          ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]
        · rw [Submodule.mem_span_pair]
          refine ⟨(-((-Complex.I))), 1, ?_⟩
          ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]
      · exact ⟨0, by ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]⟩
      · exact ⟨1, by ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]⟩
      · rw [linearIndependent_fin2]
        constructor
        · norm_num [v1, v2]
        · intro a h
          have h1 := congr_fun h (1 : Fin 4)
          norm_num [Pi.smul_apply, v1, v2] at h1
  · constructor
    · intro hr
      have hne : Matrix.rank (Audit.A3902.specialH (0:ℂ) (-Complex.I) (-Complex.I)) ≠ 2 := by
        apply rank_ne_two_of_det (Audit.A3902.specialH (0:ℂ) (-Complex.I) (-Complex.I)) ![0,1,2] ![0,1,3]
        norm_num [Audit.A3902.specialH, Matrix.det_fin_three, Matrix.submatrix, Complex.ext_iff]
      exfalso
      exact hne hr
    · intro hr; norm_num [Complex.ext_iff] at hr
  · constructor
    · intro hr
      have hne : Matrix.rank (Audit.A3902.specialH Complex.I (0:ℂ) (0:ℂ)) ≠ 2 := by
        apply rank_ne_two_of_det (Audit.A3902.specialH Complex.I (0:ℂ) (0:ℂ)) ![0,1,2] ![0,1,3]
        norm_num [Audit.A3902.specialH, Matrix.det_fin_three, Matrix.submatrix, Complex.ext_iff]
      exfalso
      exact hne hr
    · intro hr; norm_num [Complex.ext_iff] at hr
  · constructor
    · intro hr
      have hne : Matrix.rank (Audit.A3902.specialH Complex.I (0:ℂ) Complex.I) ≠ 2 := by
        apply rank_ne_two_of_det (Audit.A3902.specialH Complex.I (0:ℂ) Complex.I) ![0,1,2] ![0,1,3]
        norm_num [Audit.A3902.specialH, Matrix.det_fin_three, Matrix.submatrix, Complex.ext_iff]
      exfalso
      exact hne hr
    · intro hr; norm_num [Complex.ext_iff] at hr
  · constructor
    · intro _; simp [Complex.ext_iff]
    · intro _
      let v1 : Fin 4 → ℂ := ![0,1,1,1]
      let v2 : Fin 4 → ℂ := ![1,0,-(Complex.I),(0:ℂ)]
      apply rank_eq_two_of_cols (Audit.A3902.specialH Complex.I (0:ℂ) (-Complex.I)) v1 v2
      · intro j
        fin_cases j
        · rw [Submodule.mem_span_pair]
          refine ⟨1, 0, ?_⟩
          ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]
        · rw [Submodule.mem_span_pair]
          refine ⟨0, 1, ?_⟩
          ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]
        · rw [Submodule.mem_span_pair]
          refine ⟨Complex.I, 1, ?_⟩
          ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]
        · rw [Submodule.mem_span_pair]
          refine ⟨(-((0:ℂ))), 1, ?_⟩
          ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]
      · exact ⟨0, by ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]⟩
      · exact ⟨1, by ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]⟩
      · rw [linearIndependent_fin2]
        constructor
        · norm_num [v1, v2]
        · intro a h
          have h1 := congr_fun h (1 : Fin 4)
          norm_num [Pi.smul_apply, v1, v2] at h1
  · constructor
    · intro hr
      have hne : Matrix.rank (Audit.A3902.specialH Complex.I Complex.I (0:ℂ)) ≠ 2 := by
        apply rank_ne_two_of_det (Audit.A3902.specialH Complex.I Complex.I (0:ℂ)) ![0,1,2] ![0,1,3]
        norm_num [Audit.A3902.specialH, Matrix.det_fin_three, Matrix.submatrix, Complex.ext_iff]
      exfalso
      exact hne hr
    · intro hr; norm_num [Complex.ext_iff] at hr
  · constructor
    · intro hr
      have hne : Matrix.rank (Audit.A3902.specialH Complex.I Complex.I Complex.I) ≠ 2 := by
        apply rank_ne_two_of_det (Audit.A3902.specialH Complex.I Complex.I Complex.I) ![0,1,2] ![0,1,3]
        norm_num [Audit.A3902.specialH, Matrix.det_fin_three, Matrix.submatrix, Complex.ext_iff]
      exfalso
      exact hne hr
    · intro hr; norm_num [Complex.ext_iff] at hr
  · constructor
    · intro hr
      have hne : Matrix.rank (Audit.A3902.specialH Complex.I Complex.I (-Complex.I)) ≠ 2 := by
        apply rank_ne_two_of_det (Audit.A3902.specialH Complex.I Complex.I (-Complex.I)) ![0,1,2] ![0,1,3]
        norm_num [Audit.A3902.specialH, Matrix.det_fin_three, Matrix.submatrix, Complex.ext_iff]
      exfalso
      exact hne hr
    · intro hr; norm_num [Complex.ext_iff] at hr
  · constructor
    · intro _; simp [Complex.ext_iff]
    · intro _
      let v1 : Fin 4 → ℂ := ![0,1,1,1]
      let v2 : Fin 4 → ℂ := ![1,0,-(Complex.I),(-Complex.I)]
      apply rank_eq_two_of_cols (Audit.A3902.specialH Complex.I (-Complex.I) (0:ℂ)) v1 v2
      · intro j
        fin_cases j
        · rw [Submodule.mem_span_pair]
          refine ⟨1, 0, ?_⟩
          ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]
        · rw [Submodule.mem_span_pair]
          refine ⟨0, 1, ?_⟩
          ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]
        · rw [Submodule.mem_span_pair]
          refine ⟨Complex.I, 1, ?_⟩
          ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]
        · rw [Submodule.mem_span_pair]
          refine ⟨(-((-Complex.I))), 1, ?_⟩
          ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]
      · exact ⟨0, by ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]⟩
      · exact ⟨1, by ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]⟩
      · rw [linearIndependent_fin2]
        constructor
        · norm_num [v1, v2]
        · intro a h
          have h1 := congr_fun h (1 : Fin 4)
          norm_num [Pi.smul_apply, v1, v2] at h1
  · constructor
    · intro hr
      have hne : Matrix.rank (Audit.A3902.specialH Complex.I (-Complex.I) Complex.I) ≠ 2 := by
        apply rank_ne_two_of_det (Audit.A3902.specialH Complex.I (-Complex.I) Complex.I) ![0,1,2] ![0,1,3]
        norm_num [Audit.A3902.specialH, Matrix.det_fin_three, Matrix.submatrix, Complex.ext_iff]
      exfalso
      exact hne hr
    · intro hr; norm_num [Complex.ext_iff] at hr
  · constructor
    · intro hr
      have hne : Matrix.rank (Audit.A3902.specialH Complex.I (-Complex.I) (-Complex.I)) ≠ 2 := by
        apply rank_ne_two_of_det (Audit.A3902.specialH Complex.I (-Complex.I) (-Complex.I)) ![0,1,2] ![0,1,3]
        norm_num [Audit.A3902.specialH, Matrix.det_fin_three, Matrix.submatrix, Complex.ext_iff]
      exfalso
      exact hne hr
    · intro hr; norm_num [Complex.ext_iff] at hr
  · constructor
    · intro hr
      have hne : Matrix.rank (Audit.A3902.specialH (-Complex.I) (0:ℂ) (0:ℂ)) ≠ 2 := by
        apply rank_ne_two_of_det (Audit.A3902.specialH (-Complex.I) (0:ℂ) (0:ℂ)) ![0,1,2] ![0,1,3]
        norm_num [Audit.A3902.specialH, Matrix.det_fin_three, Matrix.submatrix, Complex.ext_iff]
      exfalso
      exact hne hr
    · intro hr; norm_num [Complex.ext_iff] at hr
  · constructor
    · intro _; simp [Complex.ext_iff]
    · intro _
      let v1 : Fin 4 → ℂ := ![0,1,1,1]
      let v2 : Fin 4 → ℂ := ![1,0,-((-Complex.I)),(0:ℂ)]
      apply rank_eq_two_of_cols (Audit.A3902.specialH (-Complex.I) (0:ℂ) Complex.I) v1 v2
      · intro j
        fin_cases j
        · rw [Submodule.mem_span_pair]
          refine ⟨1, 0, ?_⟩
          ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]
        · rw [Submodule.mem_span_pair]
          refine ⟨0, 1, ?_⟩
          ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]
        · rw [Submodule.mem_span_pair]
          refine ⟨(-Complex.I), 1, ?_⟩
          ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]
        · rw [Submodule.mem_span_pair]
          refine ⟨(-((0:ℂ))), 1, ?_⟩
          ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]
      · exact ⟨0, by ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]⟩
      · exact ⟨1, by ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]⟩
      · rw [linearIndependent_fin2]
        constructor
        · norm_num [v1, v2]
        · intro a h
          have h1 := congr_fun h (1 : Fin 4)
          norm_num [Pi.smul_apply, v1, v2] at h1
  · constructor
    · intro hr
      have hne : Matrix.rank (Audit.A3902.specialH (-Complex.I) (0:ℂ) (-Complex.I)) ≠ 2 := by
        apply rank_ne_two_of_det (Audit.A3902.specialH (-Complex.I) (0:ℂ) (-Complex.I)) ![0,1,2] ![0,1,3]
        norm_num [Audit.A3902.specialH, Matrix.det_fin_three, Matrix.submatrix, Complex.ext_iff]
      exfalso
      exact hne hr
    · intro hr; norm_num [Complex.ext_iff] at hr
  · constructor
    · intro _; simp [Complex.ext_iff]
    · intro _
      let v1 : Fin 4 → ℂ := ![0,1,1,1]
      let v2 : Fin 4 → ℂ := ![1,0,-((-Complex.I)),Complex.I]
      apply rank_eq_two_of_cols (Audit.A3902.specialH (-Complex.I) Complex.I (0:ℂ)) v1 v2
      · intro j
        fin_cases j
        · rw [Submodule.mem_span_pair]
          refine ⟨1, 0, ?_⟩
          ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]
        · rw [Submodule.mem_span_pair]
          refine ⟨0, 1, ?_⟩
          ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]
        · rw [Submodule.mem_span_pair]
          refine ⟨(-Complex.I), 1, ?_⟩
          ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]
        · rw [Submodule.mem_span_pair]
          refine ⟨(-(Complex.I)), 1, ?_⟩
          ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]
      · exact ⟨0, by ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]⟩
      · exact ⟨1, by ext i; fin_cases i <;> norm_num [Audit.A3902.specialH, Matrix.col, v1, v2]⟩
      · rw [linearIndependent_fin2]
        constructor
        · norm_num [v1, v2]
        · intro a h
          have h1 := congr_fun h (1 : Fin 4)
          norm_num [Pi.smul_apply, v1, v2] at h1
  · constructor
    · intro hr
      have hne : Matrix.rank (Audit.A3902.specialH (-Complex.I) Complex.I Complex.I) ≠ 2 := by
        apply rank_ne_two_of_det (Audit.A3902.specialH (-Complex.I) Complex.I Complex.I) ![0,1,2] ![0,1,3]
        norm_num [Audit.A3902.specialH, Matrix.det_fin_three, Matrix.submatrix, Complex.ext_iff]
      exfalso
      exact hne hr
    · intro hr; norm_num [Complex.ext_iff] at hr
  · constructor
    · intro hr
      have hne : Matrix.rank (Audit.A3902.specialH (-Complex.I) Complex.I (-Complex.I)) ≠ 2 := by
        apply rank_ne_two_of_det (Audit.A3902.specialH (-Complex.I) Complex.I (-Complex.I)) ![0,1,2] ![0,1,3]
        norm_num [Audit.A3902.specialH, Matrix.det_fin_three, Matrix.submatrix, Complex.ext_iff]
      exfalso
      exact hne hr
    · intro hr; norm_num [Complex.ext_iff] at hr
  · constructor
    · intro hr
      have hne : Matrix.rank (Audit.A3902.specialH (-Complex.I) (-Complex.I) (0:ℂ)) ≠ 2 := by
        apply rank_ne_two_of_det (Audit.A3902.specialH (-Complex.I) (-Complex.I) (0:ℂ)) ![0,1,2] ![0,1,3]
        norm_num [Audit.A3902.specialH, Matrix.det_fin_three, Matrix.submatrix, Complex.ext_iff]
      exfalso
      exact hne hr
    · intro hr; norm_num [Complex.ext_iff] at hr
  · constructor
    · intro hr
      have hne : Matrix.rank (Audit.A3902.specialH (-Complex.I) (-Complex.I) Complex.I) ≠ 2 := by
        apply rank_ne_two_of_det (Audit.A3902.specialH (-Complex.I) (-Complex.I) Complex.I) ![0,1,2] ![0,1,3]
        norm_num [Audit.A3902.specialH, Matrix.det_fin_three, Matrix.submatrix, Complex.ext_iff]
      exfalso
      exact hne hr
    · intro hr; norm_num [Complex.ext_iff] at hr
  · constructor
    · intro hr
      have hne : Matrix.rank (Audit.A3902.specialH (-Complex.I) (-Complex.I) (-Complex.I)) ≠ 2 := by
        apply rank_ne_two_of_det (Audit.A3902.specialH (-Complex.I) (-Complex.I) (-Complex.I)) ![0,1,2] ![0,1,3]
        norm_num [Audit.A3902.specialH, Matrix.det_fin_three, Matrix.submatrix, Complex.ext_iff]
      exfalso
      exact hne hr
    · intro hr; norm_num [Complex.ext_iff] at hr

end Sub.S3978
