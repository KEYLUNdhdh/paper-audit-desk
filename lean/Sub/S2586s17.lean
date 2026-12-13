import Mathlib
import Audit.A2586
import Audit.A2586s17

set_option autoImplicit false

namespace Sub.S2586s17

noncomputable def auxI2R {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => (W i j : ℝ))

noncomputable def auxR2I {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of (fun i j => if W i j = 1 then 1 else if W i j = -1 then -1 else 0)

lemma auxSqrt9 : Real.sqrt (((9 : ℕ) : ℝ)) = ((3 : ℕ) : ℝ) := by
  have h9 : (((9 : ℕ) : ℝ)) = (((3 : ℕ) : ℝ)) ^ 2 := by norm_num
  rw [h9]
  exact Real.sqrt_sq (Nat.cast_nonneg 3)

lemma auxI2R_mul_transpose {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) :
    auxI2R (A * B.transpose) = auxI2R A * (auxI2R B).transpose := by
  ext i j
  simp only [auxI2R, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Int.cast_sum, Int.cast_mul]

lemma auxI2R_nine {n : ℕ} :
    auxI2R ((9 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) =
      (((9 : ℕ) : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [auxI2R]
  · simp [auxI2R, hij]

lemma auxI2R_three_smul {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) :
    auxI2R ((3 : ℤ) • U) = (((3 : ℕ) : ℝ)) • auxI2R U := by
  ext i j
  simp [auxI2R, Matrix.smul_apply, smul_eq_mul]

lemma auxI2R_inj {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℤ}
    (h : auxI2R X = auxI2R Y) : X = Y := by
  ext i j
  have hh := congrFun (congrFun h i) j
  simp only [auxI2R, Matrix.of_apply] at hh
  exact_mod_cast hh

lemma auxI2R_isWeighing {n : ℕ} {W : Matrix (Fin n) (Fin n) ℤ}
    (h : Audit.A2586.IsW9 n W) :
    Audit.A2586s17.IsWeighingMatrix n 9 (auxI2R W) := by
  obtain ⟨hent, hprod⟩ := h
  refine ⟨?_, ?_⟩
  · intro i j
    rcases hent i j with hh | hh | hh
    · right
      right
      simp [auxI2R, hh]
    · left
      simp [auxI2R, hh]
    · right
      left
      simp [auxI2R, hh]
  · have e : auxI2R W * (auxI2R W).transpose = auxI2R (W * W.transpose) :=
      (auxI2R_mul_transpose W W).symm
    rw [e, hprod, auxI2R_nine]

lemma auxR2I_entries {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hent : ∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1) :
    ∀ i j, auxR2I W i j = -1 ∨ auxR2I W i j = 0 ∨ auxR2I W i j = 1 := by
  intro i j
  by_cases h1 : W i j = 1
  · have he : auxR2I W i j = 1 := by
      simp only [auxR2I, Matrix.of_apply, if_pos h1]
    rw [he]
    exact Or.inr (Or.inr rfl)
  · by_cases h2 : W i j = -1
    · have he : auxR2I W i j = -1 := by
        simp only [auxR2I, Matrix.of_apply, if_neg h1, if_pos h2]
      rw [he]
      exact Or.inl rfl
    · have he : auxR2I W i j = 0 := by
        simp only [auxR2I, Matrix.of_apply, if_neg h1, if_neg h2]
      rw [he]
      exact Or.inr (Or.inl rfl)

lemma auxI2R_auxR2I {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hent : ∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1) :
    auxI2R (auxR2I W) = W := by
  ext i j
  rcases hent i j with hh | hh | hh
  · have h1 : W i j ≠ 1 := by
      rw [hh]
      norm_num
    have h2 : W i j ≠ -1 := by
      rw [hh]
      norm_num
    have he : auxR2I W i j = 0 := by
      simp only [auxR2I, Matrix.of_apply, if_neg h1, if_neg h2]
    simp only [auxI2R, Matrix.of_apply, he, hh, Int.cast_zero]
  · have he : auxR2I W i j = 1 := by
      simp only [auxR2I, Matrix.of_apply, if_pos hh]
    simp only [auxI2R, Matrix.of_apply, he, hh, Int.cast_one]
  · have h1 : W i j ≠ 1 := by
      rw [hh]
      norm_num
    have he : auxR2I W i j = -1 := by
      simp only [auxR2I, Matrix.of_apply, if_neg h1, if_pos hh]
    simp only [auxI2R, Matrix.of_apply, he, hh, Int.cast_neg, Int.cast_one]

lemma auxR2I_isW9 {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (h : Audit.A2586s17.IsWeighingMatrix n 9 W) :
    Audit.A2586.IsW9 n (auxR2I W) := by
  obtain ⟨hent, hprod⟩ := h
  refine ⟨auxR2I_entries hent, ?_⟩
  apply auxI2R_inj
  have e : auxI2R (auxR2I W * (auxR2I W).transpose) = W * W.transpose := by
    rw [auxI2R_mul_transpose, auxI2R_auxR2I hent]
  rw [e, hprod, auxI2R_nine]

lemma auxPair_to_real {n : ℕ} (h : Audit.A2586.Pair9 n) :
    ∃ W₁ W₂ : Matrix (Fin n) (Fin n) ℝ,
      Audit.A2586s17.AreUnbiasedWeighingMatrices n 9 W₁ W₂ := by
  obtain ⟨W₁, W₂, h₁, h₂, U, hU, hprod⟩ := h
  refine ⟨auxI2R W₁, auxI2R W₂, auxI2R_isWeighing h₁, auxI2R_isWeighing h₂, ?_⟩
  have hc : (1 / ((3 : ℕ) : ℝ)) * ((3 : ℕ) : ℝ) = 1 := by norm_num
  have hS : (1 / Real.sqrt (((9 : ℕ) : ℝ))) •
        (auxI2R W₁ * (auxI2R W₂).transpose) = auxI2R U := by
    calc (1 / Real.sqrt (((9 : ℕ) : ℝ))) • (auxI2R W₁ * (auxI2R W₂).transpose)
        = (1 / ((3 : ℕ) : ℝ)) • (((3 : ℕ) : ℝ) • auxI2R U) := by
          rw [auxSqrt9, ← auxI2R_mul_transpose, hprod, auxI2R_three_smul]
      _ = auxI2R U := by
          rw [smul_smul, hc, one_smul]
  rw [hS]
  exact auxI2R_isWeighing hU

lemma auxReal_to_pair {n : ℕ}
    (h : ∃ W₁ W₂ : Matrix (Fin n) (Fin n) ℝ,
      Audit.A2586s17.AreUnbiasedWeighingMatrices n 9 W₁ W₂) :
    Audit.A2586.Pair9 n := by
  obtain ⟨W₁, W₂, h₁, h₂, hS⟩ := h
  refine ⟨auxR2I W₁, auxR2I W₂, auxR2I_isW9 h₁, auxR2I_isW9 h₂, ?_⟩
  refine ⟨auxR2I ((1 / Real.sqrt (((9 : ℕ) : ℝ))) • (W₁ * W₂.transpose)),
    auxR2I_isW9 hS, ?_⟩
  apply auxI2R_inj
  have hc : ((3 : ℕ) : ℝ) * (1 / ((3 : ℕ) : ℝ)) = 1 := by norm_num
  have eL : auxI2R (auxR2I W₁ * (auxR2I W₂).transpose) = W₁ * W₂.transpose := by
    rw [auxI2R_mul_transpose, auxI2R_auxR2I h₁.1, auxI2R_auxR2I h₂.1]
  have eR : auxI2R ((3 : ℤ) •
        auxR2I ((1 / Real.sqrt (((9 : ℕ) : ℝ))) • (W₁ * W₂.transpose))) =
      W₁ * W₂.transpose := by
    calc auxI2R ((3 : ℤ) •
          auxR2I ((1 / Real.sqrt (((9 : ℕ) : ℝ))) • (W₁ * W₂.transpose)))
        = ((3 : ℕ) : ℝ) • auxI2R
          (auxR2I ((1 / Real.sqrt (((9 : ℕ) : ℝ))) • (W₁ * W₂.transpose))) :=
          auxI2R_three_smul _
      _ = ((3 : ℕ) : ℝ) •
          ((1 / Real.sqrt (((9 : ℕ) : ℝ))) • (W₁ * W₂.transpose)) := by
          rw [auxI2R_auxR2I hS.1]
      _ = W₁ * W₂.transpose := by
          rw [auxSqrt9, smul_smul, hc, one_smul]
  rw [eL, eR]

theorem solution : Audit.A2586.claim_17 ↔ Audit.A2586s17.claim_1 := by
  constructor
  · intro h
    obtain ⟨h13, hsmall⟩ := h
    refine ⟨auxPair_to_real h13, ?_⟩
    intro m hm0 hm13 hex
    exact hsmall m hm0 hm13 (auxReal_to_pair hex)
  · intro h
    obtain ⟨h13, hsmall⟩ := h
    refine ⟨auxReal_to_pair h13, ?_⟩
    intro n hn1 hn13 hpair
    exact hsmall n hn1 hn13 (auxPair_to_real hpair)

end Sub.S2586s17
