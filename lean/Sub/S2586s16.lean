import Mathlib
import Audit.A2586
import Audit.A2586s16

set_option autoImplicit false

namespace Sub.S2586s16

theorem solution : Audit.A2586.claim_16 ↔ Audit.A2586s16.claim_1 := by
  have hs9 : Real.sqrt (((9 : ℕ) : ℝ)) = 3 := by
    have h9 : (((9 : ℕ) : ℝ)) = (3 : ℝ) ^ 2 := by norm_num
    rw [h9, Real.sqrt_sq (by norm_num)]
  have hWiff : ∀ (n : ℕ) (W : Matrix (Fin n) (Fin n) ℤ),
      Audit.A2586.IsW9 n W ↔ Audit.A2586s16.IsWeighingMatrix ℤ n 9 W := by
    intro n W
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro i j
        rcases h.1 i j with hh | hh | hh
        · exact Or.inr (Or.inr hh)
        · exact Or.inl hh
        · exact Or.inr (Or.inl hh)
      · simpa using h.2
    · intro h
      refine ⟨?_, ?_⟩
      · intro i j
        rcases h.1 i j with hh | hh | hh
        · exact Or.inr (Or.inl hh)
        · exact Or.inr (Or.inr hh)
        · exact Or.inl hh
      · simpa using h.2
  have hUnbiff : ∀ (n : ℕ) (W₁ W₂ : Matrix (Fin n) (Fin n) ℤ),
      Audit.A2586.Unb9 n W₁ W₂ ↔ Audit.A2586s16.AreUnbiased n 9 W₁ W₂ := by
    intro n W₁ W₂
    set V : Matrix (Fin n) (Fin n) ℝ :=
      ((Real.sqrt (((9 : ℕ) : ℝ)))⁻¹) •
        (Audit.A2586s16.castToRealMatrix n W₁ *
          Matrix.transpose (Audit.A2586s16.castToRealMatrix n W₂)) with hVdef
    have hVentry : ∀ i j, V i j =
        (3 : ℝ)⁻¹ * (((∑ c, W₁ i c * W₂ j c : ℤ) : ℝ)) := by
      intro i j
      have hsum : (∑ c, (W₁ i c : ℝ) * (W₂ j c : ℝ)) =
          (((∑ c, W₁ i c * W₂ j c : ℤ) : ℝ)) := by
        simp only [Int.cast_sum, Int.cast_mul]
      have hexp : V i j =
          (3 : ℝ)⁻¹ * (∑ c, (W₁ i c : ℝ) * (W₂ j c : ℝ)) := by
        rw [hVdef, hs9]
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
          Matrix.transpose_apply, Audit.A2586s16.castToRealMatrix, Matrix.of_apply]
      rw [hexp, hsum]
    constructor
    · intro h
      obtain ⟨U, hU, hprod⟩ := h
      have hVU : ∀ i j, V i j = (U i j : ℝ) := by
        intro i j
        rw [hVentry i j]
        have hentry := congrFun (congrFun hprod i) j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
          smul_eq_mul] at hentry
        rw [hentry]
        push_cast
        rw [← mul_assoc, inv_mul_cancel₀ (show (3 : ℝ) ≠ 0 by norm_num), one_mul]
      show Audit.A2586s16.IsWeighingMatrix ℝ n 9 V
      refine ⟨?_, ?_⟩
      · intro i j
        rw [hVU i j]
        rcases hU.1 i j with hh | hh | hh
        · rw [hh]
          exact Or.inr (Or.inr (by norm_num))
        · rw [hh]
          exact Or.inl (by norm_num)
        · rw [hh]
          exact Or.inr (Or.inl (by norm_num))
      · have hVmat : V = Matrix.of fun i j => (U i j : ℝ) := by
          ext a b
          simp only [Matrix.of_apply]
          exact hVU a b
        rw [hVmat]
        ext i j
        have hentry := congrFun (congrFun hU.2 i) j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
          smul_eq_mul, Matrix.one_apply] at hentry
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
        have hcast : (((∑ c, U i c * U j c : ℤ) : ℝ)) =
            (9 : ℝ) * (if i = j then (1 : ℝ) else 0) := by
          exact_mod_cast hentry
        have hsum : (∑ c, (U i c : ℝ) * (U j c : ℝ)) =
            (((∑ c, U i c * U j c : ℤ) : ℝ)) := by
          simp only [Int.cast_sum, Int.cast_mul]
        rw [hsum, hcast]
        norm_num
    · intro h
      have hVweigh : Audit.A2586s16.IsWeighingMatrix ℝ n 9 V := h
      obtain ⟨hent, hprodReal⟩ := hVweigh
      set U : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
        if V i j = 1 then 1 else if V i j = -1 then -1 else 0 with hUdef
      have hUcast : ∀ i j, (U i j : ℝ) = V i j := by
        intro i j
        rcases hent i j with hh | hh | hh
        · have h1 : ¬ V i j = 1 := by
            rw [hh]
            norm_num
          have h2 : ¬ V i j = -1 := by
            rw [hh]
            norm_num
          simp only [hUdef, Matrix.of_apply]
          rw [if_neg h1, if_neg h2, hh]
          norm_num
        · simp only [hUdef, Matrix.of_apply]
          rw [if_pos hh, hh]
          norm_num
        · have h1 : ¬ V i j = 1 := by
            rw [hh]
            norm_num
          simp only [hUdef, Matrix.of_apply]
          rw [if_neg h1, if_pos hh, hh]
          norm_num
      have hUent : ∀ i j, U i j = -1 ∨ U i j = 0 ∨ U i j = 1 := by
        intro i j
        rcases hent i j with hh | hh | hh
        · have h1 : ¬ V i j = 1 := by
            rw [hh]
            norm_num
          have h2 : ¬ V i j = -1 := by
            rw [hh]
            norm_num
          refine Or.inr (Or.inl ?_)
          simp only [hUdef, Matrix.of_apply]
          rw [if_neg h1, if_neg h2]
        · refine Or.inr (Or.inr ?_)
          simp only [hUdef, Matrix.of_apply]
          rw [if_pos hh]
        · have h1 : ¬ V i j = 1 := by
            rw [hh]
            norm_num
          refine Or.inl ?_
          simp only [hUdef, Matrix.of_apply]
          rw [if_neg h1, if_pos hh]
      refine ⟨U, ⟨hUent, ?_⟩, ?_⟩
      · ext i j
        have hentryR := congrFun (congrFun hprodReal i) j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
          smul_eq_mul, Matrix.one_apply] at hentryR
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
          smul_eq_mul, Matrix.one_apply]
        have hcast : (((∑ c, U i c * U j c : ℤ) : ℝ)) =
            (9 : ℝ) * (if i = j then (1 : ℝ) else 0) := by
          have hsum : (((∑ c, U i c * U j c : ℤ) : ℝ)) =
              ∑ c, V i c * V j c := by
            simp only [Int.cast_sum, Int.cast_mul, hUcast]
          rw [hsum]
          simpa using hentryR
        exact_mod_cast hcast
      · ext i j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
          smul_eq_mul]
        have hcast : (((∑ c, W₁ i c * W₂ j c : ℤ) : ℝ)) = (3 : ℝ) * (U i j : ℝ) := by
          rw [hUcast i j, hVentry i j, ← mul_assoc,
            mul_inv_cancel₀ (show (3 : ℝ) ≠ 0 by norm_num), one_mul]
        exact_mod_cast hcast
  constructor
  · intro h
    obtain ⟨hpair, -⟩ := h
    obtain ⟨W₁, W₂, h₁, h₂, hU⟩ := hpair
    refine ⟨⟨W₁, W₂, (hWiff 13 W₁).mp h₁, (hWiff 13 W₂).mp h₂,
      (hUnbiff 13 W₁ W₂).mp hU⟩, ?_⟩
    intro n hn hex
    obtain ⟨hle, heq⟩ := hn
    omega
  · intro h
    obtain ⟨hex, -⟩ := h
    obtain ⟨W₁, W₂, h₁, h₂, hU⟩ := hex
    refine ⟨⟨W₁, W₂, (hWiff 13 W₁).mpr h₁, (hWiff 13 W₂).mpr h₂,
      (hUnbiff 13 W₁ W₂).mpr hU⟩, ?_⟩
    exact Audit.A2586.prove_claim_16.2

end Sub.S2586s16
