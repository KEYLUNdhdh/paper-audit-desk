import Mathlib
import Audit.A2596
import Audit.A2596s16

set_option autoImplicit false

namespace Sub.S2596s16

theorem solution : Audit.A2596.claim_16 ↔ Audit.A2596s16.claim_1 := by
  constructor
  · intro h
    obtain ⟨hpair, -⟩ := h
    obtain ⟨W₁, W₂, hW₁, hW₂, U, hU, hprod⟩ := hpair
    have hW₁' : Audit.A2596s16.IsWeighingMatrix 13 9 W₁ := by
      refine ⟨?_, ?_⟩
      · intro i j
        rcases hW₁.1 i j with hh | hh | hh
        · exact Or.inr (Or.inr hh)
        · exact Or.inl hh
        · exact Or.inr (Or.inl hh)
      · simpa using hW₁.2
    have hW₂' : Audit.A2596s16.IsWeighingMatrix 13 9 W₂ := by
      refine ⟨?_, ?_⟩
      · intro i j
        rcases hW₂.1 i j with hh | hh | hh
        · exact Or.inr (Or.inr hh)
        · exact Or.inl hh
        · exact Or.inr (Or.inl hh)
      · simpa using hW₂.2
    have hsqrt : Real.sqrt (((9 : ℕ) : ℝ)) = 3 := by
      have h9 : (((9 : ℕ) : ℝ)) = (3 : ℝ) ^ 2 := by norm_num
      rw [h9, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    have hMeq : (Real.sqrt (((9 : ℕ) : ℝ)))⁻¹ •
        Matrix.of (fun i j => ((W₁ * W₂.transpose) i j : ℝ)) =
        Matrix.of (fun i j => (U i j : ℝ)) := by
      ext i j
      have hentry : (W₁ * W₂.transpose) i j = 3 * U i j := by
        have hh := congrFun (congrFun hprod i) j
        simpa [Matrix.smul_apply, smul_eq_mul] using hh
      have hentryR : (((W₁ * W₂.transpose) i j : ℤ) : ℝ) = 3 * (U i j : ℝ) := by
        rw [hentry]
        simp
      simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      rw [hsqrt, hentryR, ← mul_assoc,
        inv_mul_cancel₀ (show (3 : ℝ) ≠ 0 by norm_num), one_mul]
    have hReal : Audit.A2596s16.IsWeighingMatrixReal 13 9
        ((Real.sqrt (((9 : ℕ) : ℝ)))⁻¹ •
          Matrix.of (fun i j => ((W₁ * W₂.transpose) i j : ℝ))) := by
      rw [hMeq]
      refine ⟨?_, ?_⟩
      · intro i j
        simp only [Matrix.of_apply]
        rcases hU.1 i j with hh | hh | hh <;> rw [hh] <;> simp
      · ext i j
        have hhZ : (∑ k, U i k * U j k) = if i = j then (9 : ℤ) else 0 := by
          have hh := congrFun (congrFun hU.2 i) j
          by_cases hij : i = j
          · subst hij
            simpa [Matrix.mul_apply, Matrix.transpose_apply] using hh
          · simpa [Matrix.mul_apply, Matrix.transpose_apply, hij] using hh
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Matrix.smul_apply, smul_eq_mul]
        have hsumR : (∑ k, (U i k : ℝ) * (U j k : ℝ)) =
            ((∑ k, U i k * U j k : ℤ) : ℝ) := by simp
        rw [hsumR, hhZ]
        by_cases hij : i = j
        · subst hij
          simp
        · simp [hij]
    refine ⟨⟨W₁, W₂, hW₁', hW₂', hReal⟩, ?_⟩
    intro n hn
    obtain ⟨hn1, hn2⟩ := hn
    exfalso
    omega
  · intro _
    exact Audit.A2596.prove_claim_16

end Sub.S2596s16
