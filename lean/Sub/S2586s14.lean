import Mathlib
import Audit.A2586
import Audit.A2586s14

set_option autoImplicit false

namespace Sub.S2586s14

lemma aux_toReal_apply {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    Audit.A2586s14.ToRealMatrix W i j = (W i j : ℝ) :=
  rfl

lemma aux_cast_mul_transpose {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    (((X * Y.transpose) i j : ℤ) : ℝ) =
      (Audit.A2586s14.ToRealMatrix X * (Audit.A2586s14.ToRealMatrix Y).transpose) i j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, aux_toReal_apply, Int.cast_sum,
    Int.cast_mul]

lemma aux_real_of_int {n k : ℕ} {U : Matrix (Fin n) (Fin n) ℤ}
    (hU : Audit.A2586s14.IsWeighingMatrixInt k U) :
    Audit.A2586s14.IsWeighingMatrixReal k (Audit.A2586s14.ToRealMatrix U) := by
  obtain ⟨hent, hprod⟩ := hU
  refine ⟨?_, ?_⟩
  · intro i j
    rw [aux_toReal_apply]
    rcases hent i j with h | h | h
    · left
      simp [h]
    · right
      left
      simp [h]
    · right
      right
      simp [h]
  · ext i j
    rw [← aux_cast_mul_transpose]
    have hh := congrFun (congrFun hprod i) j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one] at hh ⊢
      exact_mod_cast hh
    · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hij, mul_zero] at hh ⊢
      exact_mod_cast hh

lemma aux_int_of_real {n k : ℕ} {U : Matrix (Fin n) (Fin n) ℤ}
    (hU : Audit.A2586s14.IsWeighingMatrixReal k (Audit.A2586s14.ToRealMatrix U)) :
    Audit.A2586s14.IsWeighingMatrixInt k U := by
  obtain ⟨hent, hprod⟩ := hU
  refine ⟨?_, ?_⟩
  · intro i j
    have hh := hent i j
    rw [aux_toReal_apply] at hh
    rcases hh with h | h | h
    · left
      exact_mod_cast h
    · right
      left
      exact_mod_cast h
    · right
      right
      exact_mod_cast h
  · ext i j
    have hh := congrFun (congrFun hprod i) j
    rw [← aux_cast_mul_transpose] at hh
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one] at hh ⊢
      exact_mod_cast hh
    · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hij, mul_zero] at hh ⊢
      exact_mod_cast hh

lemma aux_mem_iff {p n : ℕ} {W : Matrix (Fin n) (Fin n) ℤ} {x : Fin n → ZMod p} :
    x ∈ Audit.A2586.dualOf p W ↔ Audit.A2586s14.InDualFp p W x := by
  constructor
  · intro hx y hy
    exact hx y hy
  · intro hx y hy
    exact hx y hy

lemma aux_unb_of_are {n k : ℕ} {W₁ W₂ : Matrix (Fin n) (Fin n) ℤ} (i0 : Fin n)
    (hare : Audit.A2586s14.AreUnbiased k W₁ W₂) :
    Audit.A2586.weighUnb (Fin n) k W₁ W₂ := by
  obtain ⟨hW1i, hW2i, hAi0⟩ := hare
  by_cases hk0 : k = 0
  · subst hk0
    have hW1 : Audit.A2586.weighIs (Fin n) 0 W₁ := hW1i
    have hW2 : Audit.A2586.weighIs (Fin n) 0 W₂ := hW2i
    have hz1 : W₁ = 0 := Audit.A2586.a16_weigh_zero hW1
    have hz2 : W₂ = 0 := Audit.A2586.a16_weigh_zero hW2
    refine ⟨0, 0, rfl, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro i j
        simp
      · simp
    · rw [hz1, hz2]
      simp
  · obtain ⟨hAent0, hAprod0⟩ := hAi0
    set A : Matrix (Fin n) (Fin n) ℝ :=
      (1 / Real.sqrt (k : ℝ)) •
        (Audit.A2586s14.ToRealMatrix W₁ * (Audit.A2586s14.ToRealMatrix W₂).transpose) with hAdef
    have hAent : ∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1 := hAent0
    have hAprod : A * A.transpose = (k : ℝ) • 1 := hAprod0
    have hkpos_nat : 0 < k := Nat.pos_of_ne_zero hk0
    have hkpos_real : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos_nat
    have hkne_real : (k : ℝ) ≠ 0 := ne_of_gt hkpos_real
    have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkpos_real
    have hsqrtne : Real.sqrt (k : ℝ) ≠ 0 := ne_of_gt hsqrt_pos
    have hAapply : ∀ i j, A i j =
        (1 / Real.sqrt (k : ℝ)) * (((W₁ * W₂.transpose) i j : ℤ) : ℝ) := by
      intro i j
      simp only [hAdef, Matrix.smul_apply, smul_eq_mul]
      rw [← aux_cast_mul_transpose]
    have hrow : ∑ j, A i0 j * A i0 j = (k : ℝ) := by
      have hh := congrFun (congrFun hAprod i0) i0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply_eq, mul_one] at hh
      exact hh
    obtain ⟨j0, hj0⟩ : ∃ j, A i0 j ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      have hsum0 : ∑ j, A i0 j * A i0 j = 0 := by simp [hcon]
      rw [hsum0] at hrow
      exact hkne_real hrow.symm
    have hjpm : A i0 j0 = 1 ∨ A i0 j0 = -1 := by
      rcases hAent i0 j0 with h | h | h
      · exact Or.inr h
      · exact absurd h hj0
      · exact Or.inl h
    have hbA : (((W₁ * W₂.transpose) i0 j0 : ℤ) : ℝ) =
        Real.sqrt (k : ℝ) * A i0 j0 := by
      rw [hAapply i0 j0, one_div, ← mul_assoc, mul_inv_cancel₀ hsqrtne, one_mul]
    obtain ⟨m, hsqrtm⟩ : ∃ m : ℕ, Real.sqrt (k : ℝ) = (m : ℝ) := by
      rcases hjpm with hA1 | hA1
      · have hb_eq : (((W₁ * W₂.transpose) i0 j0 : ℤ) : ℝ) = Real.sqrt (k : ℝ) := by
          rw [hbA, hA1, mul_one]
        have hnn : 0 ≤ (W₁ * W₂.transpose) i0 j0 := by
          have hr : (0 : ℝ) ≤ (((W₁ * W₂.transpose) i0 j0 : ℤ) : ℝ) := by
            rw [hb_eq]
            exact Real.sqrt_nonneg _
          exact_mod_cast hr
        refine ⟨((W₁ * W₂.transpose) i0 j0).toNat, ?_⟩
        calc Real.sqrt (k : ℝ) = (((W₁ * W₂.transpose) i0 j0 : ℤ) : ℝ) := hb_eq.symm
          _ = ((((W₁ * W₂.transpose) i0 j0).toNat : ℕ) : ℝ) := by
              exact_mod_cast (Int.toNat_of_nonneg hnn).symm
      · have hb_eq : (((W₁ * W₂.transpose) i0 j0 : ℤ) : ℝ) = -Real.sqrt (k : ℝ) := by
          rw [hbA, hA1, mul_neg, mul_one]
        have hnn : 0 ≤ -((W₁ * W₂.transpose) i0 j0) := by
          have hr : (0 : ℝ) ≤ -(((W₁ * W₂.transpose) i0 j0 : ℤ) : ℝ) := by
            rw [hb_eq]
            simp
          exact_mod_cast hr
        refine ⟨(-((W₁ * W₂.transpose) i0 j0)).toNat, ?_⟩
        calc Real.sqrt (k : ℝ) = -(((W₁ * W₂.transpose) i0 j0 : ℤ) : ℝ) := by
              rw [hb_eq, neg_neg]
          _ = ((((-((W₁ * W₂.transpose) i0 j0)).toNat : ℕ)) : ℝ) := by
              exact_mod_cast (Int.toNat_of_nonneg hnn).symm
    have hk_eq : k = m * m := by
      have hkr : (k : ℝ) = (m : ℝ) * (m : ℝ) := by
        calc (k : ℝ) = Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) :=
              (Real.mul_self_sqrt hkpos_real.le).symm
          _ = (m : ℝ) * (m : ℝ) := by rw [hsqrtm]
      have hkr2 : (k : ℝ) = ((m * m : ℕ) : ℝ) := by
        rw [Nat.cast_mul]
        exact hkr
      exact_mod_cast hkr2
    have hexU : ∀ i j, ∃ u : ℤ, (u = -1 ∨ u = 0 ∨ u = 1) ∧ (u : ℝ) = A i j := by
      intro i j
      rcases hAent i j with h | h | h
      · exact ⟨-1, Or.inl rfl, by simp [h]⟩
      · exact ⟨0, Or.inr (Or.inl rfl), by simp [h]⟩
      · exact ⟨1, Or.inr (Or.inr rfl), by simp [h]⟩
    choose Ufun hUent hUreal using hexU
    set U : Matrix (Fin n) (Fin n) ℤ := Matrix.of Ufun with hUdef
    have hUent2 : ∀ i j, U i j = -1 ∨ U i j = 0 ∨ U i j = 1 := fun i j => hUent i j
    have hUreal2 : ∀ i j, ((U i j : ℤ) : ℝ) = A i j := fun i j => hUreal i j
    have hProdEq : W₁ * W₂.transpose = (m : ℤ) • U := by
      ext i j
      simp only [Matrix.smul_apply, smul_eq_mul]
      have hreal_eq : (((W₁ * W₂.transpose) i j : ℤ) : ℝ) =
          (m : ℝ) * ((U i j : ℤ) : ℝ) := by
        calc (((W₁ * W₂.transpose) i j : ℤ) : ℝ) =
              Real.sqrt (k : ℝ) * A i j := by
              rw [hAapply i j, one_div, ← mul_assoc, mul_inv_cancel₀ hsqrtne, one_mul]
          _ = (m : ℝ) * ((U i j : ℤ) : ℝ) := by rw [hsqrtm, ← hUreal2 i j]
      have hint_eq : (W₁ * W₂.transpose) i j = (m : ℤ) * U i j := by
        have hcast : (((W₁ * W₂.transpose) i j : ℤ) : ℝ) =
            (((m : ℤ) * U i j : ℤ) : ℝ) := by
          simp only [Int.cast_mul, Int.cast_natCast]
          exact hreal_eq
        exact_mod_cast hcast
      exact hint_eq
    have hToRealU : Audit.A2586s14.ToRealMatrix U = A := by
      ext a b
      rw [aux_toReal_apply]
      exact hUreal2 a b
    have hUreal : Audit.A2586s14.IsWeighingMatrixReal k (Audit.A2586s14.ToRealMatrix U) := by
      rw [hToRealU]
      exact ⟨hAent, hAprod⟩
    have hUweigh : Audit.A2586.weighIs (Fin n) k U := aux_int_of_real hUreal
    exact ⟨m, U, hk_eq, hUweigh, hProdEq⟩

theorem solution : Audit.A2586.claim_14 ↔ Audit.A2586s14.claim_1 := by
  constructor
  · intro h14 n k p W₁ W₂ hp hp5 hare hkp i
    have hunb := aux_unb_of_are i hare
    have hkmod : k % p = 0 := by
      unfold Nat.ModEq at hkp
      simpa using hkp
    have hW1 : Audit.A2586.weighIs (Fin n) k W₁ := hare.1
    have hW2 : Audit.A2586.weighIs (Fin n) k W₂ := hare.2.1
    have hmem := h14 p n k W₁ W₂ hp hp5 hW1 hW2 hunb hkmod i
    exact aux_mem_iff.mp hmem
  · intro _
    exact Audit.A2586.prove_claim_14

end Sub.S2586s14
