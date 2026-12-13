import Mathlib
import Audit.A2596
import Audit.A2596s17

set_option autoImplicit false

namespace Sub.S2596s17

lemma zzSqrt9 : Real.sqrt (((9 : ℕ) : ℝ)) = 3 := by
  rw [show (((9 : ℕ) : ℝ)) = (3 : ℝ) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

lemma zz9cast : (((9 : ℤ) : ℝ)) = (((9 : ℕ) : ℝ)) := by norm_num

lemma zz3cast : (((3 : ℤ) : ℝ)) = (3 : ℝ) := by norm_num

def zzR {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => (W i j : ℝ))

lemma zzR_apply {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    zzR W i j = (W i j : ℝ) := rfl

lemma zzR_entries {n : ℕ} {W : Matrix (Fin n) (Fin n) ℤ}
    (h : ∀ i j, W i j = -1 ∨ W i j = 0 ∨ W i j = 1) (i j : Fin n) :
    zzR W i j = 1 ∨ zzR W i j = -1 ∨ zzR W i j = 0 := by
  rcases h i j with hh | hh | hh
  · refine Or.inr (Or.inl ?_)
    rw [zzR_apply, hh]
    norm_num
  · refine Or.inr (Or.inr ?_)
    rw [zzR_apply, hh]
    norm_num
  · refine Or.inl ?_
    rw [zzR_apply, hh]
    norm_num

lemma zzR_mul_entry {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ} (i j : Fin n) :
    (zzR A * (zzR B).transpose) i j = ((A * B.transpose) i j : ℝ) := by
  simp only [zzR_apply, Matrix.mul_apply, Matrix.transpose_apply, Int.cast_sum, Int.cast_mul]

lemma zzIntWeigh {n : ℕ} {W : Matrix (Fin n) (Fin n) ℤ}
    (h : Audit.A2596.IsW9 n W) :
    Audit.A2596s17.IsWeighingMatrix n 9 (zzR W) := by
  refine ⟨fun i j => zzR_entries h.1 i j, ?_⟩
  ext i j
  rw [zzR_mul_entry]
  have hh := congrFun (congrFun h.2 i) j
  rw [hh]
  by_cases hij : i = j
  · subst hij
    simp only [zz9cast, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one,
      Int.cast_mul, Int.cast_one]
  · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hij, mul_zero,
      Int.cast_mul, Int.cast_zero]

lemma zzIntPair {n : ℕ} (h : Audit.A2596.Pair9 n) :
    Audit.A2596s17.ExistsPairUnbiasedWeightNine n := by
  obtain ⟨W1, W2, h1, h2, U, hU, hprod⟩ := h
  refine ⟨zzR W1, zzR W2, zzIntWeigh h1, zzIntWeigh h2, ?_⟩
  have hprod_entry : ∀ i j, (zzR W1 * (zzR W2).transpose) i j = (3 : ℝ) * (zzR U i j) := by
    intro i j
    rw [zzR_mul_entry]
    have hh := congrFun (congrFun hprod i) j
    rw [hh]
    simp only [zzR_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, zz3cast]
  have hVeq : (1 / Real.sqrt (((9 : ℕ) : ℝ))) • (zzR W1 * (zzR W2).transpose) = zzR U := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, zzSqrt9, hprod_entry]
    ring
  rw [hVeq]
  exact zzIntWeigh hU

noncomputable def zzZ {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of (fun i j => if W i j = 1 then (1 : ℤ) else if W i j = -1 then (-1 : ℤ) else 0)

lemma zzZ_apply {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    zzZ W i j = (if W i j = 1 then (1 : ℤ) else if W i j = -1 then (-1 : ℤ) else 0) := rfl

lemma zzZ_cast {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : ∀ i j, W i j = 1 ∨ W i j = -1 ∨ W i j = 0) (i j : Fin n) :
    ((zzZ W i j : ℤ) : ℝ) = W i j := by
  rcases hW i j with hh | hh | hh
  · have hz : zzZ W i j = 1 := by rw [zzZ_apply, if_pos hh]
    rw [hz, hh]
    norm_num
  · have hne : ¬ (W i j = 1) := by
      rw [hh]
      norm_num
    have hz : zzZ W i j = -1 := by rw [zzZ_apply, if_neg hne, if_pos hh]
    rw [hz, hh]
    norm_num
  · have hne1 : ¬ (W i j = 1) := by
      rw [hh]
      norm_num
    have hnem : ¬ (W i j = -1) := by
      rw [hh]
      norm_num
    have hz : zzZ W i j = 0 := by rw [zzZ_apply, if_neg hne1, if_neg hnem]
    rw [hz, hh]
    norm_num

lemma zzZ_mem {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : ∀ i j, W i j = 1 ∨ W i j = -1 ∨ W i j = 0) (i j : Fin n) :
    zzZ W i j = -1 ∨ zzZ W i j = 0 ∨ zzZ W i j = 1 := by
  have hc := zzZ_cast hW i j
  rcases hW i j with hh | hh | hh
  · refine Or.inr (Or.inr ?_)
    rw [hh] at hc
    exact_mod_cast hc
  · refine Or.inl ?_
    rw [hh] at hc
    exact_mod_cast hc
  · refine Or.inr (Or.inl ?_)
    rw [hh] at hc
    exact_mod_cast hc

lemma zzZ_mul_cast {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : ∀ i j, X i j = 1 ∨ X i j = -1 ∨ X i j = 0)
    (hY : ∀ i j, Y i j = 1 ∨ Y i j = -1 ∨ Y i j = 0) (i j : Fin n) :
    (((zzZ X * (zzZ Y).transpose) i j : ℤ) : ℝ) = (X * Y.transpose) i j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Int.cast_sum, Int.cast_mul,
    zzZ_cast hX, zzZ_cast hY]

lemma zzMatrixEqOfCast {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ}
    (h : ∀ i j, ((A i j : ℤ) : ℝ) = ((B i j : ℤ) : ℝ)) : A = B := by
  ext i j
  exact_mod_cast h i j

lemma zzRealWeigh {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (h : Audit.A2596s17.IsWeighingMatrix n 9 W) :
    Audit.A2596.IsW9 n (zzZ W) := by
  refine ⟨fun i j => zzZ_mem h.1 i j, ?_⟩
  apply zzMatrixEqOfCast
  intro i j
  rw [zzZ_mul_cast h.1 h.1 i j]
  have hh := congrFun (congrFun h.2 i) j
  rw [hh]
  by_cases hij : i = j
  · subst hij
    simp only [zz9cast, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one,
      Int.cast_mul, Int.cast_one]
  · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hij, mul_zero,
      Int.cast_mul, Int.cast_zero]

lemma zzRealPair {n : ℕ} (h : Audit.A2596s17.ExistsPairUnbiasedWeightNine n) :
    Audit.A2596.Pair9 n := by
  obtain ⟨W1, W2, h1, h2, hV⟩ := h
  refine ⟨zzZ W1, zzZ W2, zzRealWeigh h1, zzRealWeigh h2,
    zzZ ((1 / Real.sqrt (((9 : ℕ) : ℝ))) • (W1 * W2.transpose)), zzRealWeigh hV, ?_⟩
  apply zzMatrixEqOfCast
  intro i j
  rw [zzZ_mul_cast h1.1 h2.1 i j]
  have hRHS : ((((3 : ℤ) • zzZ ((1 / Real.sqrt (((9 : ℕ) : ℝ))) • (W1 * W2.transpose))) i j : ℤ) : ℝ) =
      (3 : ℝ) * (((1 / Real.sqrt (((9 : ℕ) : ℝ))) • (W1 * W2.transpose)) i j) := by
    simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, zz3cast, zzZ_cast hV.1]
  have hVentry : (((1 / Real.sqrt (((9 : ℕ) : ℝ))) • (W1 * W2.transpose)) i j) =
      (1 / 3) * ((W1 * W2.transpose) i j) := by
    simp only [Matrix.smul_apply, smul_eq_mul, zzSqrt9]
  rw [hRHS, hVentry]
  ring

theorem solution : Audit.A2596.claim_17 ↔ Audit.A2596s17.claim_1 := by
  constructor
  · intro h
    refine ⟨zzIntPair h.1, ?_⟩
    intro n hn hnR
    by_cases h13 : 13 ≤ n
    · exact h13
    · exfalso
      have hn13 : n < 13 := by omega
      have hn1 : 1 ≤ n := hn
      exact h.2 n hn1 hn13 (zzRealPair hnR)
  · intro h
    refine ⟨?_, ?_⟩
    · exact zzRealPair h.1
    · intro n hn1 hn13 hPairInt
      have hR := zzIntPair hPairInt
      have hle : 13 ≤ n := h.2 n (by omega) hR
      omega

end Sub.S2596s17
