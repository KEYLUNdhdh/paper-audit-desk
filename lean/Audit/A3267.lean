import Mathlib

set_option autoImplicit false

namespace Audit.A3267

/-- Block diagonal rotation matrix with angles a and b. -/
noncomputable def blkRot (a b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cos a, -Real.sin a, 0, 0;
     Real.sin a, Real.cos a, 0, 0;
     0, 0, Real.cos b, -Real.sin b;
     0, 0, Real.sin b, Real.cos b]
theorem blkRot_mul (a b c d : ℝ) : blkRot a b * blkRot c d = blkRot (a + c) (b + d) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blkRot, Matrix.mul_apply, Fin.sum_univ_four, Real.cos_add, Real.sin_add] <;> ring
theorem blkRot_pow (a b : ℝ) (k : ℕ) : blkRot a b ^ k = blkRot (k * a) (k * b) := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blkRot]
  | succ k ih =>
    rw [pow_succ, ih, blkRot_mul]
    congr 1 <;> push_cast <;> ring
noncomputable def rotUnit : Matrix.GeneralLinearGroup (Fin 4) ℝ :=
  ⟨blkRot (2 * Real.pi / 7) (4 * Real.pi / 7),
   blkRot (-(2 * Real.pi / 7)) (-(4 * Real.pi / 7)), by
     rw [blkRot_mul]
     ext i j
     fin_cases i <;> fin_cases j <;> simp [blkRot], by
     rw [blkRot_mul]
     ext i j
     fin_cases i <;> fin_cases j <;> simp [blkRot]⟩
theorem rotUnit_pow_seven : rotUnit ^ 7 = 1 := by
  apply Units.ext
  show (blkRot (2 * Real.pi / 7) (4 * Real.pi / 7)) ^ 7 = 1
  rw [blkRot_pow]
  have h1 : ((7 : ℕ) : ℝ) * (2 * Real.pi / 7) = 2 * Real.pi := by push_cast; ring
  have h2 : ((7 : ℕ) : ℝ) * (4 * Real.pi / 7) = 2 * (2 * Real.pi) := by push_cast; ring
  have hcos4 : Real.cos (2 * (2 * Real.pi)) = 1 := by
    rw [show (2 : ℝ) * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring, Real.cos_add]
    simp [Real.cos_two_pi, Real.sin_two_pi]
  have hsin4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [show (2 : ℝ) * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring, Real.sin_add]
    simp [Real.cos_two_pi, Real.sin_two_pi]
  rw [h1, h2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blkRot, Real.cos_two_pi, Real.sin_two_pi, hcos4, hsin4]
theorem rotUnit_ne_one : rotUnit ≠ 1 := by
  intro h
  have hval : blkRot (2 * Real.pi / 7) (4 * Real.pi / 7) = 1 := congrArg Units.val h
  have h01 : blkRot (2 * Real.pi / 7) (4 * Real.pi / 7) 0 1 = 0 := by
    rw [hval]; simp
  simp [blkRot] at h01
  have hsin : 0 < Real.sin (2 * Real.pi / 7) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · have hpi : 0 < Real.pi := Real.pi_pos
      linarith [Real.pi_gt_three]
  linarith
theorem rotUnit_order : orderOf rotUnit = 7 := by
  have hdvd : orderOf rotUnit ∣ 7 := orderOf_dvd_iff_pow_eq_one.mpr rotUnit_pow_seven
  rcases (Nat.Prime.eq_one_or_self_of_dvd (by norm_num) _ hdvd) with h1 | h1
  · exfalso
    apply rotUnit_ne_one
    exact orderOf_eq_one_iff.mp h1
  · exact h1
/-- Lemma 7.1 as printed for real matrices. -/
def claim_1 : Prop :=
  ∀ (N p : ℕ), p.Prime → ∀ g : Matrix.GeneralLinearGroup (Fin N) ℝ, orderOf g = p → p ≤ N + 1
theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have := h 4 7 (by norm_num) rotUnit rotUnit_order
  omega
/-- Example after Theorem 5.1 for rank 5: kernel of the printed d14 matrix. -/
def claim_2 : Prop :=
  (∀ x : Fin 3 → ℚ, ((40 * x 0 - 15 * x 2 = 0) ∧ (40 * x 0 - 15 * x 1 = 0)) ↔
    ∃ c : ℚ, x = c • ![3, 8, 8]) ∧
  ((11520 : ℚ) / 3840 = 3) ∧ ((11520 : ℚ) / 1440 = 8)
theorem prove_claim_2 : claim_2 := by
  constructor
  · intro x
    constructor
    · intro hx
      refine ⟨x 1 / 8, ?_⟩
      funext i
      fin_cases i <;> simp <;> linarith [hx.1, hx.2]
    · rintro ⟨c, rfl⟩
      constructor <;> simp <;> ring
  · constructor <;> norm_num
/-- Example after Theorem 5.1 for rank 6: kernel of the printed d20 matrix. -/
def claim_3 : Prop :=
  (∀ x : Fin 7 → ℚ,
    ((96 * x 2 - 21 * x 6 = 0) ∧
     (3240 * x 0 - 21 * x 4 = 0) ∧
     (1440 * x 2 - 3 * x 5 = 0) ∧
     (18 * x 3 - 6 * x 5 = 0) ∧
     (-12960 * x 0 + 12 * x 5 = 0) ∧
     (-3240 * x 0 + 9 * x 3 = 0) ∧
     (-360 * x 1 + x 3 = 0) ∧
     (-4320 * x 0 + 12 * x 3 = 0) ∧
     (960 * x 2 - 6 * x 3 = 0) ∧
     (-216 * x 1 + 96 * x 2 = 0) ∧
     (-45 * x 0 + 45 * x 1 = 0) ∧
     (-2592 * x 0 + 1152 * x 2 = 0) ∧
     (-3240 * x 0 + 1440 * x 2 = 0) ∧
     (-432 * x 0 + 192 * x 2 = 0)) ↔
    ∃ c : ℚ, x = c • ![28, 28, 63, 10080, 4320, 30240, 288]) ∧
  ((28 : ℤ) * 103680 = 63 * 46080) ∧ (63 * 46080 = 10080 * 288) ∧
  (10080 * 288 = 4320 * 672) ∧ (4320 * 672 = 30240 * 96)
theorem prove_claim_3 : claim_3 := by
  constructor
  · intro x
    constructor
    · intro hx
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hx
      refine ⟨x 6 / 288, ?_⟩
      funext i
      fin_cases i <;> simp <;> linarith [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
    · rintro ⟨c, rfl⟩
      simp only [Pi.smul_apply]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
/-- Proof step in Theorem 6.1: kernel of the printed diff10 matrix. -/
def claim_4 : Prop :=
  ∀ x : Fin 7 → ℚ,
    (((-5) * x 0 - 5 * x 2 - x 4 = 0) ∧
     (-2 * x 1 + 2 * x 3 - 2 * x 4 = 0) ∧
     (2 * x 0 - 2 * x 1 + x 2 = 0) ∧
     (2 * x 2 + x 3 = 0) ∧
     (-x 0 - 2 * x 1 + x 2 + x 4 = 0) ∧
     (4 * x 1 - x 5 - x 6 = 0)) ↔
    ∃ a b : ℚ, x = a • ![0, 0, 0, 0, 0, 1, -1] + b • ![5, 1, -8, 16, 15, 2, 2]
theorem prove_claim_4 : claim_4 := by
  intro x
  constructor
  · intro hx
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx
    refine ⟨x 5 - 2 * x 1, x 1, ?_⟩
    funext i
    fin_cases i <;> simp <;> linarith [h1, h2, h3, h4, h5, h6]
  · rintro ⟨a, b, rfl⟩
    simp only [Pi.add_apply, Pi.smul_apply]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring
/-- Mass formula display for N = 6: the printed fraction sum. -/
def claim_5 : Prop :=
  (45047 / 1451520 : ℚ) - 10633 / 11520 + 6425 / 576 - 12541 / 192 +
  7438673 / 34560 - 3841271 / 8640 + 9238 / 15 - 266865 / 448 +
  14205227 / 34560 - 14081573 / 69120 + 830183 / 11520 - 205189 / 11520 +
  61213 / 20736 - 1169 / 3840 + 17 / 1008 - 1 / 2880 = 0
theorem prove_claim_5 : claim_5 := by
  unfold claim_5
  norm_num
/-- Mass formula display for N = 7: the printed fraction sum. -/
def claim_6 : Prop :=
  (-290879 / 107520 : ℚ) + 13994381 / 103680 - 31815503 / 13824 + 1362329683 / 69120 -
  6986939119 / 69120 + 7902421301 / 23040 - 340039739981 / 414720 +
  174175928729 / 120960 - 132108094091 / 69120 + 27016703389 / 13824 -
  13463035571 / 8640 + 14977461287 / 15360 - 22103821919 / 46080 +
  8522164169 / 46080 - 17886026827 / 322560 + 1764066533 / 138240 -
  101908213 / 46080 + 12961451 / 46080 - 10538393 / 414720 + 162617 / 103680 -
  721 / 11520 + 43 / 32256 = 0
theorem prove_claim_6 : claim_6 := by
  unfold claim_6
  norm_num
/-- Diagonal matrix with first entry -1 and all other entries 1. -/
def epsMat (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal (fun k => if k = 0 then -1 else 1)
theorem epsMat_transpose (N : ℕ) : Matrix.transpose (epsMat N) = epsMat N := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [epsMat, Matrix.transpose_apply]
  · simp [epsMat, Matrix.transpose_apply, hij, Ne.symm hij]
/-- Proof step of Lemma 7.2: entrywise action of the diagonal sign matrix. -/
def claim_7 : Prop :=
  ∀ (N : ℕ) (m : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ), Matrix.IsSymm m → ∀ (i j : Fin (N + 1)),
    (Matrix.transpose (epsMat N) * m * epsMat N) i j =
      if (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) then -m i j else m i j
theorem prove_claim_7 : claim_7 := by
  intro N m _hm i j
  have hentry : (Matrix.transpose (epsMat N) * m * epsMat N) i j =
      (if i = 0 then -1 else 1) * m i j * (if j = 0 then -1 else 1) := by
    rw [epsMat_transpose]
    simp [epsMat, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [hentry]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]
/-- Theorem 7.3 part (iii) for rank 7 with rational coefficients. -/
def claim_8 : Prop :=
  ∀ m : ℕ,
    ((m = 0 ∨ m = 5 ∨ m = 11 ∨ m = 14 ∨ m = 15) →
      Nonempty (↥(groupCohomology (Rep.trivial ℚ (Matrix.SpecialLinearGroup (Fin 7) ℤ) ℚ) m) ≃ₗ[ℚ] ℚ)) ∧
    ((¬ (m = 0 ∨ m = 5 ∨ m = 11 ∨ m = 14 ∨ m = 15)) →
      Subsingleton ↥(groupCohomology (Rep.trivial ℚ (Matrix.SpecialLinearGroup (Fin 7) ℤ) ℚ) m))

end Audit.A3267
