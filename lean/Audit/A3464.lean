import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3464

open scoped BigOperators

noncomputable def cv {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i => W i j)

noncomputable def l21 {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ j, ‖cv W j‖

noncomputable def fsq {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ j, ‖cv W j‖ ^ 2

theorem fsq_eq_entries {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    fsq W = ∑ i, ∑ j, (W i j) ^ 2 := by
  rw [fsq]
  simp only [cv, EuclideanSpace.real_norm_sq_eq]
  rw [Finset.sum_comm]

noncomputable def obj {m n : ℕ} (a : ℝ) (Q W : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  a * l21 W + (1 / 2 : ℝ) * fsq (W - Q)

theorem cvsub {m n : ℕ} (W Q : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    cv (W - Q) j = cv W j - cv Q j := by
  ext i
  rfl

noncomputable def vecObj {m : ℕ} (a : ℝ) (q : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin m)) : ℝ :=
  a * ‖w‖ + (1 / 2 : ℝ) * ‖w - q‖ ^ 2

theorem vec_lower {m : ℕ} (a : ℝ) (q w : EuclideanSpace ℝ (Fin m)) :
    a * ‖w‖ + (1 / 2 : ℝ) * (‖w‖ - ‖q‖) ^ 2 ≤ vecObj a q w := by
  have hi : inner ℝ w q ≤ ‖w‖ * ‖q‖ := real_inner_le_norm w q
  have hs : ‖w - q‖ ^ 2 = ‖w‖ ^ 2 - 2 * inner ℝ w q + ‖q‖ ^ 2 := norm_sub_sq_real w q
  rw [vecObj, hs]
  nlinarith

theorem vec_unique {m : ℕ} {a : ℝ} (ha : 0 < a) (q : EuclideanSpace ℝ (Fin m)) :
    ∀ w, (∀ v, vecObj a q w ≤ vecObj a q v) →
      w = if a < ‖q‖ then ((‖q‖ - a) / ‖q‖) • q else 0 := by
  intro w hw
  by_cases h : a < ‖q‖
  · have ht : 0 < ‖q‖ := lt_trans ha h
    have hc : 0 < ‖q‖ - a := sub_pos.mpr h
    let w0 := ((‖q‖ - a) / ‖q‖) • q
    have hw0n : ‖w0‖ = ‖q‖ - a := by
      dsimp [w0]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hc ht)]
      field_simp [ne_of_gt ht]
    have hw0d : ‖w0 - q‖ = a := by
      dsimp [w0]
      have hcalc : ((‖q‖ - a) / ‖q‖) • q - q = (-(a / ‖q‖)) • q := by
        ext i
        simp [sub_eq_add_neg]
        field_simp [ne_of_gt ht]
        ring
      rw [hcalc, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos ha ht)]
      simp [ne_of_gt ht]
    have hval0 : vecObj a q w0 = a * ‖q‖ - (1 / 2 : ℝ) * a ^ 2 := by
      rw [vecObj, hw0n, hw0d]
      ring
    have hle : vecObj a q w ≤ a * ‖q‖ - (1 / 2 : ℝ) * a ^ 2 := by
      rw [← hval0]
      exact hw w0
    have hlow := vec_lower a q w
    have halg : a * ‖w‖ + (1 / 2 : ℝ) * (‖w‖ - ‖q‖) ^ 2 =
        (1 / 2 : ℝ) * (‖w‖ - (‖q‖ - a)) ^ 2 + a * ‖q‖ - (1 / 2 : ℝ) * a ^ 2 := by
      ring
    have hs_eq : ‖w‖ = ‖q‖ - a := by
      have : (1 / 2 : ℝ) * (‖w‖ - (‖q‖ - a)) ^ 2 ≤ 0 := by nlinarith
      nlinarith [sq_nonneg (‖w‖ - (‖q‖ - a))]
    have hi_eq : inner ℝ w q = ‖w‖ * ‖q‖ := by
      have hi : inner ℝ w q ≤ ‖w‖ * ‖q‖ := real_inner_le_norm w q
      have hs : ‖w - q‖ ^ 2 = ‖w‖ ^ 2 - 2 * inner ℝ w q + ‖q‖ ^ 2 := norm_sub_sq_real w q
      rw [vecObj, hs] at hle
      nlinarith
    have hpar := (inner_eq_norm_mul_iff_real.mp hi_eq)
    rw [hs_eq] at hpar
    have hw' : w = ((‖q‖ - a) / ‖q‖) • q := by
      have hscaled : ‖q‖ • w = (‖q‖ - a) • q := hpar
      have hscaled' := congrArg (fun x : EuclideanSpace ℝ (Fin m) => ‖q‖⁻¹ • x) hscaled
      have hscalar : ‖q‖⁻¹ * (‖q‖ - a) = (‖q‖ - a) / ‖q‖ := by
        field_simp [ne_of_gt ht]
      simpa [smul_smul, hscalar, inv_mul_cancel₀ (ne_of_gt ht)] using hscaled'
    rw [if_pos h]
    exact hw'
  · have ht : ‖q‖ ≤ a := le_of_not_gt h
    have hval0 : vecObj a q (0 : EuclideanSpace ℝ (Fin m)) = (1 / 2 : ℝ) * ‖q‖ ^ 2 := by
      simp [vecObj]
    have hle : vecObj a q w ≤ (1 / 2 : ℝ) * ‖q‖ ^ 2 := by
      rw [← hval0]
      exact hw 0
    have hmul : ‖q‖ * ‖w‖ ≤ a * ‖w‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg w)
    have hlow := vec_lower a q w
    have hs0 : ‖w‖ = 0 := by
      nlinarith [sq_nonneg ‖w‖]
    rw [if_neg h]
    exact norm_eq_zero.mp hs0

theorem obj_sum {m n : ℕ} (a : ℝ) (Q W : Matrix (Fin m) (Fin n) ℝ) :
    obj a Q W = ∑ j, vecObj a (cv Q j) (cv W j) := by
  rw [obj, l21, fsq]
  simp only [cvsub]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [vecObj]

def repl {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (j : Fin n)
    (v : EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin n) ℝ :=
  fun i k => if k = j then v i else W i k

def claim_1 : Prop :=
  ∀ {m n : ℕ}, ∀ (a : ℝ), 0 < a →
    ∀ (Q Wstar : Matrix (Fin m) (Fin n) ℝ),
      (∀ W, obj a Q Wstar ≤ obj a Q W) →
      ∀ j : Fin n,
        cv Wstar j = if a < ‖cv Q j‖ then ((‖cv Q j‖ - a) / ‖cv Q j‖) • cv Q j else 0

theorem prove_claim_1 : claim_1 := by
  intro m n a ha Q Wstar hmin j
  apply vec_unique ha (cv Q j) (cv Wstar j)
  intro v
  let W' := repl Wstar j v
  have hm := hmin W'
  have hcvW' : cv W' j = v := by
    ext i
    simp [cv, W', repl]
  have hcvW'k : ∀ k, k ≠ j → cv W' k = cv Wstar k := by
    intro k hk
    ext i
    simp [cv, W', repl, hk]
  have hdiff : obj a Q W' - obj a Q Wstar =
      vecObj a (cv Q j) v - vecObj a (cv Q j) (cv Wstar j) := by
    rw [obj_sum, obj_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [hcvW']
    · intro k hk hkj
      rw [hcvW'k k hkj, sub_self]
  have hnonneg : 0 ≤ obj a Q W' - obj a Q Wstar := sub_nonneg.mpr hm
  rw [hdiff] at hnonneg
  exact sub_nonneg.mp hnonneg

end Audit.A3464
