import Mathlib

set_option autoImplicit false

namespace Audit.A3345

open scoped BigOperators
open Finset

/-! claim_13 只用 Mathlib 的 Lagrange 四平方定理，与下文的形式化嵌入 φ 及假设
    jacV (φ jacQ) < 1 无关，因此定义在它们之前。 -/

def claim_13 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n

theorem prove_claim_13 : claim_13 := fun n _ => Nat.sum_four_squares n


noncomputable def jacQ : RatFunc ℚ := RatFunc.X

noncomputable def jacH (n : ℕ) : RatFunc ℚ :=
  ∏ j ∈ range n, (1 + jacQ ^ (j + 1)) / (1 - jacQ ^ (j + 1))

theorem jacH_succ (n : ℕ) :
    jacH (n + 1) = jacH n * ((1 + jacQ ^ (n + 1)) / (1 - jacQ ^ (n + 1))) := by
  unfold jacH
  rw [Finset.prod_range_succ]

theorem jac_plus (j : ℕ) : 1 + jacQ ^ j ≠ 0 := by
  have hp : (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (1 + Polynomial.X ^ j) =
      1 + jacQ ^ j := by
    simp only [map_add, map_one, map_pow, RatFunc.algebraMap_X, jacQ]
  rw [← hp]
  rw [map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (Polynomial ℚ) (RatFunc ℚ))]
  intro h
  have hc := congrArg (fun p : Polynomial ℚ => p.eval 1) h
  norm_num at hc

theorem jac_minus (j : ℕ) (hj : 0 < j) : 1 - jacQ ^ j ≠ 0 := by
  have hp : (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (1 - Polynomial.X ^ j) =
      1 - jacQ ^ j := by
    simp only [map_sub, map_one, map_pow, RatFunc.algebraMap_X, jacQ]
  rw [← hp]
  rw [map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (Polynomial ℚ) (RatFunc ℚ))]
  intro h
  have hc := congrArg (fun p : Polynomial ℚ => p.eval 0) h
  simp [Nat.ne_of_gt hj] at hc

theorem jacH_ne (n : ℕ) : jacH n ≠ 0 :=
  prod_ne_zero_iff.mpr (fun j _ => div_ne_zero (jac_plus _) (jac_minus _ (Nat.succ_pos j)))

noncomputable def jacF₂ (n k : ℕ) : RatFunc ℚ :=
  2 * (-jacQ ^ (n + 1)) ^ k / (1 + jacQ ^ k) * (jacH k / jacH n)

noncomputable def jacG₂ (n k : ℕ) : RatFunc ℚ :=
  (-jacQ ^ (n + 1)) * (1 + jacQ ^ k) / (1 + jacQ ^ (n + 1)) * jacF₂ n k

noncomputable def jacTheta (n : ℕ) : RatFunc ℚ :=
  1 + ∑ k ∈ range n, 2 * (-jacQ) ^ ((k + 1) ^ 2)

def claim_2 : Prop :=
  ∀ n : ℕ, (∑ k ∈ range (n + 1), jacF₂ n k) = jacTheta n

theorem jacG₂_closed (n k : ℕ) :
    jacG₂ n k = 2 * (-jacQ ^ (n + 1)) ^ (k + 1) * jacH k /
      ((1 + jacQ ^ (n + 1)) * jacH n) := by
  unfold jacG₂ jacF₂
  rw [pow_succ (-jacQ ^ (n + 1)) k]
  field_simp [jac_plus, jacH_ne]
  <;> ring

theorem jacF₂_shift (n k : ℕ) :
    jacF₂ (n + 1) k = jacF₂ n k *
      (jacQ ^ k * (1 - jacQ ^ (n + 1)) / (1 + jacQ ^ (n + 1))) := by
  unfold jacF₂
  rw [jacH_succ n, show n + 1 + 1 = (n + 1) + 1 by rfl,
    pow_succ jacQ (n + 1), ← neg_mul, mul_pow]
  field_simp [jac_plus, jac_minus, jacH_ne]
  <;> ring

theorem jacF₂_G₂_prev (n k : ℕ) :
    jacG₂ n k = jacF₂ n (k + 1) *
      ((1 - jacQ ^ (k + 1)) / (1 + jacQ ^ (n + 1))) := by
  rw [jacG₂_closed]
  unfold jacF₂
  rw [jacH_succ k]
  field_simp [jac_plus, jac_minus, jacH_ne]
  <;> ring

theorem jacF₂_step (n k : ℕ) :
    jacF₂ (n + 1) (k + 1) - jacF₂ n (k + 1) =
      jacG₂ n (k + 1) - jacG₂ n k := by
  rw [jacF₂_shift, jacF₂_G₂_prev n k]
  unfold jacG₂
  field_simp [jac_plus]
  <;> ring

theorem jacF₂_step_zero (n : ℕ) :
    jacF₂ (n + 1) 0 - jacF₂ n 0 = jacG₂ n 0 := by
  rw [jacF₂_shift]
  unfold jacG₂
  simp only [pow_zero]
  field_simp [jac_plus]
  <;> ring

theorem jacF₂_telescoping (n m : ℕ) :
    (∑ k ∈ range (m + 1), jacF₂ (n + 1) k) -
      (∑ k ∈ range (m + 1), jacF₂ n k) = jacG₂ n m := by
  induction m with
  | zero => simpa only [zero_add, sum_range_one] using jacF₂_step_zero n
  | succ m ih =>
    rw [sum_range_succ _ (m + 1), sum_range_succ _ (m + 1)]
    calc
      _ = ((∑ k ∈ range (m + 1), jacF₂ (n + 1) k) -
        (∑ k ∈ range (m + 1), jacF₂ n k)) +
          (jacF₂ (n + 1) (m + 1) - jacF₂ n (m + 1)) := by ring
      _ = jacG₂ n (m + 1) := by rw [ih, jacF₂_step]; ring

theorem jacF₂_boundary (n : ℕ) :
    jacG₂ n n + jacF₂ (n + 1) (n + 1) = 2 * (-jacQ) ^ ((n + 1) ^ 2) := by
  rw [jacG₂_closed]
  unfold jacF₂
  rw [div_self (jacH_ne _), mul_one, pow_succ jacQ (n + 1), ← neg_mul, mul_pow]
  have hsign : (-jacQ ^ (n + 1)) ^ (n + 1) = (-jacQ) ^ ((n + 1) ^ 2) := by
    rw [pow_two (n + 1), neg_pow (jacQ ^ (n + 1)) (n + 1),
      neg_pow jacQ ((n + 1) * (n + 1)), pow_mul jacQ]
    have hs : Even ((n + 1) * n) := by
      obtain h | h := Nat.even_or_odd n
      · exact h.mul_left _
      · exact (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr h)).mul_right _
    have he : (-1 : RatFunc ℚ) ^ ((n + 1) * (n + 1)) = (-1) ^ (n + 1) := by
      rw [show (n + 1) * (n + 1) = (n + 1) * n + (n + 1) by ring,
        pow_add, hs.neg_one_pow, one_mul]
    rw [he]
  rw [← hsign]
  field_simp [jac_plus, jacH_ne]
  <;> ring

theorem prove_claim_2 : claim_2 := by
  intro n
  induction n with
  | zero => norm_num [jacF₂, jacTheta, jacH]
  | succ n ih =>
    have step := jacF₂_telescoping n n
    rw [ih] at step
    have ht : jacTheta (n + 1) = jacTheta n + 2 * (-jacQ) ^ ((n + 1) ^ 2) := by
      unfold jacTheta
      rw [sum_range_succ _ n, add_assoc]
    change (∑ k ∈ range (n + 1 + 1), jacF₂ (n + 1) k) = jacTheta (n + 1)
    rw [sum_range_succ _ (n + 1), ht]
    linear_combination step + jacF₂_boundary n

noncomputable def jacF₁ (n k : ℕ) : RatFunc ℚ :=
  4 * (-jacQ) ^ k / (1 + jacQ ^ k) ^ 2 *
    jacH n ^ 2 * jacH (n + k) * jacH (n - k)

noncomputable def jacG₁ (n k : ℕ) : RatFunc ℚ :=
  4 * (-jacQ) ^ k * jacH n ^ 2 * jacH (n + k + 1) * jacH (n - k) *
    (jacQ ^ (n - k + 1) * (1 + (jacQ ^ (n + 1)) ^ 2) /
      ((1 - jacQ ^ (n + 1)) ^ 3 * (1 + jacQ ^ (n + 1))))

def claim_1 : Prop :=
  ∀ n : ℕ, jacF₁ n 0 + ∑ k ∈ range n, 2 * jacF₁ n (k + 1) = 1

theorem jacQ_ne : jacQ ≠ 0 := RatFunc.X_ne_zero

theorem jacWZscalar (p x y : RatFunc ℚ) (h : x * y = p)
    (hp : 1 - p ≠ 0) (hpp : 1 + p ≠ 0)
    (hx : 1 + x ≠ 0) (hy : 1 - y ≠ 0) (hxy : 1 - p * x ≠ 0) :
    (1 / (1 + x) ^ 2) *
      (((1 + p) / (1 - p)) ^ 2 * ((1 + p * x) / (1 - p * x)) *
        ((1 + y) / (1 - y)) - 1) =
      (y * (1 + p ^ 2) / ((1 - p) ^ 3 * (1 + p))) *
        ((1 + p * x) / (1 - p * x) + (1 + y) / (1 - y)) := by
  subst p
  have hxy' : 1 - x ^ 2 * y ≠ 0 := by
    simpa only [show x ^ 2 * y = x * y * x by ring] using hxy
  field_simp [hxy']
  <;> ring

theorem jacWZsym (n k : ℕ) (hk : k ≤ n) :
    jacF₁ (n + 1) k - jacF₁ n k =
      jacG₁ n k +
      (4 * (-jacQ) ^ k * jacH n ^ 2 * jacH (n + k) * jacH (n - k + 1) *
        (jacQ ^ (n - k + 1) * (1 + (jacQ ^ (n + 1)) ^ 2) /
          ((1 - jacQ ^ (n + 1)) ^ 3 * (1 + jacQ ^ (n + 1))))) := by
  have hsum : n + 1 + k = n + k + 1 := by omega
  have hdif : n + 1 - k = n - k + 1 := by omega
  have hprod : jacQ ^ k * jacQ ^ (n - k + 1) = jacQ ^ (n + 1) := by
    rw [← pow_add, show k + (n - k + 1) = n + 1 by omega]
  have hplus : jacQ ^ (n + k + 1) = jacQ ^ (n + 1) * jacQ ^ k := by
    rw [← pow_add, show n + k + 1 = n + 1 + k by omega]
  have hscalar := jacWZscalar (jacQ ^ (n + 1)) (jacQ ^ k) (jacQ ^ (n - k + 1))
    hprod (jac_minus _ (by omega)) (jac_plus _) (jac_plus _)
      (jac_minus _ (by omega)) (by rw [← hplus]; exact jac_minus _ (by omega))
  rw [← hplus] at hscalar
  unfold jacF₁ jacG₁
  rw [hsum, hdif, jacH_succ n, jacH_succ (n + k), jacH_succ (n - k)]
  linear_combination (4 * (-jacQ) ^ k * jacH n ^ 2 * jacH (n + k) * jacH (n - k)) *
    hscalar

theorem jacWZzero (n : ℕ) :
    jacF₁ (n + 1) 0 - jacF₁ n 0 = 2 * jacG₁ n 0 := by
  rw [jacWZsym n 0 (Nat.zero_le n)]
  simp only [Nat.add_zero, Nat.sub_zero, pow_zero, mul_one, jacG₁]
  ring

theorem jacWZstep (n k : ℕ) (hk : k + 1 ≤ n) :
    jacF₁ (n + 1) (k + 1) - jacF₁ n (k + 1) = jacG₁ n (k + 1) - jacG₁ n k := by
  rw [jacWZsym n (k + 1) hk]
  unfold jacG₁
  rw [show n + (k + 1) = n + k + 1 by omega, show n - (k + 1) + 1 = n - k by omega,
    show n - k + 1 = (n - (k + 1) + 1) + 1 by omega]
  rw [pow_succ (-jacQ) k, pow_succ jacQ (n - (k + 1) + 1)]
  have he : jacQ ^ (n - k) = jacQ ^ (n - (k + 1)) * jacQ := by
    rw [← pow_succ, show n - k = n - (k + 1) + 1 by omega]
  rw [he]
  ring

theorem jacWZboundary (n : ℕ) :
    jacG₁ n n + jacF₁ (n + 1) (n + 1) = 0 := by
  unfold jacG₁ jacF₁
  simp only [Nat.sub_self, zero_add, pow_one]
  rw [pow_succ (-jacQ) n, jacH_succ n,
    show n + 1 + (n + 1) = (n + n + 1) + 1 by omega,
    jacH_succ (n + n + 1)]
  have he : jacQ ^ (n + n + 1 + 1) = (jacQ ^ (n + 1)) ^ 2 := by
    rw [← pow_mul, show n + n + 1 + 1 = (n + 1) * 2 by omega]
  rw [he]
  have hd : 1 - (jacQ ^ (n + 1)) ^ 2 ≠ 0 := by
    rw [← he]
    exact jac_minus _ (by omega)
  field_simp [jac_minus, jac_plus, hd]
  <;> ring

theorem jacWZsum (n m : ℕ) (hm : m ≤ n) :
    (jacF₁ (n + 1) 0 + ∑ k ∈ range m, 2 * jacF₁ (n + 1) (k + 1)) -
      (jacF₁ n 0 + ∑ k ∈ range m, 2 * jacF₁ n (k + 1)) = 2 * jacG₁ n m := by
  induction m with
  | zero => simpa only [range_zero, sum_empty, add_zero] using jacWZzero n
  | succ m ih =>
    have h1 := ih (by omega)
    have h2 := jacWZstep n m hm
    rw [sum_range_succ _ m, sum_range_succ _ m]
    linear_combination h1 + 2 * h2

theorem prove_claim_1 : claim_1 := by
  intro n
  induction n with
  | zero => simp [jacF₁, jacH, div_pow]; norm_num
  | succ n ih =>
    have h := jacWZsum n n le_rfl
    rw [ih] at h
    rw [sum_range_succ _ n]
    linear_combination h + 2 * jacWZboundary n

noncomputable def jacAraw (n k : ℕ) : RatFunc ℚ :=
  4 * (-jacQ) ^ k / (1 + jacQ ^ k) ^ 2 *
    (jacH (n + k) / jacH n) * (jacH (n - k) / jacH n)

noncomputable def jacBraw (n k : ℕ) : RatFunc ℚ :=
  2 * (-jacQ ^ (n + 1)) ^ k / (1 + jacQ ^ k) * jacH k

def claim_3 : Prop :=
  ∀ n : ℕ, (∑ k ∈ range (n + 1), jacBraw n k) ^ 4 *
    (jacAraw n 0 + ∑ k ∈ range n, 2 * jacAraw n (k + 1)) = jacTheta n ^ 4

theorem jacAraw_eq (n k : ℕ) : jacAraw n k = jacF₁ n k / jacH n ^ 4 := by
  unfold jacAraw jacF₁
  field_simp [jacH_ne]
  <;> ring

theorem jacBraw_eq (n k : ℕ) : jacBraw n k = jacF₂ n k * jacH n := by
  unfold jacBraw jacF₂
  field_simp [jacH_ne]
  <;> ring

theorem prove_claim_3 : claim_3 := by
  intro n
  simp only [jacAraw_eq, jacBraw_eq, ← sum_mul, ← mul_div_assoc, ← sum_div, ← add_div]
  rw [prove_claim_1 n, prove_claim_2 n]
  field_simp [jacH_ne]

def claim_4 : Prop :=
  ∀ n : ℕ, 0 < n →
    (∑ r ∈ n.divisors, (-1 : ℤ) ^ ((r + 1) * (n / r + 1)) * (r : ℤ)) =
      ∑ d ∈ n.divisors.filter (fun d => ¬ 4 ∣ d), (d : ℤ)

theorem jacDivisorDouble (n : ℕ) :
    (∑ r ∈ n.divisors.filter (fun r => 2 ∣ r ∧ 2 ∣ n / r), (2 * (r : ℤ))) =
      ∑ d ∈ n.divisors.filter (fun d => 4 ∣ d), (d : ℤ) := by
  refine Finset.sum_bij (fun r _ => r * 2) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [mem_filter, Nat.mem_divisors] at hr ⊢
    exact ⟨⟨(Nat.dvd_div_iff_mul_dvd hr.1.1).mp hr.2.2, hr.1.2⟩, by omega⟩
  · intro a _ b _ h
    omega
  · intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd
    obtain ⟨s, hs⟩ := hd.2
    have he : (2 * s) * 2 = d := by omega
    have hsdiv : 2 * s ∣ n :=
      dvd_trans (show 2 * s ∣ d from ⟨2, he.symm⟩) hd.1.1
    refine ⟨2 * s, ?_, he⟩
    simp only [mem_filter, Nat.mem_divisors]
    exact ⟨⟨hsdiv, hd.1.2⟩, by omega, (Nat.dvd_div_iff_mul_dvd hsdiv).mpr
      (by rw [he]; exact hd.1.1)⟩
  · intro r _
    push_cast
    ring

theorem jacDivisorSign (r k : ℕ) :
    (-1 : ℤ) ^ ((r + 1) * (k + 1)) * (r : ℤ) =
      (r : ℤ) - if 2 ∣ r ∧ 2 ∣ k then 2 * (r : ℤ) else 0 := by
  rcases Nat.even_or_odd r with hr | hr <;> rcases Nat.even_or_odd k with hk | hk
  · have hp : Odd ((r + 1) * (k + 1)) := (hr.add_odd odd_one).mul (hk.add_odd odd_one)
    rw [hp.neg_one_pow, if_pos ⟨even_iff_two_dvd.mp hr, even_iff_two_dvd.mp hk⟩]
    ring
  · have hp : Even ((r + 1) * (k + 1)) := (hk.add_odd odd_one).mul_left _
    have hh : ¬ (2 ∣ r ∧ 2 ∣ k) := by
      obtain ⟨i, hi⟩ := hk
      intro h
      omega
    rw [hp.neg_one_pow, ite_eq_right hh]
    ring
  · have hp : Even ((r + 1) * (k + 1)) := (hr.add_odd odd_one).mul_right _
    have hh : ¬ (2 ∣ r ∧ 2 ∣ k) := by
      obtain ⟨i, hi⟩ := hr
      intro h
      omega
    rw [hp.neg_one_pow, ite_eq_right hh]
    ring
  · have hp : Even ((r + 1) * (k + 1)) := (hr.add_odd odd_one).mul_right _
    have hh : ¬ (2 ∣ r ∧ 2 ∣ k) := by
      obtain ⟨i, hi⟩ := hr
      intro h
      omega
    rw [hp.neg_one_pow, ite_eq_right hh]
    ring

theorem prove_claim_4 : claim_4 := by
  intro n _
  simp_rw [jacDivisorSign]
  rw [sum_sub_distrib, ← sum_filter, jacDivisorDouble]
  rw [sum_filter, sum_filter]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  by_cases h : 4 ∣ d <;> simp [h]

-- claims 5 和 6 用整数指标的 F₁, G₁, F₂, G₂ 重新陈述，定义和证明放在文件末尾
-- （原 jacF₁Signed / jacG₁Signed 的符号翻转约定已删除）。

open scoped PowerSeries

def jacGeometricDerivative : ℚ⟦X⟧ :=
  PowerSeries.mk fun r => (-1 : ℚ) ^ (r + 1) * (r : ℚ)

def claim_7 : Prop :=
  (PowerSeries.X : ℚ⟦X⟧) * ((1 + PowerSeries.X) ^ 2)⁻¹ = jacGeometricDerivative

theorem jacGeometricClear :
    jacGeometricDerivative * (1 + PowerSeries.X) ^ 2 = PowerSeries.X := by
  rw [show (1 + PowerSeries.X : ℚ⟦X⟧) ^ 2 =
    1 + (PowerSeries.X + PowerSeries.X) + PowerSeries.X ^ 2 by ring]
  simp only [mul_add, mul_one]
  apply PowerSeries.ext
  intro n
  have hX := PowerSeries.coeff_mul_X_pow' jacGeometricDerivative 1 n
  rw [pow_one] at hX
  simp only [map_add, PowerSeries.coeff_mul_X_pow', hX]
  cases n with
  | zero => norm_num [PowerSeries.coeff_X, jacGeometricDerivative]
  | succ n =>
    cases n with
    | zero => norm_num [PowerSeries.coeff_X, jacGeometricDerivative]
    | succ k =>
      have h1 : k + 1 + 1 - 1 = k + 1 := by omega
      have h2 : k + 1 + 1 - 2 = k := by omega
      have h3 : ¬ k + 1 + 1 = 1 := by omega
      simp [PowerSeries.coeff_X, h1, h2, h3, jacGeometricDerivative, pow_succ]
      <;> ring

theorem prove_claim_7 : claim_7 := by
  unfold claim_7
  calc
    _ = (jacGeometricDerivative * (1 + PowerSeries.X) ^ 2) *
          ((1 + PowerSeries.X) ^ 2)⁻¹ := by rw [jacGeometricClear]
    _ = _ := by rw [mul_assoc, PowerSeries.mul_inv_cancel _ (by simp), mul_one]

def claim_8 : Prop :=
  ∀ n : ℕ, 0 < n →
    (∑ k ∈ Icc 1 n, ∑ r ∈ Icc 1 n,
      if k * r = n then (-1 : ℤ) ^ ((k + 1) * (r + 1)) * (r : ℤ) else 0) =
      ∑ r ∈ n.divisors, (-1 : ℤ) ^ ((r + 1) * (n / r + 1)) * (r : ℤ)

theorem prove_claim_8 : claim_8 := by
  intro n hn
  rw [sum_comm]
  have hs : n.divisors ⊆ Icc 1 n := by
    intro r hr
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hr) hn,
      Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hr)⟩
  rw [← sum_subset hs (fun r hr hrd => by
    apply sum_eq_zero
    intro k _
    refine ite_eq_right ?_
    intro h
    have hd : r ∣ n := ⟨k, by simpa [mul_comm] using h.symm⟩
    exact hrd (Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩))]
  apply sum_congr rfl
  intro r hr
  have hd := Nat.dvd_of_mem_divisors hr
  have hp := Nat.pos_of_dvd_of_pos hd hn
  have hh : n / r * r = n := Nat.div_mul_cancel hd
  have hm : n / r ∈ Icc 1 n := mem_Icc.mpr ⟨Nat.pos_of_ne_zero (fun hz =>
    hn.ne' (by simpa [hz] using hh.symm)), Nat.div_le_self _ _⟩
  rw [sum_eq_single_of_mem (n / r) hm]
  · rw [ite_eq_left hh, mul_comm (n / r + 1)]
  · intro k _ hkn
    refine ite_eq_right ?_
    intro he
    exact hkn (Nat.eq_of_mul_eq_mul_right hp (he.trans hh.symm))

open scoped LaurentSeries Topology

noncomputable def jacLaurent : RatFunc ℚ →+* LaurentSeries ℚ :=
  IsFractionRing.lift (g := algebraMap (Polynomial ℚ) (LaurentSeries ℚ))
    (FaithfulSMul.algebraMap_injective (Polynomial ℚ) (LaurentSeries ℚ))

noncomputable def jacLambertSigned (n : ℕ) : RatFunc ℚ :=
  1 + ∑ k ∈ range n, 8 * (-jacQ) ^ (k + 1) / (1 + jacQ ^ (k + 1)) ^ 2

noncomputable def jacLambertUnsigned (n : ℕ) : RatFunc ℚ :=
  1 + ∑ k ∈ range n, 8 * jacQ ^ (k + 1) / (1 + (-jacQ) ^ (k + 1)) ^ 2

noncomputable def jacThetaUnsigned (n : ℕ) : RatFunc ℚ :=
  1 + ∑ k ∈ range n, 2 * jacQ ^ ((k + 1) ^ 2)

def claim_9 : Prop :=
  ∃ h : LaurentSeries ℚ, h ≠ 0 ∧
    Filter.Tendsto (fun n => jacLaurent (jacH n)) Filter.atTop (𝓝 h) ∧
    Filter.Tendsto (fun n => jacLaurent (jacLambertSigned n)) Filter.atTop (𝓝 (h⁻¹ ^ 4))

def claim_10 : Prop :=
  ∃ h : LaurentSeries ℚ, h ≠ 0 ∧
    Filter.Tendsto (fun n => jacLaurent (jacH n)) Filter.atTop (𝓝 h) ∧
    Filter.Tendsto (fun n => jacLaurent (jacTheta n)) Filter.atTop (𝓝 h⁻¹)

def claim_11 : Prop :=
  ∃ theta lambert : LaurentSeries ℚ,
    Filter.Tendsto (fun n => jacLaurent (jacThetaUnsigned n)) Filter.atTop (𝓝 theta) ∧
    Filter.Tendsto (fun n => jacLaurent (jacLambertUnsigned n)) Filter.atTop (𝓝 lambert) ∧
    theta ^ 4 = lambert

abbrev jacSquareReps (n : ℕ) :=
  {x : Fin 4 → ℤ // ∑ i, x i ^ 2 = (n : ℤ)}

def claim_12 : Prop :=
  ∀ n : ℕ, 0 < n →
    Nat.card (jacSquareReps n) = 8 * ∑ d ∈ n.divisors.filter (fun d => ¬ 4 ∣ d), d

open scoped WithZero
open Filter

noncomputable abbrev jacV : Valuation (LaurentSeries ℚ) ℤᵐ⁰ := Valued.v

theorem jacLaurent_X : jacLaurent jacQ =
    (HahnSeries.single (1 : ℤ) (1 : ℚ) : LaurentSeries ℚ) := by
  rw [jacQ, ← RatFunc.algebraMap_X]
  unfold jacLaurent
  rw [IsFractionRing.lift_algebraMap]
  simp

theorem jacV_small : jacV (jacLaurent jacQ) < 1 := by
  rw [jacLaurent_X]
  change Valued.v (HahnSeries.single (1 : ℤ) (1 : ℚ) : LaurentSeries ℚ) < 1
  rw [LaurentSeries.valuation_single_zpow, ← WithZero.exp_zero]
  norm_num

variable (φ : RatFunc ℚ →+* LaurentSeries ℚ)
variable (hφ : jacV (φ jacQ) < 1)

include hφ


theorem jacV_pow_small (n : ℕ) (hn : 0 < n) :
    jacV (φ (jacQ ^ n)) < 1 := by
  rw [map_pow, map_pow]
  exact pow_lt_one₀ zero_le hφ (Nat.ne_of_gt hn)

theorem jacV_plus (n : ℕ) (hn : 0 < n) :
    jacV (φ (1 + jacQ ^ n)) = 1 := by
  rw [map_add, map_one]
  exact jacV.map_one_add_of_lt ((jacV_pow_small φ hφ) n hn)

theorem jacV_minus (n : ℕ) (hn : 0 < n) :
    jacV (φ (1 - jacQ ^ n)) = 1 := by
  rw [map_sub, map_one]
  exact jacV.map_one_sub_of_lt ((jacV_pow_small φ hφ) n hn)

theorem jacV_H (n : ℕ) : jacV (φ (jacH n)) = 1 := by
  induction n with
  | zero => simp [jacH]
  | succ n ih =>
    rw [jacH_succ, map_mul, map_mul, map_div₀, map_div₀,
      (jacV_plus φ hφ) _ (Nat.succ_pos _), (jacV_minus φ hφ) _ (Nat.succ_pos _), ih, div_one, mul_one]

theorem jacV_two : jacV (φ 2) ≤ 1 := by
  simpa only [show (2 : RatFunc ℚ) = 1 + 1 by norm_num, map_add, map_one, max_self]
    using jacV.map_add (1 : LaurentSeries ℚ) 1

theorem jacH_step_sub (n : ℕ) :
    jacV (φ (jacH (n + 1)) - φ (jacH n)) ≤
      jacV (φ jacQ) ^ (n + 1) := by
  rw [← map_sub]
  have he : jacH (n + 1) - jacH n =
    jacH n * (2 * jacQ ^ (n + 1) / (1 - jacQ ^ (n + 1))) := by
      rw [jacH_succ]
      field_simp [jac_minus]
      ring
  rw [he]
  simp only [map_mul, map_div₀, (jacV_H φ hφ), one_mul]
  rw [(jacV_minus φ hφ) _ (Nat.succ_pos _), div_one, map_pow, map_pow]
  exact mul_le_of_le_one_left' (jacV_two φ hφ)

theorem jacH_tail (n m : ℕ) (hnm : n ≤ m) :
    jacV (φ (jacH m) - φ (jacH n)) ≤ jacV (φ jacQ) ^ (n + 1) := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [show φ (jacH (m + 1)) - φ (jacH n) =
      (φ (jacH (m + 1)) - φ (jacH m)) +
        (φ (jacH m) - φ (jacH n)) by ring]
    apply (jacV.map_add _ _).trans
    exact max_le (((jacH_step_sub φ hφ) m).trans
      (pow_le_pow_right_of_le_one' hφ.le (Nat.succ_le_succ hm))) ih

theorem jacH_cauchy : CauchySeq (fun n => φ (jacH n)) := by
  change Cauchy (Filter.map (fun n => φ (jacH n)) atTop)
  rw [Valued.cauchy_iff]
  refine ⟨inferInstance, fun γ => ?_⟩
  obtain ⟨N, hN⟩ := exists_pow_lt₀ hφ
    (Units.map (MonoidWithZeroHom.ValueGroup₀.embedding
      (f := (jacV : LaurentSeries ℚ →*₀ ℤᵐ⁰))) γ)
  refine ⟨Set.range fun n : ℕ => φ (jacH (n + N)), ?_, ?_⟩
  · rw [Filter.mem_map]
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    exact ⟨n - N, by simp only [Nat.sub_add_cancel hn]⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [Valuation.restrict_lt_iff_lt_embedding]
    by_cases h : a ≤ b
    · exact (((jacH_tail φ hφ) (a + N) (b + N) (by omega)).trans
        (pow_le_pow_right_of_le_one' hφ.le (by omega : N ≤ a + N + 1))).trans_lt hN
    · rw [jacV.map_sub_swap]
      exact (((jacH_tail φ hφ) (b + N) (a + N) (by omega)).trans
        (pow_le_pow_right_of_le_one' hφ.le (by omega : N ≤ b + N + 1))).trans_lt hN

theorem jacH_limit :
    ∃ h : LaurentSeries ℚ, h ≠ 0 ∧
      Tendsto (fun n => φ (jacH n)) atTop (𝓝 h) := by
  obtain ⟨h, hh⟩ := cauchySeq_tendsto_of_complete (jacH_cauchy φ hφ)
  refine ⟨h, ?_, hh⟩
  rintro rfl
  have hU : {x : LaurentSeries ℚ | jacV x < 1} ∈ 𝓝 (0 : LaurentSeries ℚ) := by
    apply Valued.mem_nhds_zero.mpr
    refine ⟨1, fun y hy => ?_⟩
    simpa only [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding, Units.val_one, map_one]
      using hy
  have he := hh.eventually hU
  obtain ⟨n, hn⟩ := he.exists
  have hf : jacV (φ (jacH n)) < 1 := hn
  simpa only [(jacV_H φ hφ), lt_self_iff_false] using hf

theorem jacV_F₂_nonzero_index (n k : ℕ) :
    jacV (φ (jacF₂ n (k + 1))) ≤ jacV (φ jacQ) ^ (n + 1) := by
  unfold jacF₂
  simp only [map_mul, map_div₀, map_neg, map_pow, (jacV_H φ hφ), div_one, mul_one, jacV.map_neg]
  have hp := (jacV_plus φ hφ) (k + 1) (Nat.succ_pos k)
  simp only [map_add, map_one, map_pow] at hp ⊢
  rw [hp, div_one, ← pow_mul]
  exact (mul_le_of_le_one_left' (jacV_two φ hφ)).trans
    (pow_le_pow_right_of_le_one' hφ.le (by
      simpa [mul_comm] using Nat.le_mul_of_pos_left (n + 1) (Nat.succ_pos k)))

theorem jacTheta_H_error (n : ℕ) :
    jacV (φ (jacTheta n) - (φ (jacH n))⁻¹) ≤
      jacV (φ jacQ) ^ (n + 1) := by
  have h := prove_claim_2 n
  rw [sum_range_succ'] at h
  have h0 : jacF₂ n 0 = (jacH n)⁻¹ := by
    norm_num [jacF₂, jacH]
  rw [h0] at h
  rw [← h, map_add, map_inv₀, add_sub_cancel_right, map_sum]
  exact jacV.map_sum_le (fun k _ => (jacV_F₂_nonzero_index φ hφ) n k)

theorem jacTheta_limit :
    ∃ h : LaurentSeries ℚ, h ≠ 0 ∧ Tendsto (fun n => φ (jacH n)) atTop (𝓝 h) ∧
      Tendsto (fun n => φ (jacTheta n)) atTop (𝓝 h⁻¹) := by
  obtain ⟨h, h0, hh⟩ := (jacH_limit φ hφ)
  refine ⟨h, h0, hh, ?_⟩
  have herror : Tendsto
      (fun n => φ (jacTheta n) - (φ (jacH n))⁻¹) atTop (𝓝 0) := by
    simp only [(Valued.hasBasis_nhds_zero (LaurentSeries ℚ) ℤᵐ⁰).tendsto_right_iff,
      Set.mem_setOf_eq, Filter.eventually_atTop, forall_const]
    intro γ
    obtain ⟨N, hN⟩ := exists_pow_lt₀ hφ
      (Units.map (MonoidWithZeroHom.ValueGroup₀.embedding
        (f := (jacV : LaurentSeries ℚ →*₀ ℤᵐ⁰))) γ)
    refine ⟨N, fun n hn => ?_⟩
    rw [Valuation.restrict_lt_iff_lt_embedding]
    exact (((jacTheta_H_error φ hφ) n).trans
      (pow_le_pow_right_of_le_one' hφ.le (by omega : N ≤ n + 1))).trans_lt hN
  simpa only [sub_add_cancel, zero_add] using herror.add (hh.inv₀ h0)

theorem jacV_H_ratio (i j : ℕ) :
    jacV (φ (jacH i / jacH j)) = 1 := by
  simp only [map_div₀, (jacV_H φ hφ), div_one]

theorem jacV_H_ratio_sub (i j : ℕ) :
    jacV (φ (jacH i / jacH j - 1)) ≤ jacV (φ jacQ) ^ (min i j + 1) := by
  have h : jacH i / jacH j - 1 = (jacH i - jacH j) / jacH j := by
    field_simp [jacH_ne]
  rw [h, map_div₀, map_div₀, (jacV_H φ hφ), div_one, map_sub]
  by_cases hij : i ≤ j
  · rw [min_eq_left hij, jacV.map_sub_swap]
    exact (jacH_tail φ hφ) i j hij
  · have hji : j ≤ i := by omega
    rw [min_eq_right hji]
    exact (jacH_tail φ hφ) j i hji

theorem jacV_H_pair_sub (n k : ℕ) :
    jacV (φ ((jacH (n + k) / jacH n) * (jacH (n - k) / jacH n) - 1)) ≤
      jacV (φ jacQ) ^ (n - k + 1) := by
  rw [show (jacH (n + k) / jacH n) * (jacH (n - k) / jacH n) - 1 =
    (jacH (n + k) / jacH n) * ((jacH (n - k) / jacH n) - 1) +
      ((jacH (n + k) / jacH n) - 1) by ring, map_add]
  apply (jacV.map_add _ _).trans
  apply max_le
  · rw [map_mul, map_mul, (jacV_H_ratio φ hφ), one_mul]
    simpa only [min_eq_left (Nat.sub_le n k)] using (jacV_H_ratio_sub φ hφ) (n - k) n
  · refine ((jacV_H_ratio_sub φ hφ) (n + k) n).trans ?_
    rw [min_eq_right (by omega : n ≤ n + k)]
    exact pow_le_pow_right_of_le_one' hφ.le (by omega)

omit hφ in
theorem jacAraw_sum (n : ℕ) :
    jacAraw n 0 + ∑ k ∈ range n, 2 * jacAraw n (k + 1) = (jacH n)⁻¹ ^ 4 := by
  simp only [jacAraw_eq, ← mul_div_assoc, ← sum_div, ← add_div]
  rw [prove_claim_1 n, one_div, inv_pow]

omit hφ in
theorem jacAraw_zero (n : ℕ) : jacAraw n 0 = 1 := by
  norm_num [jacAraw, jacH_ne]

noncomputable def jacLambertTerm (k : ℕ) : RatFunc ℚ :=
  8 * (-jacQ) ^ k / (1 + jacQ ^ k) ^ 2

theorem jacV_lambert_term (k : ℕ) (hk : 0 < k) :
    jacV (φ (jacLambertTerm k)) ≤ jacV (φ jacQ) ^ k := by
  unfold jacLambertTerm
  rw [map_div₀, map_div₀, map_pow, map_pow, (jacV_plus φ hφ) k hk, one_pow, div_one,
    map_mul, map_mul, map_pow, map_pow, map_neg, jacV.map_neg]
  apply mul_le_of_le_one_left'
  rw [show (8 : RatFunc ℚ) = 2 ^ 3 by norm_num, map_pow, map_pow]
  exact pow_le_one₀ zero_le (jacV_two φ hφ)

theorem jacAraw_lambert_error (n : ℕ) :
    jacV ((φ (jacH n))⁻¹ ^ 4 - φ (jacLambertSigned n)) ≤
      jacV (φ jacQ) ^ (n + 1) := by
  rw [← map_inv₀, ← map_pow, ← jacAraw_sum, jacAraw_zero]
  unfold jacLambertSigned
  rw [← map_sub, add_sub_add_left_eq_sub, ← sum_sub_distrib, map_sum]
  apply jacV.map_sum_le
  intro k hk
  have hkn : k + 1 ≤ n := Nat.succ_le_of_lt (mem_range.mp hk)
  have ht : 2 * jacAraw n (k + 1) -
      8 * (-jacQ) ^ (k + 1) / (1 + jacQ ^ (k + 1)) ^ 2 =
        jacLambertTerm (k + 1) *
          ((jacH (n + (k + 1)) / jacH n) * (jacH (n - (k + 1)) / jacH n) - 1) := by
    unfold jacAraw jacLambertTerm
    ring
  rw [ht, map_mul, map_mul]
  calc
    _ ≤ jacV (φ jacQ) ^ (k + 1) *
          jacV (φ jacQ) ^ (n - (k + 1) + 1) :=
      mul_le_mul' ((jacV_lambert_term φ hφ) _ (Nat.succ_pos _)) ((jacV_H_pair_sub φ hφ) n (k + 1))
    _ = _ := by rw [← pow_add, show k + 1 + (n - (k + 1) + 1) = n + 1 by omega]

theorem jacLambert_limit :
    ∃ h : LaurentSeries ℚ, h ≠ 0 ∧ Tendsto (fun n => φ (jacH n)) atTop (𝓝 h) ∧
      Tendsto (fun n => φ (jacLambertSigned n)) atTop (𝓝 (h⁻¹ ^ 4)) := by
  obtain ⟨h, h0, hh⟩ := (jacH_limit φ hφ)
  refine ⟨h, h0, hh, ?_⟩
  have herror : Tendsto
      (fun n => (φ (jacH n))⁻¹ ^ 4 - φ (jacLambertSigned n)) atTop (𝓝 0) := by
    simp only [(Valued.hasBasis_nhds_zero (LaurentSeries ℚ) ℤᵐ⁰).tendsto_right_iff,
      Set.mem_setOf_eq, Filter.eventually_atTop, forall_const]
    intro γ
    obtain ⟨N, hN⟩ := exists_pow_lt₀ hφ
      (Units.map (MonoidWithZeroHom.ValueGroup₀.embedding
        (f := (jacV : LaurentSeries ℚ →*₀ ℤᵐ⁰))) γ)
    refine ⟨N, fun n hn => ?_⟩
    rw [Valuation.restrict_lt_iff_lt_embedding]
    exact (((jacAraw_lambert_error φ hφ) n).trans
      (pow_le_pow_right_of_le_one' hφ.le (by omega : N ≤ n + 1))).trans_lt hN
  simpa only [sub_sub_cancel, sub_zero] using ((hh.inv₀ h0).pow 4).sub herror


omit hφ

theorem prove_claim_9 : claim_9 := jacLambert_limit jacLaurent jacV_small

theorem prove_claim_10 : claim_10 := jacTheta_limit jacLaurent jacV_small

theorem jacPolyNeg_inj :
    Function.Injective (Polynomial.compRingHom (-(Polynomial.X : Polynomial ℚ))) := by
  intro a b hab
  change a.comp (-Polynomial.X) = b.comp (-Polynomial.X) at hab
  have h := congrArg (fun p : Polynomial ℚ => p.comp (-Polynomial.X)) hab
  simpa only [Polynomial.comp_neg_X_comp_neg_X] using h

noncomputable def jacNegBase : Polynomial ℚ →+* RatFunc ℚ :=
  (algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp (Polynomial.compRingHom (-Polynomial.X))

theorem jacNegBase_inj : Function.Injective jacNegBase := by
  intro a b h
  apply jacPolyNeg_inj
  exact FaithfulSMul.algebraMap_injective (Polynomial ℚ) (RatFunc ℚ) h

noncomputable def jacNeg : RatFunc ℚ →+* RatFunc ℚ :=
  IsFractionRing.lift (g := jacNegBase) jacNegBase_inj

theorem jacNeg_X : jacNeg jacQ = -jacQ := by
  rw [jacQ, ← RatFunc.algebraMap_X]
  unfold jacNeg
  rw [IsFractionRing.lift_algebraMap]
  simp [jacNegBase]

theorem jacNeg_theta (n : ℕ) : jacNeg (jacTheta n) = jacThetaUnsigned n := by
  simp [jacTheta, jacThetaUnsigned, map_sum, jacNeg_X, map_ofNat]

theorem jacNeg_lambert (n : ℕ) : jacNeg (jacLambertSigned n) = jacLambertUnsigned n := by
  simp [jacLambertSigned, jacLambertUnsigned, map_sum, jacNeg_X, map_div₀, map_ofNat]

theorem prove_claim_11 : claim_11 := by
  let ψ := jacLaurent.comp jacNeg
  have hψ : jacV (ψ jacQ) < 1 := by
    change jacV (jacLaurent (jacNeg jacQ)) < 1
    simpa only [jacNeg_X, map_neg, jacV.map_neg] using jacV_small
  obtain ⟨h, _, hh, ht⟩ := jacTheta_limit ψ hψ
  obtain ⟨g, _, hg, hl⟩ := jacLambert_limit ψ hψ
  have he : g = h := tendsto_nhds_unique hg hh
  subst g
  refine ⟨h⁻¹, h⁻¹ ^ 4, ?_, ?_, rfl⟩
  · simpa only [ψ, RingHom.comp_apply, jacNeg_theta] using ht
  · simpa only [ψ, RingHom.comp_apply, jacNeg_lambert] using hl

abbrev jacSquareIndex (N : ℕ) := Option (Bool × Fin N)

def jacIndexValue {N : ℕ} : jacSquareIndex N → ℤ
  | none => 0
  | some (true, i) => (i.val : ℤ) + 1
  | some (false, i) => -((i.val : ℤ) + 1)

def jacIndexDegree {N : ℕ} (i : jacSquareIndex N) : ℕ := (jacIndexValue i).natAbs ^ 2

theorem jacIndexDegree_some (N : ℕ) (b : Bool) (i : Fin N) :
    jacIndexDegree (some (b, i)) = (i.val + 1) ^ 2 := by
  have h : ((i.val : ℤ) + 1).natAbs = i.val + 1 := by norm_cast
  cases b <;> simp only [jacIndexDegree, jacIndexValue, Int.natAbs_neg, h]

theorem jacIndexValue_inj (N : ℕ) : Function.Injective (@jacIndexValue N) := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b =>
      rcases b with ⟨b, j⟩
      cases b <;> simp [jacIndexValue] at h <;> omega
  | some a =>
    rcases a with ⟨a, i⟩
    cases b with
    | none => cases a <;> simp [jacIndexValue] at h <;> omega
    | some b =>
      rcases b with ⟨b, j⟩
      cases a <;> cases b <;> simp [jacIndexValue] at h
      · have hij : i = j := Fin.ext (by omega)
        simp [hij]
      · omega
      · omega
      · have hij : i = j := Fin.ext (by omega)
        simp [hij]

theorem jacIndexValue_surj (N : ℕ) (x : ℤ) (hx : x.natAbs ≤ N) :
    ∃ i : jacSquareIndex N, jacIndexValue i = x := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact ⟨none, rfl⟩
    | succ n =>
      have hn : n + 1 ≤ N := by change n + 1 ≤ N at hx; exact hx
      refine ⟨some (true, ⟨n, hn⟩), ?_⟩
      simp [jacIndexValue, Int.ofNat_eq_natCast]
  | negSucc n =>
    refine ⟨some (false, ⟨n, by simpa using hx⟩), ?_⟩
    simp [jacIndexValue, Int.negSucc_eq]

theorem jacTheta_box (N : ℕ) :
    jacThetaUnsigned N = ∑ i : Option (Bool × Fin N), jacQ ^ jacIndexDegree i := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  have h0 : jacIndexDegree (none : jacSquareIndex N) = 0 := rfl
  simp only [jacIndexDegree_some, jacThetaUnsigned, Fintype.sum_bool, h0, pow_zero]
  simp_rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => jacQ ^ ((k + 1) ^ 2))]
  rw [← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem jacAllRepsBound (n : ℕ) (x : jacSquareReps n) (i : Fin 4) :
    (x.val i).natAbs ≤ n := by
  have h : x.val i ^ 2 ≤ (n : ℤ) := by
    calc
      _ ≤ ∑ j, x.val j ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (x.val j)) (Finset.mem_univ i)
      _ = _ := x.property
  have hsq : (x.val i).natAbs ^ 2 ≤ n := by
    exact_mod_cast (by simpa only [Int.natAbs_sq] using h :
      ((x.val i).natAbs : ℤ) ^ 2 ≤ (n : ℤ))
  exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hsq

theorem jacIndexDegree_cast {N : ℕ} (i : jacSquareIndex N) :
    (jacIndexDegree i : ℤ) = jacIndexValue i ^ 2 := by
  simp [jacIndexDegree, Int.natAbs_sq]

abbrev jacIndexReps (N n : ℕ) :=
  {f : Fin 4 → Option (Bool × Fin N) // ∑ i, jacIndexDegree (f i) = n}

def jacIndexRepsMap (N n : ℕ) (f : jacIndexReps N n) : jacSquareReps n :=
  ⟨fun i => jacIndexValue (f.val i), by
    have hf := congrArg (fun a : ℕ => (a : ℤ)) f.property
    push_cast at hf
    simpa only [jacIndexDegree_cast] using hf⟩

theorem jacIndexRepsMap_bij (N n : ℕ) (hN : n ≤ N) :
    Function.Bijective (jacIndexRepsMap N n) := by
  constructor
  · intro f g h
    apply Subtype.ext
    funext i
    apply jacIndexValue_inj N
    exact congrArg (fun x : jacSquareReps n => x.val i) h
  · intro x
    choose f hf using fun i => jacIndexValue_surj N (x.val i) ((jacAllRepsBound n x i).trans hN)
    have hsum : ∑ i, jacIndexDegree (f i) = n := by
      apply Int.ofNat_inj.mp
      change ((∑ i, jacIndexDegree (f i) : ℕ) : ℤ) = (n : ℤ)
      push_cast
      simpa only [jacIndexDegree_cast, hf] using x.property
    refine ⟨⟨f, hsum⟩, ?_⟩
    apply Subtype.ext
    exact funext hf

theorem jacRepsCoeff (N n : ℕ) (hN : n ≤ N) :
    HahnSeries.coeff ((jacLaurent (jacThetaUnsigned N)) ^ 4) (n : ℤ) =
      (Nat.card (jacSquareReps n) : ℚ) := by
  classical
  rw [jacTheta_box, ← map_pow]
  let A := Option (Bool × Fin N)
  have he : (∑ i : A, jacQ ^ jacIndexDegree i) ^ 4 =
      ∑ f : Fin 4 → A, jacQ ^ (∑ i, jacIndexDegree (f i)) := by
    calc
      _ = ∏ _ : Fin 4, ∑ i : A, jacQ ^ jacIndexDegree i := by simp
      _ = _ := by
        rw [Fintype.prod_sum]
        apply Finset.sum_congr rfl
        intro f _
        rw [← Finset.prod_pow_eq_pow_sum]
  rw [he, map_sum]
  simp only [HahnSeries.coeff_sum, map_pow, jacLaurent_X]
  simp_rw [← RatFunc.single_one_eq_pow, HahnSeries.coeff_single, Int.natCast_inj]
  have hf : Nat.card (jacSquareReps n) = Nat.card (jacIndexReps N n) :=
    (Nat.card_congr (Equiv.ofBijective _ (jacIndexRepsMap_bij N n hN))).symm
  rw [hf]
  classical
  have hcard : Nat.card (jacIndexReps N n) =
      ((univ : Finset (Fin 4 → A)).filter (fun f => ∑ i, jacIndexDegree (f i) = n)).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype _
  rw [hcard, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  simp only [Nat.cast_one, eq_comm]

noncomputable def jacSigSubst (k : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.rescale (-1) (PowerSeries.subst ((PowerSeries.X : ℚ⟦X⟧) ^ k) jacGeometricDerivative)

theorem jacSigSubst_clear (k : ℕ) (hk : 0 < k) :
    jacSigSubst k * (1 + (-(PowerSeries.X : ℚ⟦X⟧)) ^ k) ^ 2 =
      (-PowerSeries.X) ^ k := by
  let g : ℚ⟦X⟧ →ₐ[ℚ] ℚ⟦X⟧ :=
    PowerSeries.substAlgHom (PowerSeries.HasSubst.X_pow hk.ne')
  have h := congrArg g jacGeometricClear
  simp only [map_mul, map_pow, map_add, map_one, g, PowerSeries.substAlgHom_X] at h
  have h' := congrArg (PowerSeries.rescale (-1 : ℚ)) h
  simpa only [map_mul, map_pow, map_add, map_one, PowerSeries.rescale_neg_one_X,
    PowerSeries.coe_substAlgHom, jacSigSubst] using h'

theorem jacSigSubst_coeff (k n : ℕ) (hk : 0 < k) :
    PowerSeries.coeff n (jacSigSubst k) =
      if k ∣ n then (-1 : ℚ) ^ n * ((-1 : ℚ) ^ (n / k + 1) * (n / k : ℕ)) else 0 := by
  simp only [jacSigSubst, PowerSeries.coeff_rescale, PowerSeries.coeff_subst_X_pow hk.ne',
    Algebra.algebraMap_self, RingHom.id_apply, jacGeometricDerivative, PowerSeries.coeff_mk]
  split_ifs <;> ring

noncomputable def jacLambertSummand (k : ℕ) : RatFunc ℚ :=
  8 * jacQ ^ k / (1 + (-jacQ) ^ k) ^ 2

theorem jacLambertSubst (k : ℕ) (hk : 0 < k) :
    jacLaurent (jacLambertSummand k) =
      (HahnSeries.ofPowerSeries ℤ ℚ)
        (PowerSeries.C (8 * (-1) ^ k : ℚ) * jacSigSubst k) := by
  have hx : (HahnSeries.ofPowerSeries ℤ ℚ) PowerSeries.X = jacLaurent jacQ := by
    rw [jacLaurent_X, HahnSeries.ofPowerSeries_X]
  let ps := HahnSeries.ofPowerSeries ℤ ℚ
  have h := congrArg ps (jacSigSubst_clear k hk)
  simp only [map_mul, map_pow, map_add, map_one, map_neg, ps, hx] at h
  have hnz : 1 + (-(jacLaurent jacQ)) ^ k ≠ 0 := by
    have hv : jacV ((-(jacLaurent jacQ)) ^ k) < 1 := by
      rw [map_pow, jacV.map_neg]
      exact pow_lt_one₀ zero_le jacV_small hk.ne'
    have hu := jacV.map_one_add_of_lt hv
    intro hz
    rw [hz, map_zero] at hu
    exact zero_ne_one hu
  unfold jacLambertSummand
  simp only [map_div₀, map_mul, map_pow, map_add, map_one, map_neg,
    HahnSeries.ofPowerSeries_C]
  have hc : (HahnSeries.C (8 : ℚ) : LaurentSeries ℚ) = 8 := by norm_num
  rw [hc, map_ofNat]
  apply (div_eq_iff (pow_ne_zero 2 hnz)).2
  rw [mul_assoc, h, mul_assoc, ← mul_pow, neg_one_mul, neg_neg]

theorem jacLambertSummandCoeff (k n : ℕ) (hk : 0 < k) :
    (jacLaurent (jacLambertSummand k)).coeff (n : ℤ) =
      if k ∣ n then 8 * ((-1 : ℚ) ^ ((k + 1) * (n / k + 1)) * (n / k : ℕ)) else 0 := by
  rw [jacLambertSubst k hk, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_C_mul,
    jacSigSubst_coeff k n hk]
  split_ifs with h
  · have he : (k + 1) * (n / k + 1) = k + n + (n / k + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_div_cancel' h]
      omega
    rw [he, pow_add, pow_add]
    ring
  · ring

theorem jacCoeffEventually {u : ℕ → LaurentSeries ℚ} {f : LaurentSeries ℚ}
    (hu : Tendsto u atTop (𝓝 f)) (n : ℤ) :
    ∀ᶠ N in atTop, (u N).coeff n = f.coeff n := by
  letI : UniformSpace ℚ := ⊥
  letI : DiscreteTopology ℚ := ⟨rfl⟩
  have h := ((LaurentSeries.uniformContinuous_coeff (K := ℚ) n).continuous.tendsto f).comp hu
  have hU : {(f : LaurentSeries ℚ).coeff n} ∈ 𝓝 ((f : LaurentSeries ℚ).coeff n) :=
    IsOpen.mem_nhds (isOpen_discrete _) (by simp)
  exact h.eventually hU

theorem jacSumPositive (N : ℕ) (f : ℕ → ℚ) :
    (∑ k ∈ range N, f (k + 1)) = ∑ k ∈ Icc 1 N, f k := by
  refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [mem_range] at ha
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro a _ b _ he
    omega
  · intro b hb
    have h := mem_Icc.mp hb
    exact ⟨b - 1, mem_range.mpr (by omega), by omega⟩
  · intro k _
    rfl

theorem jacCoeffLambert (N n : ℕ) (hn : 0 < n) (hN : n ≤ N) :
    (jacLaurent (jacLambertUnsigned N)).coeff (n : ℤ) =
      (8 * (∑ d ∈ n.divisors.filter (fun d => ¬ 4 ∣ d), d) : ℕ) := by
  have hh : jacLambertUnsigned N = 1 + ∑ k ∈ range N, jacLambertSummand (k + 1) := rfl
  rw [hh, map_add, map_one, map_sum, HahnSeries.coeff_add, HahnSeries.coeff_sum]
  have hn0 : (n : ℤ) ≠ 0 := by omega
  rw [HahnSeries.coeff_one, ite_eq_right hn0, zero_add,
    jacSumPositive N (fun k => (jacLaurent (jacLambertSummand k)).coeff (n : ℤ))]
  have hsub : Icc 1 n ⊆ Icc 1 N := by
    intro k hk
    exact mem_Icc.mpr ⟨(mem_Icc.mp hk).1, (mem_Icc.mp hk).2.trans hN⟩
  rw [← sum_subset hsub (fun k hk hkn => by
    have hk0 : 0 < k := (mem_Icc.mp hk).1
    rw [jacLambertSummandCoeff k n hk0]
    exact ite_eq_right fun hd => hkn (mem_Icc.mpr ⟨hk0, Nat.le_of_dvd hn hd⟩))]
  have hterm (k : ℕ) (hk : k ∈ Icc 1 n) :
      (jacLaurent (jacLambertSummand k)).coeff (n : ℤ) =
        8 * ∑ r ∈ Icc 1 n, if k * r = n then (-1 : ℚ) ^ ((k + 1) * (r + 1)) * (r : ℚ) else 0 := by
    have hk0 : 0 < k := (mem_Icc.mp hk).1
    rw [jacLambertSummandCoeff k n hk0]
    by_cases hd : k ∣ n
    · have he : k * (n / k) = n := Nat.mul_div_cancel' hd
      have hm : n / k ∈ Icc 1 n := mem_Icc.mpr ⟨Nat.pos_of_ne_zero (fun hz =>
        hn.ne' (by simpa [hz] using he.symm)), Nat.div_le_self _ _⟩
      rw [ite_eq_left hd, sum_eq_single_of_mem _ hm, ite_eq_left he]
      intro r _ hr
      exact ite_eq_right fun ht => hr (Nat.eq_of_mul_eq_mul_left hk0 (ht.trans he.symm))
    · rw [ite_eq_right hd, sum_eq_zero, mul_zero]
      exact fun r _ => ite_eq_right fun he => hd ⟨r, he.symm⟩
  rw [sum_congr rfl hterm, ← mul_sum]
  have he := (prove_claim_8 n hn).trans (prove_claim_4 n hn)
  have hc := congrArg (fun a : ℤ => (a : ℚ)) he
  push_cast at hc ⊢
  congr 1

theorem prove_claim_12 : claim_12 := by
  intro n hn
  obtain ⟨theta, lambert, ht, hl, he⟩ := prove_claim_11
  have h₁ := jacCoeffEventually (ht.pow 4) (n : ℤ)
  have h₂ := jacCoeffEventually hl (n : ℤ)
  have h₃ : ∀ᶠ N : ℕ in atTop, n ≤ N := eventually_ge_atTop n
  obtain ⟨N, ha, hb, hc⟩ := (h₁.and (h₂.and h₃)).exists
  rw [he] at ha
  have hf := ha.trans hb.symm
  rw [jacRepsCoeff N n hc, jacCoeffLambert N n hn hc] at hf
  exact_mod_cast hf

theorem jacF₁_reflection (k : ℕ) :
    (-jacQ) ^ (-(k : ℤ)) / (1 + jacQ ^ (-(k : ℤ))) ^ 2 =
      (-jacQ) ^ k / (1 + jacQ ^ k) ^ 2 := by
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  have h : (-jacQ) ^ k * (-jacQ) ^ k = jacQ ^ k * jacQ ^ k := by
    rw [← pow_two ((-jacQ) ^ k), ← pow_two (jacQ ^ k), ← pow_mul, ← pow_mul,
      Nat.mul_comm k 2, pow_mul, pow_mul, neg_sq]
  have hq : jacQ ^ k ≠ 0 := pow_ne_zero _ jacQ_ne
  have hp : (-jacQ) ^ k ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr jacQ_ne)
  have he : 1 + (jacQ ^ k)⁻¹ = (1 + jacQ ^ k) / jacQ ^ k := by
    field_simp
    ring
  rw [he]
  field_simp [hq, hp, jac_plus]
  linear_combination -h

theorem jacG₁_printed_nonnegative (n k : ℕ) :
    jacG₁ n k = (jacQ ^ (n - k + 1) * (1 + jacQ ^ (2 * n + 2)) *
      (1 + jacQ ^ k) ^ 2 * (1 + jacQ ^ (n + k + 1)) /
      ((1 - jacQ ^ (n + 1)) ^ 3 * (1 - jacQ ^ (n + k + 1)) *
        (1 + jacQ ^ (n + 1)))) * jacF₁ n k := by
  unfold jacG₁ jacF₁
  have he : jacQ ^ (2 * n + 2) = (jacQ ^ (n + 1)) ^ 2 := by
    rw [← pow_mul, show 2 * n + 2 = (n + 1) * 2 by omega]
  rw [jacH_succ (n + k), he]
  field_simp [jac_plus, jac_minus, (show 0 < n + k + 1 by omega)]
  <;> ring

/-! ## 整数指标的 F₁, G₁, F₂, G₂：claim_5 与 claim_6

论文的 (1) 对整数 k 陈述，求和范围分别是 k = -n-1, …, n+1 与 k = 0, …, n+1。
这里把 H, F₁, G₁, F₂, G₂ 提升到 k : ℤ：

* `jacHz m`：m ≥ 0 时就是 `jacH m`，m < 0 时取 0（和式在 |k| > n 处本来没有项）；
* q 的整数幂用 `zpow`，所以 k < 0 时直接是印刷公式的取值，而不是「符号翻转」约定；
* `jacG₁z` 用的是印刷公式的等价写法：把其中的 〔(1+q^{n+k+1})/(1-q^{n+k+1})〕·H_{n+k}
  写成 `H_{n+k+1}`（对 n+k+1 ≥ 1 是恒等式）。印刷式在 k = -n-1 处分母
  `1-q^{n+k+1}` 恰为 0（可去奇点），这个写法给出该点唯一使恒等式成立的值。 -/

noncomputable def jacHz (m : ℤ) : RatFunc ℚ := if 0 ≤ m then jacH m.toNat else 0

theorem jacHz_natCast (m : ℕ) : jacHz (m : ℤ) = jacH m := by
  simp only [jacHz, if_pos (show (0 : ℤ) ≤ (m : ℤ) by exact_mod_cast Nat.zero_le m),
    Int.toNat_natCast]

theorem jacHz_neg_succ (m : ℕ) : jacHz (-((m : ℤ) + 1)) = 0 := by
  simp only [jacHz, if_neg (show ¬ (0 : ℤ) ≤ -((m : ℤ) + 1) by omega)]

theorem jacHz_neg_one : jacHz (-1) = 0 := by
  simpa using jacHz_neg_succ 0

noncomputable def jacF₁z (n : ℕ) (k : ℤ) : RatFunc ℚ :=
  4 * (-jacQ) ^ k / (1 + jacQ ^ k) ^ 2 * jacH n ^ 2 *
    jacHz ((n : ℤ) + k) * jacHz ((n : ℤ) - k)

noncomputable def jacG₁z (n : ℕ) (k : ℤ) : RatFunc ℚ :=
  4 * (-jacQ) ^ k * jacH n ^ 2 * jacHz ((n : ℤ) + k + 1) * jacHz ((n : ℤ) - k) *
    (jacQ ^ ((n : ℤ) - k + 1) * (1 + (jacQ ^ ((n : ℤ) + 1)) ^ 2) /
      ((1 - jacQ ^ ((n : ℤ) + 1)) ^ 3 * (1 + jacQ ^ ((n : ℤ) + 1))))

noncomputable def jacF₂z (n : ℕ) (k : ℤ) : RatFunc ℚ :=
  2 * (-jacQ ^ ((n : ℤ) + 1)) ^ k / (1 + jacQ ^ k) * (jacHz k / jacH n)

noncomputable def jacG₂z (n : ℕ) (k : ℤ) : RatFunc ℚ :=
  2 * (-jacQ ^ ((n : ℤ) + 1)) ^ (k + 1) * jacHz k /
    ((1 + jacQ ^ ((n : ℤ) + 1)) * jacH n)

/-! ### 与 ℕ 指标版本的一致性（0 ≤ k ≤ n 时就是原来的 F₁, G₁, F₂, G₂） -/

theorem jacF₁z_natCast (n m : ℕ) (hm : m ≤ n) : jacF₁z n (m : ℤ) = jacF₁ n m := by
  unfold jacF₁z jacF₁
  have h1 : ((n : ℤ) + (m : ℤ)) = (((n + m : ℕ)) : ℤ) := by push_cast; ring
  have h2 : ((n : ℤ) - (m : ℤ)) = (((n - m : ℕ)) : ℤ) := by
    rw [← Nat.cast_sub hm]
  rw [h1, h2, zpow_natCast, zpow_natCast, jacHz_natCast, jacHz_natCast]

theorem jacG₁z_natCast (n m : ℕ) (hm : m ≤ n) : jacG₁z n (m : ℤ) = jacG₁ n m := by
  unfold jacG₁z jacG₁
  have h1 : ((n : ℤ) + (m : ℤ) + 1) = (((n + m + 1 : ℕ)) : ℤ) := by push_cast; ring
  have h2 : ((n : ℤ) - (m : ℤ)) = (((n - m : ℕ)) : ℤ) := by
    rw [← Nat.cast_sub hm]
  have h3 : ((↑(n - m) : ℤ) + 1) = (((n - m + 1 : ℕ)) : ℤ) := by push_cast; ring
  have h4 : ((n : ℤ) + 1) = (((n + 1 : ℕ)) : ℤ) := by push_cast; ring
  rw [h1, h2, h3, h4, zpow_natCast, zpow_natCast, zpow_natCast, jacHz_natCast,
    jacHz_natCast]

theorem jacF₂z_natCast (n m : ℕ) : jacF₂z n (m : ℤ) = jacF₂ n m := by
  have hb : (-jacQ ^ ((n : ℤ) + 1)) = (-jacQ ^ (n + 1)) := by
    rw [show ((n : ℤ) + 1) = (((n + 1 : ℕ)) : ℤ) by push_cast; ring, zpow_natCast]
  simp [jacF₂z, jacF₂, jacHz_natCast, hb]

theorem jacG₂z_natCast (n m : ℕ) : jacG₂z n (m : ℤ) = jacG₂ n m := by
  rw [jacG₂_closed]
  unfold jacG₂z
  have h1 : ((n : ℤ) + 1) = (((n + 1 : ℕ)) : ℤ) := by push_cast; ring
  have h2 : ((m : ℤ) + 1) = (((m + 1 : ℕ)) : ℤ) := by push_cast; ring
  rw [h1, h2, zpow_natCast, zpow_natCast, jacHz_natCast]

/-! ### 整数幂的移位与符号 -/

theorem jacNegPow_shift (k a : ℤ) :
    (-jacQ) ^ k * jacQ ^ (a - k) = (-1 : RatFunc ℚ) ^ k * jacQ ^ a := by
  have h := zpow_add₀ jacQ_ne k (a - k)
  rw [show k + (a - k) = a by ring] at h
  have h1 : (-jacQ) = (-1 : RatFunc ℚ) * jacQ := by ring
  calc (-jacQ) ^ k * jacQ ^ (a - k)
      = ((-1 : RatFunc ℚ) ^ k * jacQ ^ k) * jacQ ^ (a - k) := by rw [h1, mul_zpow]
    _ = (-1 : RatFunc ℚ) ^ k * (jacQ ^ k * jacQ ^ (a - k)) := by rw [mul_assoc]
    _ = (-1 : RatFunc ℚ) ^ k * jacQ ^ a := by rw [h.symm]

theorem jacSign_neg (m : ℕ) :
    (-1 : RatFunc ℚ) ^ (-(m : ℤ)) = -((-1 : RatFunc ℚ) ^ ((m : ℤ) - 1)) := by
  have h1 : (-1 : RatFunc ℚ) ^ (-(m : ℤ)) = (-1 : RatFunc ℚ) ^ (m : ℤ) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg_one]
  rw [h1]
  have h2 := zpow_add₀ (show (-1 : RatFunc ℚ) ≠ 0 by norm_num) ((m : ℤ) - 1) 1
  rw [show ((m : ℤ) - 1) + 1 = (m : ℤ) by ring, zpow_one] at h2
  rw [h2]
  ring

/-! ### 把权重 (-q)^k 与 q 的幂分离 -/

theorem jacF₁z_eq (n : ℕ) (k : ℤ) :
    jacF₁z n k = 4 * ((-jacQ) ^ k / (1 + jacQ ^ k) ^ 2) * jacH n ^ 2 *
      jacHz ((n : ℤ) + k) * jacHz ((n : ℤ) - k) := by
  unfold jacF₁z
  ring

theorem jacG₁z_eq (n : ℕ) (k : ℤ) :
    jacG₁z n k = 4 * ((-1 : RatFunc ℚ) ^ k * jacQ ^ ((n : ℤ) + 1)) * jacH n ^ 2 *
      jacHz ((n : ℤ) + k + 1) * jacHz ((n : ℤ) - k) *
      ((1 + (jacQ ^ ((n : ℤ) + 1)) ^ 2) /
        ((1 - jacQ ^ ((n : ℤ) + 1)) ^ 3 * (1 + jacQ ^ ((n : ℤ) + 1)))) := by
  have key : (-jacQ) ^ k * jacQ ^ ((n : ℤ) - k + 1) =
      (-1 : RatFunc ℚ) ^ k * jacQ ^ ((n : ℤ) + 1) := by
    rw [show ((n : ℤ) - k + 1) = ((n : ℤ) + 1) - k by ring]
    exact jacNegPow_shift k ((n : ℤ) + 1)
  calc jacG₁z n k
      = 4 * ((-jacQ) ^ k * jacQ ^ ((n : ℤ) - k + 1)) * jacH n ^ 2 *
          jacHz ((n : ℤ) + k + 1) * jacHz ((n : ℤ) - k) *
          ((1 + (jacQ ^ ((n : ℤ) + 1)) ^ 2) /
            ((1 - jacQ ^ ((n : ℤ) + 1)) ^ 3 * (1 + jacQ ^ ((n : ℤ) + 1)))) := by
        unfold jacG₁z
        ring
    _ = _ := by rw [key]

/-! ### 负下标的反射关系（直接由公式得到，不是额外约定） -/

theorem jacF₁z_reflect (n m : ℕ) : jacF₁z n (-(m : ℤ)) = jacF₁z n (m : ℤ) := by
  simp only [jacF₁z_eq]
  rw [show ((n : ℤ) + -(m : ℤ)) = ((n : ℤ) - (m : ℤ)) by ring,
    show ((n : ℤ) - -(m : ℤ)) = ((n : ℤ) + (m : ℤ)) by ring]
  rw [jacF₁_reflection m, zpow_natCast, zpow_natCast]
  ring

theorem jacG₁z_reflect (n m : ℕ) :
    jacG₁z n (-(m : ℤ)) = -jacG₁z n ((m : ℤ) - 1) := by
  simp only [jacG₁z_eq]
  have h1 : ((n : ℤ) + -(m : ℤ) + 1) = ((n : ℤ) - (m : ℤ) + 1) := by ring
  have h2 : ((n : ℤ) - ((m : ℤ) - 1)) = ((n : ℤ) - (m : ℤ) + 1) := by ring
  have h3 : ((n : ℤ) - -(m : ℤ)) = ((n : ℤ) + (m : ℤ)) := by ring
  have h4 : ((n : ℤ) + ((m : ℤ) - 1) + 1) = ((n : ℤ) + (m : ℤ)) := by ring
  rw [h1, h2, h3, h4, jacSign_neg m]
  ring

/-! ### 边界项 -/

theorem jacF₁z_top (n : ℕ) : jacF₁z n (((n + 1 : ℕ)) : ℤ) = 0 := by
  unfold jacF₁z
  have h : ((n : ℤ) - (((n + 1 : ℕ)) : ℤ)) = -1 := by push_cast; ring
  rw [h, jacHz_neg_one]
  ring

theorem jacG₁z_top (n : ℕ) : jacG₁z n (((n + 1 : ℕ)) : ℤ) = 0 := by
  unfold jacG₁z
  have h : ((n : ℤ) - (((n + 1 : ℕ)) : ℤ)) = -1 := by push_cast; ring
  rw [h, jacHz_neg_one]
  ring

theorem jacG₁z_neg_one (n : ℕ) : jacG₁z n (-1) = -jacG₁ n 0 := by
  have h := jacG₁z_reflect n 0
  simp only [Nat.cast_zero, neg_zero, zero_sub] at h
  rw [show jacG₁z n (0 : ℤ) = jacG₁ n 0 from by
      simpa using jacG₁z_natCast n 0 (Nat.zero_le _)] at h
  linear_combination h

theorem jacG₂z_neg_one (n : ℕ) : jacG₂z n (-1) = 0 := by
  unfold jacG₂z
  rw [show ((-1 : ℤ) + 1) = 0 by ring, zpow_zero, jacHz_neg_one]
  ring

/-! ### 逐步恒等式 -/

theorem jacF₁z_step_zero (n : ℕ) :
    jacF₁z (n + 1) (0 : ℤ) - jacF₁z n (0 : ℤ) =
      jacG₁z n (0 : ℤ) - jacG₁z n ((0 : ℤ) - 1) := by
  have h1 : jacF₁z (n + 1) (0 : ℤ) = jacF₁ (n + 1) 0 := by
    simpa using jacF₁z_natCast (n + 1) 0 (Nat.zero_le _)
  have h2 : jacF₁z n (0 : ℤ) = jacF₁ n 0 := by
    simpa using jacF₁z_natCast n 0 (Nat.zero_le _)
  have h3 : jacG₁z n (0 : ℤ) = jacG₁ n 0 := by
    simpa using jacG₁z_natCast n 0 (Nat.zero_le _)
  have h4 : jacG₁z n ((0 : ℤ) - 1) = -jacG₁ n 0 := by
    rw [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
    exact jacG₁z_neg_one n
  rw [h1, h2, h3, h4, jacWZzero]
  ring

theorem jacF₁z_step_pos (n j : ℕ) (hj : j + 1 ≤ n) :
    jacF₁z (n + 1) (((j + 1 : ℕ)) : ℤ) - jacF₁z n (((j + 1 : ℕ)) : ℤ) =
      jacG₁z n (((j + 1 : ℕ)) : ℤ) - jacG₁z n ((j : ℕ) : ℤ) := by
  rw [jacF₁z_natCast (n + 1) (j + 1) (by omega), jacF₁z_natCast n (j + 1) (by omega),
    jacG₁z_natCast n (j + 1) hj, jacG₁z_natCast n j (by omega)]
  exact jacWZstep n j hj

theorem jacF₁z_step_top (n : ℕ) :
    jacF₁z (n + 1) (((n + 1 : ℕ)) : ℤ) - jacF₁z n (((n + 1 : ℕ)) : ℤ) =
      jacG₁z n (((n + 1 : ℕ)) : ℤ) - jacG₁z n ((n : ℕ) : ℤ) := by
  rw [jacF₁z_top, jacF₁z_natCast (n + 1) (n + 1) le_rfl, jacG₁z_top,
    jacG₁z_natCast n n le_rfl]
  linear_combination jacWZboundary n

theorem jacF₁z_step_succ (n j : ℕ) (hj : j + 1 ≤ n + 1) :
    jacF₁z (n + 1) (((j + 1 : ℕ)) : ℤ) - jacF₁z n (((j + 1 : ℕ)) : ℤ) =
      jacG₁z n (((j + 1 : ℕ)) : ℤ) - jacG₁z n ((j : ℕ) : ℤ) := by
  rcases lt_or_eq_of_le hj with hlt | heq
  · exact jacF₁z_step_pos n j (by omega)
  · have hjn : j = n := by omega
    rw [hjn]
    exact jacF₁z_step_top n

theorem jacF₂z_shift_top (n : ℕ) :
    (1 - jacQ ^ (n + 1)) * jacF₂ n (n + 1) = 2 * (-jacQ) ^ ((n + 1) ^ 2) := by
  unfold jacF₂
  rw [jacH_succ n, mul_div_cancel_left₀ _ (jacH_ne n)]
  have hsign : (-jacQ ^ (n + 1)) ^ (n + 1) = (-jacQ) ^ ((n + 1) ^ 2) := by
    rw [pow_two (n + 1), neg_pow (jacQ ^ (n + 1)) (n + 1),
      neg_pow jacQ ((n + 1) * (n + 1)), pow_mul jacQ]
    have hs : Even ((n + 1) * n) := by
      obtain h | h := Nat.even_or_odd n
      · exact h.mul_left _
      · exact (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr h)).mul_right _
    have he : (-1 : RatFunc ℚ) ^ ((n + 1) * (n + 1)) = (-1) ^ (n + 1) := by
      rw [show (n + 1) * (n + 1) = (n + 1) * n + (n + 1) by ring,
        pow_add, hs.neg_one_pow, one_mul]
    rw [he]
  rw [hsign]
  field_simp [jac_plus, jac_minus]

theorem jacF₂_step_top (n : ℕ) :
    jacF₂ (n + 1) (n + 1) - jacF₂ n (n + 1) = jacG₂ n (n + 1) - jacG₂ n n := by
  have h1 := jacF₂_boundary n
  have h2 := jacF₂z_shift_top n
  have h3 : jacG₂ n (n + 1) = -jacQ ^ (n + 1) * jacF₂ n (n + 1) := by
    rw [jacG₂_closed]
    unfold jacF₂
    field_simp [jac_plus, jacH_ne]
    ring
  linear_combination h1 - h2 - h3

theorem jacF₂z_step_zero (n : ℕ) :
    jacF₂z (n + 1) (0 : ℤ) - jacF₂z n (0 : ℤ) =
      jacG₂z n (0 : ℤ) - jacG₂z n ((0 : ℤ) - 1) := by
  have h1 : jacF₂z (n + 1) (0 : ℤ) = jacF₂ (n + 1) 0 := by
    simpa using jacF₂z_natCast (n + 1) 0
  have h2 : jacF₂z n (0 : ℤ) = jacF₂ n 0 := by simpa using jacF₂z_natCast n 0
  have h3 : jacG₂z n (0 : ℤ) = jacG₂ n 0 := by simpa using jacG₂z_natCast n 0
  have h4 : jacG₂z n ((0 : ℤ) - 1) = 0 := by
    rw [show ((0 : ℤ) - 1) = (-1 : ℤ) by norm_num]
    exact jacG₂z_neg_one n
  rw [h1, h2, h3, h4, jacF₂_step_zero]
  ring

/-! ### claim_5：印刷版 (1) 的第一条恒等式，k = -n-1, …, n+1 -/

def claim_5 : Prop :=
  ∀ (n : ℕ) (k : ℤ), -((n : ℤ)) - 1 ≤ k → k ≤ (n : ℤ) + 1 →
    jacF₁z (n + 1) k - jacF₁z n k = jacG₁z n k - jacG₁z n (k - 1)

theorem prove_claim_5 : claim_5 := by
  intro n k hlo hhi
  rcases k with m | m
  · rw [Int.ofNat_eq_natCast] at hhi
    rw [Int.ofNat_eq_natCast]
    rcases m with _ | j
    · show jacF₁z (n + 1) (0 : ℤ) - jacF₁z n (0 : ℤ) =
        jacG₁z n (0 : ℤ) - jacG₁z n ((0 : ℤ) - 1)
      exact jacF₁z_step_zero n
    · have hj : j + 1 ≤ n + 1 := by
        rw [show ((n : ℤ) + 1) = (((n + 1 : ℕ)) : ℤ) by push_cast; ring] at hhi
        exact_mod_cast hhi
      rw [show ((↑(j + 1) : ℤ)) - 1 = ((j : ℕ) : ℤ) by push_cast; ring]
      exact jacF₁z_step_succ n j hj
  · rw [Int.negSucc_eq] at hlo
    have hm : m + 1 ≤ n + 1 := by
      have h1 : ((m : ℤ) + 1) ≤ ((n : ℤ) + 1) := by linarith
      rw [show ((n : ℤ) + 1) = (((n + 1 : ℕ)) : ℤ) by push_cast; ring,
        show ((m : ℤ) + 1) = (((m + 1 : ℕ)) : ℤ) by push_cast; ring] at h1
      exact_mod_cast h1
    rw [Int.negSucc_eq]
    rw [show -((m : ℤ) + 1) = -(((m + 1 : ℕ)) : ℤ) by push_cast; ring,
      show (-(((m + 1 : ℕ)) : ℤ) - 1) = -(((m + 2 : ℕ)) : ℤ) by push_cast; ring]
    rw [jacF₁z_reflect (n + 1) (m + 1), jacF₁z_reflect n (m + 1),
      jacG₁z_reflect n (m + 1), jacG₁z_reflect n (m + 2)]
    rw [show (((m + 1 : ℕ)) : ℤ) - 1 = ((m : ℕ) : ℤ) by push_cast; ring,
      show (((m + 2 : ℕ)) : ℤ) - 1 = (((m + 1 : ℕ)) : ℤ) by push_cast; ring]
    rw [jacF₁z_step_succ n m hm]
    ring

/-! ### claim_6：印刷版 (1) 的第二条恒等式，k = 0, …, n+1 -/

def claim_6 : Prop :=
  ∀ (n : ℕ) (k : ℤ), 0 ≤ k → k ≤ (n : ℤ) + 1 →
    jacF₂z (n + 1) k - jacF₂z n k = jacG₂z n k - jacG₂z n (k - 1)

theorem prove_claim_6 : claim_6 := by
  intro n k hk0 hkn
  rcases k with m | m
  · rw [Int.ofNat_eq_natCast] at hkn
    rw [Int.ofNat_eq_natCast]
    rcases m with _ | j
    · show jacF₂z (n + 1) (0 : ℤ) - jacF₂z n (0 : ℤ) =
        jacG₂z n (0 : ℤ) - jacG₂z n ((0 : ℤ) - 1)
      exact jacF₂z_step_zero n
    · have hj : j + 1 ≤ n + 1 := by
        rw [show ((n : ℤ) + 1) = (((n + 1 : ℕ)) : ℤ) by push_cast; ring] at hkn
        exact_mod_cast hkn
      rw [show ((↑(j + 1) : ℤ)) - 1 = ((j : ℕ) : ℤ) by push_cast; ring,
        jacF₂z_natCast (n + 1) (j + 1), jacF₂z_natCast n (j + 1),
        jacG₂z_natCast n (j + 1), jacG₂z_natCast n j]
      rcases lt_or_eq_of_le hj with hlt | heq
      · exact jacF₂_step n j
      · have hjn : j = n := by omega
        rw [hjn]
        exact jacF₂_step_top n
  · exfalso
    rw [Int.negSucc_eq] at hk0
    omega

end Audit.A3345
