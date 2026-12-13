import Mathlib

set_option autoImplicit false

namespace Audit.A3323

/-!
# 论文 1711.03786 的结论形式化
Malesevic, Rasajski, Lutovac,
Refined estimates and generalizations of inequalities related to
the arctangent function and Shafer's inequality.

命题编号见 meta.json。用到的记号：
* `Ct1`  是定理 1 里的系数序列 C(m)（C(0)=C(1)=0，m≥2 时照印刷公式）；
* `Et2`  是定理 2 里的 E(m)；
* `C3`   是定理 3 里的 C(m)；
* `fc`、`b1f`、`b1t`、`b1` 是引理 3、4 里的 beta_1(m) 及其级数；
* `recurB` 是 (4) 式右端的序列。
-/

/-- 式 (4) 的右端：(-1)^m (2m-1)! / (2^(2m-1) (m-1)! (m+1)!) -/
noncomputable def recurB (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * (Nat.factorial (2 * m - 1) : ℝ) /
    ((2 : ℝ) ^ (2 * m - 1) * ((Nat.factorial (m - 1) : ℝ) * (Nat.factorial (m + 1) : ℝ)))

/-- 定理 1 里的系数 C(m)。m≥2 照印刷公式取值，C(0)=C(1)=0。 -/
noncomputable def Ct1 (m : ℕ) : ℝ :=
  if m ≤ 1 then 0 else
    (1 : ℝ) / (2 * m + 1) - (4 : ℝ) ^ (m - 1) / (3 : ℝ) ^ m *
      (1 - 8 * ∑ i ∈ Finset.Icc 2 m,
        (Nat.factorial (2 * i - 2) : ℝ) /
          ((Nat.factorial (i - 1) : ℝ) * (Nat.factorial i : ℝ) * (2 : ℝ) ^ (2 * i - 1)) *
          (3 / 4) ^ i)

/-- 定理 2 里的系数 E(m)。 -/
noncomputable def Et2 (m : ℕ) : ℝ :=
  (3 : ℝ) / (2 * m + 1) - ∑ i ∈ Finset.range m,
    (Nat.factorial (2 * m - 2 * i - 2) : ℝ) /
      ((2 : ℝ) ^ (2 * m - 2 * i - 2) * (2 * i + 1) *
        ((Nat.factorial (m - i - 1) : ℝ) * (Nat.factorial (m - i) : ℝ)))

/-- 定理 3 里的系数 C(m) = 1/(2m+1) - (2m-1)!! / ((m+1)! 2^m)。 -/
noncomputable def C3 (m : ℕ) : ℝ :=
  (1 : ℝ) / (2 * m + 1) -
    (∏ i ∈ Finset.range m, (2 * (i : ℝ) + 1)) / ((Nat.factorial (m + 1) : ℝ) * (2 : ℝ) ^ m)

/-- 定理 1 的 f（照印刷版：分母是 2 + sqrt(1+x^2)）。 -/
noncomputable def fT1 (x : ℝ) : ℝ := Real.arctan x - 3 * x / (2 + Real.sqrt (1 + x ^ 2))

/-- 定理 1 中的有限和 sum_{m=0}^{n} (-1)^m C(m) x^{2m+1}。 -/
noncomputable def sumT1 (n : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), (-1 : ℝ) ^ m * Ct1 m * x ^ (2 * m + 1)

/-- 定理 2 中的有限和 sum_{m=2}^{n} (-1)^m E(m) x^{2m+1}。 -/
noncomputable def sumE (n : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 2 n, (-1 : ℝ) ^ m * Et2 m * x ^ (2 * m + 1)

/-- 定理 3 中的有限和 sum_{m=1}^{n} (-1)^m C(m) x^{2m+1}。 -/
noncomputable def sumC3 (n : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 n, (-1 : ℝ) ^ m * C3 m * x ^ (2 * m + 1)

/-- 引理 3、4 里的 beta_1(m) 的第 n 个乘积因子。 -/
noncomputable def fc (m n : ℕ) : ℝ := ((m : ℝ) + 1 / 2 + n) / ((m : ℝ) + 2 + n)

/-- beta_1(m) 级数第 k 项的连乘积部分。 -/
noncomputable def b1f (m k : ℕ) : ℝ := ∏ n ∈ Finset.range k, fc m n

/-- beta_1(m) 级数的第 k 项。 -/
noncomputable def b1t (m k : ℕ) : ℝ := b1f m k * (3 / 4) ^ k

/-- 引理 3、4 里的 beta_1(m) = sum_k (prod_{n<k} (m+1/2+n)/(m+2+n)) (3/4)^k。 -/
noncomputable def b1 (m : ℕ) : ℝ := ∑' k, b1t m k

/-- (2m-1)!! = ∏_{i<m} (2i+1)。 -/
noncomputable def dfactOdd (m : ℕ) : ℝ := ∏ i ∈ Finset.range m, (2 * (i : ℝ) + 1)

/-- (2m)!! = ∏_{i<m} (2i+2)。 -/
noncomputable def dfactEven (m : ℕ) : ℝ := ∏ i ∈ Finset.range m, (2 * (i : ℝ) + 2)

/-- 引理 2 里 beta^+(m) 级数的第 k 项（不含常数因子与 (3/4)^k）。 -/
noncomputable def bpTerm (m k : ℕ) : ℝ :=
  (Nat.factorial (2 * (m + k) - 1) : ℝ) /
    ((Nat.factorial (m + k - 1) : ℝ) * (Nat.factorial (m + k + 1) : ℝ) * (2 : ℝ) ^ (2 * k))

/-- 引理 2 里的 beta^+(m) = (3/2^{2m+1}) sum_k (2k+2m-1)!/((k+m-1)!(k+m+1)! 2^{2k}) (3/4)^k。 -/
noncomputable def bplus (m : ℕ) : ℝ :=
  (3 / (2 : ℝ) ^ (2 * m + 1)) * ∑' k, bpTerm m k * (3 / 4) ^ k

/-- 引理 1 里 beta(m) 级数的第 k 项：(2k+2m-1)!/((k+m-1)!(k+m+1)!) (3/16)^k（注意：不含 2^{2k}，那个因子属于 beta^+ 配 (3/4)^k）。 -/
noncomputable def bTerm (m k : ℕ) : ℝ :=
  (Nat.factorial (2 * (m + k) - 1) : ℝ) /
    ((Nat.factorial (m + k - 1) : ℝ) * (Nat.factorial (m + k + 1) : ℝ)) * (3 / 16) ^ k

/-- 引理 1 里的 beta(m)：m ≥ 2 时用级数定义，另外 beta(0)=1、beta(1)=-1/3。 -/
noncomputable def bseq (m : ℕ) : ℝ :=
  if m = 0 then 1 else if m = 1 then -(1 / 3)
    else (3 * (-1 : ℝ) ^ m / (2 : ℝ) ^ (2 * m + 1)) * ∑' k, bTerm m k

/-! ## 命题 -/

/-- 推论 1：满足同一递推关系 (4) 且前两项相同的两个序列相等。 -/
def claim_1 : Prop :=
  ∀ (B b : ℕ → ℝ), B 0 = 1 → B 1 = -(1 / 3) → b 0 = 1 → b 1 = -(1 / 3) →
    (∀ m : ℕ, 1 ≤ m → B (m + 1) + (4 / 3) * B m = recurB m) →
    (∀ m : ℕ, 1 ≤ m → b (m + 1) + (4 / 3) * b m = recurB m) →
    ∀ m : ℕ, B m = b m

/-- 引理 3 的下界：8(m+2)/(2m+13) < beta_1(m)，对 m 属于 N_0。 -/
def claim_2 : Prop :=
  ∀ m : ℕ, (8 : ℝ) * ((m : ℝ) + 2) / (2 * (m : ℝ) + 13) < b1 m

/-- 引理 3 的上界：beta_1(m) < 4，对 m 属于 N_0。 -/
def claim_7 : Prop :=
  ∀ m : ℕ, b1 m < 4

/-- 引理 2：beta^+(m) = (3/2)((2m-1)!!/(2m+2)!!) beta_1(m)，对 m ≥ 1。 -/
def claim_8 : Prop :=
  ∀ m : ℕ, 1 ≤ m → bplus m = (3 / 2) * (dfactOdd m / dfactEven (m + 1)) * b1 m

/-- 引理 1（照印刷版）：由级数定义的 beta 满足递推 (4)。 -/
def claim_9 : Prop :=
  ∀ m : ℕ, 1 ≤ m → bseq (m + 1) + (4 / 3) * bseq m = recurB m

/-- 引理 4：beta_1(m+1) > beta_1(m) (m+2)/(m+1/2) (1 - 3/(2(m+2)))，对 m 属于 N_0。 -/
def claim_3 : Prop :=
  ∀ m : ℕ, b1 (m + 1) >
    b1 m * (((m : ℝ) + 2) / ((m : ℝ) + 1 / 2)) * (1 - (3 / 2) / ((m : ℝ) + 2))

/-- 定理 1（照印刷版：f 的分母写成 2+sqrt(1+x^2)）。 -/
def claim_4 : Prop :=
  ∀ (k : ℕ) (x : ℝ), 1 ≤ k → 0 < x → x ≤ Real.sqrt 3 / 2 →
    sumT1 (2 * k + 1) x < fT1 x ∧ fT1 x < sumT1 (2 * k) x

/-- 定理 2。 -/
def claim_5 : Prop :=
  ∀ (k : ℕ) (x : ℝ), 1 ≤ k → 0 < x → x ≤ 1 →
    (3 * x + sumE (2 * k + 1) x) / (1 + 2 * Real.sqrt (1 + x ^ 2)) < Real.arctan x ∧
      Real.arctan x < (3 * x + sumE (2 * k) x) / (1 + 2 * Real.sqrt (1 + x ^ 2))

/-- 定理 3。 -/
def claim_6 : Prop :=
  ∀ (k : ℕ) (x : ℝ), 1 ≤ k → 0 < x → x ≤ 1 →
    sumC3 (2 * k - 1) x < Real.arctan x - 2 * x / (1 + Real.sqrt (1 + x ^ 2)) ∧
      Real.arctan x - 2 * x / (1 + Real.sqrt (1 + x ^ 2)) < sumC3 (2 * k) x

/-! ## 分式比较的辅助引理 -/

theorem div_le_div_aux {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    a / b ≤ c / d := by
  rw [div_le_iff₀ hb, div_mul_eq_mul_div, le_div_iff₀ hd]
  linarith

theorem div_lt_div_aux {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d) (h : a * d < c * b) :
    a / b < c / d := by
  rw [div_lt_iff₀ hb, div_mul_eq_mul_div, lt_div_iff₀ hd]
  linarith

/-! ## beta_1 的级数：逐项估计 -/

theorem fc_pos (m n : ℕ) : 0 < fc m n := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [fc]
  apply div_pos <;> linarith

theorem fc_lt_one (m n : ℕ) : fc m n < 1 := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [fc, div_lt_one (by linarith)]
  linarith

theorem fc_ge (m n : ℕ) : fc m 0 ≤ fc m n := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [fc, fc]
  apply div_le_div_aux (by linarith) (by linarith)
  push_cast
  nlinarith

theorem fc_lt_succ (m n : ℕ) : fc m n < fc m (n + 1) := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [fc, fc]
  apply div_lt_div_aux (by linarith) (by linarith)
  push_cast
  nlinarith

theorem fc_mono (m n : ℕ) : fc m n ≤ fc (m + 1) n := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [fc, fc]
  apply div_le_div_aux (by linarith) (by linarith)
  push_cast
  nlinarith

theorem fc_mono_lt (m n : ℕ) : fc m n < fc (m + 1) n := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [fc, fc]
  apply div_lt_div_aux (by linarith) (by linarith)
  push_cast
  nlinarith

theorem b1f_pos (m k : ℕ) : 0 < b1f m k := by
  rw [b1f]
  exact Finset.prod_pos (fun i _ => fc_pos m i)

theorem b1t_pos (m k : ℕ) : 0 < b1t m k := by
  rw [b1t]
  exact mul_pos (b1f_pos m k) (pow_pos (by norm_num) k)

theorem b1f_le_one (m k : ℕ) : b1f m k ≤ 1 := by
  rw [b1f]
  calc ∏ n ∈ Finset.range k, fc m n ≤ ∏ _n ∈ Finset.range k, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun i _ => (fc_pos m i).le) (fun i _ => (fc_lt_one m i).le)
    _ = 1 := by simp

theorem b1f_lt_one (m k : ℕ) (hk : 1 ≤ k) : b1f m k < 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [b1f, Finset.prod_range_succ]
  have h1 : (∏ n ∈ Finset.range j, fc m n) ≤ 1 := by
    rw [← b1f]
    exact b1f_le_one m j
  calc (∏ n ∈ Finset.range j, fc m n) * fc m j
      ≤ 1 * fc m j := mul_le_mul_of_nonneg_right h1 (fc_pos m j).le
    _ = fc m j := one_mul _
    _ < 1 := fc_lt_one m j

theorem b1t_le (m k : ℕ) : b1t m k ≤ (3 / 4) ^ k := by
  rw [b1t]
  have h1 := b1f_le_one m k
  have h0 : (0 : ℝ) ≤ (3 / 4) ^ k := by positivity
  nlinarith [h1, h0]

theorem b1t_lt (m k : ℕ) (hk : 1 ≤ k) : b1t m k < (3 / 4) ^ k := by
  rw [b1t]
  have h1 := b1f_lt_one m k hk
  have h0 : (0 : ℝ) < (3 / 4) ^ k := pow_pos (by norm_num) k
  nlinarith [h1, h0]

theorem b1f_ge (m k : ℕ) : (fc m 0) ^ k ≤ b1f m k := by
  rw [b1f]
  calc (fc m 0) ^ k = ∏ _n ∈ Finset.range k, fc m 0 := by simp
    _ ≤ ∏ n ∈ Finset.range k, fc m n :=
        Finset.prod_le_prod₀ (fun i _ => (fc_pos m 0).le) (fun i _ => fc_ge m i)

theorem b1f_mono (m k : ℕ) : b1f m k ≤ b1f (m + 1) k := by
  rw [b1f, b1f]
  exact Finset.prod_le_prod₀ (fun i _ => (fc_pos m i).le) (fun i _ => fc_mono m i)

theorem b1f_mono_lt (m k : ℕ) (hk : 1 ≤ k) : b1f m k < b1f (m + 1) k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [b1f, b1f, Finset.prod_range_succ, Finset.prod_range_succ]
  have h1 : (∏ n ∈ Finset.range j, fc m n) ≤ (∏ n ∈ Finset.range j, fc (m + 1) n) := by
    rw [← b1f, ← b1f]
    exact b1f_mono m j
  have h2 : fc m j < fc (m + 1) j := fc_mono_lt m j
  have hpos : (0 : ℝ) < ∏ n ∈ Finset.range j, fc (m + 1) n := by
    rw [← b1f]
    exact b1f_pos (m + 1) j
  calc (∏ n ∈ Finset.range j, fc m n) * fc m j
      ≤ (∏ n ∈ Finset.range j, fc (m + 1) n) * fc m j :=
        mul_le_mul_of_nonneg_right h1 (fc_pos m j).le
    _ < (∏ n ∈ Finset.range j, fc (m + 1) n) * fc (m + 1) j :=
        mul_lt_mul_of_pos_left h2 hpos

theorem b1t_mono (m k : ℕ) : b1t m k ≤ b1t (m + 1) k := by
  rw [b1t, b1t]
  have h := b1f_mono m k
  have h2 : (0 : ℝ) ≤ (3 / 4) ^ k := by positivity
  nlinarith [h, h2]

theorem b1t_mono_lt (m k : ℕ) (hk : 1 ≤ k) : b1t m k < b1t (m + 1) k := by
  rw [b1t, b1t]
  have h := b1f_mono_lt m k hk
  have h2 : (0 : ℝ) < (3 / 4) ^ k := pow_pos (by norm_num) k
  nlinarith [h, h2]

theorem b1t_summable (m : ℕ) : Summable (b1t m) :=
  Summable.of_nonneg_of_le (f := fun k => (3 / 4 : ℝ) ^ k)
    (fun k => (b1t_pos m k).le) (fun k => b1t_le m k)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

theorem geom_tsum_four : (∑' k : ℕ, (3 / 4 : ℝ) ^ k) = 4 := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (by norm_num : (3 / 4 : ℝ) < 1)).tsum_eq
  rw [h]
  norm_num

/-- 引理 3 的右边：beta_1(m) < 4。 -/
theorem b1_upper (m : ℕ) : b1 m < 4 := by
  have hg : Summable (fun k : ℕ => (3 / 4 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hlt : b1t m 1 < (3 / 4 : ℝ) ^ 1 := b1t_lt m 1 (by norm_num)
  have key := Summable.tsum_lt_tsum_of_nonneg (f := b1t m) (g := fun k : ℕ => (3 / 4 : ℝ) ^ k)
    (fun k => (b1t_pos m k).le) (fun k => b1t_le m k) hlt hg
  rw [geom_tsum_four] at key
  exact key

/-- 引理 3 的左边：8(m+2)/(2m+13) < beta_1(m)。 -/
theorem b1_lower (m : ℕ) :
    (8 : ℝ) * ((m : ℝ) + 2) / (2 * (m : ℝ) + 13) < b1 m := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hr0 : (0 : ℝ) ≤ fc m 0 := (fc_pos m 0).le
  have hr1 : fc m 0 < 1 := fc_lt_one m 0
  have hle : ∀ k : ℕ, (fc m 0 * (3 / 4)) ^ k ≤ b1t m k := by
    intro k
    rw [mul_pow, b1t]
    have h1 := b1f_ge m k
    have h2 : (0 : ℝ) ≤ (3 / 4) ^ k := by positivity
    exact mul_le_mul_of_nonneg_right h1 h2
  have hlt : (fc m 0 * (3 / 4)) ^ 2 < b1t m 2 := by
    have h2eq : b1f m 2 = fc m 0 * fc m 1 := by
      rw [b1f, Finset.prod_range_succ, Finset.prod_range_succ]
      simp
    have hstep : fc m 0 < fc m 1 := by
      have := fc_lt_succ m 0
      simpa using this
    have hs : (fc m 0) ^ 2 < b1f m 2 := by
      rw [h2eq, pow_two]
      exact mul_lt_mul_of_pos_left hstep (fc_pos m 0)
    rw [mul_pow, b1t]
    have h3 : (0 : ℝ) < (3 / 4) ^ 2 := by norm_num
    have := mul_lt_mul_of_pos_right hs h3
    linarith [this]
  have key := Summable.tsum_lt_tsum_of_nonneg
    (f := fun k : ℕ => (fc m 0 * (3 / 4)) ^ k) (g := b1t m)
    (fun k => by positivity) hle hlt (b1t_summable m)
  have hsum : (∑' k : ℕ, (fc m 0 * (3 / 4)) ^ k) =
      (8 : ℝ) * ((m : ℝ) + 2) / (2 * (m : ℝ) + 13) := by
    have hg := hasSum_geometric_of_lt_one (r := fc m 0 * (3 / 4))
      (by positivity) (by nlinarith [hr1])
    rw [hg.tsum_eq]
    have hfceq : fc m 0 = ((m : ℝ) + 1 / 2) / ((m : ℝ) + 2) := by
      rw [fc]
      norm_num
    rw [hfceq]
    have hden : (1 : ℝ) - ((m : ℝ) + 1 / 2) / ((m : ℝ) + 2) * (3 / 4) =
        (2 * (m : ℝ) + 13) / (8 * ((m : ℝ) + 2)) := by
      field_simp
      ring
    rw [hden, inv_div]
    try ring
  rw [hsum] at key
  exact key

/-- beta_1 严格递增。 -/
theorem b1_strictMono (m : ℕ) : b1 m < b1 (m + 1) := by
  have hlt : b1t m 1 < b1t (m + 1) 1 := b1t_mono_lt m 1 (by norm_num)
  have key := Summable.tsum_lt_tsum_of_nonneg (f := b1t m) (g := b1t (m + 1))
    (fun k => (b1t_pos m k).le) (fun k => b1t_mono m k) hlt (b1t_summable (m + 1))
  exact key

/-- 引理 3 的下界 -/
theorem prove_claim_2 : claim_2 := by
  intro m
  exact b1_lower m

/-- 引理 3 的上界 -/
theorem prove_claim_7 : claim_7 := by
  intro m
  exact b1_upper m

/-- 引理 4 -/
theorem prove_claim_3 : claim_3 := by
  intro m
  have hfac : (((m : ℝ) + 2) / ((m : ℝ) + 1 / 2)) * (1 - (3 / 2) / ((m : ℝ) + 2)) = 1 := by
    field_simp
    ring
  rw [mul_assoc, hfac, mul_one]
  exact b1_strictMono m

/-- 推论 1 -/
theorem prove_claim_1 : claim_1 := by
  intro B b hB0 hB1 hb0 hb1 hB hb m
  induction m using Nat.twoStepInduction with
  | zero => rw [hB0, hb0]
  | one => rw [hB1, hb1]
  | more n ih1 ih2 =>
    have h1 := hB (n + 1) (by omega)
    have h2 := hb (n + 1) (by omega)
    have e : n + 1 + 1 = n + 2 := by omega
    rw [e] at h1 h2
    have e1 : B (n + 2) = recurB (n + 1) - (4 / 3) * B (n + 1) := by linarith
    have e2 : b (n + 2) = recurB (n + 1) - (4 / 3) * b (n + 1) := by linarith
    rw [e1, e2, ih2]

/-- 定理 1 的印刷版不成立：取 k=1、x=1/sqrt(3) 即违反左边的界。 -/
theorem refute_claim_4 : ¬ claim_4 := by
  intro h
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hx0 : (0 : ℝ) < (Real.sqrt 3)⁻¹ := by positivity
  have hx1 : (Real.sqrt 3)⁻¹ ≤ Real.sqrt 3 / 2 := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith [h3]
  obtain ⟨hlo, _⟩ := h 1 ((Real.sqrt 3)⁻¹) (by norm_num) hx0 hx1
  have hlo3 : sumT1 3 ((Real.sqrt 3)⁻¹) < fT1 ((Real.sqrt 3)⁻¹) := hlo
  have hsum : sumT1 3 ((Real.sqrt 3)⁻¹) =
      (((Real.sqrt 3)⁻¹) ^ 5) * (1 / 180 - 13 * ((Real.sqrt 3)⁻¹) ^ 2 / 1512) := by
    have h0 : Ct1 0 = 0 := by
      have hh : (0 : ℕ) ≤ 1 := by norm_num
      simp only [Ct1, hh, ite_true]
    have h1 : Ct1 1 = 0 := by
      have hh : (1 : ℕ) ≤ 1 := by norm_num
      simp only [Ct1, hh, ite_true]
    have h2 : Ct1 2 = 1 / 180 := by
      have hh : ¬ (2 : ℕ) ≤ 1 := by norm_num
      simp only [Ct1, hh, ite_false]
      rw [Finset.Icc_self]
      norm_num
    have h3c : Ct1 3 = 13 / 1512 := by
      have hh : ¬ (3 : ℕ) ≤ 1 := by norm_num
      simp only [Ct1, hh, ite_false]
      rw [Finset.sum_Icc_succ_top (show 2 ≤ 2 + 1 by norm_num)]
      rw [Finset.Icc_self]
      norm_num
    rw [sumT1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3c]
    ring
  have hsq : ((Real.sqrt 3)⁻¹) ^ 2 = 1 / 3 := by
    field_simp
    nlinarith [h3, hpos]
  have hsumpos : 0 < sumT1 3 ((Real.sqrt 3)⁻¹) := by
    rw [hsum, hsq]
    have h5 : (0 : ℝ) < ((Real.sqrt 3)⁻¹) ^ 5 := by positivity
    have hc : (1 : ℝ) / 180 - 13 * (1 / 3) / 1512 > 0 := by norm_num
    nlinarith [h5, hc]
  have harctan : Real.arctan ((Real.sqrt 3)⁻¹) = Real.pi / 6 := Real.arctan_inv_sqrt_three
  have hsix : (1 : ℝ) + 1 / 3 = 4 / 3 := by norm_num
  have hsqrt : Real.sqrt (1 + ((Real.sqrt 3)⁻¹) ^ 2) ≤ 6 / 5 := by
    rw [hsq, hsix]
    have hs : (Real.sqrt (4 / 3)) ^ 2 = 4 / 3 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ Real.sqrt (4 / 3) := Real.sqrt_nonneg _
    nlinarith [hs, hnn]
  have hlt3 : Real.sqrt 3 < 7 / 4 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 7 / 4)]
    norm_num
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hfx : fT1 ((Real.sqrt 3)⁻¹) < 0 := by
    have hbound : (Real.pi / 6) * (2 + Real.sqrt (1 + ((Real.sqrt 3)⁻¹) ^ 2)) <
        3 * ((Real.sqrt 3)⁻¹) := by
      have step1 : (Real.pi / 6) * (2 + Real.sqrt (1 + ((Real.sqrt 3)⁻¹) ^ 2)) ≤
          (Real.pi / 6) * (16 / 5) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [hsqrt]
      have step2 : (Real.pi / 6) * (16 / 5) < 3 * ((Real.sqrt 3)⁻¹) := by
        have hpipos : (0 : ℝ) < Real.pi := Real.pi_pos
        have hprod : Real.pi * Real.sqrt 3 < 3.15 * (7 / 4) :=
          mul_lt_mul hpi hlt3.le hpos (by norm_num : (0 : ℝ) ≤ 3.15)
        have hinv : 3 * ((Real.sqrt 3)⁻¹) = 3 / Real.sqrt 3 := by field_simp
        have heq : (Real.pi / 6) * (16 / 5) = 8 * Real.pi / 15 := by ring
        rw [hinv, heq, lt_div_iff₀ (by linarith)]
        nlinarith [hprod, hpipos, hpos]
      linarith
    have hlt' : Real.pi / 6 <
        3 * ((Real.sqrt 3)⁻¹) / (2 + Real.sqrt (1 + ((Real.sqrt 3)⁻¹) ^ 2)) := by
      have hden : (0 : ℝ) < 2 + Real.sqrt (1 + ((Real.sqrt 3)⁻¹) ^ 2) := by positivity
      rw [lt_div_iff₀ hden]
      linarith [hbound]
    rw [fT1, harctan]
    linarith [hlt']
  linarith [hlo3, hsumpos, hfx]

/-! ## 引理 2：beta^+(m) 与 beta_1(m) 的比例关系 -/

theorem dfactEven_eq (m : ℕ) : dfactEven m = (2 : ℝ) ^ m * (Nat.factorial m : ℝ) := by
  induction m with
  | zero => simp [dfactEven]
  | succ m ih =>
    have hstep : dfactEven (m + 1) = dfactEven m * (2 * (m : ℝ) + 2) := by
      rw [dfactEven, Finset.prod_range_succ, ← dfactEven]
    rw [hstep, ih, pow_succ]
    have hf : (Nat.factorial (m + 1) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hf]
    ring

theorem dfactOdd_succ (m : ℕ) : dfactOdd (m + 1) = dfactOdd m * (2 * (m : ℝ) + 1) := by
  rw [dfactOdd, Finset.prod_range_succ, ← dfactOdd]

theorem dfactEven_succ (m : ℕ) : dfactEven (m + 1) = dfactEven m * (2 * (m : ℝ) + 2) := by
  rw [dfactEven, Finset.prod_range_succ, ← dfactEven]

theorem fact_odd_even (j : ℕ) :
    (Nat.factorial (2 * j + 1) : ℝ) = dfactOdd (j + 1) * dfactEven j := by
  induction j with
  | zero => simp [dfactOdd, dfactEven]
  | succ j ih =>
    show (Nat.factorial (2 * (j + 1) + 1) : ℝ) = dfactOdd ((j + 1) + 1) * dfactEven (j + 1)
    have hfac : (Nat.factorial (2 * (j + 1) + 1) : ℝ)
        = (Nat.factorial (2 * j + 1) : ℝ) * ((2 * j + 2 : ℕ) : ℝ) * ((2 * j + 3 : ℕ) : ℝ) := by
      have e1 : 2 * (j + 1) + 1 = (2 * j + 2) + 1 := by ring
      rw [e1, Nat.factorial_succ]
      conv_lhs => rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega]
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hodd : dfactOdd ((j + 1) + 1) = dfactOdd (j + 1) * (2 * (j : ℝ) + 3) := by
      have h := dfactOdd_succ (j + 1)
      have e : (2 * ((j + 1 : ℕ) : ℝ) + 1) = (2 * (j : ℝ) + 3) := by push_cast; ring
      rw [e] at h
      exact h
    have hev : dfactEven (j + 1) = dfactEven j * (2 * (j : ℝ) + 2) := dfactEven_succ j
    rw [hfac, ih, hodd, hev]
    push_cast
    ring

theorem fact_odd_eq (j : ℕ) :
    (Nat.factorial (2 * j + 1) : ℝ) = dfactOdd (j + 1) * (2 : ℝ) ^ j * (Nat.factorial j : ℝ) := by
  rw [fact_odd_even j, dfactEven_eq j]
  ring


theorem bpTerm_succ (m k : ℕ) (hm : 1 ≤ m) :
    bpTerm m (k + 1) = bpTerm m k * fc m k := by
  have e1 : 2 * (m + (k + 1)) - 1 = (2 * (m + k) - 1) + 2 := by omega
  have e2 : m + (k + 1) - 1 = m + k := by omega
  have e3 : m + (k + 1) + 1 = m + k + 2 := by omega
  have e4 : 2 * (k + 1) = 2 * k + 2 := by ring
  have hmk : (1 : ℝ) ≤ (m : ℝ) + (k : ℝ) := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h2 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have f1 : Nat.factorial (2 * (m + (k + 1)) - 1)
      = Nat.factorial (2 * (m + k) - 1) * (2 * (m + k)) * (2 * (m + k) + 1) := by
    rw [e1]
    conv_lhs => rw [show (2 * (m + k) - 1) + 2 = ((2 * (m + k) - 1) + 1) + 1 by omega]
    rw [Nat.factorial_succ]
    rw [Nat.factorial_succ]
    have h1 : ((2 * (m + k) - 1) + 1) + 1 = 2 * (m + k) + 1 := by omega
    have h2 : (2 * (m + k) - 1) + 1 = 2 * (m + k) := by omega
    rw [h1, h2]
    ring
  have f2 : Nat.factorial (m + (k + 1) - 1) = Nat.factorial (m + k - 1) * (m + k) := by
    rw [e2]
    conv_lhs => rw [show m + k = (m + k - 1) + 1 by omega]
    rw [Nat.factorial_succ]
    have h2 : (m + k - 1) + 1 = m + k := by omega
    rw [h2]
    ring
  have f3 : Nat.factorial (m + (k + 1) + 1)
      = Nat.factorial (m + k + 1) * (m + k + 2) := by
    rw [e3]
    conv_lhs => rw [show m + k + 2 = (m + k + 1) + 1 by omega]
    rw [Nat.factorial_succ]
    have h3 : (m + k + 1) + 1 = m + k + 2 := by omega
    rw [h3]
    ring
  simp only [bpTerm, fc, e4]
  rw [f1, f2, f3]
  push_cast
  have hp1 : ((m : ℝ) + (k : ℝ)) ≠ 0 := by linarith
  have hp3 : ((m : ℝ) + (k : ℝ) + 1) ≠ 0 := by linarith
  have hp4 : ((m : ℝ) + (k : ℝ) + 2) ≠ 0 := by linarith
  have hpow : (2 : ℝ) ^ (2 * k + 2) = (2 : ℝ) ^ (2 * k) * 4 := by
    rw [show 2 * k + 2 = 2 * k + 2 by ring, pow_add]
    norm_num
  rw [hpow]
  field_simp
  ring

theorem bpTerm_eq (m : ℕ) (hm : 1 ≤ m) (k : ℕ) : bpTerm m k = bpTerm m 0 * b1f m k := by
  induction k with
  | zero => simp [b1f]
  | succ k ih =>
    rw [bpTerm_succ m k hm, ih]
    have hstep : b1f m (k + 1) = b1f m k * fc m k := by
      rw [b1f, Finset.prod_range_succ, ← b1f]
    rw [hstep]
    ring

theorem bplus_eq (m : ℕ) (hm : 1 ≤ m) :
    bplus m = (3 / 2) * (dfactOdd m / dfactEven (m + 1)) * b1 m := by
  have hbase : (3 / (2 : ℝ) ^ (2 * m + 1)) * bpTerm m 0
      = (3 / 2) * (dfactOdd m / dfactEven (m + 1)) := by
    have hb0 : bpTerm m 0 = (Nat.factorial (2 * m - 1) : ℝ) /
        ((Nat.factorial (m - 1) : ℝ) * (Nat.factorial (m + 1) : ℝ)) := by
      simp [bpTerm]
    have f1 : (Nat.factorial (2 * m - 1) : ℝ)
        = dfactOdd m * (2 : ℝ) ^ (m - 1) * (Nat.factorial (m - 1) : ℝ) := by
      have h := fact_odd_eq (m - 1)
      have e1 : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
      have e2 : (m - 1) + 1 = m := by omega
      rw [e1, e2] at h
      exact h
    have hf1 : (Nat.factorial (m + 1) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hf2 : (Nat.factorial m : ℝ) = (m : ℝ) * (Nat.factorial (m - 1) : ℝ) := by
      have hnat : Nat.factorial m = m * Nat.factorial (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega]
        rw [Nat.factorial_succ]
        congr 1
        omega
      rw [hnat]
      push_cast
      ring
    have f2 : (Nat.factorial (m + 1) : ℝ)
        = ((m : ℝ) + 1) * ((m : ℝ) * (Nat.factorial (m - 1) : ℝ)) := by
      rw [hf1, hf2]
    have fe : dfactEven (m + 1)
        = (2 : ℝ) ^ (m + 1) * (((m : ℝ) + 1) * ((m : ℝ) * (Nat.factorial (m - 1) : ℝ))) := by
      rw [dfactEven_eq (m + 1), f2]
    rw [hb0, f1, fe, f2]
    have hp : (2 : ℝ) ^ (2 * m + 1) = (2 : ℝ) ^ (m - 1) * (2 : ℝ) ^ (m + 1) * 2 := by
      have h1 : (2 : ℝ) ^ (m - 1) * (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (2 * m) := by
        rw [← pow_add]
        congr 1
        omega
      rw [h1, pow_succ]
    rw [hp]
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hz0 : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
    have hz1 : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
    have hz2 : (m : ℝ) ≠ 0 := by linarith
    have hz3 : ((m : ℝ) + 1) ≠ 0 := by linarith
    have hz4 : (Nat.factorial (m - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
    try ring
  have hsum : (∑' k, bpTerm m k * (3 / 4) ^ k) = bpTerm m 0 * b1 m := by
    have hfun : (fun k => bpTerm m k * (3 / 4) ^ k)
        = (fun k => bpTerm m 0 * (b1f m k * (3 / 4) ^ k)) := by
      funext k
      rw [bpTerm_eq m hm k, mul_assoc]
    rw [hfun, tsum_mul_left]
    rfl
  rw [bplus, hsum, ← mul_assoc, hbase]

/-- 引理 2 -/
theorem prove_claim_8 : claim_8 := bplus_eq

end Audit.A3323
