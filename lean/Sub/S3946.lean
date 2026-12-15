import Mathlib
import Audit.A3819

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3946

open Audit.A3819

noncomputable def c7Trans : Bool → Bool → Bool → ℝ :=
  fun s a s' => if s = false then
    (if a = false then (if s' = false then 1 else 0) else (if s' = true then 1 else 0))
    else (if s' = true then 1 else 0)

noncomputable def c7Mhat : MDPStruct Bool Bool where
  reward := fun s a => if s = false then (if a = false then 0 else 1) else 0
  trans := c7Trans
  trans_nonneg := by
    intro s a s'
    cases s <;> cases a <;> cases s' <;> norm_num [c7Trans]
  trans_sum := by
    intro s a
    cases s <;> cases a <;> norm_num [c7Trans, Fintype.sum_bool]

noncomputable def c7M : MDPStruct Bool Bool where
  reward := fun s a => if s = false then
    (if a = false then 1 / Real.sqrt 99 else 2) else 1 / Real.sqrt 5000000000
  trans := c7Trans
  trans_nonneg := by
    intro s a s'
    cases s <;> cases a <;> cases s' <;> norm_num [c7Trans]
  trans_sum := by
    intro s a
    cases s <;> cases a <;> norm_num [c7Trans, Fintype.sum_bool]

noncomputable def c7Beta : Bool → Bool → ℝ :=
  fun s a => if s = false then (if a = false then 99 / 100 else 1 / 100) else 1 / 2

noncomputable def c7PiStar : Bool → Bool → ℝ :=
  fun s a => if s = false then (if a = false then 0 else 1) else 1 / 2

noncomputable def c7Rho : Bool → ℝ := fun s => if s = false then 1 else 0

noncomputable def c7Counts : Bool → Bool → ℕ :=
  fun s a => if s = false then (if a = false then 99 else 1) else 5000000000

lemma c7_kernel_piStar (s s' : Bool) :
    PolicyKernel c7Mhat c7PiStar s s' = if s' = true then 1 else 0 := by
  cases s <;> cases s' <;> norm_num [PolicyKernel, Fintype.sum_bool, c7PiStar, c7Trans, c7Mhat]

lemma c7_kernel_beta_ff : PolicyKernel c7Mhat c7Beta false false = 99 / 100 := by
  norm_num [PolicyKernel, Fintype.sum_bool, c7Beta, c7Trans, c7Mhat]

lemma c7_kernel_beta_ft : PolicyKernel c7Mhat c7Beta false true = 1 / 100 := by
  norm_num [PolicyKernel, Fintype.sum_bool, c7Beta, c7Trans, c7Mhat]

lemma c7_kernel_beta_tf : PolicyKernel c7Mhat c7Beta true false = 0 := by
  norm_num [PolicyKernel, Fintype.sum_bool, c7Beta, c7Trans, c7Mhat]

lemma c7_kernel_beta_tt : PolicyKernel c7Mhat c7Beta true true = 1 := by
  norm_num [PolicyKernel, Fintype.sum_bool, c7Beta, c7Trans, c7Mhat]

lemma c7_distIter_piStar (n : ℕ) :
    DistIter c7Rho (PolicyKernel c7Mhat c7PiStar) n
      = fun s => if n = 0 then (if s = false then 1 else 0) else (if s = true then 1 else 0) := by
  induction n with
  | zero =>
    funext s
    cases s <;> rfl
  | succ n ih =>
    funext s'
    show (PushDist (DistIter c7Rho (PolicyKernel c7Mhat c7PiStar) n)
      (PolicyKernel c7Mhat c7PiStar)) s' = _
    simp only [PushDist, Fintype.sum_bool, ih, c7_kernel_piStar]
    cases s' <;> by_cases hn : n = 0 <;> simp [hn]

lemma c7_distIter_beta (n : ℕ) (s : Bool) :
    DistIter c7Rho (PolicyKernel c7Mhat c7Beta) n s
      = if s = false then ((99 : ℝ) / 100) ^ n else 1 - ((99 : ℝ) / 100) ^ n := by
  induction n generalizing s with
  | zero =>
    cases s <;> simp only [DistIter, c7Rho] <;> norm_num
  | succ n ih =>
    show (PushDist (DistIter c7Rho (PolicyKernel c7Mhat c7Beta) n)
      (PolicyKernel c7Mhat c7Beta)) s = _
    cases s with
    | false =>
      simp [PushDist, Fintype.sum_bool, ih, c7_kernel_beta_tf, c7_kernel_beta_ff, pow_succ]
    | true =>
      simp [PushDist, Fintype.sum_bool, ih, c7_kernel_beta_tt, c7_kernel_beta_ft, pow_succ]
      ring

lemma c7_polrew_Mhat_piStar_false : PolicyReward c7Mhat c7PiStar false = 1 := by
  norm_num [PolicyReward, Fintype.sum_bool, c7PiStar, c7Mhat]

lemma c7_polrew_Mhat_piStar_true : PolicyReward c7Mhat c7PiStar true = 0 := by
  norm_num [PolicyReward, Fintype.sum_bool, c7PiStar, c7Mhat]

lemma c7_polrew_M_piStar_false : PolicyReward c7M c7PiStar false = 2 := by
  norm_num [PolicyReward, Fintype.sum_bool, c7PiStar, c7M]

lemma c7_polrew_M_piStar_true :
    PolicyReward c7M c7PiStar true = 1 / Real.sqrt 5000000000 := by
  rw [PolicyReward]
  simp only [Fintype.sum_bool]
  norm_num [c7PiStar, c7M]
  ring

lemma c7_polrew_Mhat_beta_false : PolicyReward c7Mhat c7Beta false = 1 / 100 := by
  norm_num [PolicyReward, Fintype.sum_bool, c7Beta, c7Mhat]

lemma c7_polrew_Mhat_beta_true : PolicyReward c7Mhat c7Beta true = 0 := by
  norm_num [PolicyReward, Fintype.sum_bool, c7Beta, c7Mhat]

lemma c7_polrew_M_beta_false :
    PolicyReward c7M c7Beta false = Real.sqrt 99 / 100 + 1 / 50 := by
  rw [PolicyReward]
  simp only [Fintype.sum_bool]
  have h99 : Real.sqrt 99 * Real.sqrt 99 = 99 := Real.mul_self_sqrt (by norm_num)
  have hpos : (0 : ℝ) < Real.sqrt 99 := Real.sqrt_pos.mpr (by norm_num)
  simp only [c7Beta, c7M]
  norm_num
  field_simp
  nlinarith [h99]

lemma c7_polrew_M_beta_true :
    PolicyReward c7M c7Beta true = 1 / Real.sqrt 5000000000 := by
  rw [PolicyReward]
  simp only [Fintype.sum_bool]
  norm_num [c7Beta, c7M]
  ring

lemma c7_gamma_summable : Summable fun n : ℕ => ((999 : ℝ) / 1000) ^ n :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

lemma c7_ret_Mhat_piStar :
    DiscountedReturn c7Mhat c7PiStar c7Rho (999 / 1000) = 1 := by
  have hinner : ∀ n, (∑ s, DistIter c7Rho (PolicyKernel c7Mhat c7PiStar) n s
        * PolicyReward c7Mhat c7PiStar s) = if n = 0 then 1 else 0 := by
    intro n
    rw [c7_distIter_piStar n]
    cases n with
    | zero => simp [Fintype.sum_bool, c7_polrew_Mhat_piStar_false, c7_polrew_Mhat_piStar_true]
    | succ n => simp [Fintype.sum_bool, c7_polrew_Mhat_piStar_false, c7_polrew_Mhat_piStar_true]
  unfold DiscountedReturn
  simp only [hinner]
  rw [tsum_eq_single 0]
  · simp
  · intro b hb
    simp [hb]

lemma c7_ret_M_piStar :
    DiscountedReturn c7M c7PiStar c7Rho (999 / 1000)
      = 2 + 999 / Real.sqrt 5000000000 := by
  have hinner : ∀ n, (∑ s, DistIter c7Rho (PolicyKernel c7M c7PiStar) n s
        * PolicyReward c7M c7PiStar s)
      = if n = 0 then 2 else 1 / Real.sqrt 5000000000 := by
    intro n
    have hdist : DistIter c7Rho (PolicyKernel c7M c7PiStar) n
        = DistIter c7Rho (PolicyKernel c7Mhat c7PiStar) n := rfl
    rw [hdist, c7_distIter_piStar n]
    cases n with
    | zero => simp [Fintype.sum_bool, c7_polrew_M_piStar_false, c7_polrew_M_piStar_true]
    | succ n => simp [Fintype.sum_bool, c7_polrew_M_piStar_false, c7_polrew_M_piStar_true]
  unfold DiscountedReturn
  simp only [hinner]
  have hsplit : (fun n : ℕ => ((999 : ℝ) / 1000) ^ n
        * (if n = 0 then (2 : ℝ) else 1 / Real.sqrt 5000000000))
      = fun n => ((999 : ℝ) / 1000) ^ n * (1 / Real.sqrt 5000000000)
        + (if n = 0 then (2 - 1 / Real.sqrt 5000000000) else 0) := by
    funext n
    by_cases hn : n = 0
    · simp [hn]
    · simp [hn]
  rw [hsplit, Summable.tsum_add (c7_gamma_summable.mul_right _)
    (summable_of_ne_finset_zero (s := {0}) (by intro b hb; simp at hb ⊢; simp [hb]))]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  rw [tsum_eq_single 0 (by intro b hb; simp [hb])]
  norm_num
  field_simp
  ring

lemma c7_ret_Mhat_beta :
    DiscountedReturn c7Mhat c7Beta c7Rho (999 / 1000) = 1000 / 1099 := by
  have hinner : ∀ n, (∑ s, DistIter c7Rho (PolicyKernel c7Mhat c7Beta) n s
        * PolicyReward c7Mhat c7Beta s) = ((99 : ℝ) / 100) ^ n * (1 / 100) := by
    intro n
    simp only [Fintype.sum_bool, c7_distIter_beta, c7_polrew_Mhat_beta_false,
      c7_polrew_Mhat_beta_true]
    simp
  unfold DiscountedReturn
  simp only [hinner]
  have hterm : ∀ n : ℕ, ((999 : ℝ) / 1000) ^ n * (((99 : ℝ) / 100) ^ n * (1 / 100))
      = (1 / 100) * (((999 : ℝ) / 1000) * (99 / 100)) ^ n := by
    intro n
    rw [mul_pow]
    ring
  simp only [hterm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

lemma c7_ret_M_beta :
    DiscountedReturn c7M c7Beta c7Rho (999 / 1000)
      = (1 / Real.sqrt 5000000000) * 1000
        + (Real.sqrt 99 / 100 + 1 / 50 - 1 / Real.sqrt 5000000000) * (100000 / 1099) := by
  have hinner : ∀ n, (∑ s, DistIter c7Rho (PolicyKernel c7M c7Beta) n s
        * PolicyReward c7M c7Beta s)
      = 1 / Real.sqrt 5000000000
        + ((99 : ℝ) / 100) ^ n
          * (Real.sqrt 99 / 100 + 1 / 50 - 1 / Real.sqrt 5000000000) := by
    intro n
    have hdist : DistIter c7Rho (PolicyKernel c7M c7Beta) n
        = DistIter c7Rho (PolicyKernel c7Mhat c7Beta) n := rfl
    rw [hdist]
    simp only [Fintype.sum_bool, c7_distIter_beta, c7_polrew_M_beta_false,
      c7_polrew_M_beta_true]
    simp
    ring
  unfold DiscountedReturn
  simp only [hinner]
  have hsplit : (fun n : ℕ => ((999 : ℝ) / 1000) ^ n
        * (1 / Real.sqrt 5000000000
          + ((99 : ℝ) / 100) ^ n
            * (Real.sqrt 99 / 100 + 1 / 50 - 1 / Real.sqrt 5000000000)))
      = fun n => ((999 : ℝ) / 1000) ^ n * (1 / Real.sqrt 5000000000)
        + (((999 : ℝ) / 1000) * (99 / 100)) ^ n
          * (Real.sqrt 99 / 100 + 1 / 50 - 1 / Real.sqrt 5000000000) := by
    funext n
    rw [mul_pow]
    ring
  rw [hsplit, Summable.tsum_add (c7_gamma_summable.mul_right _)
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ (999 / 1000) * (99 / 100))
      (by norm_num)).mul_right _)]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num
  ring

lemma c7_occ_piStar_false :
    DiscountedOccupancy c7Mhat c7PiStar c7Rho (999 / 1000) false = 1 / 1000 := by
  have hd : ∀ n, DistIter c7Rho (PolicyKernel c7Mhat c7PiStar) n false
      = if n = 0 then 1 else 0 := by
    intro n
    rw [c7_distIter_piStar n]
    by_cases hn : n = 0 <;> simp [hn]
  unfold DiscountedOccupancy
  simp only [hd]
  have hterm : ∀ n : ℕ, ((999 : ℝ) / 1000) ^ n * (if n = 0 then (1 : ℝ) else 0)
      = if n = 0 then 1 else 0 := by
    intro n
    by_cases hn : n = 0 <;> simp [hn]
  simp only [hterm]
  rw [tsum_eq_single 0 (by intro b hb; simp [hb])]
  norm_num

lemma c7_occ_piStar_true :
    DiscountedOccupancy c7Mhat c7PiStar c7Rho (999 / 1000) true = 999 / 1000 := by
  have hd : ∀ n, DistIter c7Rho (PolicyKernel c7Mhat c7PiStar) n true
      = if n = 0 then 0 else 1 := by
    intro n
    rw [c7_distIter_piStar n]
    by_cases hn : n = 0 <;> simp [hn]
  unfold DiscountedOccupancy
  simp only [hd]
  have hterm : ∀ n : ℕ, ((999 : ℝ) / 1000) ^ n * (if n = 0 then (0 : ℝ) else 1)
      = ((999 : ℝ) / 1000) ^ n - (if n = 0 then 1 else 0) := by
    intro n
    by_cases hn : n = 0 <;> simp [hn]
  simp only [hterm]
  rw [Summable.tsum_sub c7_gamma_summable
    (summable_of_ne_finset_zero (s := {0}) (by intro b hb; simp at hb ⊢; simp [hb])),
    tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    tsum_eq_single 0 (by intro b hb; simp [hb])]
  norm_num

lemma c7_penself_piStar_false : CQLStatePenaltySelf c7PiStar c7Beta false = 99 := by
  norm_num [CQLStatePenaltySelf, CQLPenaltySelf, Fintype.sum_bool, c7PiStar, c7Beta]

lemma c7_penself_piStar_true : CQLStatePenaltySelf c7PiStar c7Beta true = 0 := by
  norm_num [CQLStatePenaltySelf, CQLPenaltySelf, Fintype.sum_bool, c7PiStar, c7Beta]

lemma c7_sampling :
    SamplingTerm c7M c7Mhat c7PiStar c7Beta c7Rho (999 / 1000) 1 0 2 c7Counts
      = Real.sqrt 2 * (100999 / 100000) := by
  have hNfalse : ((c7Counts false true + c7Counts false false : ℕ) : ℝ) = 100 := by
    norm_num [c7Counts]
  have hNtrue : ((c7Counts true true + c7Counts true false : ℕ) : ℝ) = 10000000000 := by
    norm_num [c7Counts]
  have hsqrt100 : Real.sqrt (100 : ℝ) = 10 := by
    rw [show (100 : ℝ) = (10 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hsqrtBig : Real.sqrt (10000000000 : ℝ) = 100000 := by
    rw [show (10000000000 : ℝ) = (100000 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  simp only [SamplingTerm, Fintype.sum_bool, c7_occ_piStar_false, c7_occ_piStar_true,
    c7_penself_piStar_false, c7_penself_piStar_true, Fintype.card_bool, Nat.cast_ofNat,
    hNfalse, hNtrue, hsqrt100, hsqrtBig, zero_add, Real.sqrt_one,
    show (99 : ℝ) + 1 = 100 by norm_num]
  ring

lemma c7_penself_nonneg (q : Bool → Bool → ℝ) (hq : IsPolicyFamily q) (s : Bool) :
    0 ≤ CQLStatePenaltySelf q c7Beta s := by
  have hβpos : ∀ a, 0 < c7Beta s a := by
    intro a
    cases s <;> cases a <;> norm_num [c7Beta]
  have hβsum : ∑ a, c7Beta s a = 1 := by
    cases s <;> norm_num [c7Beta, Fintype.sum_bool]
  have hid : CQLStatePenaltySelf q c7Beta s
      = ∑ a, (q s a - c7Beta s a) ^ 2 / c7Beta s a := by
    have hterm : ∀ a, q s a * (q s a / c7Beta s a - 1)
        = (q s a - c7Beta s a) ^ 2 / c7Beta s a + (q s a - c7Beta s a) := by
      intro a
      field_simp [(hβpos a).ne']
      ring
    unfold CQLStatePenaltySelf CQLPenaltySelf
    rw [Finset.sum_congr rfl (fun a _ => hterm a), Finset.sum_add_distrib,
      Finset.sum_sub_distrib, (hq s).2, hβsum]
    simp
  rw [hid]
  apply Finset.sum_nonneg
  intro a _
  exact div_nonneg (sq_nonneg _) (hβpos a).le

lemma c7_kernel_q_tf (q : Bool → Bool → ℝ) :
    PolicyKernel c7Mhat q true false = 0 := by
  norm_num [PolicyKernel, Fintype.sum_bool, c7Trans, c7Mhat]

lemma c7_kernel_q_tt (q : Bool → Bool → ℝ) (hq : IsPolicyFamily q) :
    PolicyKernel c7Mhat q true true = 1 := by
  have hsum := (hq true).2
  rw [Fintype.sum_bool] at hsum
  simp [PolicyKernel, Fintype.sum_bool, c7Trans, c7Mhat]
  linarith

lemma c7_kernel_q_ff (q : Bool → Bool → ℝ) :
    PolicyKernel c7Mhat q false false = q false false := by
  norm_num [PolicyKernel, Fintype.sum_bool, c7Trans, c7Mhat]

lemma c7_kernel_q_ft (q : Bool → Bool → ℝ) :
    PolicyKernel c7Mhat q false true = q false true := by
  norm_num [PolicyKernel, Fintype.sum_bool, c7Trans, c7Mhat]

lemma c7_distIter_q (q : Bool → Bool → ℝ) (hq : IsPolicyFamily q) (n : ℕ) :
    DistIter c7Rho (PolicyKernel c7Mhat q) n false = (1 - q false true) ^ n
      ∧ DistIter c7Rho (PolicyKernel c7Mhat q) n true = 1 - (1 - q false true) ^ n := by
  have hq00 : q false false = 1 - q false true := by
    have h2 := (hq false).2
    rw [Fintype.sum_bool] at h2
    linarith
  induction n with
  | zero =>
    constructor <;> simp only [DistIter, c7Rho] <;> norm_num
  | succ n ih =>
    obtain ⟨ihf, iht⟩ := ih
    constructor
    · show (PushDist (DistIter c7Rho (PolicyKernel c7Mhat q) n)
        (PolicyKernel c7Mhat q)) false = _
      simp only [PushDist, Fintype.sum_bool, ihf, iht, c7_kernel_q_tf, c7_kernel_q_ff,
        hq00, mul_zero, zero_mul, zero_add, pow_succ]
    · show (PushDist (DistIter c7Rho (PolicyKernel c7Mhat q) n)
        (PolicyKernel c7Mhat q)) true = _
      simp only [PushDist, Fintype.sum_bool, ihf, iht, c7_kernel_q_tt q hq, c7_kernel_q_ft,
        hq00, mul_one, pow_succ]
      ring

lemma c7_ret_q (q : Bool → Bool → ℝ) (hq : IsPolicyFamily q) :
    DiscountedReturn c7Mhat q c7Rho (999 / 1000)
      = 1000 * (q false true) / (1 + 999 * (q false true)) := by
  have hp1 : q false true ≤ 1 := by
    have h1 := (hq false).1 false
    have h2 := (hq false).2
    rw [Fintype.sum_bool] at h2
    linarith
  have hpolrew : PolicyReward c7Mhat q true = 0 := by
    norm_num [PolicyReward, Fintype.sum_bool, c7Mhat]
  have hpolrewf : PolicyReward c7Mhat q false = q false true := by
    rw [PolicyReward]
    simp only [Fintype.sum_bool]
    norm_num [c7Mhat]
  have hinner : ∀ n, (∑ s, DistIter c7Rho (PolicyKernel c7Mhat q) n s
        * PolicyReward c7Mhat q s) = (1 - q false true) ^ n * (q false true) := by
    intro n
    simp only [Fintype.sum_bool, (c7_distIter_q q hq n).1, (c7_distIter_q q hq n).2,
      hpolrewf, hpolrew]
    ring
  have h0le : (0 : ℝ) ≤ (999 / 1000) * (1 - q false true) := by
    apply mul_nonneg (by norm_num)
    linarith
  have hlt1 : (999 / 1000 : ℝ) * (1 - q false true) < 1 := by
    have hle : (999 / 1000 : ℝ) * (1 - q false true) ≤ 999 / 1000 := by
      have h1p : (1 : ℝ) - q false true ≤ 1 := by linarith [(hq false).1 true]
      calc (999 / 1000 : ℝ) * (1 - q false true) ≤ (999 / 1000) * 1 :=
            mul_le_mul_of_nonneg_left h1p (by norm_num)
        _ = 999 / 1000 := mul_one _
    linarith
  unfold DiscountedReturn
  simp only [hinner]
  have hterm : ∀ n : ℕ, ((999 : ℝ) / 1000) ^ n * ((1 - q false true) ^ n * (q false true))
      = (((999 : ℝ) / 1000) * (1 - q false true)) ^ n * (q false true) := by
    intro n
    rw [mul_pow]
    ring
  simp only [hterm]
  rw [tsum_mul_right, tsum_geometric_of_lt_one h0le hlt1]
  have hden : (1 : ℝ) + 999 * (q false true) ≠ 0 := by
    have := (hq false).1 true
    positivity
  have he : (1 : ℝ) - (999 / 1000) * (1 - q false true) = (1 + 999 * (q false true)) / 1000 := by
    ring
  rw [he, inv_div, div_mul_eq_mul_div]

lemma c7_occ_q_false (q : Bool → Bool → ℝ) (hq : IsPolicyFamily q) :
    DiscountedOccupancy c7Mhat q c7Rho (999 / 1000) false
      = 1 / (1 + 999 * (q false true)) := by
  have hp1 : q false true ≤ 1 := by
    have h1 := (hq false).1 false
    have h2 := (hq false).2
    rw [Fintype.sum_bool] at h2
    linarith
  have h0le : (0 : ℝ) ≤ (999 / 1000) * (1 - q false true) := by
    apply mul_nonneg (by norm_num)
    linarith
  have hlt1 : (999 / 1000 : ℝ) * (1 - q false true) < 1 := by
    have hle : (999 / 1000 : ℝ) * (1 - q false true) ≤ 999 / 1000 := by
      have h1p : (1 : ℝ) - q false true ≤ 1 := by linarith [(hq false).1 true]
      calc (999 / 1000 : ℝ) * (1 - q false true) ≤ (999 / 1000) * 1 :=
            mul_le_mul_of_nonneg_left h1p (by norm_num)
        _ = 999 / 1000 := mul_one _
    linarith
  unfold DiscountedOccupancy
  simp only [(c7_distIter_q q hq _).1]
  have hterm : ∀ n : ℕ, ((999 : ℝ) / 1000) ^ n * (1 - q false true) ^ n
      = (((999 : ℝ) / 1000) * (1 - q false true)) ^ n := by
    intro n
    rw [mul_pow]
  simp only [hterm]
  rw [tsum_geometric_of_lt_one h0le hlt1]
  have hden : (1 : ℝ) + 999 * (q false true) ≠ 0 := by
    have := (hq false).1 true
    positivity
  have he : (1 : ℝ) - (999 / 1000) * (1 - q false true) = (1 + 999 * (q false true)) / 1000 := by
    ring
  rw [he, inv_div]
  field_simp [hden]
  ring

lemma c7_occ_q_true (q : Bool → Bool → ℝ) (hq : IsPolicyFamily q) :
    DiscountedOccupancy c7Mhat q c7Rho (999 / 1000) true
      = 999 * (q false true) / (1 + 999 * (q false true)) := by
  have hp1 : q false true ≤ 1 := by
    have h1 := (hq false).1 false
    have h2 := (hq false).2
    rw [Fintype.sum_bool] at h2
    linarith
  have h0le : (0 : ℝ) ≤ (999 / 1000) * (1 - q false true) := by
    apply mul_nonneg (by norm_num)
    linarith
  have hlt1 : (999 / 1000 : ℝ) * (1 - q false true) < 1 := by
    have hle : (999 / 1000 : ℝ) * (1 - q false true) ≤ 999 / 1000 := by
      have h1p : (1 : ℝ) - q false true ≤ 1 := by linarith [(hq false).1 true]
      calc (999 / 1000 : ℝ) * (1 - q false true) ≤ (999 / 1000) * 1 :=
            mul_le_mul_of_nonneg_left h1p (by norm_num)
        _ = 999 / 1000 := mul_one _
    linarith
  unfold DiscountedOccupancy
  simp only [(c7_distIter_q q hq _).2]
  have hterm : ∀ n : ℕ, ((999 : ℝ) / 1000) ^ n * (1 - (1 - q false true) ^ n)
      = ((999 : ℝ) / 1000) ^ n - (((999 : ℝ) / 1000) * (1 - q false true)) ^ n := by
    intro n
    rw [mul_pow]
    ring
  simp only [hterm]
  rw [Summable.tsum_sub c7_gamma_summable (summable_geometric_of_lt_one h0le hlt1),
    tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    tsum_geometric_of_lt_one h0le hlt1]
  have hden : (1 : ℝ) + 999 * (q false true) ≠ 0 := by
    have := (hq false).1 true
    positivity
  field_simp
  have hden' : (1 : ℝ) + q false true * 999 ≠ 0 := by
    have := (hq false).1 true
    positivity
  have h1 : (1 + q false true * 999)⁻¹ * (1 + q false true * 999) = 1 :=
    inv_mul_cancel₀ hden'
  linear_combination -h1

lemma c7_penself_q_false (q : Bool → Bool → ℝ) (hq : IsPolicyFamily q) :
    CQLStatePenaltySelf q c7Beta false
      = 100 * (q false true) ^ 2 + (100 / 99) * (1 - q false true) ^ 2 - 1 := by
  have hq00 : q false false = 1 - q false true := by
    have h2 := (hq false).2
    rw [Fintype.sum_bool] at h2
    linarith
  have hβf : c7Beta false false = 99 / 100 := by norm_num [c7Beta]
  have hβt : c7Beta false true = 1 / 100 := by norm_num [c7Beta]
  unfold CQLStatePenaltySelf CQLPenaltySelf
  simp only [Fintype.sum_bool, hβf, hβt, hq00]
  field_simp
  ring

lemma c7_scalar (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1000 * x - (100 * x ^ 2 + (100 / 99) * (1 - x) ^ 2 - 1) / 1000
      ≤ (1 - 99 / 1000000) * (1 + 999 * x) := by
  have hfact : (1 - 99 / 1000000) * (1 + 999 * x)
        - (1000 * x - (100 * x ^ 2 + (100 / 99) * (1 - x) ^ 2 - 1) / 1000)
      = (10 / 99) * (1 - x) * (98991199 / 10000000 - x) := by ring
  have hnonneg : (0 : ℝ) ≤ (10 / 99) * (1 - x) * (98991199 / 10000000 - x) := by
    apply mul_nonneg _ (by linarith [hx1] : (0 : ℝ) ≤ 98991199 / 10000000 - x)
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr hx1)
  linarith [hfact, hnonneg]

lemma c7_obj_piStar :
    CQLPenalizedObjective c7Mhat c7PiStar c7Beta c7Rho (999 / 1000) (1 / 1000000)
      = 1 - 99 / 1000000 := by
  unfold CQLPenalizedObjective
  rw [c7_ret_Mhat_piStar, Fintype.sum_bool, c7_occ_piStar_false, c7_occ_piStar_true,
    c7_penself_piStar_false, c7_penself_piStar_true,
    show ((1 / 1000000 : ℝ) / (1 - 999 / 1000)) = 1 / 1000 by norm_num]
  norm_num

lemma c7_maximizes :
    Maximizes (CQLPenalizedObjective c7Mhat · c7Beta c7Rho (999 / 1000) (1 / 1000000))
      c7PiStar := by
  constructor
  · intro s
    constructor
    · intro a
      cases s <;> cases a <;> norm_num [c7PiStar]
    · cases s <;> norm_num [c7PiStar, Fintype.sum_bool]
  · intro q hq
    have hp0 : 0 ≤ q false true := (hq false).1 true
    have hp1 : q false true ≤ 1 := by
      have h1 := (hq false).1 false
      have h2 := (hq false).2
      rw [Fintype.sum_bool] at h2
      linarith
    have hden : (0 : ℝ) < 1 + 999 * (q false true) := by linarith
    show CQLPenalizedObjective c7Mhat q c7Beta c7Rho (999 / 1000) (1 / 1000000)
      ≤ CQLPenalizedObjective c7Mhat c7PiStar c7Beta c7Rho (999 / 1000) (1 / 1000000)
    rw [c7_obj_piStar]
    have hobj : CQLPenalizedObjective c7Mhat q c7Beta c7Rho (999 / 1000) (1 / 1000000)
        = 1000 * (q false true) / (1 + 999 * (q false true))
          - (1 / 1000) * ((1 / (1 + 999 * (q false true)))
              * (100 * (q false true) ^ 2 + (100 / 99) * (1 - q false true) ^ 2 - 1)
            + (999 * (q false true) / (1 + 999 * (q false true)))
              * CQLStatePenaltySelf q c7Beta true) := by
      unfold CQLPenalizedObjective
      rw [c7_ret_q q hq, Fintype.sum_bool, c7_occ_q_false q hq, c7_occ_q_true q hq,
        c7_penself_q_false q hq,
        show ((1 / 1000000 : ℝ) / (1 - 999 / 1000)) = 1 / 1000 by norm_num]
      ring
    rw [hobj]
    have hpen1 : 0 ≤ CQLStatePenaltySelf q c7Beta true := c7_penself_nonneg q hq true
    have hocc1 : (0 : ℝ) ≤ 999 * (q false true) / (1 + 999 * (q false true)) := by
      apply div_nonneg (by linarith) hden.le
    have hocc1nn : (0 : ℝ) ≤ (999 * (q false true) / (1 + 999 * (q false true)))
        * CQLStatePenaltySelf q c7Beta true := mul_nonneg hocc1 hpen1
    have hEq : 1000 * (q false true) / (1 + 999 * (q false true))
        - (1 / 1000) * ((1 / (1 + 999 * (q false true)))
          * (100 * (q false true) ^ 2 + (100 / 99) * (1 - q false true) ^ 2 - 1))
        = (1000 * (q false true)
          - (100 * (q false true) ^ 2 + (100 / 99) * (1 - q false true) ^ 2 - 1) / 1000)
          / (1 + 999 * (q false true)) := by
      field_simp
    have hnum : 1000 * (q false true)
        - (100 * (q false true) ^ 2 + (100 / 99) * (1 - q false true) ^ 2 - 1) / 1000
        ≤ (1 - 99 / 1000000) * (1 + 999 * (q false true)) :=
      c7_scalar (q false true) hp0 hp1
    have hgoal : 1000 * (q false true) / (1 + 999 * (q false true))
        - (1 / 1000) * ((1 / (1 + 999 * (q false true)))
            * (100 * (q false true) ^ 2 + (100 / 99) * (1 - q false true) ^ 2 - 1)
          + (999 * (q false true) / (1 + 999 * (q false true)))
            * CQLStatePenaltySelf q c7Beta true)
        ≤ (1 - 99 / 1000000) := by
      have hle1 : 1000 * (q false true) / (1 + 999 * (q false true))
          - (1 / 1000) * ((1 / (1 + 999 * (q false true)))
              * (100 * (q false true) ^ 2 + (100 / 99) * (1 - q false true) ^ 2 - 1)
            + (999 * (q false true) / (1 + 999 * (q false true)))
              * CQLStatePenaltySelf q c7Beta true)
          ≤ 1000 * (q false true) / (1 + 999 * (q false true))
            - (1 / 1000) * ((1 / (1 + 999 * (q false true)))
              * (100 * (q false true) ^ 2 + (100 / 99) * (1 - q false true) ^ 2 - 1)) := by
        have hnn : (0 : ℝ) ≤ (1 / 1000)
            * ((999 * (q false true) / (1 + 999 * (q false true)))
              * CQLStatePenaltySelf q c7Beta true) :=
          mul_nonneg (by norm_num) hocc1nn
        linarith [hnn]
      rw [hEq] at hle1
      refine le_trans hle1 ?_
      rw [div_le_iff₀ hden]
      exact hnum
    exact hgoal

theorem refute_claim_6 : ¬ Audit.A3819.claim_6 := by
  intro h
  have hβpol : IsPolicyFamily c7Beta := by
    intro s
    constructor
    · intro a
      cases s <;> cases a <;> norm_num [c7Beta]
    · cases s <;> norm_num [c7Beta, Fintype.sum_bool]
  have hβpos : ∀ s a, 0 < c7Beta s a := by
    intro s a
    cases s <;> cases a <;> norm_num [c7Beta]
  have hρ : IsStateDist c7Rho := by
    constructor
    · intro s
      cases s <;> simp [c7Rho]
    · norm_num [c7Rho, Fintype.sum_bool]
  have hMrew : ∀ s a, |c7M.reward s a| ≤ 2 := by
    intro s a
    cases s with
    | false =>
      cases a with
      | false =>
        have h1 : (1 : ℝ) ≤ Real.sqrt 99 := Real.one_le_sqrt.mpr (by norm_num)
        have h2 : (1 : ℝ) / Real.sqrt 99 ≤ 1 := by
          rw [div_le_one (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 99))]
          exact h1
        have hnn : (0 : ℝ) ≤ 1 / Real.sqrt 99 := by positivity
        show |(1 : ℝ) / Real.sqrt 99| ≤ 2
        rw [abs_of_nonneg hnn]
        linarith
      | true => norm_num [c7M]
    | true =>
      have h1 : (1 : ℝ) ≤ Real.sqrt 5000000000 := Real.one_le_sqrt.mpr (by norm_num)
      have h2 : (1 : ℝ) / Real.sqrt 5000000000 ≤ 1 := by
        rw [div_le_one (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5000000000))]
        exact h1
      have hnn : (0 : ℝ) ≤ 1 / Real.sqrt 5000000000 := by positivity
      show |(1 : ℝ) / Real.sqrt 5000000000| ≤ 2
      rw [abs_of_nonneg hnn]
      linarith
  have hEmp : IsEmpiricalMDP c7Mhat c7Counts := by
    refine ⟨fun s a _ => if s = false then (if a = false then 0 else 1) else 0,
      fun s a _ => if s = false then (if a = false then false else true) else true,
      ?_, ?_, ?_⟩
    · intro s a
      cases s <;> cases a <;> norm_num [c7Counts]
    · funext s a
      cases s with
      | false =>
        cases a with
        | false => simp [EmpiricalReward, c7Counts, c7Mhat]
        | true =>
          simp [EmpiricalReward, c7Counts, c7Mhat, Finset.card_univ, Fintype.card_fin]
          show (1 : ℝ) = ((1 : ℕ) : ℝ)
          norm_num
      | true =>
        cases a <;> simp [EmpiricalReward, c7Counts, c7Mhat]
    · funext s a s'
      cases s with
      | false =>
        cases a with
        | false =>
          cases s' with
          | false =>
            simp [EmpiricalTrans, c7Counts, c7Mhat, c7Trans]
            show (1 : ℝ) = ((99 : ℕ) : ℝ) / 99
            norm_num
          | true => simp [EmpiricalTrans, c7Counts, c7Mhat, c7Trans]
        | true =>
          cases s' with
          | false => simp [EmpiricalTrans, c7Counts, c7Mhat, c7Trans]
          | true =>
            simp [EmpiricalTrans, c7Counts, c7Mhat, c7Trans]
            show (1 : ℝ) = ((1 : ℕ) : ℝ)
            norm_num
      | true =>
        cases a with
        | false =>
          cases s' with
          | false =>
            show (0 : ℝ) = (∑ i : Fin (5000000000 : ℕ),
              (if true = false then (1 : ℝ) else 0)) / ((5000000000 : ℕ) : ℝ)
            rw [if_neg (by decide), Finset.sum_const_zero, zero_div]
          | true =>
            show (1 : ℝ) = (∑ i : Fin (5000000000 : ℕ),
              (if true = true then (1 : ℝ) else 0)) / ((5000000000 : ℕ) : ℝ)
            rw [if_pos rfl, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one, div_self (by norm_num)]
        | true =>
          cases s' with
          | false =>
            show (0 : ℝ) = (∑ i : Fin (5000000000 : ℕ),
              (if true = false then (1 : ℝ) else 0)) / ((5000000000 : ℕ) : ℝ)
            rw [if_neg (by decide), Finset.sum_const_zero, zero_div]
          | true =>
            show (1 : ℝ) = (∑ i : Fin (5000000000 : ℕ),
              (if true = true then (1 : ℝ) else 0)) / ((5000000000 : ℕ) : ℝ)
            rw [if_pos rfl, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one, div_self (by norm_num)]
  have hTie : ∀ s a, c7Beta s a * ((∑ a', c7Counts s a' : ℕ) : ℝ)
      = (c7Counts s a : ℝ) := by
    intro s a
    cases s <;> cases a <;> norm_num [c7Beta, c7Counts, Fintype.sum_bool]
  have hRewErr : ∀ s a, |c7Mhat.reward s a - c7M.reward s a|
      ≤ 1 / Real.sqrt (c7Counts s a : ℝ) := by
    intro s a
    cases s with
    | false =>
      cases a with
      | false =>
        have hnn : (0 : ℝ) ≤ 1 / Real.sqrt 99 := by positivity
        show |(0 : ℝ) - 1 / Real.sqrt 99| ≤ 1 / Real.sqrt ((99 : ℕ) : ℝ)
        rw [zero_sub, abs_neg, abs_of_nonneg hnn]
        norm_num
      | true => norm_num [c7Mhat, c7M, c7Counts]
    | true =>
      have hnn : (0 : ℝ) ≤ 1 / Real.sqrt 5000000000 := by positivity
      cases a <;>
        · show |(0 : ℝ) - 1 / Real.sqrt 5000000000|
            ≤ 1 / Real.sqrt ((5000000000 : ℕ) : ℝ)
          rw [zero_sub, abs_neg, abs_of_nonneg hnn]
          norm_num
  have hTransErr : ∀ s a, (∑ s', |c7Mhat.trans s a s' - c7M.trans s a s'|)
      ≤ 0 / Real.sqrt (c7Counts s a : ℝ) := by
    intro s a
    simp [c7Mhat, c7M]
  have hspec := h Unit Bool Bool (fun _ => 1) (1 / 2) (fun _ => True) c7M
    (fun _ => c7Mhat) (fun _ => c7Beta) (fun _ => c7PiStar) c7Rho (999 / 1000)
    (1 / 1000000) 1 0 2 (fun _ => c7Counts)
    (fun ω => by norm_num) (by simp) (by norm_num) (by norm_num)
    (by simp [EventProb]) (fun ω => hβpol) (fun ω s a => hβpos s a) hρ
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hMrew (fun ω _ => hEmp) (fun ω _ => hTie) (fun ω _ => hRewErr) (fun ω _ => hTransErr)
    (fun ω _ => c7_maximizes) () trivial
  obtain ⟨_, hpart2⟩ := hspec
  simp only [Zeta] at hpart2
  rw [c7_ret_M_piStar, c7_ret_M_beta, c7_ret_Mhat_piStar, c7_ret_Mhat_beta, c7_sampling]
    at hpart2
  have hs99 : (9 : ℝ) < Real.sqrt 99 := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 9)]
    norm_num
  have hs2 : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3 / 2)]
    norm_num
  have hsM : (70000 : ℝ) < Real.sqrt 5000000000 := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 70000)]
    norm_num
  have hE1 : (1 : ℝ) / Real.sqrt 5000000000 < 1 / 70000 :=
    one_div_lt_one_div_of_lt (by norm_num) hsM
  have hE1pos : (0 : ℝ) < 1 / Real.sqrt 5000000000 := by positivity
  ring_nf at hpart2 hE1
  nlinarith [hpart2, hs99, hs2, hE1, hE1pos]

end Sub.S3946
