import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Equiv.Fintype
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Audit.A2924

def stEqui {n : ℕ} (f : Fin n × Fin n → Fin n) : Prop :=
  ∀ a, (Finset.univ.filter (fun p => f p = a)).card = n

def stTrans {n : ℕ} (f : Fin n × Fin n → Fin n) (T : Finset (Fin n × Fin n)) : Prop :=
  Set.InjOn Prod.fst (T : Set (Fin n × Fin n)) ∧
  Set.InjOn Prod.snd (T : Set (Fin n × Fin n)) ∧
  Set.InjOn f (T : Set (Fin n × Fin n))

def claim_1 : Prop :=
  ∀ (n : ℕ) (f : Fin n × Fin n → Fin n), stEqui f →
    ∃ T, stTrans f T ∧ T.card = n - 1

def claim_2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ f : Fin n × Fin n → Fin n, stEqui f ∧
      ∀ T, stTrans f T → (T.card : ℝ) ≤ (n : ℝ) - Real.log (n : ℝ) / 42

theorem stTrans_size {n : ℕ} {f : Fin n × Fin n → Fin n} {T} (hT : stTrans f T) :
    T.card ≤ n := by
  classical
  calc
    T.card = (T.image Prod.fst).card := (Finset.card_image_of_injOn hT.1).symm
    _ ≤ n := by simpa using Finset.card_le_univ (T.image Prod.fst)

theorem stIntegerEstimate {n z b : ℕ} (hzb : b ≤ 2 * (n - z)) (hzn : z ≤ n)
    (hlog : Real.log (n : ℝ) / 21 ≤ (b : ℝ)) :
    (z : ℝ) ≤ (n : ℝ) - Real.log (n : ℝ) / 42 := by
  have h : (b : ℝ) ≤ 2 * ((n : ℝ) - (z : ℝ)) := by
    have hh : (b : ℝ) ≤ ((2 * (n - z) : ℕ) : ℝ) := by exact_mod_cast hzb
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hzn] using hh
  linarith

theorem stRefuteStein (h : claim_2) : ¬ claim_1 := by
  intro hc
  obtain ⟨N, hN⟩ := h
  let n : ℕ := max N (3 ^ 43)
  have hn : N ≤ n := le_max_left _ _
  have hpow : (3 ^ 43 : ℕ) ≤ n := le_max_right _ _
  have hlog3 : 1 < Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos _) (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have hn1 : 1 ≤ n := by omega
  have hlog : 42 < Real.log (n : ℝ) := by
    have hmono := Real.log_le_log (show (0 : ℝ) < 3 ^ (43 : ℕ) by positivity)
      (show (3 : ℝ) ^ (43 : ℕ) ≤ (n : ℝ) by exact_mod_cast hpow)
    rw [Real.log_pow] at hmono
    norm_num at hmono
    linarith
  obtain ⟨f, hf, hs⟩ := hN n hn
  obtain ⟨T, hT, he⟩ := hc n f hf
  have ht := hs T hT
  rw [he, Nat.cast_sub hn1] at ht
  norm_num at ht
  linarith

theorem stPrefixRange {m : ℕ} (g : ℕ → ℕ) (i : Fin m) :
    ∑ j ∈ Finset.Iic i, g (j : ℕ) = ∑ j ∈ Finset.range ((i : ℕ) + 1), g j := by
  classical
  have hset : Finset.Iic i = Finset.univ.filter (fun j : Fin m => (j : ℕ) < (i : ℕ) + 1) := by
    ext j
    simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    omega
  rw [hset, Finset.sum_filter]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < (i : ℕ) + 1 then g j else 0)]
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem stSqTruncate (x : ℕ → ℕ) {m n : ℕ} (hmn : m ≤ n)
    (h0 : ∀ i, m ≤ i → x (i + 1) = 0) :
    ∑ i ∈ Finset.range n, (x (i + 1) : ℝ) ^ 2 =
      ∑ i : Fin m, (x ((i : ℕ) + 1) : ℝ) ^ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (x (i + 1) : ℝ) ^ 2)]
  symm
  apply Finset.sum_subset (Finset.range_mono hmn)
  intro i _ hi
  rw [h0 i (by simpa using hi)]
  norm_num

theorem stBGeom {n : ℕ} (hn : 0 < n) (hlog : 420 ≤ Real.log (n : ℝ)) :
    let b := ⌊Real.log (n : ℝ) / 20⌋₊
    Real.log (n : ℝ) / 21 ≤ (b : ℝ) ∧ 2 * b ≤ n := by
  dsimp
  have hf := Nat.lt_floor_add_one (Real.log (n : ℝ) / 20)
  have hpos : 0 ≤ Real.log (n : ℝ) / 20 := by linarith
  have hu := Nat.floor_le hpos
  constructor
  · linarith
  · have hR := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) by exact_mod_cast hn)
    exact_mod_cast (show (2 : ℝ) * (⌊Real.log (n : ℝ) / 20⌋₊ : ℝ) ≤ (n : ℝ) by linarith)

set_option maxRecDepth 4096 in
theorem stLargeLog {n : ℕ} (hn : 10 ^ 240 ≤ n) :
    (10^60 : ℕ) ≤ n ∧ 420 ≤ Real.log (n : ℝ) := by
  constructor
  · exact (Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (by decide : 60 ≤ 240)).trans hn
  · have h3 : 1 < Real.log 3 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos _) (lt_trans Real.exp_one_lt_d9 (by norm_num))
    have h10a := Real.log_lt_log (by norm_num : (0 : ℝ) < 3 ^ (2 : ℕ))
      (by norm_num : (3 : ℝ) ^ (2 : ℕ) < 10)
    rw [Real.log_pow] at h10a
    norm_num at h10a
    have hn' : ((10^240 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    rw [Nat.cast_pow, Nat.cast_ofNat] at hn'
    have hp : (0 : ℝ) < 10 ^ (240 : ℕ) := pow_pos (show (0 : ℝ) < (10 : ℝ) by norm_num) 240
    have h := Real.log_le_log hp hn'
    rw [Real.log_pow] at h
    norm_num at h
    linarith

def claim_3 : Prop :=
  ∀ n : ℕ, 10^60 ≤ n →
    Real.log (n : ℝ) / 21 ≤ (⌊Real.log (n : ℝ) / 20⌋₊ : ℝ)

theorem refute_claim_3 : ¬ claim_3 := by
  intro hc
  have hlowexp : Real.exp 1 < (14 / 5 : ℝ) :=
    lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hhighExp : (27 / 10 : ℝ) < Real.exp 1 :=
    lt_trans (by norm_num) Real.exp_one_gt_d9
  have elow : (Real.exp 1) ^ 21 < (10 : ℝ) ^ 10 :=
    (pow_lt_pow_left₀ hlowexp (Real.exp_pos _).le (by norm_num : (21 : ℕ) ≠ 0)).trans
      (by norm_num)
  have ehigh : (10 : ℝ) ^ 3 < (Real.exp 1) ^ 7 :=
    (by norm_num : (10 : ℝ) ^ 3 < (27 / 10 : ℝ) ^ 7).trans
      (pow_lt_pow_left₀ hhighExp (by norm_num) (by norm_num : (7 : ℕ) ≠ 0))
  have hlow := Real.log_lt_log (by positivity : 0 < (Real.exp 1) ^ 21) elow
  have hhigh := Real.log_lt_log (by positivity : (0 : ℝ) < 10 ^ 3) ehigh
  simp only [Real.log_pow, Real.log_exp, mul_one, Nat.cast_ofNat] at hlow hhigh
  let L : ℝ := Real.log ((10 ^ 60 : ℕ) : ℝ)
  have hlog : 126 < L ∧ L < 140 := by
    change (126 : ℝ) < Real.log ((10 ^ 60 : ℕ) : ℝ) ∧ Real.log ((10 ^ 60 : ℕ) : ℝ) < 140
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    norm_num
    constructor <;> linarith
  have hpos : 0 ≤ L / 20 := by linarith only [hlog.1]
  have h7 : L / 20 < (7 : ℝ) := by linarith only [hlog.2]
  have hfloor : ⌊L/20⌋₊ < 7 := (Nat.floor_lt hpos).mpr (by simpa using h7)
  have h6 : ⌊L/20⌋₊ ≤ 6 := by omega
  have hfl : (⌊L/20⌋₊ : ℝ) ≤ 6 := by exact_mod_cast h6
  have h := hc (10^60) le_rfl
  change L / 21 ≤ (⌊L/20⌋₊ : ℝ) at h
  linarith only [h, hfl, hlog.1]

noncomputable def stSize (n i : ℕ) : ℕ := ⌊Real.sqrt ((n : ℝ) / (i : ℝ)) / 3⌋₊

theorem stSize_zero (n : ℕ) : stSize n 0 = 0 := by
  simp [stSize]

theorem stSize_pos_iff (n i : ℕ) (hi : 0 < i) : 0 < stSize n i ↔ 9*i ≤ n := by
  have hi' : 0 < (i : ℝ) := by exact_mod_cast hi
  rw [stSize, Nat.floor_pos, le_div_iff₀ (by norm_num : (0 : ℝ) < 3), one_mul,
    Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ hi']
  norm_num
  exact_mod_cast Iff.rfl

theorem stLog_ge (n : ℕ) (hn : 10^60 ≤ n) : 120 ≤ Real.log n := by
  have h : (2 : ℝ)^180 ≤ (n : ℝ) := by
    exact_mod_cast (show 2^180 ≤ n from le_trans (by norm_num : (2 : ℕ)^180 ≤ 10^60) hn)
  refine le_trans ?_ (Real.log_le_log (by positivity) h)
  rw [Real.log_pow]
  norm_num
  linarith [Real.log_two_gt_d9]

theorem stIntegral (t : ℕ) (ht : 1 ≤ t) :
    (∫ x in (1 : ℝ)..(t : ℝ), 1 / Real.sqrt x) = 2 * (Real.sqrt t - 1) := by
  have ht' : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  calc
    _ = ∫ x in (1 : ℝ)..(t : ℝ), x ^ (-(1/2) : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le ht'] at hx
      dsimp only
      rw [Real.rpow_neg (le_trans zero_le_one hx.1), ← Real.sqrt_eq_rpow, one_div]
    _ = _ := by
      rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1/2))),
        show (-(1/2) : ℝ) + 1 = 1/2 by norm_num, Real.one_rpow, ← Real.sqrt_eq_rpow]
      ring

def stEstimate (n t : ℕ) : Prop :=
  let a := (∑ i ∈ Finset.range t, Real.sqrt ((n : ℝ) / ↑(i+1))) / 3
  let b := Real.sqrt n / 3 * (1 + ∑ i ∈ Finset.Ico 1 t, 1 / Real.sqrt ↑(i+1))
  let c := Real.sqrt n / 3 * (1 + ∫ x in (1 : ℝ)..(t : ℝ), 1 / Real.sqrt x)
  let d := Real.sqrt n / 3 * (1 + 2 * (Real.sqrt t - 1))
  let e := 2 * Real.sqrt ((n : ℝ) * (t : ℝ)) / 3
  a = b ∧ b ≤ c ∧ c = d ∧ d ≤ e

theorem stEstimate_of_pos (n t : ℕ) (ht : 1 ≤ t) : stEstimate n t := by
  unfold stEstimate
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Finset.sum_range_add_sum_Ico _ ht]
    simp only [Finset.range_one, Finset.sum_singleton, zero_add, Nat.cast_one, div_one]
    rw [mul_add, mul_one, Finset.mul_sum, add_div, Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.sqrt_div (by positivity)]
    ring
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add_right
    have ha : AntitoneOn (fun x : ℝ => 1 / Real.sqrt x) (Set.Icc (↑(1 : ℕ)) (t : ℝ)) := by
      intro x hx y _ hxy
      have hx' : (1 : ℝ) ≤ x := by simpa using hx.1
      exact one_div_le_one_div_of_le (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_le_sqrt hxy)
    simpa only [Nat.cast_one] using ha.sum_le_integral_Ico ht
  · rw [stIntegral t ht]
  · rw [Real.sqrt_mul (by positivity)]
    linarith [Real.sqrt_nonneg (n : ℝ)]

def claim_4 : Prop :=
  ∀ n : ℕ, 10^60 ≤ n → ∀ t : ℕ, 0 < t → stEstimate n t

theorem prove_claim_4 : claim_4 := by
  intro n _ t ht
  exact stEstimate_of_pos n t ht

theorem stRootSum_le (n t : ℕ) (ht : 1 ≤ t) :
    (∑ i ∈ Finset.range t, Real.sqrt ((n : ℝ) / ↑(i+1)) / 3)
      ≤ 2 * Real.sqrt ((n : ℝ) * (t : ℝ)) / 3 := by
  obtain ⟨ha,hb,hc,hd⟩ := stEstimate_of_pos n t ht
  rw [← Finset.sum_div]
  exact ha.le.trans (hb.trans (hc.le.trans hd))

theorem stSize_mul_sum_le (n t : ℕ) :
    4 * (stSize n t * ∑ i ∈ Finset.range t, stSize n (i+1)) ≤ n := by
  by_cases ht : t = 0
  · simp [ht]
  have ht' : 0 < (t : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ht
  have hs : (∑ i ∈ Finset.range t, (stSize n (i+1) : ℝ)) ≤
      2 * Real.sqrt ((n : ℝ) * (t : ℝ)) / 3 := by
    refine le_trans ?_ (stRootSum_le n t (Nat.pos_of_ne_zero ht))
    exact Finset.sum_le_sum fun i _ => Nat.floor_le (by positivity)
  have hp : (stSize n t : ℝ) ≤ Real.sqrt ((n : ℝ) / (t : ℝ)) / 3 :=
    Nat.floor_le (by positivity)
  have hprod := mul_le_mul hp hs (by positivity) (by positivity)
  have heq : Real.sqrt ((n : ℝ) / (t : ℝ)) / 3 *
      (2 * Real.sqrt ((n : ℝ) * (t : ℝ)) / 3) = 2 * (n : ℝ) / 9 := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
    have hp' := Real.sqrt_pos.2 ht'
    field_simp
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ))]
  rw [heq] at hprod
  have hfinal : 4 * ((stSize n t : ℝ) * ∑ i ∈ Finset.range t, (stSize n (i+1) : ℝ))
      ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact_mod_cast hfinal

theorem stFloorSq (y : ℝ) (hy : 0 ≤ y) : y^2 - 2*y ≤ (⌊y⌋₊ : ℝ)^2 := by
  have h := Nat.lt_floor_add_one y
  nlinarith [sq_nonneg ((⌊y⌋₊ : ℝ)-y),
    mul_nonneg hy (show 0 ≤ (⌊y⌋₊ : ℝ) + 1 - y by linarith)]

theorem stSize_sq_sum_ge (n : ℕ) (hn : 10^60 ≤ n) :
    (n : ℝ) * Real.log n / 10 ≤ ∑ i ∈ Finset.range n, (stSize n (i+1) : ℝ)^2 := by
  have hn' : 1 ≤ n := le_trans (by norm_num : (1 : ℕ) ≤ 10^60) hn
  have hsum := stRootSum_le n n hn'
  rw [Real.sqrt_mul_self (by positivity)] at hsum
  have hlog : Real.log n ≤ ∑ i ∈ Finset.range n, (↑(i+1) : ℝ)⁻¹ := by
    have hh := log_le_harmonic_floor (n : ℝ) (by positivity)
    simpa only [Nat.floor_natCast, harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using hh
  calc
    _ ≤ (n : ℝ) / 9 * Real.log n - 2 * (2 * n / 3 : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left (stLog_ge n hn) (Nat.cast_nonneg (α := ℝ) n)]
    _ ≤ (n : ℝ) / 9 * (∑ i ∈ Finset.range n, (↑(i+1) : ℝ)⁻¹) -
        2 * ∑ i ∈ Finset.range n, Real.sqrt ((n : ℝ) / ↑(i+1)) / 3 :=
      sub_le_sub (mul_le_mul_of_nonneg_left hlog (by positivity))
        (mul_le_mul_of_nonneg_left hsum (by norm_num))
    _ ≤ _ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro i _
      have aux := stFloorSq (Real.sqrt ((n : ℝ) / ↑(i+1)) / 3) (by positivity)
      rw [div_pow, Real.sq_sqrt (by positivity)] at aux
      unfold stSize
      convert aux using 1
      ring

def claim_5 : Prop :=
  ∀ n : ℕ, 10^60 ≤ n →
    (∀ t : ℕ, 0 < t → (stSize n t : ℝ) * (∑ i ∈ Finset.range t, (stSize n (i+1) : ℝ))
      ≤ (n : ℝ) / 4) ∧
    (n : ℝ) * Real.log n / 10 ≤ ∑ i ∈ Finset.range n, (stSize n (i+1) : ℝ)^2

theorem prove_claim_5 : claim_5 := by
  intro n hn
  refine ⟨?_, stSize_sq_sum_ge n hn⟩
  intro t _
  have h : 4 * ((stSize n t : ℝ) * ∑ i ∈ Finset.range t, (stSize n (i+1) : ℝ))
      ≤ (n : ℝ) := by exact_mod_cast stSize_mul_sum_le n t
  linarith
def claim_6 : Prop :=
  ∀ (f : ℝ → ℝ) (a b : ℤ), a ≤ b →
    AntitoneOn f (Set.Icc ((a : ℝ) - 1) (b : ℝ)) →
      (∫ x in (a : ℝ)..(b : ℝ), f x) ≤ (∑ i ∈ Finset.Icc a b, f (i : ℝ)) ∧
      (∑ i ∈ Finset.Icc a b, f (i : ℝ)) ≤ ∫ x in ((a : ℝ)-1)..(b : ℝ), f x

theorem refute_claim_6 : ¬ claim_6 := by
  intro h
  have hf := (h (fun x => -x) 1 2 (by norm_num)
    (fun _ _ _ _ hxy => neg_le_neg hxy)).1
  have hs : Finset.Icc (1 : ℤ) 2 = {1, 2} := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hs, intervalIntegral.integral_neg, integral_id] at hf
  norm_num at hf

noncomputable def stA (t : ℕ) : ℝ := 1 / Real.sqrt t

def claim_7 : Prop :=
  (∃ L : ℝ, Filter.Tendsto (fun t : ℕ =>
    stA t * ∑ i ∈ Finset.range t, stA (i+1)) Filter.atTop (nhds L)) ∧
  Filter.Tendsto (fun t : ℕ => ∑ i ∈ Finset.range t, stA (i+1)^2) Filter.atTop Filter.atTop

theorem stABound (t : ℕ) (ht : 1 ≤ t) :
    2 - 2 / Real.sqrt t ≤ stA t * (∑ i ∈ Finset.range t, stA (i+1)) ∧
    stA t * (∑ i ∈ Finset.range t, stA (i+1)) ≤ 2 := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t from ht)
  have hs := Real.sqrt_pos.2 ht'
  have hs' : ∑ i ∈ Finset.range t, stA (i+1) = ∑ j ∈ Finset.Ico 1 (t+1), stA j := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' stA 0 t (c := 1)]
  have ha : AntitoneOn (fun x : ℝ => 1 / Real.sqrt x)
      (Set.Icc (↑(1 : ℕ)) (↑(t+1) : ℝ)) := by
    intro x hx y _ hxy
    have hx' : (1 : ℝ) ≤ x := by simpa using hx.1
    exact one_div_le_one_div_of_le (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_le_sqrt hxy)
  have hl := ha.integral_le_sum_Ico (by omega : 1 ≤ t+1)
  rw [Nat.cast_one, stIntegral (t+1) (by omega)] at hl
  have hlow : 2 * (Real.sqrt t - 1) ≤ ∑ i ∈ Finset.range t, stA (i+1) := by
    rw [hs']
    refine le_trans ?_ hl
    have hmono := Real.sqrt_le_sqrt (show (t : ℝ) ≤ ↑(t+1) by norm_num)
    linarith
  have hu : (∑ i ∈ Finset.range t, stA (i+1)) ≤ 2 * Real.sqrt t := by
    have hh := stRootSum_le 1 t ht
    simp only [Nat.cast_one, Real.sqrt_div zero_le_one, Real.sqrt_one, one_mul,
      ← Finset.sum_div] at hh
    unfold stA
    linarith
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow (show 0 ≤ stA t by unfold stA; positivity))
    unfold stA
    field_simp
    linarith
  · refine le_trans (mul_le_mul_of_nonneg_left hu (show 0 ≤ stA t by unfold stA; positivity)) ?_
    unfold stA
    field_simp
    <;> linarith

theorem prove_claim_7 : claim_7 := by
  constructor
  · refine ⟨2, ?_⟩
    have hzero : Filter.Tendsto (fun t : ℕ => 2 / Real.sqrt t) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hlo : Filter.Tendsto (fun t : ℕ => 2 - 2 / Real.sqrt t) Filter.atTop (nhds 2) := by
      simpa only [sub_zero] using hzero.const_sub 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo
      (tendsto_const_nhds (x := (2 : ℝ))) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with t ht using (stABound t ht).1
    · filter_upwards [Filter.eventually_ge_atTop 1] with t ht using (stABound t ht).2
  · refine Filter.tendsto_atTop_mono (f := fun t : ℕ => Real.log t) ?_
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    intro t
    have hh := log_le_harmonic_floor (t : ℝ) (by positivity)
    simpa only [Nat.floor_natCast, harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
      stA, inv_pow, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _), one_div] using hh

def stBlkPref {m : ℕ} (x : Fin m → ℕ) (i : Fin m) : ℕ :=
  ∑ j ∈ Finset.Iic i, x j

def stBlkBefore {m : ℕ} (x : Fin m → ℕ) (i : Fin m) : ℕ :=
  ∑ j ∈ Finset.Iio i, x j

def stBlkR (n : ℕ) {m : ℕ} (x : Fin m → ℕ) (i : Fin m) : Finset (Fin n) :=
  (Finset.univ.filter (fun a : Fin n => a.val < stBlkPref x i)) \
    (Finset.univ.filter (fun a : Fin n => a.val < stBlkBefore x i))

def stBlkTail (n : ℕ) {m : ℕ} (x : Fin m → ℕ) (i : Fin m) : Finset (Fin n) :=
  Finset.univ \ (Finset.univ.filter (fun a : Fin n => a.val < stBlkPref x i))

def stBlkF (n : ℕ) {m : ℕ} (x : Fin m → ℕ) (i : Fin m) : Finset (Fin n × Fin n) :=
  (stBlkR n x i) ×ˢ (stBlkR n x i)

def stBlkH (n : ℕ) {m : ℕ} (x : Fin m → ℕ) (i : Fin m) : Finset (Fin n × Fin n) :=
  (stBlkR n x i) ×ˢ (stBlkTail n x i)

def stBlkJ (n : ℕ) {m : ℕ} (x : Fin m → ℕ) (i : Fin m) : Finset (Fin n × Fin n) :=
  (stBlkTail n x i) ×ˢ (stBlkR n x i)

def stBlkE (n : ℕ) {m : ℕ} (x : Fin m → ℕ) (i : Fin m) : Finset (Fin n × Fin n) :=
  stBlkH n x i ∪ stBlkJ n x i

theorem stBlkPref_eq {m : ℕ} (x : Fin m → ℕ) (i : Fin m) :
    stBlkPref x i = x i + stBlkBefore x i := by
  unfold stBlkPref stBlkBefore
  rw [← Finset.insert_Iio i, Finset.sum_insert Finset.notMem_Iio_self]

theorem stBlkPref_le {m n : ℕ} {x : Fin m → ℕ} (ht : ∑ j, x j ≤ n) (i : Fin m) :
    stBlkPref x i ≤ n := by
  exact le_trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) ht

theorem stBlkPref_order {m : ℕ} (x : Fin m → ℕ) {i j : Fin m} (hij : i < j) :
    stBlkPref x i ≤ stBlkBefore x j := by
  apply Finset.sum_le_sum_of_subset
  intro t ht
  exact Finset.mem_Iio.mpr (lt_of_le_of_lt (Finset.mem_Iic.mp ht) hij)

theorem stBlkR_mem {n m : ℕ} {x : Fin m → ℕ} {i : Fin m} {a : Fin n} :
    a ∈ stBlkR n x i ↔ a.val < stBlkPref x i ∧ stBlkBefore x i ≤ a.val := by
  simp [stBlkR]

theorem stBlkTail_mem {n m : ℕ} {x : Fin m → ℕ} {i : Fin m} {a : Fin n} :
    a ∈ stBlkTail n x i ↔ stBlkPref x i ≤ a.val := by
  simp [stBlkTail]

theorem stBlkR_card {m n : ℕ} {x : Fin m → ℕ} (ht : ∑ j, x j ≤ n) (i : Fin m) :
    (stBlkR n x i).card = x i := by
  have h := stBlkPref_le ht i
  have he := stBlkPref_eq x i
  have h' : stBlkBefore x i ≤ n := by omega
  have hin : (Finset.univ.filter (fun a : Fin n => a.val < stBlkBefore x i)) ⊆
      (Finset.univ.filter (fun a : Fin n => a.val < stBlkPref x i)) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    omega
  unfold stBlkR
  rw [Finset.card_sdiff_of_subset hin, Fin.card_filter_val_lt, Fin.card_filter_val_lt,
    min_eq_right h, min_eq_right h']
  omega

theorem stBlkTail_card {m n : ℕ} {x : Fin m → ℕ} (ht : ∑ j, x j ≤ n) (i : Fin m) :
    (stBlkTail n x i).card = n - stBlkPref x i := by
  unfold stBlkTail
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Fin.card_filter_val_lt,
    min_eq_right (stBlkPref_le ht i), Finset.card_univ, Fintype.card_fin]

theorem stBlkF_card {m n : ℕ} {x : Fin m → ℕ} (ht : ∑ j, x j ≤ n) (i : Fin m) :
    (stBlkF n x i).card = (x i)^2 := by
  rw [stBlkF, Finset.card_product, stBlkR_card ht i, pow_two]

theorem stBlkRT_disj (n : ℕ) {m : ℕ} (x : Fin m → ℕ) (i : Fin m) :
    Disjoint (stBlkR n x i) (stBlkTail n x i) := by
  rw [Finset.disjoint_left]
  exact fun a ha hb => not_lt_of_ge (stBlkTail_mem.mp hb) (stBlkR_mem.mp ha).1

theorem stBlkR_disj (n : ℕ) {m : ℕ} (x : Fin m → ℕ) :
    Pairwise (fun i j => Disjoint (stBlkR n x i) (stBlkR n x j)) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro a hi hj
  obtain ⟨h1, h2⟩ := stBlkR_mem.mp hi
  obtain ⟨h3, h4⟩ := stBlkR_mem.mp hj
  rcases lt_or_gt_of_ne hij with h | h
  · have := stBlkPref_order x h
    omega
  · have := stBlkPref_order x h
    omega

theorem stBlkF_disj (n : ℕ) {m : ℕ} (x : Fin m → ℕ) :
    Pairwise (fun i j => Disjoint (stBlkF n x i) (stBlkF n x j)) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro a hi hj
  exact Finset.disjoint_left.mp (stBlkR_disj n x hij)
    (Finset.mem_product.mp hi).1 (Finset.mem_product.mp hj).1

theorem stBlkHJ_disj (n : ℕ) {m : ℕ} (x : Fin m → ℕ) (i : Fin m) :
    Disjoint (stBlkH n x i) (stBlkJ n x i) := by
  rw [Finset.disjoint_left]
  intro a hi hj
  exact Finset.disjoint_left.mp (stBlkRT_disj n x i)
    (Finset.mem_product.mp hi).1 (Finset.mem_product.mp hj).1

theorem stBlkEF_disj (n : ℕ) {m : ℕ} (x : Fin m → ℕ) (i j : Fin m) :
    Disjoint (stBlkE n x i) (stBlkF n x j) := by
  rw [Finset.disjoint_left]
  intro a hi hj
  obtain ⟨rj, cj⟩ := Finset.mem_product.mp hj
  rcases Finset.mem_union.mp hi with hi | hi
  · obtain ⟨ri, ci⟩ := Finset.mem_product.mp hi
    by_cases he : i = j
    · subst j
      exact Finset.disjoint_left.mp (stBlkRT_disj n x i) cj ci
    · exact Finset.disjoint_left.mp (stBlkR_disj n x he) ri rj
  · obtain ⟨ri, ci⟩ := Finset.mem_product.mp hi
    by_cases he : i = j
    · subst j
      exact Finset.disjoint_left.mp (stBlkRT_disj n x i) rj ri
    · exact Finset.disjoint_left.mp (stBlkR_disj n x he) ci cj

theorem stBlkE_disj_lt (n : ℕ) {m : ℕ} (x : Fin m → ℕ) {i j : Fin m} (hij : i < j) :
    Disjoint (stBlkE n x i) (stBlkE n x j) := by
  have hp := stBlkPref_order x hij
  have hq := stBlkPref_eq x j
  rw [Finset.disjoint_left]
  intro a hi hj
  simp only [stBlkE, stBlkH, stBlkJ, Finset.mem_union, Finset.mem_product,
    stBlkR_mem, stBlkTail_mem] at hi hj
  omega

theorem stBlkE_disj (n : ℕ) {m : ℕ} (x : Fin m → ℕ) :
    Pairwise (fun i j => Disjoint (stBlkE n x i) (stBlkE n x j)) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact stBlkE_disj_lt n x h
  · exact (stBlkE_disj_lt n x h).symm

theorem stBlkE_exact {m n : ℕ} {x : Fin m → ℕ} (ht : ∑ j, x j ≤ n) (i : Fin m) :
    (stBlkE n x i).card = 2 * (x i * (n - stBlkPref x i)) := by
  unfold stBlkE
  rw [Finset.card_union_of_disjoint (stBlkHJ_disj n x i)]
  simp only [stBlkH, stBlkJ, Finset.card_product, stBlkR_card ht, stBlkTail_card ht]
  ring

theorem stBlkE_strict {m n : ℕ} {x : Fin m → ℕ} (ht : ∑ j, x j ≤ n) (i : Fin m)
    (hpos : 0 < x i) (hcap : 4 * (x i * stBlkPref x i) ≤ n) :
    n * (2 * x i - 1) < (stBlkE n x i).card := by
  have hp : 0 < stBlkPref x i := by rw [stBlkPref_eq]; omega
  have hm := Nat.mul_pos hpos hp
  have hxn : n ≤ x i * n := by simpa using Nat.mul_le_mul_right n (show 1 ≤ x i from hpos)
  have hle := Nat.mul_le_mul_left (x i) (stBlkPref_le ht i)
  rw [stBlkE_exact ht i, Nat.mul_sub, Nat.mul_sub, Nat.mul_sub]
  have he : n * (2 * x i) = 2 * (x i * n) := by ring
  omega

theorem stBlkE_card {m n : ℕ} {x : Fin m → ℕ} (ht : ∑ j, x j ≤ n) (i : Fin m)
    (hpos : 0 < x i) (hcap : 4 * (x i * stBlkPref x i) ≤ n) :
    n * (2 * x i - 1) ≤ (stBlkE n x i).card :=
  (stBlkE_strict ht i hpos hcap).le

theorem stBlkE_xor (n : ℕ) {m : ℕ} (x : Fin m → ℕ) (i : Fin m)
    {p : Fin n × Fin n} (hp : p ∈ stBlkE n x i) :
    (p.1 ∈ stBlkR n x i ∧ p.2 ∉ stBlkR n x i) ∨ (p.1 ∉ stBlkR n x i ∧ p.2 ∈ stBlkR n x i) := by
  have hd : ∀ ⦃a : Fin n⦄, a ∈ stBlkR n x i → a ∈ stBlkTail n x i → False :=
    Finset.disjoint_left.mp (stBlkRT_disj n x i)
  rcases Finset.mem_union.mp hp with h | h
  · obtain ⟨h1, h2⟩ := Finset.mem_product.mp h
    exact Or.inl ⟨h1, fun hh => hd hh h2⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_product.mp h
    exact Or.inr ⟨fun hh => hd hh h1, h2⟩

theorem stPack {I X C : Type} [Fintype I] [Fintype X] [Fintype C] [DecidableEq X] [DecidableEq C]
    (n : ℕ) (E : I → Finset X) (N : I → Finset C)
    (hE : ∀ i j, i ≠ j → Disjoint (E i) (E j))
    (hN : ∀ i j, i ≠ j → Disjoint (N i) (N j))
    (hcap : ∀ i, n * (N i).card ≤ (E i).card)
    (htot : Fintype.card X = n * Fintype.card C) :
    ∃ f : X → C, (∀ c, (Finset.univ.filter (fun x => f x = c)).card = n) ∧
      ∀ i x, f x ∈ N i → x ∈ E i := by
  classical
  have em : ∀ i, Nonempty ((Fin n × ↥(N i)) ↪ ↥(E i)) := by
    intro i
    apply Function.Embedding.nonempty_of_card_le
    simpa using hcap i
  let g := fun i => Classical.choice (em i)
  let e : (Fin n × C) ≃ X := Fintype.equivOfCardEq (by simp [htot])
  let a : (Σ i, Fin n × ↥(N i)) → X := fun t => e (t.2.1, t.2.2.val)
  let b : (Σ i, Fin n × ↥(N i)) → X := fun t => (g t.1 t.2).val
  have ha : Function.Injective a := by
    rintro ⟨i, k, c, hc⟩ ⟨j, l, d, hd⟩ he
    obtain ⟨hk, hcd⟩ := Prod.mk.inj (e.injective he)
    change k = l at hk
    change c = d at hcd
    subst l d
    have heq : i = j := by
      by_contra hij
      exact Finset.disjoint_left.mp (hN i j hij) hc hd
    subst j
    rfl
  have hb : Function.Injective b := by
    rintro ⟨i, y⟩ ⟨j, z⟩ he
    change (g i y).val = (g j z).val at he
    have heq : i = j := by
      by_contra hij
      exact Finset.disjoint_left.mp (hE i j hij) (g i y).property (by rw [he]; exact (g j z).property)
    subst j
    have hyz : y = z := (g i).injective (Subtype.ext he)
    subst z
    rfl
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair a b ha hb
  let u := e.trans σ
  refine ⟨fun x => (u.symm x).2, ?_, ?_⟩
  · intro c
    refine Eq.trans (b := (Finset.univ : Finset (Fin n)).card) ?_ (by simp)
    apply Finset.card_bij (fun x _ => (u.symm x).1)
    · intro x _
      exact Finset.mem_univ _
    · intro x hx y hy hxy
      exact u.symm.injective (Prod.ext hxy
        ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))
    · intro k _
      exact ⟨u (k,c), by simp, by simp⟩
  · intro i x hx
    let t : Σ j, Fin n × ↥(N j) := ⟨i, (u.symm x).1, (u.symm x).2, hx⟩
    have hu : u (u.symm x) = b t := hσ t
    have hm : b t ∈ E i := (g i t.2).property
    rwa [← hu, u.apply_symm_apply] at hm

theorem stCount_bound {α β : Type} [DecidableEq α] [DecidableEq β]
    (T : Finset (α × β)) (R : Finset α) (C : Finset β) (U : Finset (α × β))
    (hr : Set.InjOn Prod.fst (T : Set (α × β))) (hc : Set.InjOn Prod.snd (T : Set (α × β)))
    (hu : ∀ p ∈ U, (p.1 ∈ R ∧ p.2 ∉ C) ∨ (p.1 ∉ R ∧ p.2 ∈ C)) :
    (T ∩ U).card + 2 * (T ∩ (R ×ˢ C)).card ≤ R.card + C.card := by
  let X := T.filter (fun p => p.1 ∈ R)
  let Y := T.filter (fun p => p.2 ∈ C)
  have rx : X.card ≤ R.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
    · exact hr.mono (fun _ hp => (Finset.mem_filter.mp hp).1)
  have cy : Y.card ≤ C.card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
    · exact hc.mono (fun _ hp => (Finset.mem_filter.mp hp).1)
  have hxy : T ∩ (R ×ˢ C) = X ∩ Y := by
    ext p
    simp only [X, Y, Finset.mem_inter, Finset.mem_filter, Finset.mem_product]
    exact ⟨fun ⟨ht, hrx, hcy⟩ => ⟨⟨ht, hrx⟩, ht, hcy⟩, fun ⟨⟨ht, hrx⟩, _, hcy⟩ => ⟨ht, hrx, hcy⟩⟩
  have hu' : T ∩ U ⊆ (X ∪ Y) \ (X ∩ Y) := by
    intro p hp
    obtain ⟨ht, hpu⟩ := Finset.mem_inter.mp hp
    rcases hu p hpu with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
      simp [X, Y, ht, h₁, h₂]
  have inUnion : X ∩ Y ⊆ X ∪ Y := by
    intro p hp
    exact Finset.mem_union.mpr (.inl (Finset.mem_inter.mp hp).1)
  have hlt := Finset.card_le_card hu'
  rw [Finset.card_sdiff_of_subset inUnion] at hlt
  have hxy' := Finset.card_union_add_card_inter X Y
  have hsub := Finset.card_le_card inUnion
  rw [hxy]
  omega

def claim_8 : Prop :=
  ∀ (n x s : ℕ) (f : Fin n × Fin n → Fin n) (T : Finset (Fin n × Fin n))
    (R C R' C' : Finset (Fin n)),
    Set.InjOn Prod.fst (T : Set (Fin n × Fin n)) → Set.InjOn Prod.snd (T : Set (Fin n × Fin n)) → Set.InjOn f (T : Set (Fin n × Fin n)) →
    R.card = x → C.card = x → Disjoint R R' → Disjoint C C' →
    (T ∩ (R ×ˢ C)).card = s →
    (T ∩ ((R ×ˢ C') ∪ (R' ×ˢ C))).card + 2 * s ≤ 2 * x

theorem prove_claim_8 : claim_8 := by
  intro n x s f T R C R' C' hr hc _ hR hC hdR hdC hs
  have hu : ∀ p ∈ (R ×ˢ C') ∪ (R' ×ˢ C),
      (p.1 ∈ R ∧ p.2 ∉ C) ∨ (p.1 ∉ R ∧ p.2 ∈ C) := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp h
      exact .inl ⟨h₁, Finset.disjoint_left.mp hdC.symm h₂⟩
    · obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp h
      exact .inr ⟨Finset.disjoint_left.mp hdR.symm h₁, h₂⟩
  have h := stCount_bound T R C _ hr hc hu
  rw [hs, hR, hC] at h
  omega

theorem stCount_shortage {ι : Type} (I : Finset ι) (x z used : ι → ℕ)
    (hcap : ∀ i ∈ I, used i + 2 * z i ≤ 2 * x i) :
    ∑ i ∈ I, z i ≤ ∑ i ∈ I, ((2 * x i - 1) - used i) := by
  apply Finset.sum_le_sum
  intro i hi
  have := hcap i hi
  omega

theorem stCount_transversal_bound {n : ℕ} {ι : Type} [Fintype ι]
    (f : Fin n × Fin n → Fin n) (T : Finset (Fin n × Fin n))
    (R : ι → Finset (Fin n)) (U : ι → Finset (Fin n × Fin n))
    (N : ι → Finset (Fin n)) (B : Finset (Fin n))
    (hr : Set.InjOn Prod.fst (T : Set (Fin n × Fin n))) (hc : Set.InjOn Prod.snd (T : Set (Fin n × Fin n))) (hf : Set.InjOn f (T : Set (Fin n × Fin n)))
    (hu : ∀ i p, p ∈ U i → (p.1 ∈ R i ∧ p.2 ∉ R i) ∨ (p.1 ∉ R i ∧ p.2 ∈ R i))
    (hN : ∀ i j, i ≠ j → Disjoint (N i) (N j))
    (hplace : ∀ i p, f p ∈ N i → p ∈ U i)
    (hB : ∀ p, f p ∈ B → p ∈ Finset.univ.biUnion (fun i => R i ×ˢ R i))
    (hcard : ∀ i, (N i).card = 2 * (R i).card - 1) :
    B.card ≤ 2 * (n - T.card) := by
  let V := T.image f
  let F := fun i => T ∩ (R i ×ˢ R i)
  let M := fun i => N i \ V
  let W := (Finset.univ : Finset (Fin n)) \ V
  have hW : W.card = n - T.card := by
    unfold W V
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injOn hf,
        Finset.card_univ, Fintype.card_fin]
  have hdist : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint M := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro a hi hj
    exact Finset.disjoint_left.mp (hN i j hij) (Finset.mem_sdiff.mp hi).1
      (Finset.mem_sdiff.mp hj).1
  have hmiss : Finset.univ.biUnion M ⊆ W := by
    intro a ha
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ha
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hi).2⟩
  have htotal : ∑ i : ι, (F i).card ≤ W.card := by
    calc
      _ ≤ ∑ i : ι, (M i).card := by
        apply Finset.sum_le_sum
        intro i _
        have hsub : (N i ∩ V) ⊆ (T ∩ U i).image f := by
          intro a ha
          obtain ⟨haN, haV⟩ := Finset.mem_inter.mp ha
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp haV
          exact Finset.mem_image.mpr ⟨p, Finset.mem_inter.mpr ⟨hp, hplace i p haN⟩, rfl⟩
        have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
        have hcap := stCount_bound T (R i) (R i) (U i) hr hc (hu i)
        have hstep := Finset.card_sdiff_add_card_inter (N i) V
        rw [hcard] at hstep
        unfold M F
        omega
      _ = (Finset.univ.biUnion M).card := (Finset.card_biUnion hdist).symm
      _ ≤ _ := Finset.card_le_card hmiss
  have hused : B ∩ V ⊆ (Finset.univ.biUnion F).image f := by
    intro a ha
    obtain ⟨haB, haV⟩ := Finset.mem_inter.mp ha
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp haV
    obtain ⟨i, hi, hpF⟩ := Finset.mem_biUnion.mp (hB p haB)
    exact Finset.mem_image.mpr ⟨p, Finset.mem_biUnion.mpr ⟨i, hi,
      Finset.mem_inter.mpr ⟨hp, hpF⟩⟩, rfl⟩
  have huB : (B ∩ V).card ≤ W.card :=
    (((Finset.card_le_card hused).trans Finset.card_image_le).trans
      Finset.card_biUnion_le).trans htotal
  have hleft : B \ V ⊆ W := by
    intro a ha
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp ha).2⟩
  have hb := Finset.card_le_card hleft
  have hh := Finset.card_sdiff_add_card_inter B V
  omega

theorem prove_claim_2 : claim_2 := by
  classical
  refine ⟨10 ^ 240, ?_⟩
  intro n hn
  obtain ⟨hbig, hlog⟩ := stLargeLog hn
  have hnpos : 0 < n := by omega
  let m := n / 9
  let x : Fin m → ℕ := fun i => stSize n ((i : ℕ) + 1)
  let b := ⌊Real.log (n : ℝ) / 20⌋₊
  have hmpos : 0 < m := by dsimp [m]; omega
  have hmle : m ≤ n := Nat.div_le_self _ _
  have hmt : 9 * m ≤ n := by dsimp [m]; omega
  have hxpos (i : Fin m) : 0 < x i := by
    apply (stSize_pos_iff n ((i : ℕ) + 1) (by omega)).2
    have hi := i.isLt
    omega
  have hprefix (i : Fin m) : 4 * (x i * stBlkPref x i) ≤ n := by
    unfold stBlkPref
    simp only [x]
    rw [stPrefixRange (fun j => stSize n (j + 1)) i]
    exact stSize_mul_sum_le n _
  have hlast : 0 < stSize n m := (stSize_pos_iff n m hmpos).2 hmt
  have hsum4 : 4 * (∑ i : Fin m, x i) ≤ n := by
    dsimp [x]
    rw [Fin.sum_univ_eq_sum_range (fun i => stSize n (i + 1))]
    have hi := stSize_mul_sum_le n m
    have h := Nat.le_mul_of_pos_left (∑ i ∈ Finset.range m, stSize n (i + 1)) hlast
    omega
  have hsum : ∑ i : Fin m, x i ≤ n := by omega
  have hlogb : Real.log (n : ℝ) / 21 ≤ (b : ℝ) := (stBGeom hnpos hlog).1
  have hb2 : 2 * b ≤ n := (stBGeom hnpos hlog).2
  let y : Fin (m + 1) → ℕ := Fin.snoc (fun i : Fin m => 2 * x i - 1) b
  have hy : (∑ i, y i) ≤ n := by
    dsimp [y]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hny : ∑ i : Fin m, (2 * x i - 1) ≤ 2 * ∑ i : Fin m, x i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => Nat.sub_le _ _
    omega
  let R := stBlkR n x
  let F := stBlkF n x
  let U := stBlkE n x
  let N : Fin (m + 1) → Finset (Fin n) := stBlkR n y
  let B := N (Fin.last m)
  let E : Fin (m + 1) → Finset (Fin n × Fin n) :=
    Fin.snoc U (Finset.univ.biUnion F)
  have hycard (i : Fin (m + 1)) : (N i).card = y i := stBlkR_card hy i
  have hBcard : B.card = b := by simpa [B, y] using hycard (Fin.last m)
  have hNdisj : ∀ i j, i ≠ j → Disjoint (N i) (N j) := by
    exact fun i j h => stBlkR_disj n y h
  have hBcap : n * b ≤ (Finset.univ.biUnion F).card := by
    rw [Finset.card_biUnion]
    swap
    · exact fun i _ j _ hij => stBlkF_disj n x hij
    simp only [F, stBlkF_card hsum]
    have h0 : ∀ i, m ≤ i → stSize n (i + 1) = 0 := by
      intro i hi
      have hz : ¬ 0 < stSize n (i + 1) := by
        rw [stSize_pos_iff n (i + 1) (by omega)]
        dsimp [m] at hi
        omega
      omega
    have hbigsum := stSize_sq_sum_ge n hbig
    rw [stSqTruncate (stSize n) hmle h0] at hbigsum
    have hb : (b : ℝ) ≤ Real.log (n : ℝ) / 20 := by
      apply Nat.floor_le
      linarith
    have hh : (n : ℝ) * (b : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) / 10 := by
      have hp : 0 ≤ (n : ℝ) := by positivity
      calc
        _ ≤ (n : ℝ) * (Real.log (n : ℝ) / 20) := mul_le_mul_of_nonneg_left hb hp
        _ ≤ _ := by nlinarith
    exact_mod_cast (hh.trans hbigsum)
  have hEdisj : ∀ i j, i ≠ j → Disjoint (E i) (E j) := by
    intro i j hij
    revert hij
    refine Fin.lastCases ?_ (fun ii => ?_) i
    · refine Fin.lastCases ?_ (fun jj => ?_) j
      · simp
      · intro _
        simp only [E, Fin.snoc_last, Fin.snoc_castSucc]
        refine (Finset.disjoint_biUnion_left _ _ _).mpr ?_
        intro k _
        exact (stBlkEF_disj n x jj k).symm
    · refine Fin.lastCases ?_ (fun jj => ?_) j
      · intro _
        simp only [E, Fin.snoc_last, Fin.snoc_castSucc]
        refine (Finset.disjoint_biUnion_right _ _ _).mpr ?_
        intro k _
        exact stBlkEF_disj n x ii k
      · intro h
        simp only [E, Fin.snoc_castSucc]
        exact stBlkE_disj n x (fun heq => h (congrArg Fin.castSucc heq))
  have hEcap : ∀ i, n * (N i).card ≤ (E i).card := by
    intro i
    rw [hycard i]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [y, E] using hBcap
    · simpa [y, E, U] using stBlkE_card hsum j (hxpos j) (hprefix j)
  have htot : Fintype.card (Fin n × Fin n) = n * Fintype.card (Fin n) := by simp
  obtain ⟨f, hf, hplace⟩ := stPack n E N hEdisj hNdisj hEcap htot
  refine ⟨f, hf, ?_⟩
  intro T hT
  have hbound := stCount_transversal_bound f T R U (fun i : Fin m => N i.castSucc) B
    hT.1 hT.2.1 hT.2.2
    (fun i p hp => stBlkE_xor n x i hp)
    (fun i j hij => hNdisj i.castSucc j.castSucc (fun heq => hij (Fin.castSucc_injective _ heq)))
    (by intro i p hp; simpa only [E, Fin.snoc_castSucc] using hplace i.castSucc p hp)
    (by
      intro p hp
      change p ∈ Finset.univ.biUnion F
      simpa only [E, Fin.snoc_last] using hplace (Fin.last m) p hp)
    (by intro i; rw [hycard]; simpa [y, R] using congrArg (fun a : ℕ => 2 * a - 1) (stBlkR_card hsum i).symm)
  rw [hBcard] at hbound
  exact stIntegerEstimate hbound (stTrans_size hT) hlogb

theorem refute_claim_1 : ¬ claim_1 := stRefuteStein prove_claim_2

def claim_9 : Prop :=
  ∀ N₀ : ℕ, ∃ N ≥ N₀, ∃ m : ℕ, ∃ g : Fin N × Fin N → Fin m ⊕ (Fin N × Fin N),
    (∀ c, ((Finset.univ.filter (fun p => g p = c)).card : ℝ) ≤
      (N : ℝ) - Real.log (N : ℝ) / 85) ∧
    ¬ ∃ T : Finset (Fin N × Fin N), T.card = N ∧
      Set.InjOn Prod.fst (T : Set (Fin N × Fin N)) ∧
      Set.InjOn Prod.snd (T : Set (Fin N × Fin N)) ∧
      Set.InjOn g (T : Set (Fin N × Fin N))

theorem stAppend_counts {n N : ℕ} (hn : 1 ≤ n)
    (f : Fin n × Fin n → Fin n) (hf : stEqui f)
    (p : Fin n × Fin n → Fin N × Fin N)
    (g : Fin N × Fin N → Fin n ⊕ (Fin N × Fin N))
    (hold : ∀ a, g (p a) = Sum.inl (f a))
    (hnew : ∀ b, (¬ ∃ a, p a = b) → g b = Sum.inr b)
    (c : Fin n ⊕ (Fin N × Fin N)) :
    (Finset.univ.filter (fun b => g b = c)).card ≤ n := by
  classical
  cases c with
  | inl x =>
    refine (Finset.card_le_card (t := (Finset.univ.filter (fun a => f a = x)).image p)
      ?_).trans (Finset.card_image_le.trans (hf x).le)
    intro b hb
    have he := (Finset.mem_filter.mp hb).2
    by_cases ha : ∃ a, p a = b
    · obtain ⟨a, rfl⟩ := ha
      rw [hold] at he
      exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Sum.inl.inj he⟩, rfl⟩
    · rw [hnew b ha] at he
      contradiction
  | inr x =>
    refine (Finset.card_le_card (t := {x}) ?_).trans ((Finset.card_singleton _).le.trans hn)
    intro b hb
    have he := (Finset.mem_filter.mp hb).2
    by_cases ha : ∃ a, p a = b
    · obtain ⟨a, rfl⟩ := ha
      rw [hold] at he
      contradiction
    · rw [hnew b ha] at he
      exact Finset.mem_singleton.mpr (Sum.inr.inj he)

theorem stAppend_cover {n N : ℕ} (e : Fin n → Fin N) (he : Function.Injective e)
    (T : Finset (Fin N × Fin N))
    (hr : Set.InjOn Prod.fst (T : Set (Fin N × Fin N)))
    (hc : Set.InjOn Prod.snd (T : Set (Fin N × Fin N))) :
    T.card ≤ (Finset.univ.filter (fun a : Fin n × Fin n => (e a.1, e a.2) ∈ T)).card
      + ((N - n) + (N - n)) := by
  classical
  let R := Finset.univ.image e
  let S := Finset.univ.filter (fun a : Fin n × Fin n => (e a.1, e a.2) ∈ T)
  let A := T.filter (fun b => b.1 ∉ R)
  let B := T.filter (fun b => b.2 ∉ R)
  have hR : Rᶜ.card = N - n := by
    simp only [R, Finset.card_compl, Finset.card_image_of_injective _ he,
      Finset.card_univ, Fintype.card_fin]
  have hA : A.card ≤ N - n := by
    rw [← hR]
    apply Finset.card_le_card_of_injOn Prod.fst
    · exact fun b hb => Finset.mem_compl.mpr (Finset.mem_filter.mp hb).2
    · exact hr.mono fun b hb => (Finset.mem_filter.mp hb).1
  have hB : B.card ≤ N - n := by
    rw [← hR]
    apply Finset.card_le_card_of_injOn Prod.snd
    · exact fun b hb => Finset.mem_compl.mpr (Finset.mem_filter.mp hb).2
    · exact hc.mono fun b hb => (Finset.mem_filter.mp hb).1
  have ht : T ⊆ S.image (fun a => (e a.1, e a.2)) ∪ (A ∪ B) := by
    rintro ⟨i,j⟩ h
    by_cases hi : i ∈ R
    · by_cases hj : j ∈ R
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_union.mpr (.inl (Finset.mem_image.mpr
          ⟨(u,v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩))
      · exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr
          (.inr (Finset.mem_filter.mpr ⟨h,hj⟩))))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr
        (.inl (Finset.mem_filter.mpr ⟨h,hi⟩))))
  exact (Finset.card_le_card ht).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le ((Finset.card_union_le _ _).trans
      (Nat.add_le_add hA hB))))

theorem stAppend_bound (h : claim_2) : claim_9 := by
  classical
  obtain ⟨n₀, h₀⟩ := h
  intro N₀
  let n := max N₀ (max n₀ ⌈Real.exp 7300⌉₊)
  have hn : n₀ ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hn' : ⌈Real.exp 7300⌉₊ ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  have hexp : Real.exp 7300 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn')
  have hnpos := lt_of_lt_of_le (Real.exp_pos _) hexp
  have hn1 : 1 ≤ n := by exact_mod_cast hnpos
  have hl : 7300 ≤ Real.log (n : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp
  let d := ⌊Real.log (n : ℝ) / 84⌋₊
  let N := n + d
  have hd : (d : ℝ) ≤ Real.log (n : ℝ) / 84 :=
    Nat.floor_le (by linarith)
  have hd' : Real.log (n : ℝ) / 84 < (d : ℝ) + 1 := Nat.lt_floor_add_one _
  have hN : (N : ℝ) = (n : ℝ) + (d : ℝ) := Nat.cast_add _ _
  have hNpos : (0 : ℝ) < N := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hNle : (N : ℝ) ≤ 2 * (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hnpos]
  have hlN := Real.log_le_log hNpos hNle
  rw [Real.log_mul (by norm_num) hnpos.ne'] at hlN
  have hmult : (n : ℝ) ≤ (N : ℝ) - Real.log (N : ℝ) / 85 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  obtain ⟨f, hf, hbound⟩ := h₀ n hn
  let e : Fin n → Fin N := Fin.castLE (Nat.le_add_right _ _)
  have he : Function.Injective e := Fin.castLE_injective _
  let p : Fin n × Fin n → Fin N × Fin N := fun a => (e a.1, e a.2)
  have hp : Function.Injective p :=
    fun _ _ h => Prod.ext (he (congrArg Prod.fst h)) (he (congrArg Prod.snd h))
  let g : Fin N × Fin N → Fin n ⊕ (Fin N × Fin N) :=
    Function.extend p (fun a => Sum.inl (f a)) Sum.inr
  have hold : ∀ a, g (p a) = Sum.inl (f a) := hp.extend_apply _ _
  have hnew : ∀ b, (¬ ∃ a, p a = b) → g b = Sum.inr b :=
    fun b hb => Function.extend_apply' _ _ b hb
  refine ⟨N, (le_max_left _ _).trans (Nat.le_add_right _ _), n, g, ?_, ?_⟩
  · intro c
    exact le_trans (by exact_mod_cast stAppend_counts hn1 f hf p g hold hnew c) hmult
  · rintro ⟨T, hT, hr, hc, hg⟩
    let S := Finset.univ.filter (fun a => p a ∈ T)
    have hmem : ∀ a ∈ S, p a ∈ T := fun _ ha => (Finset.mem_filter.mp ha).2
    have hS : stTrans f S := by
      refine ⟨?_, ?_, ?_⟩
      · exact fun a ha b hb hab => hp (hr (hmem a ha) (hmem b hb) (congrArg e hab))
      · exact fun a ha b hb hab => hp (hc (hmem a ha) (hmem b hb) (congrArg e hab))
      · intro a ha b hb hab
        apply hp
        apply hg (hmem a ha) (hmem b hb)
        rw [hold, hold, hab]
    have hupper := hbound S hS
    have hlow : T.card ≤ S.card + ((N - n) + (N - n)) := stAppend_cover e he T hr hc
    have hcard : n ≤ S.card + d := by dsimp [N] at hlow hT; omega
    have hreal : (n : ℝ) ≤ (S.card : ℝ) + (d : ℝ) := by exact_mod_cast hcard
    linarith

theorem prove_claim_9 : claim_9 := stAppend_bound prove_claim_2

abbrev stAsymV (k : ℕ) := Fin k × Bool × Fin k × Fin 3
abbrev stAsymE (k : ℕ) := Fin k × Fin k × Fin k × Fin 3 × Fin 3

def stAsymInc {k : ℕ} (v : stAsymV k) (e : stAsymE k) : Prop :=
  v.1 = e.1 ∧ v.2.2.1 = (if v.2.1 then e.2.1 else e.2.2.1) ∧
  v.2.2.2 ≠ (if v.2.1 then e.2.2.2.1 else e.2.2.2.2)

theorem stAsymTri : ∀ a : Fin 3, (∑ b : Fin 3, if b = a then 0 else 1 : ℕ) = 2 := by decide
theorem stAsymTri2 : ∀ a : Fin 3, (∑ b : Fin 3, if a = b then 0 else 1 : ℕ) = 2 := by decide
theorem stAsymTri3 : ∀ a : Fin 3, (∑ b : Fin 3, ∑ _c : Fin 3, if a = b then 0 else 1 : ℕ) = 6 := by decide
theorem stAsymUniform {k : ℕ} (e : stAsymE k) :
    ∑ v : stAsymV k, @ite ℕ (stAsymInc v e) (Classical.propDecidable _) 1 0 = 4 := by
  classical
  rcases e with ⟨x,y,z,a,b⟩
  simp [Fintype.sum_prod_type, stAsymInc, ite_and, stAsymTri]

theorem stAsymRegular {k : ℕ} (v : stAsymV k) :
    ∑ e : stAsymE k, @ite ℕ (stAsymInc v e) (Classical.propDecidable _) 1 0 = 6*k := by
  classical
  rcases v with ⟨x,y,z,a⟩
  cases y <;> simp [Fintype.sum_prod_type, stAsymInc, ite_and, stAsymTri2, stAsymTri3] <;> ring

theorem stAsymOther : ∀ a b : Fin 3, ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by decide

theorem stAsymSimple {k : ℕ} (e f : stAsymE k)
    (h : ∀ v, stAsymInc v e ↔ stAsymInc v f) : e = f := by
  rcases e with ⟨x,y,z,a,b⟩
  rcases f with ⟨x',y',z',a',b'⟩
  obtain ⟨c,hc,_⟩ := stAsymOther a a
  obtain ⟨d,hd,_⟩ := stAsymOther b b
  have ea := (h (x,true,y,c)).mp (by simp [stAsymInc,hc])
  have eb := (h (x,false,z,d)).mp (by simp [stAsymInc,hd])
  simp [stAsymInc] at ea eb
  have ha : a = a' := by
    by_contra ha
    have t := (h (x,true,y,a')).mp (by simp [stAsymInc, Ne.symm ha])
    simp [stAsymInc] at t
  have hb : b = b' := by
    by_contra hb
    have t := (h (x,false,z,b')).mp (by simp [stAsymInc, Ne.symm hb])
    simp [stAsymInc] at t
  simp [ea.1, ea.2.1, eb.2.1, ha, hb]

theorem stAsymBound {k : ℕ} (M : Finset (stAsymE k))
    (h : ∀ e ∈ M, ∀ f ∈ M, ∀ v, stAsymInc v e → stAsymInc v f → e = f) :
    M.card ≤ k*k := by
  classical
  let g : stAsymE k → Fin k × Fin k := fun e => (e.1, e.2.1)
  have hi : Set.InjOn g (M : Set (stAsymE k)) := by
    rintro ⟨x,y,z,a,b⟩ he ⟨x',y',z',a',b'⟩ hf heq
    simp [g] at heq
    obtain ⟨c,hc,hc'⟩ := stAsymOther a a'
    exact h _ he _ hf (x,true,y,c) (by simp [stAsymInc, hc]) (by simp [stAsymInc, heq.1, heq.2, hc'])
  rw [← Finset.card_image_of_injOn hi]
  simpa using Finset.card_le_univ (M.image g)
noncomputable def stAsymNum {X : Type} [Fintype X] (P : X → Prop) : ℕ :=
  ∑ x : X, @ite ℕ (P x) (Classical.propDecidable _) 1 0

def stAsymMatch {V E : Type} (R : V → E → Prop) (M : Finset E) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, ∀ v, R v e → R v f → e = f

def stAsymReg {V E : Type} [Fintype V] [Fintype E]
    (R : V → E → Prop) (r d : ℕ) : Prop :=
  (∀ e f, (∀ v, R v e ↔ R v f) → e = f) ∧
  (∀ e, stAsymNum (fun v => R v e) = r) ∧
  (∀ v, stAsymNum (R v) = d)

def claim_10 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ r : ℕ, 0 < r → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (V E : Type) [Fintype V] [Fintype E] (d : ℕ) (R : V → E → Prop),
      N ≤ Fintype.card V → N ≤ d → stAsymReg R r d →
      (∀ u v, u ≠ v → (stAsymNum (fun e => R u e ∧ R v e) : ℝ) ≤ δ * Fintype.card V) →
      ∃ M : Finset E, stAsymMatch R M ∧ (1-ε) * Fintype.card V / r ≤ (M.card : ℝ)

theorem refute_claim_10 : ¬ claim_10 := by
  intro h
  obtain ⟨δ,hδ,N,hN⟩ := h (1/4) (by norm_num) 4 (by norm_num)
  obtain ⟨k,hk⟩ := exists_nat_gt ((N:ℝ) + 1/δ)
  have hk0 : 0 < (k:ℝ) := lt_of_le_of_lt (by positivity) hk
  have hnk : N ≤ k := by
    exact_mod_cast (show (N:ℝ) ≤ (k:ℝ) by linarith [one_div_pos.mpr hδ])
  have hk1 : 1 ≤ k := by exact_mod_cast (show 0 < (k:ℝ) from hk0)
  have hc : Fintype.card (stAsymV k) = 6*k*k := by
    simp [stAsymV, Fintype.card_prod]
    ring
  have hn : N ≤ Fintype.card (stAsymV k) := by
    rw [hc]
    exact (show N ≤ 6*k by omega).trans (Nat.le_mul_of_pos_right _ hk1)
  have hd : 1 ≤ δ * (k:ℝ) := by
    have h' : 1/δ < (k:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
    linarith [(div_lt_iff₀ hδ).mp h']
  have hcodeg : ∀ u v : stAsymV k, u ≠ v →
      (stAsymNum (fun e => stAsymInc u e ∧ stAsymInc v e) : ℝ) ≤ δ * Fintype.card (stAsymV k) := by
    intro u v _
    have hle : stAsymNum (fun e => stAsymInc u e ∧ stAsymInc v e) ≤ 6*k := by
      rw [← stAsymRegular u]
      apply Finset.sum_le_sum
      intro e _
      split <;> split <;> first | omega | tauto
    rw [hc]
    refine (Nat.cast_le.mpr hle).trans ?_
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hd (show (0:ℝ) ≤ 6*k by positivity)]
  obtain ⟨M,hM,hcard⟩ := hN (stAsymV k) (stAsymE k) (6*k) stAsymInc hn (by omega)
    ⟨stAsymSimple, stAsymUniform, stAsymRegular⟩ hcodeg
  rw [hc] at hcard
  have hb : (M.card : ℝ) ≤ ((k*k : ℕ):ℝ) := Nat.cast_le.mpr (stAsymBound M hM)
  push_cast at hcard hb
  nlinarith [mul_pos hk0 hk0]

def stAsymLine {n : ℕ} (f : Fin n × Fin n → Fin n) (δ : ℝ) : Prop :=
  ∀ i a : Fin n,
    ((Finset.univ.filter (fun j : Fin n => f (i,j) = a)).card : ℝ) ≤ δ*n ∧
    ((Finset.univ.filter (fun j : Fin n => f (j,i) = a)).card : ℝ) ≤ δ*n

def claim_11 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ f : Fin n × Fin n → Fin n, (∀ a, (Finset.univ.filter (fun x => f x = a)).card = n) →
      stAsymLine f δ →
      ∃ T : Finset (Fin n × Fin n), Set.InjOn Prod.fst (T : Set (Fin n × Fin n)) ∧
        Set.InjOn Prod.snd (T : Set (Fin n × Fin n)) ∧ Set.InjOn f (T : Set (Fin n × Fin n)) ∧
        (1-ε) * n ≤ (T.card : ℝ)

def stAsymGood {n : ℕ} (f : Fin n × Fin n → ℕ) (ε : ℝ) : Prop :=
  (∀ a : ℕ, ((Finset.univ.filter (fun p => f p = a)).card : ℝ) ≤ (1-ε) * n) ∧
  (∀ i, Function.Injective (fun j => f (i,j))) ∧
  (∀ j, Function.Injective (fun i => f (i,j)))

def stAsymFull {n : ℕ} (f : Fin n × Fin n → ℕ) (T : Finset (Fin n × Fin n)) : Prop :=
  T.card = n ∧ Set.InjOn Prod.fst (T : Set (Fin n × Fin n)) ∧
  Set.InjOn Prod.snd (T : Set (Fin n × Fin n)) ∧ Set.InjOn f (T : Set (Fin n × Fin n))

def claim_12 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ f : Fin n × Fin n → ℕ, stAsymGood f ε → ∃ T, stAsymFull f T

def claim_13 : Prop :=
  ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ f : Fin n × Fin n → ℕ, stAsymGood f ε →
    ∃ D : Finset (Finset (Fin n × Fin n)), (∀ T ∈ D, stAsymFull f T) ∧
      (∀ T ∈ D, ∀ U ∈ D, T ≠ U → Disjoint T U) ∧ (1-η) * n ≤ (D.card : ℝ)

theorem stAsymStrongImp (h : claim_13) : claim_12 := by
  intro ε hε
  obtain ⟨N,hN⟩ := h ε (1/2) hε (by norm_num)
  refine ⟨N+1, ?_⟩
  intro n hn f hf
  obtain ⟨D,hD,_,hcard⟩ := hN n (by omega) f hf
  have hpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hne : 0 < D.card := by exact_mod_cast (show (0:ℝ) < (D.card:ℝ) by linarith)
  obtain ⟨T,hT⟩ := Finset.card_pos.mp hne
  exact ⟨T,hD T hT⟩

def grSort {n : ℕ} (x y : Fin n) : Fin n × Fin n :=
  if x < y then (x,y) else (y,x)

def grFew {n : ℕ} {C : Type} (c : Fin n × Fin n → C) : Prop :=
  ∀ a : C, (∃ x y : Fin n, x < y ∧ c (x,y) = a) →
    2 * Nat.card {e : Fin n × Fin n // e.1 < e.2 ∧ c e = a} + 2 ≤ n

def grPath {n : ℕ} {C : Type} (c : Fin n × Fin n → C) (k : ℕ) : Prop :=
  ∃ p : Fin (k+1) → Fin n, Function.Injective p ∧
    ∃ a : C, ∀ i j : Fin (k+1), i.val + 1 = j.val → c (grSort (p i) (p j)) = a

def claim_14 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (C : Type) (c : Fin n × Fin n → C),
    grFew c → grPath c (n-1)

theorem grFewId (n : ℕ) (hn : 4 ≤ n) : grFew (id : Fin n × Fin n → Fin n × Fin n) := by
  intro a _
  let T := {e : Fin n × Fin n // e.1 < e.2 ∧ id e = a}
  have h : Nat.card T ≤ Nat.card (Fin 1) :=
    Nat.card_le_card_of_injective (fun _ : T => (0 : Fin 1))
      (fun x y _ => Subtype.ext (x.2.2.trans y.2.2.symm))
  rw [Nat.card_fin] at h
  change 2 * Nat.card T + 2 ≤ n
  omega

theorem grShortId (n k : ℕ) (h : grPath (id : Fin n × Fin n → Fin n × Fin n) k) :
    k ≤ 1 := by
  obtain ⟨p, hp, a, e⟩ := h
  by_contra hk
  let i : Fin (k+1) := ⟨0,by omega⟩
  let j : Fin (k+1) := ⟨1,by omega⟩
  let l : Fin (k+1) := ⟨2,by omega⟩
  have he : grSort (p i) (p j) = grSort (p j) (p l) :=
    (e i j rfl).trans (e j l rfl).symm
  have h1 : p i ≠ p j := fun u => absurd (congrArg Fin.val (hp u)) (show (0 : ℕ) ≠ 1 by decide)
  have h2 : p i ≠ p l := fun u => absurd (congrArg Fin.val (hp u)) (show (0 : ℕ) ≠ 2 by decide)
  unfold grSort at he
  split at he <;> split at he <;> simp [h1, h2] at he

theorem refute_claim_14 : ¬ claim_14 := by
  intro h
  have hw := grShortId 4 (4-1) (h 4 (by decide) _ id (grFewId 4 (by decide)))
  omega

def claim_15 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ (C : Type) (c : Fin n × Fin n → C),
    grFew c ∧ ∀ k : ℕ, grPath c k → (k : ℝ) ≤ (n : ℝ) - Real.log (n : ℝ) / 42

theorem prove_claim_15 : claim_15 := by
  refine ⟨4,fun n hn => ⟨Fin n × Fin n, id, grFewId n hn, ?_⟩⟩
  intro k hk
  have a : (k : ℝ) ≤ 1 := by exact_mod_cast grShortId n k hk
  have b : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have c := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) by linarith)
  linarith

def claim_16 : Prop :=
  ∀ (L R C : Type) [Finite L] [Finite R] [Finite C] (G : L → R → Prop)
    (c : L × R → C) (d : ℕ),
    (∀ x, Nat.card {y // G x y} ≤ d) →
    (∀ y, Nat.card {x // G x y} ≤ d) →
    (∀ a, d + 1 < Nat.card {e : L × R // G e.1 e.2 ∧ c e = a}) →
    ∃ m : C → L × R, Function.Injective (fun a => (m a).1) ∧
      Function.Injective (fun a => (m a).2) ∧ ∀ a, G (m a).1 (m a).2 ∧ c (m a) = a

abbrev grV := Fin 6 × Fin 4

def grG (x y : grV) : Prop := x.1 = y.1 ∧ (x.2 = 0 ∨ y.2 = 0)

def grC (e : grV × grV) : Option (Fin 6) :=
  if e.1.2 = 0 ∧ e.2.2 = 0 then none else some e.1.1

def grFan (a : Option (Fin 6)) (i : Fin 6) : grV × grV :=
  match a with
  | none => ((i,0),(i,0))
  | some b =>
    if hi : i.val < 3 then ((b,⟨i.val+1,by omega⟩),(b,0))
    else ((b,0),(b,⟨i.val-2,by omega⟩))

theorem grMany : ∀ a, 4 + 1 < Nat.card {e : grV × grV // grG e.1 e.2 ∧ grC e = a} := by
  have h : ∀ a i, grG (grFan a i).1 (grFan a i).2 ∧ grC (grFan a i) = a := by
    unfold grG
    decide
  have h' : ∀ a i j, grFan a i = grFan a j → i = j := by decide
  intro a
  let T := {e : grV × grV // grG e.1 e.2 ∧ grC e = a}
  let f : Fin 6 → T := fun i => ⟨grFan a i,h a i⟩
  have q := Nat.card_le_card_of_injective f
    (fun i j he => h' a i j (congrArg Subtype.val he))
  rw [Nat.card_fin] at q
  change 4 + 1 < Nat.card T
  omega

theorem refute_claim_16 : ¬ claim_16 := by
  intro h
  have hl : ∀ x, Nat.card {y // grG x y} ≤ 4 := by
    intro x
    rw [← Nat.card_fin 4]
    exact Nat.card_le_card_of_injective (fun y : {y // grG x y} => y.val.2)
      (fun a b he => Subtype.ext (Prod.ext (a.2.1.symm.trans b.2.1) he))
  have hr : ∀ y, Nat.card {x // grG x y} ≤ 4 := by
    intro y
    rw [← Nat.card_fin 4]
    exact Nat.card_le_card_of_injective (fun x : {x // grG x y} => x.val.2)
      (fun a b he => Subtype.ext (Prod.ext (a.2.1.trans b.2.1.symm) he))
  obtain ⟨m, ml, mr, hm⟩ := h grV grV (Option (Fin 6)) grG grC 4 hl hr grMany
  obtain ⟨⟨h0,_⟩, hc⟩ := hm none
  have hz : (m none).1.2 = 0 ∧ (m none).2.2 = 0 := by
    unfold grC at hc
    split at hc
    · assumption
    · contradiction
  let b := (m none).1.1
  obtain ⟨⟨he,hd⟩,hh⟩ := hm (some b)
  have hu : (m (some b)).1.1 = b := by
    unfold grC at hh
    split at hh
    · contradiction
    · exact Option.some.inj hh
  rcases hd with d | d
  · have hx : (m (some b)).1 = (m none).1 := Prod.ext hu (d.trans hz.1.symm)
    have : some b = none := ml hx
    contradiction
  · have hy : (m (some b)).2 = (m none).2 :=
      Prod.ext (he.symm.trans (hu.trans h0)) (d.trans hz.2.symm)
    have : some b = none := mr hy
    contradiction

def grTrans {n : ℕ} {C : Type} (S : Fin n × Fin n → C)
    (T : Finset (Fin n × Fin n)) : Prop :=
  Set.InjOn Prod.fst (T : Set (Fin n × Fin n)) ∧ Set.InjOn Prod.snd (T : Set (Fin n × Fin n)) ∧ Set.InjOn S (T : Set (Fin n × Fin n))

def grMatch {n : ℕ} {C : Type} (S : Fin n × Fin n → C)
    (M : Finset (Fin n × Fin n)) : Prop :=
  ∀ e ∈ M, ∀ e' ∈ M, e ≠ e' → e.1 ≠ e'.1 ∧ e.2 ≠ e'.2 ∧ S e ≠ S e'

def claim_17 : Prop :=
  ∀ (n : ℕ) (C : Type) (S : Fin n × Fin n → C) T, grTrans S T ↔ grMatch S T

theorem prove_claim_17 : claim_17 := by
  intro n C S T
  constructor
  · intro h e he e' he' hn
    exact ⟨fun q => hn (h.1 he he' q), fun q => hn (h.2.1 he he' q),
      fun q => hn (h.2.2 he he' q)⟩
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro e he e' he' hq
      exact Classical.byContradiction (fun hn => (h e he e' he' hn).1 hq)
    · intro e he e' he' hq
      exact Classical.byContradiction (fun hn => (h e he e' he' hn).2.1 hq)
    · intro e he e' he' hq
      exact Classical.byContradiction (fun hn => (h e he e' he' hn).2.2 hq)

def grDegTwo {n : ℕ} {C : Type} (S : Fin n × Fin n → C)
    (E : Finset (Fin n × Fin n)) : Prop :=
  (∀ e ∈ E, e.1 < e.2) ∧ Set.InjOn S (E : Set (Fin n × Fin n)) ∧
    ∀ i, (E.filter (fun e => e.1 = i ∨ e.2 = i)).card ≤ 2

def claim_18 : Prop :=
  ∀ (n : ℕ) (C : Type) (S : Fin n × Fin n → C),
    (∀ i j, S (i,j) = S (j,i)) →
    ∀ E : Finset (Fin n × Fin n), grDegTwo S E ↔
      ∃ T : Finset (Fin n × Fin n), grTrans S T ∧
        T.image (fun e => grSort e.1 e.2) = E

theorem refute_claim_18 : ¬ claim_18 := by
  intro h
  let S := fun _ : Fin 1 × Fin 1 => (0 : ℕ)
  let T : Finset (Fin 1 × Fin 1) := {(0,0)}
  have ht : grTrans S T := by
    refine ⟨?_,?_,?_⟩ <;> intro e he e' he' _ <;> exact Subsingleton.elim _ _
  have hx := (h 1 ℕ S (fun _ _ => rfl) T).mpr
    ⟨T, ht, by simp [T, grSort]⟩
  exact (lt_irrefl (0 : Fin 1)) (hx.1 (0,0) (by simp [T]))

def grDeleted (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun e => e.1 ≠ e.2 ∧ (e.1.val + 1) % n ≠ e.2.val)

def claim_19 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 2 < n ∧
    (∀ x, ((grDeleted n).filter (fun e => e.1 = x)).card = n - 2) ∧
    (∀ y, ((grDeleted n).filter (fun e => e.2 = y)).card = n - 2) ∧
    ∃ c : Fin n × Fin n → Fin (n-2),
      (∀ a, ((grDeleted n).filter (fun e => c e = a)).card = n) ∧
      ∀ M ⊆ grDeleted n, grMatch c M →
        (M.card : ℝ) < (n : ℝ) - Real.log (n : ℝ) / 42

end Audit.A2924
