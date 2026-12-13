import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Setoid.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option autoImplicit false

namespace Audit.A3370

open scoped BigOperators

noncomputable instance auditSetoidFintype (A : Type*) [Fintype A] : Fintype (Setoid A) := by
  classical
  exact Fintype.ofInjective (fun r : Setoid A => r.r) (by
    intro a b h
    exact Setoid.ext (fun x y => (congrFun (congrFun h x) y).to_iff))

noncomputable instance auditSetoidDecidableEq (A : Type*) : DecidableEq (Setoid A) := Classical.decEq _

noncomputable def blocks {A : Type*} [Fintype A] [DecidableEq A]
    (r : Setoid A) : Finset (Finset A) := by
  classical
  exact Finset.univ.image (fun a => Finset.univ.filter (fun b => r.r a b))

noncomputable def numClasses {A : Type*} [Fintype A] [DecidableEq A]
    (r : Setoid A) : ℕ := (blocks r).card

def isCoarser {A : Type*} (r1 r2 : Setoid A) : Prop :=
  ∀ a b, r2.r a b → r1.r a b

noncomputable def numSubClasses {A : Type*} [Fintype A] [DecidableEq A]
    (B : Finset A) (r : Setoid A) : ℕ := by
  classical
  exact ((blocks r).filter (fun C => C ⊆ B)).card

noncomputable def omegaExact {A G : Type*} [Fintype A] [Fintype G]
    (r : Setoid A) : Finset (A → G) := by
  classical
  exact Finset.univ.filter (fun w => ∀ a b, w a = w b ↔ r.r a b)

noncomputable def omegaLe {A G : Type*} [Fintype A] [Fintype G]
    (r : Setoid A) : Finset (A → G) := by
  classical
  exact Finset.univ.filter (fun w => ∀ a b, r.r a b → w a = w b)

def claim_1 : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (f : ℝ → ℝ), ConvexOn ℝ (Set.Icc 0 1) f →
  (∀ (x : Fin k → ℝ), (∀ j, 0 ≤ x j) → (∑ j, x j) = 1 →
    (∑ j, f (x j)) ≤ ((k : ℝ) - 1) * f 0 + f 1) ∧
  (∃ (j : Fin k) (x : Fin k → ℝ),
    (∀ i, x i = if i = j then 1 else 0) ∧ (∀ i, 0 ≤ x i) ∧
    (∑ i, x i) = 1 ∧ (∑ i, f (x i)) = ((k : ℝ) - 1) * f 0 + f 1)

def claim_2 : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (F : ℝ → ℝ),
  (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < F t) →
  ConvexOn ℝ (Set.Icc 0 1) (fun t => Real.log (F t)) →
  (∀ (x : Fin k → ℝ), (∀ j, 0 ≤ x j) → (∑ j, x j) = 1 →
    (∏ j, F (x j)) ≤ F 0 ^ (k - 1) * F 1) ∧
  (∃ (j : Fin k) (x : Fin k → ℝ),
    (∀ i, x i = if i = j then 1 else 0) ∧ (∀ i, 0 ≤ x i) ∧
    (∑ i, x i) = 1 ∧ (∏ i, F (x i)) = F 0 ^ (k - 1) * F 1)

noncomputable def claim_3 : Prop := by
  classical
  exact   ∀ (A G : Type) [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype G] [Nonempty G] [DecidableEq G],
  ∀ (r : Setoid A) (f : (A → G) → ℂ),
  (∑ w ∈ omegaExact r, f w) =
    ∑ r1 ∈ Finset.univ.filter (fun r1 => isCoarser r1 r),
      (-1 : ℂ) ^ (numClasses r - numClasses r1) *
      (∏ B ∈ blocks r1, ((numSubClasses B r - 1).factorial : ℂ)) *
      ∑ w ∈ omegaLe r1, f w

noncomputable def stirling2 (n k : ℕ) : ℕ := Nat.stirlingSecond n k

noncomputable def F_poly (n : ℕ) (τ : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, ((k - 1).factorial : ℝ) * (stirling2 n k : ℝ) *
    (-1 : ℝ) ^ (n - k) * τ ^ k

noncomputable def seriesTerm (n : ℕ) (τ : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n + k + 1) *
    (τ ^ (k + 1) * ((k + 1 : ℝ) ^ (n - 1)) / (1 - τ) ^ (k + 1))

def claim_4 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (τ : ℝ), 0 ≤ τ → τ < 1 / 2 →
    Summable (seriesTerm n τ) ∧ (∑' k, seriesTerm n τ k) = F_poly n τ

def claim_5 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (τ : ℝ), 0 ≤ τ → τ < 1 / 2 →
    (τ / (1 - τ) ≤ Real.exp (1 - (n : ℝ)) → |F_poly n τ| ≤ τ / (1 - τ)) ∧
    (Real.exp (1 - (n : ℝ)) < τ / (1 - τ) →
      |F_poly n τ| ≤ Real.exp (((n : ℝ) - 1) *
        (Real.log ((n : ℝ) - 1) - Real.log (Real.log ((1 - τ) / τ)) - 1)))

noncomputable def claim_6 : Prop := by
  classical
  exact ∀ (n N : ℕ) [NeZero N], 1 ≤ n → 1 ≤ N →
    ∀ (τ : ℝ), 0 < τ → τ < 1 / 2 →
    ∀ (f : (Fin (2 * n) → ZMod N) → ℂ),
    (∑ r : Setoid (Fin (2 * n)), (τ : ℂ) ^ numClasses r *
      (∑ w ∈ omegaExact r, f w)) =
    ∑ r : Setoid (Fin (2 * n)), (∑ w ∈ omegaLe r, f w) *
      ∏ B ∈ blocks r, (F_poly B.card τ : ℂ)

noncomputable def dft (N : ℕ) [NeZero N] (f : ZMod N → ℂ) (k : ZMod N) : ℂ :=
  ∑ t, f t * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
    (k.val : ℂ) * (t.val : ℂ) / (N : ℂ))

noncomputable def H0_mat (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N)) :
    Matrix T T ℂ := fun t s =>
  if t = s then 0 else -∑ w ∈ Ω, Complex.exp
    (2 * (Real.pi : ℂ) * Complex.I * (w.val : ℂ) *
      ((t.val.val : ℂ) - (s.val.val : ℂ)) / (N : ℂ))

noncomputable def E_bernoulli (N : ℕ) [NeZero N] (τ : ℝ)
    (X : Finset (ZMod N) → ℂ) : ℂ :=
  ∑ Ω : Finset (ZMod N),
    ((τ ^ Ω.card * (1 - τ) ^ (N - Ω.card) : ℝ) : ℂ) * X Ω

noncomputable def nextIndex (n : ℕ) (j : Fin (2 * n)) : Fin (2 * n) :=
  ⟨(j.val + 1) % (2 * n), Nat.mod_lt _ (by have := j.isLt; omega)⟩

noncomputable def validTuples (N : ℕ) [NeZero N] (T : Finset (ZMod N))
    (n : ℕ) (r : Setoid (Fin (2 * n))) : Finset (Fin (2 * n) → ZMod N) := by
  classical
  exact Finset.univ.filter (fun t => (∀ j, t j ∈ T ∧ t j ≠ t (nextIndex n j)) ∧
    ∀ B ∈ blocks r, (∑ j ∈ B, (t j - t (nextIndex n j))) = 0)

noncomputable def claim_7 : Prop := by
  classical
  exact ∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ (n : ℕ), 1 ≤ n →
    ∀ (τ : ℝ), 0 < τ → τ < 1 / 2 → ∀ T : Finset (ZMod N), T.Nonempty →
    E_bernoulli N τ (fun Ω => ((H0_mat N T Ω) ^ (2 * n)).trace) =
    ∑ r : Setoid (Fin (2 * n)), ∑ _t ∈ validTuples N T n r,
      (N : ℂ) ^ numClasses r * ∏ B ∈ blocks r, (F_poly B.card τ : ℂ)

noncomputable def P_no_singletons (n k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun r : Setoid (Fin n) =>
    numClasses r = k ∧ ∀ B ∈ blocks r, 2 ≤ B.card)).card

def claim_8 : Prop :=
  ∀ (n k : ℕ), 1 ≤ k → 2 * k ≤ n → ∀ (L : ℝ),
  (1 + Real.sqrt 5) / 2 ≤ L →
  (P_no_singletons n k : ℝ) ≤ L ^ n *
    ∏ j ∈ Finset.range k, ((n - 1 - 2 * j : ℕ) : ℝ)

noncomputable def G_u (u : ℝ) (m : ℕ) : ℝ :=
  if Real.log u ≤ 1 - (m : ℝ) then u else
    Real.exp (((m : ℝ) - 1) *
      (Real.log ((m : ℝ) - 1) - Real.log (Real.log (1 / u)) - 1))

noncomputable def f_conv (N T_card n : ℕ) (τ : ℝ) (k : ℕ) : ℝ :=
  (N : ℝ) ^ k * (T_card : ℝ) ^ (2 * n - k) *
    (∏ j ∈ Finset.range k, ((2 * n - 1 - 2 * j : ℕ) : ℝ)) *
    G_u (τ / (1 - τ)) 2 ^ (k - 1) * G_u (τ / (1 - τ)) (2 * n - 2 * k + 2)

def claim_9 : Prop :=
  ∀ (N T_card n k : ℕ) (τ : ℝ), 1 ≤ T_card → T_card ≤ N →
  2 ≤ n → 1 ≤ k → k ≤ n - 1 → 0 < τ → τ < 1 / 2 →
  f_conv N T_card n τ k - f_conv N T_card n τ (k - 1) ≤
    f_conv N T_card n τ (k + 1) - f_conv N T_card n τ k

noncomputable def c_tau (τ : ℝ) : ℝ := Real.exp 1 * Real.log ((1 - τ) / τ)

noncomputable def a_n (N T_card n : ℕ) (τ : ℝ) : ℝ :=
  ((2 * n - 1 : ℕ) : ℝ) ^ (2 * n) / c_tau τ ^ (2 * n - 1) *
    (N : ℝ) * (T_card : ℝ) ^ (2 * n)

noncomputable def b_n (N T_card n : ℕ) (τ : ℝ) : ℝ :=
  ((2 * n).factorial : ℝ) / ((n.factorial : ℝ) * 2 ^ n) *
    (τ / (1 - τ)) ^ n * (N : ℝ) ^ n * (T_card : ℝ) ^ (n + 1)

noncomputable def gamma_sq (τ : ℝ) : ℝ :=
  2 * ((1 + Real.sqrt 5) / 2) ^ 2 / (1 - τ)

def eq_goodE (N T_card n : ℕ) (τ α : ℝ) : Prop :=
  ∃ αM : ℝ, 0 < αM ∧ αM ≤ α ∧
    (T_card : ℝ) ≤ αM ^ 2 / gamma_sq τ * (τ * (N : ℝ) / (n : ℝ)) ∧
    αM ^ 2 / gamma_sq τ * (τ * (N : ℝ) / (n : ℝ)) < (T_card : ℝ) + 1

def eq_n_small (N T_card n : ℕ) (τ : ℝ) : Prop :=
  a_n N T_card n τ ≤ 2 ^ (n + 1) * Real.exp (-(n : ℝ)) * (n : ℝ) ^ n *
    (τ / (1 - τ)) ^ n * (N : ℝ) ^ n * (T_card : ℝ) ^ n

noncomputable def frobeniusNorm (N : ℕ) [NeZero N] (T : Finset (ZMod N))
    (M : Matrix T T ℂ) : ℝ := Real.sqrt (∑ i, ∑ j, ‖M i j‖ ^ 2)

noncomputable def tailProbability (N : ℕ) [NeZero N] (T : Finset (ZMod N))
    (n : ℕ) (τ α : ℝ) : ℝ := by
  classical
  exact (E_bernoulli N τ (fun Ω =>
    if α ^ n * (τ * (N : ℝ)) ^ n ≤ frobeniusNorm N T (H0_mat N T Ω ^ n)
    then 1 else 0)).re

noncomputable def claim_10 : Prop :=
  ∀ (N : ℕ) [NeZero N], 1 ≤ N → ∀ (T : Finset (ZMod N)), T.Nonempty →
  ∀ (n : ℕ) (τ α : ℝ), 0 < τ → τ ≤ 44 / 100 → 0 < α → α < 1 →
  4 ≤ n → eq_goodE N T.card n τ α →
  eq_n_small N T.card n τ ∧
    tailProbability N T n τ α ≤ 2 * (α ^ 2 / gamma_sq τ) * Real.exp (-(n : ℝ)) *
      (τ * (N : ℝ))

noncomputable def supp {N : ℕ} [NeZero N] (f : ZMod N → ℂ) : Finset (ZMod N) := by
  classical
  exact Finset.univ.filter (fun t => f t ≠ 0)

noncomputable def sgn_vec {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (t : ZMod N) : ℂ :=
  by
    classical
    exact if f t = 0 then 0 else f t / (‖f t‖ : ℂ)

noncomputable def l1_norm {N : ℕ} [NeZero N] (f : ZMod N → ℂ) : ℝ := ∑ t, ‖f t‖

def isUniqueL1Minimizer (N : ℕ) [NeZero N] (Ω : Finset (ZMod N))
    (f : ZMod N → ℂ) : Prop :=
  ∀ g : ZMod N → ℂ, (∀ k ∈ Ω, dft N g k = dft N f k) →
    l1_norm f ≤ l1_norm g ∧ (l1_norm g = l1_norm f → g = f)

def hasDualCert (N : ℕ) [NeZero N] (Ω : Finset (ZMod N))
    (f : ZMod N → ℂ) : Prop :=
  ∃ P : ZMod N → ℂ, (∀ k, k ∉ Ω → dft N P k = 0) ∧
    (∀ t ∈ supp f, P t = sgn_vec f t) ∧ (∀ t, t ∉ supp f → ‖P t‖ < 1)

noncomputable def restrictedDFT (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N))
    (f : T → ℂ) : Ω → ℂ := by
  classical
  exact fun k => dft N (fun t => if h : t ∈ T then f ⟨t, h⟩ else 0) k

def claim_11 : Prop :=
  ∀ (N : ℕ) [NeZero N], 1 ≤ N → ∀ (Ω : Finset (ZMod N)) (f : ZMod N → ℂ),
    (hasDualCert N Ω f → Function.Injective (restrictedDFT N (supp f) Ω) →
      isUniqueL1Minimizer N Ω f) ∧
    (isUniqueL1Minimizer N Ω f → hasDualCert N Ω f)

noncomputable def claim_12 : Prop :=
  ∀ (N : ℕ) [NeZero N], 1 ≤ N → ∀ (T : Finset (ZMod N)) (n : ℕ), 1 ≤ n →
  ∀ (τ : ℝ), 0 < τ → τ < 1 →
    (E_bernoulli N τ (fun Ω => ((H0_mat N T Ω) ^ (2 * n)).trace)).re ≤
      (n : ℝ) * ((1 + Real.sqrt 5) / 2) ^ (2 * n) * max (a_n N T.card n τ) (b_n N T.card n τ)

theorem simplex_coordinate {k : ℕ} (x : Fin k → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hs : (∑ j, x j) = 1) (j : Fin k) : x j ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact hx j
  · rw [← hs]
    exact Finset.single_le_sum (fun i _ => hx i) (Finset.mem_univ j)

theorem prove_claim_1 : claim_1 := by
  intro k hk f hf
  constructor
  · intro x hx hs
    have hpoint (j : Fin k) : f (x j) ≤ (1 - x j) * f 0 + x j * f 1 := by
      have hj := simplex_coordinate x hx hs j
      have h := hf.2 (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)
        (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)
        (sub_nonneg.mpr hj.2) hj.1 (by ring : (1 - x j) + x j = 1)
      simpa using h
    calc
      (∑ j, f (x j)) ≤ ∑ j, ((1 - x j) * f 0 + x j * f 1) :=
        Finset.sum_le_sum (fun j _ => hpoint j)
      _ = ((k : ℝ) - 1) * f 0 + f 1 := by
        simp [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, hs]
  · cases k with
    | zero => omega
    | succ m =>
      refine ⟨0, (fun i => if i = 0 then 1 else 0), (fun _ => rfl), ?_, ?_, ?_⟩
      · intro i
        dsimp
        split <;> norm_num
      · simp
      · simp [Fin.sum_univ_succ]
        ring

theorem prove_claim_2 : claim_2 := by
  intro k hk F hF hlog
  have h0 : 0 < F 0 := hF 0 (by norm_num)
  have h1 : 0 < F 1 := hF 1 (by norm_num)
  constructor
  · intro x hx hs
    have hpos (j : Fin k) : 0 < F (x j) := hF _ (simplex_coordinate x hx hs j)
    have h := (prove_claim_1 k hk (fun t => Real.log (F t)) hlog).1 x hx hs
    have heq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      exact Nat.cast_sub hk
    apply (Real.log_le_log_iff (Finset.prod_pos (fun j _ => hpos j))
      (mul_pos (pow_pos h0 _) h1)).mp
    rw [Real.log_prod (fun j _ => (hpos j).ne'), Real.log_mul (pow_ne_zero _ h0.ne') h1.ne',
      Real.log_pow, heq]
    exact h
  · cases k with
    | zero => omega
    | succ m =>
      refine ⟨0, (fun i => if i = 0 then 1 else 0), (fun _ => rfl), ?_, ?_, ?_⟩
      · intro i
        dsimp
        split <;> norm_num
      · simp
      · simp [Fin.prod_univ_succ, mul_comm]

theorem log_small_parameter : Real.log (1 / 1000 : ℝ) ≤ -5 := by
  have h : Real.exp 5 < (1000 : ℝ) := by
    have he := Real.exp_one_lt_d9
    have hp := pow_lt_pow_left₀ (by linarith : Real.exp 1 < 3)
      (Real.exp_pos 1).le (by norm_num : (5 : ℕ) ≠ 0)
    rw [← Real.exp_nat_mul] at hp
    norm_num at hp
    linarith
  have hlog : (5 : ℝ) ≤ Real.log 1000 := by
    exact (Real.le_log_iff_exp_le (by norm_num)).mpr h.le
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]
  linarith

theorem refute_claim_9 : ¬ claim_9 := by
  intro h
  have hb (m : ℕ) (hm : m ≤ 6) : G_u (1 / 1000) m = 1 / 1000 := by
    have hc : (m : ℝ) ≤ 6 := by exact_mod_cast hm
    exact ite_eq_left (by linarith [log_small_parameter])
  have hh := h 577 1 3 2 (1 / 1001) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [f_conv, Finset.prod_range_succ, hb] at hh


theorem small_condition_failure : ¬ eq_n_small 1000 11 4 (44 / 100) := by
  have hl : 0 < Real.log (14 / 11 : ℝ) := Real.log_pos (by norm_num)
  have hlu : Real.log (14 / 11 : ℝ) ≤ 3 / 11 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 14 / 11)
    linarith
  have hc : 0 < c_tau (44 / 100) := by
    norm_num [c_tau]
    positivity
  have hcu : c_tau (44 / 100) ≤ 9 / 11 := by
    norm_num [c_tau]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
  have hd : c_tau (44 / 100) ^ 7 ≤ (9 / 11 : ℝ) ^ 7 :=
    pow_le_pow_left₀ hc.le hcu 7
  have he : Real.exp (-4) ≤ (1 / 16 : ℝ) := by
    have he4 : (16 : ℝ) < Real.exp 1 ^ 4 := by
      have h := pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num : (0 : ℝ) ≤ 2)
        (by norm_num : (4 : ℕ) ≠ 0)
      norm_num only [Nat.reducePow] at h
      exact h
    rw [show (-4 : ℝ) = -(4 * 1) by ring, Real.exp_neg]
    rw [show (4 : ℝ) * 1 = (4 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 16) he4.le
    simpa only [one_div] using hi
  intro h
  have ha : (7 : ℝ) ^ 8 / (9 / 11 : ℝ) ^ 7 * 1000 * 11 ^ 8 ≤ a_n 1000 11 4 (44 / 100) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hd
  have hr : 2 ^ (4 + 1) * Real.exp (-(4 : ℝ)) * (4 : ℝ) ^ 4 *
      ((44 / 100 : ℝ) / (1 - 44 / 100)) ^ 4 * (1000 : ℝ) ^ 4 * (11 : ℝ) ^ 4 ≤
      2 ^ (4 + 1) * (1 / 16 : ℝ) * (4 : ℝ) ^ 4 *
      ((44 / 100 : ℝ) / (1 - 44 / 100)) ^ 4 * (1000 : ℝ) ^ 4 * (11 : ℝ) ^ 4 := by
    gcongr
  have hz := ha.trans (h.trans hr)
  norm_num at hz

theorem good_condition_witness : eq_goodE 1000 11 4 (44 / 100) (99 / 100) := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hs0 := Real.sqrt_nonneg (5 : ℝ)
  have hslo : (11 / 5 : ℝ) < Real.sqrt 5 := by nlinarith
  have hshi : Real.sqrt 5 < (9 / 4 : ℝ) := by nlinarith
  have hglo : (9 : ℝ) < gamma_sq (44 / 100) := by
    dsimp [gamma_sq]
    norm_num only [show (1 - (44 / 100 : ℝ)) = 14 / 25 by norm_num]
    rw [lt_div_iff₀ (by norm_num)]
    nlinarith
  have hghi : gamma_sq (44 / 100) < (49 / 5 : ℝ) := by
    dsimp [gamma_sq]
    norm_num only [show (1 - (44 / 100 : ℝ)) = 14 / 25 by norm_num]
    rw [div_lt_iff₀ (by norm_num)]
    nlinarith
  refine ⟨99 / 100, by norm_num, le_rfl, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    norm_num
    linarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    norm_num
    linarith

theorem refute_claim_10 : ¬ claim_10 := by
  classical
  let T : Finset (ZMod 1000) := Finset.univ.map (Fin.castLEEmb (by norm_num : 11 ≤ 1000))
  have hcard : T.card = 11 := by
    exact (Finset.card_map (s := (Finset.univ : Finset (Fin 11))) (Fin.castLEEmb (by norm_num : 11 ≤ 1000))).trans (by decide)
  have hnon : T.Nonempty := Finset.card_pos.mp (by rw [hcard]; norm_num)
  intro h
  have hh := h 1000 (by norm_num) T hnon 4 (44 / 100) (99 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [hcard] at hh
  exact small_condition_failure (hh good_condition_witness).1


theorem setoids_two : (Finset.univ : Finset (Setoid (Fin 2))) = {⊥, ⊤} := by
  classical
  ext r
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  by_cases h : r.r 0 1
  · right
    apply Setoid.ext
    intro a b
    change r.r a b ↔ True
    rw [iff_true]
    fin_cases a <;> fin_cases b
    · exact r.refl _
    · exact h
    · exact r.symm h
    · exact r.refl _
  · left
    apply Setoid.ext
    intro a b
    change r.r a b ↔ a = b
    fin_cases a <;> fin_cases b <;> simp_all
    intro hh
    exact h (r.symm hh)

theorem blocks_two_bot : blocks (⊥ : Setoid (Fin 2)) = {{0}, {1}} := by
  classical
  simp [blocks, Fin.univ_succ, Finset.image_insert, Finset.filter_insert, Finset.filter_singleton]

theorem blocks_two_top : blocks (⊤ : Setoid (Fin 2)) = {{0, 1}} := by
  classical
  simp [blocks, Fin.univ_succ, Finset.image_insert]

theorem maps_two : (Finset.univ : Finset (Fin 2 → ZMod 2)) =
    {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by
  classical
  ext w
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have h0 : w 0 = 0 ∨ w 0 = 1 := by exact (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) _
  have h1 : w 1 = 0 ∨ w 1 = 1 := by exact (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) _
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · left; ext i; fin_cases i <;> simp_all
  · right; left; ext i; fin_cases i <;> simp_all
  · right; right; left; ext i; fin_cases i <;> simp_all
  · right; right; right; ext i; fin_cases i <;> simp_all

theorem F_poly_one (τ : ℝ) : F_poly 1 τ = τ := by
  norm_num [F_poly, stirling2, Nat.stirlingSecond]

theorem F_poly_two (τ : ℝ) : F_poly 2 τ = -τ + τ ^ 2 := by
  have hi : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  simp only [F_poly, hi]
  norm_num [stirling2, Nat.stirlingSecond]

theorem omegaLe_bot_two : (omegaLe (⊥ : Setoid (Fin 2)) : Finset (Fin 2 → ZMod 2)) = Finset.univ := by
  classical
  ext w
  simp [omegaLe]

theorem omegaExact_top_two : (omegaExact (⊤ : Setoid (Fin 2)) : Finset (Fin 2 → ZMod 2)) = omegaLe ⊤ := by
  classical
  ext w
  simp [omegaExact, omegaLe]

set_option maxHeartbeats 2000000 in
theorem refute_claim_6 : ¬ claim_6 := by
  classical
  intro h
  have hh := h 1 2 (by norm_num) (by norm_num) (1 / 4) (by norm_num)
    (by norm_num) (fun _ => 1)
  have hne : (⊥ : Setoid (Fin 2)) ≠ ⊤ := by
    intro he
    have ht : (⊥ : Setoid (Fin 2)).r 0 1 := by rw [he]; trivial
    exact (by decide : (0 : Fin 2) ≠ 1) ht
  change (∑ r : Setoid (Fin 2), ((1 / 4 : ℝ) : ℂ) ^ numClasses r *
    (∑ w ∈ (omegaExact r : Finset (Fin 2 → ZMod 2)), (1 : ℂ))) =
    ∑ r : Setoid (Fin 2), (∑ w ∈ (omegaLe r : Finset (Fin 2 → ZMod 2)), (1 : ℂ)) *
      ∏ B ∈ blocks r, (F_poly B.card (1 / 4) : ℂ) at hh
  rw [setoids_two] at hh
  simp only [Finset.sum_insert (show (⊥ : Setoid (Fin 2)) ∉ ({⊤} : Finset _) from by
    simpa only [Finset.mem_singleton] using hne), Finset.sum_singleton] at hh
  simp only [numClasses, blocks_two_bot, blocks_two_top, omegaLe_bot_two, omegaExact_top_two] at hh
  norm_num [F_poly_one, F_poly_two, Fintype.card_fun] at hh
  have he : (1 : ℝ) ≤ ((omegaLe (⊤ : Setoid (Fin 2)) : Finset (Fin 2 → ZMod 2)).card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨fun _ => 0, by simp [omegaLe]⟩ :
      0 < (omegaLe (⊤ : Setoid (Fin 2)) : Finset (Fin 2 → ZMod 2)).card)
  have hn : (0 : ℝ) ≤ ((omegaExact (⊥ : Setoid (Fin 2)) : Finset (Fin 2 → ZMod 2)).card : ℝ) := by positivity
  have hhRe := congrArg Complex.re hh
  norm_num at hhRe
  linarith

set_option maxHeartbeats 2000000 in
theorem H0_conjugate (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N)) (i j : T) :
    star (H0_mat N T Ω j i) = H0_mat N T Ω i j := by
  classical
  by_cases h : i = j
  · subst j
    simp [H0_mat]
  · simp only [H0_mat, ite_eq_right h, ite_eq_right (Ne.symm h), star_neg, star_sum,
      Complex.star_def, ← Complex.exp_conj]
    congr 1
    apply Finset.sum_congr rfl
    intro w hw
    congr 1
    simp only [map_div₀, map_mul, map_sub, map_ofNat, map_natCast,
      Complex.conj_ofReal, Complex.conj_I]
    ring

theorem H0_square_trace_nonneg (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N)) :
    0 ≤ ((H0_mat N T Ω) ^ 2).trace.re := by
  classical
  rw [pow_two, Matrix.trace, Complex.re_sum]
  apply Finset.sum_nonneg
  intro i hi
  change 0 ≤ ((H0_mat N T Ω * H0_mat N T Ω) i i).re
  rw [Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_nonneg
  intro j hj
  rw [← H0_conjugate N T Ω j i]
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (H0_mat N T Ω i j).re, sq_nonneg (H0_mat N T Ω i j).im]

theorem expected_square_nonneg (N : ℕ) [NeZero N] (T : Finset (ZMod N)) (τ : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    0 ≤ (E_bernoulli N τ (fun Ω => ((H0_mat N T Ω) ^ 2).trace)).re := by
  classical
  unfold E_bernoulli
  rw [Complex.re_sum]
  apply Finset.sum_nonneg
  intro Ω hΩ
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (mul_nonneg (pow_nonneg hτ _) (pow_nonneg (sub_nonneg.mpr hτ1) _))
    (H0_square_trace_nonneg N T Ω)

theorem valid_two_bot : validTuples 2 Finset.univ 1 (⊥ : Setoid (Fin 2)) = ∅ := by
  classical
  unfold validTuples
  change (Finset.univ.filter (fun t : Fin 2 → ZMod 2 =>
    (∀ j : Fin 2, t j ∈ (Finset.univ : Finset (ZMod 2)) ∧ t j ≠ t (nextIndex 1 j)) ∧
    ∀ B ∈ blocks (⊥ : Setoid (Fin 2)), (∑ j ∈ B, (t j - t (nextIndex 1 j))) = 0)) = ∅
  rw [maps_two]
  norm_num [Fin.forall_fin_two, blocks_two_bot, nextIndex,
    Finset.filter_insert, Finset.filter_singleton]

theorem valid_two_top : validTuples 2 Finset.univ 1 (⊤ : Setoid (Fin 2)) =
    {![0, 1], ![1, 0]} := by
  classical
  unfold validTuples
  change (Finset.univ.filter (fun t : Fin 2 → ZMod 2 =>
    (∀ j : Fin 2, t j ∈ (Finset.univ : Finset (ZMod 2)) ∧ t j ≠ t (nextIndex 1 j)) ∧
    ∀ B ∈ blocks (⊤ : Setoid (Fin 2)), (∑ j ∈ B, (t j - t (nextIndex 1 j))) = 0)) =
    {![0, 1], ![1, 0]}
  rw [maps_two]
  norm_num [Fin.forall_fin_two, blocks_two_top, nextIndex,
    Finset.filter_insert, Finset.filter_singleton]

set_option maxHeartbeats 400000 in
theorem two_trace_rhs : (∑ r : Setoid (Fin 2), ∑ _t ∈ validTuples 2 Finset.univ 1 r,
      (2 : ℂ) ^ numClasses r * ∏ B ∈ blocks r, (F_poly B.card (1 / 4) : ℂ)) = -3 / 4 := by
  classical
  have hne : (⊥ : Setoid (Fin 2)) ≠ ⊤ := by
    intro he
    have ht : (⊥ : Setoid (Fin 2)).r 0 1 := by rw [he]; trivial
    exact (by decide : (0 : Fin 2) ≠ 1) ht
  rw [setoids_two]
  simp only [Finset.sum_insert (show (⊥ : Setoid (Fin 2)) ∉ ({⊤} : Finset _) from by
    simpa only [Finset.mem_singleton] using hne), Finset.sum_singleton,
    valid_two_bot, valid_two_top, Finset.sum_empty, zero_add]
  have htu : (![0, 1] : Fin 2 → ZMod 2) ≠ ![1, 0] := by
    intro he
    have he0 := congrFun he 0
    norm_num at he0
  simp only [numClasses, blocks_two_top]
  norm_num [F_poly_two, htu]

set_option maxHeartbeats 400000 in
theorem refute_claim_7 : ¬ claim_7 := by
  classical
  intro h
  have hh := h 2 (by norm_num) 1 (by norm_num) (1 / 4) (by norm_num)
    (by norm_num) Finset.univ ⟨0, Finset.mem_univ 0⟩
  conv at hh => rhs; simp only [Nat.cast_ofNat]; rw [two_trace_rhs]
  have hp := expected_square_nonneg 2 Finset.univ (1 / 4) (by norm_num) (by norm_num)
  have hhReal := congrArg Complex.re hh
  norm_num only [Nat.reduceMul] at hhReal
  rw [hhReal] at hp
  norm_num at hp

set_option maxHeartbeats 1600000 in
theorem refute_claim_8 : ¬ claim_8 := by
  classical
  have lower (n : ℕ) (hn : 4 ≤ n) :
      2 ^ (n - 1) - n - 1 ≤ P_no_singletons n 2 := by
    let : NeZero n := ⟨by omega⟩
    let U : Finset (Fin n) := Finset.univ
    let X := (U.erase 0).powerset.image (fun s => insert 0 s)
    let B := insert ({0} : Finset (Fin n))
      (insert U ((U.erase 0).image (fun i => U.erase i)))
    let G := X \ B
    have hX : X.card = 2 ^ (n - 1) := by
      rw [Finset.card_image_of_injOn]
      · simp [U]
      · intro s hs t ht he
        have hs0 : (0 : Fin n) ∉ s := by
          have := Finset.mem_powerset.mp hs
          exact fun h => (Finset.mem_erase.mp (this h)).1 rfl
        have ht0 : (0 : Fin n) ∉ t := by
          have := Finset.mem_powerset.mp ht
          exact fun h => (Finset.mem_erase.mp (this h)).1 rfl
        simpa [hs0, ht0] using congrArg (fun s => s.erase 0) he
    have hB : B.card ≤ n + 1 := by
      calc
        B.card ≤ ((U.erase 0).image (fun i => U.erase i)).card + 1 + 1 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
        _ ≤ (U.erase 0).card + 1 + 1 := by gcongr; exact Finset.card_image_le
        _ = n + 1 := by
          simp only [U, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          omega
    have hG : 2 ^ (n - 1) - n - 1 ≤ G.card := by
      have := Finset.card_sdiff_add_card_inter X B
      have hi : (X ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
      dsimp [G]
      omega
    let R (s : Finset (Fin n)) : Setoid (Fin n) :=
      ⟨fun a b => (a ∈ s ↔ b ∈ s), ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩⟩
    have hg (s) (hs : s ∈ G) : (0 : Fin n) ∈ s ∧ 2 ≤ s.card ∧ 2 ≤ sᶜ.card := by
      obtain ⟨hx, hb⟩ := Finset.mem_sdiff.mp hs
      have h0 : (0 : Fin n) ∈ s := by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_insert_self _ _
      have hn : s ≠ {0} := by
        intro he; apply hb; simp [B, he]
      have hsc : 2 ≤ s.card := by
        have hp := Finset.card_pos.mpr ⟨0, h0⟩
        by_contra hc
        have he := Finset.card_eq_one.mp (by omega : s.card = 1)
        obtain ⟨i, hi⟩ := he
        have : i = 0 := by symm; simpa [hi] using h0
        exact hn (by simpa [this] using hi)
      refine ⟨h0, hsc, ?_⟩
      by_contra hc
      have hc1 : sᶜ.card = 0 ∨ sᶜ.card = 1 := by omega
      rcases hc1 with hc1 | hc1
      · have he : s = U := by
          have he := Finset.card_eq_zero.mp hc1
          ext i
          have : i ∉ sᶜ := by rw [he]; simp
          simpa [U] using this
        apply hb
        simp [B, he]
      · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc1
        have hi0 : i ≠ 0 := by
          intro he
          have : (0 : Fin n) ∈ sᶜ := by simp [hi, he]
          simp [h0] at this
        have he : s = U.erase i := by
          have he := congrArg (fun t : Finset (Fin n) => tᶜ) hi
          rw [compl_compl] at he
          rw [he]
          ext a
          simp [U, ne_comm]
        apply hb
        simp only [B, Finset.mem_insert]
        right; right
        exact Finset.mem_image.mpr ⟨i, by simp [U, hi0], he.symm⟩
    have hr (s) (hs : s ∈ G) : blocks (R s) = {s, sᶜ} := by
      obtain ⟨h0, _, hc⟩ := hg s hs
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < sᶜ.card)
      have hf (a : Fin n) :
          Finset.univ.filter (fun b => (R s).r a b) = if a ∈ s then s else sᶜ := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change (a ∈ s ↔ b ∈ s) ↔ _
        by_cases ha : a ∈ s <;> simp [ha]
      simp only [blocks, hf]
      ext t
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨a, rfl⟩
        split <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, ite_eq_left h0⟩
        · exact ⟨i, ite_eq_right (by simpa using hi)⟩
    have hv (s) (hs : s ∈ G) : numClasses (R s) = 2 ∧
        ∀ C ∈ blocks (R s), 2 ≤ C.card := by
      obtain ⟨h0, hsc, hc⟩ := hg s hs
      have hne : s ≠ sᶜ := by
        intro he
        have : (0 : Fin n) ∈ sᶜ := he ▸ h0
        simp [h0] at this
      rw [numClasses, hr s hs]
      constructor
      · simp [hne]
      · intro C hC
        simp only [Finset.mem_insert, Finset.mem_singleton] at hC
        rcases hC with rfl | rfl <;> assumption
    have hinj : Set.InjOn R G := by
      intro s hs t ht he
      ext a
      have hz := Setoid.ext_iff.mp he 0 a
      change ((0 : Fin n) ∈ s ↔ a ∈ s) ↔ ((0 : Fin n) ∈ t ↔ a ∈ t) at hz
      simpa [(hg s hs).1, (hg t ht).1] using hz
    apply hG.trans
    calc
      G.card = (G.image R).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ _ := Finset.card_le_card (by
        intro r hr'
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv s hs⟩)
  have hl : 549755813847 ≤ P_no_singletons 40 2 := by
    simpa using lower 40 (by norm_num)
  intro h
  have hu := h 40 2 (by norm_num) (by norm_num) ((1 + Real.sqrt 5) / 2) le_rfl
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hs0 := Real.sqrt_nonneg (5 : ℝ)
  have hs1 : Real.sqrt 5 < (22361 / 10000 : ℝ) := by nlinarith only [hs, hs0]
  have hp : ((1 + Real.sqrt 5) / 2) ^ 40 ≤ (32361 / 20000 : ℝ) ^ 40 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hs1]) 40
  have hnum : (32361 / 20000 : ℝ) ^ 40 * 39 * 37 < 549755813847 := by norm_num
  have hlr : (549755813847 : ℝ) ≤ P_no_singletons 40 2 := by exact_mod_cast hl
  norm_num [Finset.prod_range_succ] at hu
  nlinarith only [hu, hp, hnum, hlr]

theorem refute_claim_11 : ¬ claim_11 := by
  classical
  let Ω : Finset (ZMod 4) := {1, 2, 3}
  let f : ZMod 4 → ℂ := fun t => if t = 0 then 1 else if t = 1 then -1 else
    if t = 2 then Complex.I else 0
  have hu : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h21 : (2 : ZMod 4) ≠ 1 := by decide
  have h30 : (3 : ZMod 4) ≠ 0 := by decide
  have h31 : (3 : ZMod 4) ≠ 1 := by decide
  have h32 : (3 : ZMod 4) ≠ 2 := by decide
  have sum4 {A : Type} [AddCommMonoid A] (g : ZMod 4 → A) :
      (∑ t, g t) = g 0 + g 1 + g 2 + g 3 := by
    rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    abel
  have he (k t : ZMod 4) :
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) *
        (t.val : ℂ) / (4 : ℂ)) = (-Complex.I) ^ (k.val * t.val) := by
    rw [show -2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (t.val : ℂ) / 4 =
      ((k.val * t.val : ℕ) : ℂ) * (-(Real.pi : ℂ) / 2 * Complex.I) by push_cast; ring]
    rw [Complex.exp_nat_mul, Complex.exp_neg_pi_div_two_mul_I]
  have hd (g : ZMod 4 → ℂ) :
      dft 4 g 0 = g 0 + g 1 + g 2 + g 3 ∧
      dft 4 g 1 = g 0 - g 1 * Complex.I - g 2 + g 3 * Complex.I ∧
      dft 4 g 2 = g 0 - g 1 + g 2 - g 3 ∧
      dft 4 g 3 = g 0 + g 1 * Complex.I - g 2 - g 3 * Complex.I := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold dft
    all_goals simp only [Nat.cast_ofNat, he]
    all_goals rw [sum4]
    all_goals norm_num [show (0 : ZMod 4).val = 0 from rfl, show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl, pow_succ, Complex.I_sq]
    all_goals ring
  have hf : l1_norm f = 3 := by
    unfold l1_norm
    rw [sum4]
    norm_num [f, h10, h20, h21, h30, h31, h32]
  have hmin : isUniqueL1Minimizer 4 Ω f := by
    intro g hg
    have h1 := hg 1 (by simp [Ω])
    have h2 := hg 2 (by simp [Ω])
    have h3 := hg 3 (by simp [Ω])
    rw [(hd g).2.1, (hd f).2.1] at h1
    rw [(hd g).2.2.1, (hd f).2.2.1] at h2
    rw [(hd g).2.2.2, (hd f).2.2.2] at h3
    norm_num [f, h10, h20, h21, h30, h31, h32] at h1 h2 h3
    let c := g 3
    have h02 : g 0 - g 2 = 1 - Complex.I := by linear_combination (h1 + h3) / 2
    have h13 : g 1 - g 3 = -1 := by
      have hh : (g 1 - g 3 + 1) * Complex.I = 0 := by linear_combination (h3 - h1) / 2
      have hz := (mul_eq_zero.mp hh).resolve_right Complex.I_ne_zero
      linear_combination hz
    have hg0 : g 0 = 1 + c := by dsimp [c]; linear_combination (h2 + h02 + h13) / 2
    have hg1 : g 1 = -1 + c := by dsimp [c]; linear_combination h13
    have hg2 : g 2 = Complex.I + c := by dsimp [c]; linear_combination (h2 - h02 + h13) / 2
    have hn : l1_norm g = ‖1 + c‖ + ‖-1 + c‖ + ‖Complex.I + c‖ + ‖c‖ := by
      unfold l1_norm
      rw [sum4, hg0, hg1, hg2]
    have ha : 2 ≤ ‖1 + c‖ + ‖-1 + c‖ := by
      have hp := Complex.re_le_norm (1 + c)
      have hm := Complex.re_le_norm (-(-1 + c))
      simp only [Complex.add_re, Complex.neg_re, Complex.one_re, norm_neg] at hp hm
      linarith
    have hb : 1 ≤ ‖Complex.I + c‖ + ‖c‖ := by
      have hp := Complex.im_le_norm (Complex.I + c)
      have hm := Complex.im_le_norm (-c)
      simp only [Complex.add_im, Complex.neg_im, Complex.I_im, norm_neg] at hp hm
      linarith
    constructor
    · rw [hf, hn]; linarith
    · intro hh
      rw [hf, hn] at hh
      have him : c.im = 0 := by
        by_contra hc
        have hp := lt_of_le_of_lt (le_abs_self (1 + c).re)
          (Complex.abs_re_lt_norm.mpr (by simpa using hc) : |(1 + c).re| < ‖1 + c‖)
        have hm := Complex.re_le_norm (-(-1 + c))
        simp only [Complex.add_re, Complex.neg_re, Complex.one_re, norm_neg] at hp hm
        linarith
      have hre : c.re = 0 := by
        by_contra hc
        have hp := lt_of_le_of_lt (le_abs_self (Complex.I + c).im)
          (Complex.abs_im_lt_norm.mpr (by simpa using hc) : |(Complex.I + c).im| < ‖Complex.I + c‖)
        have hm := Complex.im_le_norm (-c)
        simp only [Complex.add_im, Complex.neg_im, Complex.I_im, norm_neg] at hp hm
        linarith
      have hc : c = 0 := Complex.ext hre him
      funext t
      have htall : ∀ a : ZMod 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
      have ht := htall t
      rcases ht with rfl | rfl | rfl | rfl
      · simpa [f, hc] using hg0
      · simpa [f, hc, h10] using hg1
      · simpa [f, hc, h20, h21] using hg2
      · simpa [f, h30, h31, h32] using hc
  have hnot : ¬ hasDualCert 4 Ω f := by
    rintro ⟨P, hp, hm, hb⟩
    have hp0 := hp 0 (by decide)
    rw [(hd P).1] at hp0
    have h0 := hm 0 (by norm_num [supp, f, h10, h20, h21, h30, h31, h32])
    have h1 := hm 1 (by norm_num [supp, f, h10, h20, h21, h30, h31, h32])
    have h2 := hm 2 (by norm_num [supp, f, h10, h20, h21, h30, h31, h32])
    norm_num [sgn_vec, f, h10, h20, h21, h30, h31, h32] at h0 h1 h2
    have hp3 : P 3 = -Complex.I := by linear_combination hp0 - h0 - h1 - h2
    have hh := hb 3 (by norm_num [supp, f, h10, h20, h21, h30, h31, h32])
    simp [hp3] at hh
  intro h
  exact hnot ((h 4 (by norm_num) Ω f).2 hmin)

set_option maxHeartbeats 800000 in
theorem prove_claim_4 : claim_4 := by
  classical
  have poly (m : ℕ) (v : ℝ) :
      (∑ j ∈ Finset.range (m + 2), ((j - 1).factorial : ℝ) *
        (Nat.stirlingSecond (m + 1) j : ℝ) * v ^ j) =
      (1 + v) * (∑ j ∈ Finset.range (m + 1),
        (Nat.stirlingSecond m j : ℝ) * (j.factorial : ℝ) * v ^ j) -
        (Nat.stirlingSecond m 0 : ℝ) := by
    let a (j : ℕ) : ℝ := (Nat.stirlingSecond m j : ℝ) * (j.factorial : ℝ) * v ^ j
    have az : a 0 = (Nat.stirlingSecond m 0 : ℝ) := by simp [a]
    have ae : a (m + 1) = 0 := by
      simp [a, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self m)]
    have shift : (∑ j ∈ Finset.range (m + 1), a (j + 1)) =
        (∑ j ∈ Finset.range (m + 1), a j) - a 0 := by
      have h := Finset.sum_range_succ' a (m + 1)
      rw [Finset.sum_range_succ, ae, add_zero] at h
      linarith only [h]
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.stirlingSecond_succ_zero, Nat.cast_zero,
      mul_zero, zero_mul, add_zero]
    have point (j : ℕ) : (j.factorial : ℝ) *
        (Nat.stirlingSecond (m + 1) (j + 1) : ℝ) * v ^ (j + 1) =
        a (j + 1) + v * a j := by
      simp only [a, Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, Nat.factorial_succ, pow_succ]
      ring
    simp_rw [point]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, shift, az]
    dsimp [a]
    ring
  intro n hn τ hτ hτh
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hd : 0 < 1 - τ := by linarith only [hτh]
  let u := -τ / (1 - τ)
  have hu : ‖u‖ < 1 := by
    dsimp [u]
    rw [abs_div, abs_neg, abs_of_nonneg hτ, abs_of_pos hd]
    exact (div_lt_one hd).mpr (by linarith only [hτh])
  have hden : 1 - u = 1 / (1 - τ) := by
    dsimp [u]
    field_simp [hd.ne']
    ring
  have hv : u / (1 - u) = -τ := by
    rw [hden]
    dsimp [u]
    field_simp [hd.ne']
  have hi : 1 / (1 - u) = 1 - τ := by
    rw [hden, one_div_one_div]
  have hs := (hasSum_nat_add_iff' (f := fun k : ℕ => (k : ℝ) ^ m * u ^ k) 1).mpr
    (hasSum_pow_mul_geometric_of_norm_lt_one m hu)
  have hval : (∑ j ∈ Finset.range (m + 1),
      (Nat.stirlingSecond m j : ℝ) * (j.factorial : ℝ) * u ^ j / (1 - u) ^ (j + 1)) =
      (1 - τ) * (∑ j ∈ Finset.range (m + 1),
        (Nat.stirlingSecond m j : ℝ) * (j.factorial : ℝ) * (-τ) ^ j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ, ← div_div, mul_div_assoc, ← div_pow, hv]
    rw [div_eq_mul_one_div, hi]
    ring
  have hz : (0 : ℝ) ^ m = (Nat.stirlingSecond m 0 : ℝ) := by
    cases m <;> simp
  have hvsum : HasSum (fun k : ℕ => ((k + 1 : ℝ) ^ m) * u ^ (k + 1))
      (∑ j ∈ Finset.range (m + 2), ((j - 1).factorial : ℝ) *
        (Nat.stirlingSecond (m + 1) j : ℝ) * (-τ) ^ j) := by
    rw [poly]
    rw [hval] at hs
    simpa only [Finset.sum_range_one, Nat.cast_zero, pow_zero, mul_one, hz,
      Nat.cast_add, Nat.cast_one, sub_eq_add_neg] using hs
  have hterm (k : ℕ) : seriesTerm (m + 1) τ k =
      (-1 : ℝ) ^ (m + 1) * (((k + 1 : ℝ) ^ m) * u ^ (k + 1)) := by
    dsimp [seriesTerm, u]
    rw [show m + 1 + k + 1 = (m + 1) + (k + 1) by omega, pow_add, div_pow, neg_pow]
    ring
  have hfinal := hvsum.mul_left ((-1 : ℝ) ^ (m + 1))
  have hF : (-1 : ℝ) ^ (m + 1) *
      (∑ j ∈ Finset.range (m + 2), ((j - 1).factorial : ℝ) *
        (Nat.stirlingSecond (m + 1) j : ℝ) * (-τ) ^ j) = F_poly (m + 1) τ := by
    unfold F_poly stirling2
    rw [Finset.mul_sum]
    have hsub : Finset.Icc 1 (m + 1) ⊆ Finset.range (m + 2) := by
      intro j hj
      simp only [Finset.mem_Icc, Finset.mem_range] at *
      omega
    rw [← Finset.sum_subset hsub (by
      intro j hj hnj
      have hj0 : j = 0 := by
        simp only [Finset.mem_range, Finset.mem_Icc, not_and, not_le] at *
        omega
      subst j
      simp)]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn := (Finset.mem_Icc.mp hj).2
    have hsign : (-1 : ℝ) ^ (m + 1 - j) = (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ j := by
      calc
        (-1 : ℝ) ^ (m + 1 - j) = (-1 : ℝ) ^ ((m + 1 - j) % 2) :=
          neg_one_pow_eq_pow_mod_two _
        _ = (-1 : ℝ) ^ ((m + 1 + j) % 2) := by congr 1; omega
        _ = (-1 : ℝ) ^ (m + 1 + j) := (neg_one_pow_eq_pow_mod_two _).symm
        _ = _ := pow_add _ _ _
    rw [hsign, neg_pow]
    ring
  rw [hF] at hfinal
  have hh : HasSum (seriesTerm (m + 1) τ) (F_poly (m + 1) τ) := by
    have heq : seriesTerm (m + 1) τ = (fun k : ℕ =>
        (-1 : ℝ) ^ (m + 1) * (((k + 1 : ℝ) ^ m) * u ^ (k + 1))) := funext hterm
    rw [heq]
    exact hfinal
  exact ⟨hh.summable, hh.tsum_eq⟩

set_option maxHeartbeats 1600000 in
theorem prove_claim_5 : claim_5 := by
  classical
  have decBound (b : ℕ → ℝ) (hb : Antitone b) (hs : Summable b) :
      0 ≤ ∑' k, (-1 : ℝ) ^ k * b k ∧
      (∑' k, (-1 : ℝ) ^ k * b k) ≤ b 0 := by
    constructor
    · simpa using hb.alternating_series_le_tendsto hs.tendsto_alternating_series_tsum 0
    · simpa using hb.tendsto_le_alternating_series hs.tendsto_alternating_series_tsum 0
  have prefBound (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) : ∀ K : ℕ,
      (∀ k < K, a k ≤ a (k + 1)) →
      0 ≤ (-1 : ℝ) ^ K * (∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k * a k) ∧
      (-1 : ℝ) ^ K * (∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k * a k) ≤ a K := by
    intro K
    induction K with
    | zero => simp [ha]
    | succ K ih =>
      intro h
      obtain ⟨hlo, hhi⟩ := ih (fun k hk => h k (by omega))
      have hid : (-1 : ℝ) ^ (K + 1) *
          (∑ k ∈ Finset.range (K + 1 + 1), (-1 : ℝ) ^ k * a k) =
          a (K + 1) - (-1 : ℝ) ^ K *
          (∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k * a k) := by
        rw [Finset.sum_range_succ, pow_succ]
        have hp : ((-1 : ℝ) ^ K) ^ 2 = 1 := by rw [← pow_mul]; simp
        linear_combination hp * a (K + 1)
      rw [hid]
      constructor <;> linarith [h K (by omega)]
  have uniBound (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (hs : Summable a)
      (K : ℕ) (hu : ∀ k < K, a k ≤ a (k + 1))
      (hd : ∀ k, K ≤ k → a (k + 1) ≤ a k) :
      |∑' k, (-1 : ℝ) ^ k * a k| ≤ a K := by
    have ht : Antitone (fun k => a (k + K)) :=
      antitone_nat_of_succ_le (fun k => by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hd (k + K) (by omega))
    obtain ⟨hlo, hhi⟩ := decBound _ ht ((summable_nat_add_iff K).mpr hs)
    have heq := hs.alternating.sum_add_tsum_nat_add K
    have htEq : (∑' k, (-1 : ℝ) ^ (k + K) * a (k + K)) =
        (-1 : ℝ) ^ K * (∑' k, (-1 : ℝ) ^ k * a (k + K)) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      rw [pow_add]
      ring
    rw [htEq] at heq
    have hp : ((-1 : ℝ) ^ K) ^ 2 = 1 := by rw [← pow_mul]; simp
    have habs : |(-1 : ℝ) ^ K * (∑' k, (-1 : ℝ) ^ k * a k)| =
        |∑' k, (-1 : ℝ) ^ k * a k| := by simp [abs_mul]
    rw [← habs, abs_le]
    have hscaled : (-1 : ℝ) ^ K * (∑' k, (-1 : ℝ) ^ k * a k) =
        (-1 : ℝ) ^ K * (∑ k ∈ Finset.range K, (-1 : ℝ) ^ k * a k) +
        (∑' k, (-1 : ℝ) ^ k * a (k + K)) := by
      rw [← heq]
      calc
        _ = (-1 : ℝ) ^ K * (∑ k ∈ Finset.range K, (-1 : ℝ) ^ k * a k) +
            ((-1 : ℝ) ^ K) ^ 2 * (∑' k, (-1 : ℝ) ^ k * a (k + K)) := by ring
        _ = _ := by rw [hp, one_mul]
    rw [hscaled]
    simp only [zero_add] at hhi
    cases K with
    | zero =>
      simp only [Nat.add_zero] at hlo hhi ⊢
      simpa using And.intro (by linarith [ha 0]) hhi
    | succ j =>
      obtain ⟨hp0, hp1⟩ := prefBound a ha j (fun k hk => hu k (by omega))
      have hj := hu j (by omega)
      rw [pow_succ]
      constructor <;> nlinarith
  intro n hn τ hτ hτh
  by_cases hz : τ = 0
  · subst τ
    have hF : F_poly n 0 = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      simp [zero_pow hk0]
    simp [hF, (Real.exp_pos (1 - (n : ℝ))).le]
  have hτp : 0 < τ := lt_of_le_of_ne hτ (Ne.symm hz)
  have hd : 0 < 1 - τ := by linarith
  let u := τ / (1 - τ)
  let p := n - 1
  let a : ℕ → ℝ := fun k => u ^ (k + 1) * ((k + 1 : ℝ) ^ p)
  have hu0 : 0 < u := div_pos hτp hd
  have hu1 : u < 1 := (div_lt_one hd).mpr (by linarith)
  have hap (k : ℕ) : 0 < a k := by
    exact mul_pos (pow_pos hu0 _) (pow_pos (by positivity) _)
  have hterm (k : ℕ) : seriesTerm n τ k =
      (-1 : ℝ) ^ (n + 1) * ((-1 : ℝ) ^ k * a k) := by
    dsimp [seriesTerm, a, u, p]
    rw [show n + k + 1 = n + 1 + k by omega, pow_add, div_pow]
    ring
  obtain ⟨hs0, hF⟩ := prove_claim_4 n hn τ hτ hτh
  have hs : Summable a := by
    have hab (k : ℕ) : ‖seriesTerm n τ k‖ = a k := by
      rw [hterm]
      simp [Real.norm_eq_abs, (hap k).le]
    exact (hs0.norm.congr hab)
  have hnorm : |F_poly n τ| = |∑' k, (-1 : ℝ) ^ k * a k| := by
    rw [← hF]
    simp_rw [hterm]
    rw [tsum_mul_left]
    simp [abs_mul]
  let R : ℕ → ℝ := fun k => u * (((k + 2 : ℝ) / (k + 1 : ℝ)) ^ p)
  have hrec (k : ℕ) : a (k + 1) = R k * a k := by
    dsimp only [a, R]
    push_cast
    have hratio : (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ p *
        ((k : ℝ) + 1) ^ p = ((k : ℝ) + 2) ^ p := by
      rw [← mul_pow, div_mul_cancel₀ _ (by positivity)]
    rw [show (k : ℝ) + 1 + 1 = k + 2 by ring, pow_succ]
    calc
      _ = u * u ^ (k + 1) * ((k : ℝ) + 2) ^ p := by ring
      _ = _ := by rw [← hratio]; ring
  have hR : Antitone R := by
    intro i j hij
    dsimp [R]
    apply mul_le_mul_of_nonneg_left _ hu0.le
    apply pow_le_pow_left₀ (by positivity)
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    nlinarith
  have hdesc : ∃ k, a (k + 1) ≤ a k := by
    by_contra hh
    push Not at hh
    have hm : Monotone a := monotone_nat_of_le_succ (fun k => (hh k).le)
    have he : a 0 ≤ 0 := ge_of_tendsto hs.tendsto_atTop_zero
      (Filter.Eventually.of_forall (fun k => hm (Nat.zero_le k)))
    linarith [hap 0]
  let K := Nat.find hdesc
  have hKu : ∀ k < K, a k ≤ a (k + 1) := by
    intro k hk
    exact (lt_of_not_ge (Nat.find_min hdesc hk)).le
  have hKd : ∀ k, K ≤ k → a (k + 1) ≤ a k := by
    intro k hk
    have hr0 : R K ≤ 1 := by
      have := Nat.find_spec hdesc
      rw [hrec] at this
      nlinarith [hap K]
    rw [hrec]
    have := hR hk
    nlinarith [hap k]
  rw [hnorm]
  constructor
  · intro hb
    have hR0 : R 0 ≤ 1 := by
      have hlog : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      have hnp : (p : ℝ) = (n : ℝ) - 1 := by simp only [p, Nat.cast_sub hn, Nat.cast_one]
      have hex : (2 : ℝ) ^ p ≤ Real.exp ((n : ℝ) - 1) := by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        rw [hnp]
        nlinarith [show 0 ≤ (p : ℝ) by positivity]
      have := mul_le_mul hb hex (by positivity) (Real.exp_pos _).le
      simpa [R, ← Real.exp_add] using this
    have had : Antitone a := antitone_nat_of_succ_le (fun k => by
      rw [hrec]
      have := hR (Nat.zero_le k)
      nlinarith [hap k])
    obtain ⟨hlo, hhi⟩ := decBound a had hs
    rw [abs_of_nonneg hlo]
    simpa [a] using hhi
  · intro hb
    have hn2 : 2 ≤ n := by
      by_contra hh
      have hn1 : n = 1 := by omega
      subst n
      simp at hb
      exact (not_lt_of_ge hu1.le) hb
    let c := Real.log ((1 - τ) / τ)
    have hc : c = -Real.log u := by
      dsimp [c, u]
      rw [Real.log_div hd.ne' hτp.ne', Real.log_div hτp.ne' hd.ne']
      ring
    have hc0 : 0 < c := by rw [hc]; exact neg_pos.mpr (Real.log_neg hu0 hu1)
    have hp0 : 0 < (p : ℝ) := by dsimp [p]; exact_mod_cast (by omega : 0 < n - 1)
    have hnp : (p : ℝ) = (n : ℝ) - 1 := by
      simp only [p, Nat.cast_sub hn, Nat.cast_one]
    have bound (k : ℕ) : a k ≤ Real.exp ((p : ℝ) *
        (Real.log (p : ℝ) - Real.log c - 1)) := by
      let x : ℝ := k + 1
      have hx : 0 < x := by dsimp [x]; positivity
      have hl := Real.log_le_sub_one_of_pos (div_pos (mul_pos hc0 hx) hp0)
      rw [Real.log_div (mul_pos hc0 hx).ne' hp0.ne',
        Real.log_mul hc0.ne' hx.ne'] at hl
      have hl' := mul_le_mul_of_nonneg_left hl hp0.le
      have hcancel : (p : ℝ) * (c * x / (p : ℝ) - 1) = c * x - p := by
        field_simp
      rw [hcancel] at hl'
      have haexp : a k = Real.exp ((p : ℝ) * Real.log x - c * x) := by
        change u ^ (k + 1) * x ^ p = _
        have he1 : u ^ (k + 1) = Real.exp (((k + 1 : ℕ) : ℝ) * Real.log u) := by
          rw [Real.exp_nat_mul, Real.exp_log hu0]
        have he2 : x ^ p = Real.exp ((p : ℝ) * Real.log x) := by
          rw [Real.exp_nat_mul, Real.exp_log hx]
        rw [he1, he2, ← Real.exp_add, hc]
        congr 1
        dsimp [x]
        push_cast
        ring
      rw [haexp]
      apply Real.exp_le_exp.mpr
      nlinarith
    exact (uniBound a (fun k => (hap k).le) hs K hKu hKd).trans (by
      simpa [hnp] using bound K)

noncomputable instance auditQuotientFintype {A : Type*} [Fintype A]
    (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

noncomputable instance auditQuotientDecidableEq {A : Type*} (r : Setoid A) :
    DecidableEq (Quotient r) := Classical.decEq _

noncomputable def auditBlock {A : Type*} [Fintype A] (r : Setoid A) (a : A) : Finset A := by
  classical
  exact Finset.univ.filter (fun b => r.r a b)

theorem audit_mem_blocks {A : Type*} [Fintype A] [DecidableEq A]
    (r : Setoid A) (B : Finset A) :
    B ∈ blocks r ↔ ∃ a, B = auditBlock r a := by
  classical
  simp only [blocks, auditBlock, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩

theorem audit_block_eq {A : Type*} [Fintype A] [DecidableEq A]
    (r : Setoid A) (a b : A) :
    auditBlock r a =
      auditBlock r b ↔ r.r a b := by
  classical
  constructor
  · intro h
    have hb : b ∈ auditBlock r b := by simp [auditBlock]
    rw [← h] at hb
    simpa [auditBlock] using hb
  · intro h
    ext x
    simp only [auditBlock, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ha => r.trans (r.symm h) ha, fun hb => r.trans h hb⟩

noncomputable def auditQuotientBlocksEquiv {A : Type*} [Fintype A] [DecidableEq A]
    (r : Setoid A) : Quotient r ≃ {B // B ∈ blocks r}  := by
  classical
  exact {
  toFun := Quotient.lift
    (fun a => ⟨auditBlock r a,
      (audit_mem_blocks r _).mpr ⟨a, rfl⟩⟩)
    (fun a b h => Subtype.ext ((audit_block_eq r a b).mpr h))
  invFun B := Quotient.mk r (Classical.choose ((audit_mem_blocks r B.1).mp B.2))
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | h a =>
      apply Quotient.sound
      apply (audit_block_eq r _ a).mp
      exact (Classical.choose_spec ((audit_mem_blocks r _).mp
        ((audit_mem_blocks r _).mpr ⟨a, rfl⟩))).symm
  right_inv := by
    intro B
    apply Subtype.ext
    exact (Classical.choose_spec ((audit_mem_blocks r _).mp B.2)).symm
  }

theorem audit_numClasses_quotient {A : Type*} [Fintype A] [DecidableEq A]
    (r : Setoid A) : numClasses r = Fintype.card (Quotient r) := by
  classical
  exact (Fintype.card_congr (auditQuotientBlocksEquiv r)).trans
    (Fintype.card_coe _ ) |>.symm

theorem audit_isCoarser_iff {A : Type*} (r s : Setoid A) :
    isCoarser s r ↔ r ≤ s := by
  rfl

noncomputable def auditCoarserEquiv {A : Type*} [Fintype A]
    (r : Setoid A) : {s // isCoarser s r} ≃ Setoid (Quotient r) :=
  (Setoid.correspondence r).toEquiv

theorem audit_correspondence_rel {A : Type*} (r s : Setoid A) (h : r ≤ s)
    (a b : A) :
    ((Setoid.correspondence r) ⟨s, h⟩).r (Quotient.mk r a) (Quotient.mk r b) ↔
      s.r a b := by
  rfl

noncomputable def auditQuotientFunctionsEquiv {A G : Type*}
    [Fintype A] [Fintype G] (r : Setoid A) :
    (Quotient r → G) ≃ {w : A → G // w ∈ omegaLe r} where
  toFun v := ⟨v ∘ Quotient.mk r, by
    classical
    simp only [omegaLe, Finset.mem_filter, Finset.mem_univ, true_and]
    intro a b h
    exact congrArg v (Quotient.sound h)⟩
  invFun w := Quotient.lift w.1 (by
    classical
    simpa only [omegaLe, Finset.mem_filter, Finset.mem_univ, true_and] using w.2)
  left_inv := by
    intro v
    funext q
    induction q using Quotient.inductionOn with
    | h a => rfl
  right_inv := by intro w; rfl

theorem audit_omegaExact_quotient {A G : Type*} [Fintype A] [Fintype G]
    (r : Setoid A) (v : Quotient r → G) :
    v ∘ Quotient.mk r ∈ omegaExact r ↔ v ∈ omegaExact (⊥ : Setoid (Quotient r)) := by
  classical
  simp only [omegaExact, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h q t
    induction q using Quotient.inductionOn with
    | h a =>
      induction t using Quotient.inductionOn with
      | h b =>
        change v (Quotient.mk r a) = v (Quotient.mk r b) ↔ Quotient.mk r a = Quotient.mk r b
        exact (h a b).trans Quotient.eq'.symm
  · intro h a b
    exact (h (Quotient.mk r a) (Quotient.mk r b)).trans Quotient.eq'

theorem audit_omegaLe_quotient {A G : Type*} [Fintype A] [Fintype G]
    (r s : Setoid A) (h : r ≤ s) (v : Quotient r → G) :
    v ∘ Quotient.mk r ∈ omegaLe s ↔
      v ∈ omegaLe ((Setoid.correspondence r) ⟨s, h⟩) := by
  classical
  simp only [omegaLe, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hv q t
    induction q using Quotient.inductionOn with
    | h a =>
      induction t using Quotient.inductionOn with
      | h b => exact hv a b
  · intro hv a b
    exact hv (Quotient.mk r a) (Quotient.mk r b)

noncomputable def auditPullback {A Q : Type*} [Fintype A]
    (p : A → Q) (C : Finset Q) : Finset A := by
  classical
  exact Finset.univ.filter (fun a => p a ∈ C)

theorem audit_mem_pullback {A Q : Type*} [Fintype A]
    (p : A → Q) (C : Finset Q) (a : A) : a ∈ auditPullback p C ↔ p a ∈ C := by
  classical
  simp [auditPullback]

theorem audit_pullback_injective {A Q : Type*} [Fintype A]
    (p : A → Q) (hp : Function.Surjective p) : Function.Injective (auditPullback p) := by
  classical
  intro C D h
  ext q
  obtain ⟨a, rfl⟩ := hp q
  exact (audit_mem_pullback p C a).symm.trans
    ((Iff.of_eq (congrArg (fun B => a ∈ B) h)).trans (audit_mem_pullback p D a))

theorem audit_blocks_comap {A Q : Type*} [Fintype A] [DecidableEq A]
    [Fintype Q] [DecidableEq Q] (p : A → Q) (hp : Function.Surjective p)
    (s : Setoid Q) :
    blocks (s.comap p) = (blocks s).image (auditPullback p) := by
  classical
  ext B
  rw [audit_mem_blocks, Finset.mem_image]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨auditBlock s (p a), (audit_mem_blocks s _).mpr ⟨p a, rfl⟩, ?_⟩
    ext b
    simp [auditPullback, auditBlock, Setoid.comap_rel]
  · rintro ⟨C, hC, rfl⟩
    obtain ⟨q, rfl⟩ := (audit_mem_blocks s C).mp hC
    obtain ⟨a, rfl⟩ := hp q
    refine ⟨a, ?_⟩
    ext b
    simp [auditPullback, auditBlock, Setoid.comap_rel]

theorem audit_numClasses_comap {A Q : Type*} [Fintype A] [DecidableEq A]
    [Fintype Q] [DecidableEq Q] (p : A → Q) (hp : Function.Surjective p)
    (s : Setoid Q) : numClasses (s.comap p) = numClasses s := by
  classical
  unfold numClasses
  rw [audit_blocks_comap p hp s, Finset.card_image_of_injective _
    (audit_pullback_injective p hp)]

theorem audit_quotient_block {A : Type*} [Fintype A] [DecidableEq A]
    (r : Setoid A) (q : Quotient r) :
    (auditQuotientBlocksEquiv r q).val = auditPullback (Quotient.mk r) {q} := by
  classical
  induction q using Quotient.inductionOn with
  | h a =>
    ext b
    change b ∈ auditBlock r a ↔ b ∈ auditPullback (Quotient.mk r) {Quotient.mk r a}
    simp only [auditBlock, Finset.mem_filter, Finset.mem_univ, true_and, audit_mem_pullback,
      Finset.mem_singleton]
    exact ⟨fun h => Quotient.sound (r.symm h), fun h => r.symm (Quotient.exact h)⟩

theorem audit_numSubClasses_pullback {A : Type*} [Fintype A] [DecidableEq A]
    (r : Setoid A) (C : Finset (Quotient r)) :
    numSubClasses (auditPullback (Quotient.mk r) C) r = C.card := by
  classical
  let e := auditQuotientBlocksEquiv r
  have hi : Function.Injective (fun q => (e q).val) := by
    intro q t h
    exact e.injective (Subtype.ext h)
  have hh : (blocks r).filter (fun B => B ⊆ auditPullback (Quotient.mk r) C) =
      C.image (fun q => (e q).val) := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hB, hsub⟩
      let q := e.symm ⟨B, hB⟩
      have heq : (e q).val = B := congrArg Subtype.val (e.apply_symm_apply ⟨B, hB⟩)
      refine ⟨q, ?_, heq⟩
      obtain ⟨a, ha⟩ := Quotient.mk_surjective q
      rw [← ha]
      apply (audit_mem_pullback (Quotient.mk r) C a).mp
      apply hsub
      rw [← heq, audit_quotient_block]
      exact (audit_mem_pullback _ _ _).mpr (by simp [ha])
    · rintro ⟨q, hq, rfl⟩
      refine ⟨(e q).property, ?_⟩
      intro a ha
      rw [audit_quotient_block] at ha
      have he : Quotient.mk r a = q := by simpa only [audit_mem_pullback,
        Finset.mem_singleton] using ha
      exact (audit_mem_pullback _ _ _).mpr (he ▸ hq)
  unfold numSubClasses
  rw [hh, Finset.card_image_of_injective _ hi]

theorem audit_sum_omegaLe_quotient {A G : Type*} [Fintype A] [Fintype G]
    (r s : Setoid A) (h : r ≤ s) (f : (A → G) → ℂ) :
    (∑ v ∈ omegaLe ((Setoid.correspondence r) ⟨s, h⟩), f (v ∘ Quotient.mk r)) =
      ∑ w ∈ omegaLe s, f w := by
  classical
  apply Finset.sum_bij (fun v _ => v ∘ Quotient.mk r)
  · intro v hv
    exact (audit_omegaLe_quotient r s h v).mpr hv
  · intro v hv t ht heq
    funext q
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective q
    exact congrFun heq a
  · intro w hw
    have hw' : ∀ a b, s.r a b → w a = w b := by
      simpa only [omegaLe, Finset.mem_filter, Finset.mem_univ, true_and] using hw
    let v : Quotient r → G := Quotient.lift w (fun a b hab => hw' a b (h hab))
    have heq : v ∘ Quotient.mk r = w := rfl
    refine ⟨v, ?_, heq⟩
    apply (audit_omegaLe_quotient r s h v).mp
    rw [heq]
    exact hw
  · intro v hv
    rfl

theorem audit_sum_omegaExact_quotient {A G : Type*} [Fintype A] [Fintype G]
    (r : Setoid A) (f : (A → G) → ℂ) :
    (∑ v ∈ omegaExact (⊥ : Setoid (Quotient r)), f (v ∘ Quotient.mk r)) =
      ∑ w ∈ omegaExact r, f w := by
  classical
  apply Finset.sum_bij (fun v _ => v ∘ Quotient.mk r)
  · intro v hv
    exact (audit_omegaExact_quotient r v).mpr hv
  · intro v hv t ht heq
    funext q
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective q
    exact congrFun heq a
  · intro w hw
    have hw' : ∀ a b, w a = w b ↔ r.r a b := by
      simpa only [omegaExact, Finset.mem_filter, Finset.mem_univ, true_and] using hw
    let v : Quotient r → G := Quotient.lift w (fun a b hab => (hw' a b).mpr hab)
    have heq : v ∘ Quotient.mk r = w := rfl
    refine ⟨v, ?_, heq⟩
    apply (audit_omegaExact_quotient r v).mp
    rw [heq]
    exact hw
  · intro v hv
    rfl

theorem audit_product_quotient {A : Type*} [Fintype A] [DecidableEq A]
    (r : Setoid A) (s : Setoid (Quotient r)) :
    (∏ B ∈ blocks (s.comap (Quotient.mk r)), ((numSubClasses B r - 1).factorial : ℂ)) =
      ∏ C ∈ blocks s, ((C.card - 1).factorial : ℂ) := by
  classical
  rw [audit_blocks_comap (Quotient.mk r) Quotient.mk_surjective s,
    Finset.prod_image]
  · apply Finset.prod_congr rfl
    intro C hC
    rw [audit_numSubClasses_pullback]
  · exact (audit_pullback_injective (Quotient.mk r) Quotient.mk_surjective).injOn

theorem audit_coarser_comap {A : Type*} (r : Setoid A) (s : Setoid (Quotient r)) :
    r ≤ s.comap (Quotient.mk r) := by
  intro a b hab
  change s.r (Quotient.mk r a) (Quotient.mk r b)
  rw [Quotient.sound hab]

theorem audit_sum_omegaLe_comap {A G : Type*} [Fintype A] [Fintype G]
    (r : Setoid A) (s : Setoid (Quotient r)) (f : (A → G) → ℂ) :
    (∑ v ∈ omegaLe s, f (v ∘ Quotient.mk r)) =
      ∑ w ∈ omegaLe (s.comap (Quotient.mk r)), f w := by
  classical
  have he : (Setoid.correspondence r)
      ⟨s.comap (Quotient.mk r), audit_coarser_comap r s⟩ = s :=
    (Setoid.correspondence r).apply_symm_apply s
  rw [← he]
  exact audit_sum_omegaLe_quotient r _ _ f

noncomputable instance auditCoarserDecidable {A : Type*} (r s : Setoid A) :
    Decidable (isCoarser s r) := Classical.propDecidable _

theorem audit_rhs_quotient {A G : Type*} [Fintype A] [DecidableEq A] [Fintype G]
    (r : Setoid A) (f : (A → G) → ℂ) :
    (∑ s : Setoid (Quotient r),
      (-1 : ℂ) ^ (Fintype.card (Quotient r) - numClasses s) *
      (∏ C ∈ blocks s, ((C.card - 1).factorial : ℂ)) *
      ∑ v ∈ omegaLe s, f (v ∘ Quotient.mk r)) =
    ∑ s ∈ Finset.univ.filter (fun s => isCoarser s r),
      (-1 : ℂ) ^ (numClasses r - numClasses s) *
      (∏ B ∈ blocks s, ((numSubClasses B r - 1).factorial : ℂ)) *
      ∑ w ∈ omegaLe s, f w := by
  classical
  apply Finset.sum_bij (fun s _ => s.comap (Quotient.mk r))
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, audit_isCoarser_iff]
    exact audit_coarser_comap r s
  · intro s hs t ht heq
    apply Setoid.ext
    intro q u
    induction q using Quotient.inductionOn with
    | h a =>
      induction u using Quotient.inductionOn with
      | h b =>
        exact Iff.of_eq (congrArg (fun v : Setoid A => v.r a b) heq)
  · intro s hs
    have h : r ≤ s := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, audit_isCoarser_iff] using hs
    refine ⟨(Setoid.correspondence r) ⟨s, h⟩, Finset.mem_univ _, ?_⟩
    exact congrArg Subtype.val ((Setoid.correspondence r).symm_apply_apply ⟨s, h⟩)
  · intro s hs
    rw [audit_numClasses_quotient r,
      audit_numClasses_comap (Quotient.mk r) Quotient.mk_surjective s,
      audit_product_quotient r s, audit_sum_omegaLe_comap r s f]

theorem audit_claim3_quotient_reduction {A G : Type*}
    [Fintype A] [DecidableEq A] [Fintype G]
    (r : Setoid A) (f : (A → G) → ℂ)
    (h : (∑ v ∈ omegaExact (⊥ : Setoid (Quotient r)), f (v ∘ Quotient.mk r)) =
      ∑ s : Setoid (Quotient r),
        (-1 : ℂ) ^ (Fintype.card (Quotient r) - numClasses s) *
        (∏ C ∈ blocks s, ((C.card - 1).factorial : ℂ)) *
        ∑ v ∈ omegaLe s, f (v ∘ Quotient.mk r)) :
    (∑ w ∈ omegaExact r, f w) =
      ∑ s ∈ Finset.univ.filter (fun s => isCoarser s r),
        (-1 : ℂ) ^ (numClasses r - numClasses s) *
        (∏ B ∈ blocks s, ((numSubClasses B r - 1).factorial : ℂ)) *
        ∑ w ∈ omegaLe s, f w := by
  rw [← audit_sum_omegaExact_quotient r f, h, audit_rhs_quotient r f]

theorem audit_discrete_one {G : Type*} [Fintype G] (f : (Fin 1 → G) → ℂ) :
    (∑ w ∈ omegaExact (⊥ : Setoid (Fin 1)), f w) =
    ∑ s : Setoid (Fin 1),
      (-1 : ℂ) ^ (1 - numClasses s) *
      (∏ B ∈ blocks s, ((B.card - 1).factorial : ℂ)) *
      ∑ w ∈ omegaLe s, f w := by
  classical
  have hs : ∀ s : Setoid (Fin 1), s = ⊥ := by
    intro s
    apply Setoid.ext
    intro a b
    have he : a = b := Subsingleton.elim _ _
    subst b
    simp
  let : Unique (Setoid (Fin 1)) := { default := ⊥, uniq := hs }
  have hblock : blocks (⊥ : Setoid (Fin 1)) = {Finset.univ} := by
    ext B
    rw [audit_mem_blocks]
    simp only [Finset.mem_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      ext b
      simp [auditBlock, Subsingleton.elim a b]
    · intro hB
      refine ⟨0, ?_⟩
      rw [hB]
      ext b
      simp [auditBlock, Subsingleton.elim (0 : Fin 1) b]
  have he : omegaExact (⊥ : Setoid (Fin 1)) = (Finset.univ : Finset (Fin 1 → G)) := by
    ext w
    simp only [omegaExact, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro a b
    have h : a = b := Subsingleton.elim _ _
    subst b
    simp
  have hl : omegaLe (⊥ : Setoid (Fin 1)) = (Finset.univ : Finset (Fin 1 → G)) := by
    ext w
    simp [omegaLe]
  rw [he]
  conv_rhs => rw [Fintype.sum_unique]
  change _ = (-1 : ℂ) ^ (1 - numClasses (⊥ : Setoid (Fin 1))) *
    (∏ B ∈ blocks (⊥ : Setoid (Fin 1)), ((B.card - 1).factorial : ℂ)) *
    ∑ w ∈ omegaLe (⊥ : Setoid (Fin 1)), f w
  simp [numClasses, hblock, hl]

theorem audit_claim3_of_discrete
    (h : ∀ (Q G : Type) [Fintype Q] [Nonempty Q] [DecidableEq Q]
      [Fintype G] [Nonempty G] [DecidableEq G],
      ∀ (f : (Q → G) → ℂ),
      (∑ w ∈ omegaExact (⊥ : Setoid Q), f w) =
      ∑ s : Setoid Q, (-1 : ℂ) ^ (Fintype.card Q - numClasses s) *
        (∏ C ∈ blocks s, ((C.card - 1).factorial : ℂ)) *
        ∑ w ∈ omegaLe s, f w) : claim_3 := by
  classical
  intro A G _ _ _ _ _ _ r f
  let : Nonempty (Quotient r) := Nonempty.map (Quotient.mk r) inferInstance
  apply audit_claim3_quotient_reduction r f
  exact h (Quotient r) G (fun v => f (v ∘ Quotient.mk r))

theorem audit_pullback_equiv_card {A Q : Type*} [Fintype A] [DecidableEq A]
    [Fintype Q] [DecidableEq Q] (e : A ≃ Q) (C : Finset Q) :
    (auditPullback e C).card = C.card := by
  classical
  have h : auditPullback e C = C.image e.symm := by
    ext a
    simp only [audit_mem_pullback, Finset.mem_image]
    exact ⟨fun ha => ⟨e a, ha, e.symm_apply_apply a⟩,
      fun ⟨q, hq, hqa⟩ => by simpa [← hqa] using hq⟩
  rw [h, Finset.card_image_of_injective _ e.symm.injective]

theorem audit_product_equiv {A Q : Type*} [Fintype A] [DecidableEq A]
    [Fintype Q] [DecidableEq Q] (e : A ≃ Q) (s : Setoid Q) :
    (∏ B ∈ blocks (s.comap e), ((B.card - 1).factorial : ℂ)) =
      ∏ C ∈ blocks s, ((C.card - 1).factorial : ℂ) := by
  classical
  rw [audit_blocks_comap e e.surjective s, Finset.prod_image]
  · apply Finset.prod_congr rfl
    intro C hC
    rw [audit_pullback_equiv_card]
  · exact (audit_pullback_injective e e.surjective).injOn

theorem audit_sum_omegaLe_equiv {A Q G : Type*} [Fintype A] [Fintype Q]
    [Fintype G] (e : A ≃ Q) (s : Setoid Q) (f : (A → G) → ℂ) :
    (∑ v ∈ omegaLe s, f (v ∘ e)) = ∑ w ∈ omegaLe (s.comap e), f w := by
  classical
  apply Finset.sum_bij (fun v _ => v ∘ e)
  · intro v hv
    simp only [omegaLe, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact fun a b hab => hv (e a) (e b) hab
  · intro v hv t ht heq
    funext q
    simpa using congrFun heq (e.symm q)
  · intro w hw
    refine ⟨w ∘ e.symm, ?_, ?_⟩
    · simp only [omegaLe, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      intro q t hqt
      apply hw (e.symm q) (e.symm t)
      change s.r (e (e.symm q)) (e (e.symm t))
      simpa using hqt
    · funext a
      simp
  · intro v hv
    rfl

theorem audit_block_member_unique {A : Type*} [Fintype A] [DecidableEq A]
    (r : Setoid A) (a : A) (B : Finset A) (hB : B ∈ blocks r) :
    a ∈ B ↔ B = auditBlock r a := by
  classical
  obtain ⟨b, rfl⟩ := (audit_mem_blocks r B).mp hB
  simp only [auditBlock, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (audit_block_eq r b a).symm

theorem audit_numClasses_le_card {A : Type*} [Fintype A] [DecidableEq A]
    (r : Setoid A) : numClasses r ≤ Fintype.card A := by
  rw [audit_numClasses_quotient]
  exact Fintype.card_le_of_surjective _ Quotient.mk_surjective

theorem audit_sum_blocks {A : Type*} [Fintype A] [DecidableEq A]
    (r : Setoid A) (g : A → ℂ) :
    (∑ B ∈ blocks r, ∑ a ∈ B, g a) = ∑ a, g a := by
  classical
  calc
    _ = ∑ B ∈ blocks r, ∑ a : A, if a ∈ B then g a else 0 := by
      apply Finset.sum_congr rfl
      intro B hB
      simp
    _ = ∑ a : A, ∑ B ∈ blocks r, if a ∈ B then g a else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_eq_single (auditBlock r a)]
      · simp [auditBlock]
      · intro B hB hne
        have hn : a ∉ B := by
          intro h
          exact hne ((audit_block_member_unique r a B hB).mp h)
        simp [hn]
      · intro hn
        exact (hn ((audit_mem_blocks r _).mpr ⟨a, rfl⟩)).elim

theorem audit_sum_omegaExact_equiv {A Q G : Type*} [Fintype A] [Fintype Q]
    [Fintype G] (e : A ≃ Q) (f : (A → G) → ℂ) :
    (∑ v ∈ omegaExact (⊥ : Setoid Q), f (v ∘ e)) =
      ∑ w ∈ omegaExact (⊥ : Setoid A), f w := by
  classical
  apply Finset.sum_bij (fun v _ => v ∘ e)
  · intro v hv
    simp only [omegaExact, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    intro a b
    exact (hv (e a) (e b)).trans e.injective.eq_iff
  · intro v hv t ht heq
    funext q
    simpa using congrFun heq (e.symm q)
  · intro w hw
    refine ⟨w ∘ e.symm, ?_, ?_⟩
    · simp only [omegaExact, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      intro q t
      exact (hw (e.symm q) (e.symm t)).trans e.symm.injective.eq_iff
    · funext a
      simp
  · intro v hv
    rfl

theorem audit_rhs_equiv {A Q G : Type*} [Fintype A] [DecidableEq A]
    [Fintype Q] [DecidableEq Q] [Fintype G] (e : A ≃ Q) (f : (A → G) → ℂ) :
    (∑ s : Setoid Q, (-1 : ℂ) ^ (Fintype.card Q - numClasses s) *
      (∏ C ∈ blocks s, ((C.card - 1).factorial : ℂ)) *
      ∑ v ∈ omegaLe s, f (v ∘ e)) =
    ∑ s : Setoid A, (-1 : ℂ) ^ (Fintype.card A - numClasses s) *
      (∏ B ∈ blocks s, ((B.card - 1).factorial : ℂ)) *
      ∑ w ∈ omegaLe s, f w := by
  classical
  apply Finset.sum_bij (fun s _ => s.comap e)
  · intro s hs
    exact Finset.mem_univ _
  · intro s hs t ht heq
    apply Setoid.ext
    intro q u
    have h := congrArg (fun r : Setoid A => r.r (e.symm q) (e.symm u)) heq
    change s.r (e (e.symm q)) (e (e.symm u)) = t.r (e (e.symm q)) (e (e.symm u)) at h
    simpa using Iff.of_eq h
  · intro s hs
    refine ⟨s.comap e.symm, Finset.mem_univ _, ?_⟩
    apply Setoid.ext
    intro a b
    change s.r (e.symm (e a)) (e.symm (e b)) ↔ s.r a b
    simp
  · intro s hs
    rw [Fintype.card_congr e, audit_numClasses_comap e e.surjective,
      audit_product_equiv e s, audit_sum_omegaLe_equiv e s f]

theorem audit_discrete_equiv {A Q G : Type*} [Fintype A] [DecidableEq A]
    [Fintype Q] [DecidableEq Q] [Fintype G] (e : A ≃ Q) (f : (A → G) → ℂ)
    (h : (∑ v ∈ omegaExact (⊥ : Setoid Q), f (v ∘ e)) =
      ∑ s : Setoid Q, (-1 : ℂ) ^ (Fintype.card Q - numClasses s) *
        (∏ C ∈ blocks s, ((C.card - 1).factorial : ℂ)) *
        ∑ v ∈ omegaLe s, f (v ∘ e)) :
    (∑ w ∈ omegaExact (⊥ : Setoid A), f w) =
      ∑ s : Setoid A, (-1 : ℂ) ^ (Fintype.card A - numClasses s) *
        (∏ B ∈ blocks s, ((B.card - 1).factorial : ℂ)) *
        ∑ w ∈ omegaLe s, f w := by
  rw [← audit_sum_omegaExact_equiv e f, h, audit_rhs_equiv e f]

theorem audit_claim3_of_fin
    (h : ∀ (m : ℕ), 1 ≤ m → ∀ (G : Type) [Fintype G] [Nonempty G]
      [DecidableEq G] (f : (Fin m → G) → ℂ),
      (∑ w ∈ omegaExact (⊥ : Setoid (Fin m)), f w) =
      ∑ s : Setoid (Fin m), (-1 : ℂ) ^ (m - numClasses s) *
        (∏ B ∈ blocks s, ((B.card - 1).factorial : ℂ)) *
        ∑ w ∈ omegaLe s, f w) : claim_3 := by
  apply audit_claim3_of_discrete
  intro Q G _ _ _ _ _ _ f
  apply audit_discrete_equiv (Fintype.equivFin Q) f
  simpa only [Fintype.card_fin] using
    h (Fintype.card Q) (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero) G
      (fun v => f (v ∘ Fintype.equivFin Q))

theorem audit_mem_discrete {A G : Type*} [Fintype A] [Fintype G] (w : A → G) :
    w ∈ omegaExact (⊥ : Setoid A) ↔ Function.Injective w := by
  classical
  simp only [omegaExact, Finset.mem_filter, Finset.mem_univ, true_and]
  change (∀ a b, w a = w b ↔ a = b) ↔ Function.Injective w
  exact ⟨fun h a b hab => (h a b).mp hab, fun h a b => h.eq_iff⟩

theorem audit_discrete_snoc_sum {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (f : (Fin (m + 1) → G) → ℂ) :
    (∑ w ∈ omegaExact (⊥ : Setoid (Fin (m + 1))), f w) =
      ∑ w ∈ omegaExact (⊥ : Setoid (Fin m)),
        ∑ x ∈ Finset.univ \ Finset.univ.image w, f (Fin.snoc w x) := by
  classical
  rw [Finset.sum_sigma']
  symm
  apply Finset.sum_bij (fun p _ => Fin.snoc p.1 p.2)
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hw, hx⟩
    apply (audit_mem_discrete _).mpr
    apply Fin.snoc_injective_iff.mpr
    refine ⟨(audit_mem_discrete _).mp hw, ?_⟩
    simpa only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image,
      true_and, Set.mem_range] using hx
  · intro p hp q hq hpq
    obtain ⟨h₁, h₂⟩ := Fin.snoc_injective2 hpq
    exact Sigma.ext h₁ (heq_of_eq h₂)
  · intro w hw
    let v : Fin m → G := fun i => w i.castSucc
    have hi : Function.Injective w := (audit_mem_discrete _).mp hw
    have he : Fin.snoc v (w (Fin.last m)) = w := Fin.snoc_init_self w
    refine ⟨⟨v, w (Fin.last m)⟩, ?_, he⟩
    apply Finset.mem_sigma.mpr
    constructor
    · apply (audit_mem_discrete _).mpr
      exact hi.comp (Fin.castSucc_injective m)
    · simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and,
        not_exists]
      intro i heq
      exact Fin.ne_of_lt i.castSucc_lt_last (hi heq)
  · intro p hp
    rfl

theorem audit_discrete_snoc_recurrence {m : ℕ} {G : Type*}
    [Fintype G] [DecidableEq G] (f : (Fin (m + 1) → G) → ℂ) :
    (∑ w ∈ omegaExact (⊥ : Setoid (Fin (m + 1))), f w) =
      (∑ w ∈ omegaExact (⊥ : Setoid (Fin m)), ∑ x : G, f (Fin.snoc w x)) -
      ∑ j : Fin m, ∑ w ∈ omegaExact (⊥ : Setoid (Fin m)),
        f (Fin.snoc w (w j)) := by
  classical
  rw [audit_discrete_snoc_sum, Finset.sum_comm (s := Finset.univ), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w hw
  rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ _)]
  congr 1
  exact Finset.sum_image ((audit_mem_discrete w).mp hw).injOn

def auditMergeProjection {m : ℕ} (j : Fin m) : Fin (m + 1) → Fin m :=
  Fin.snoc id j

theorem audit_merge_projection_surjective {m : ℕ} (j : Fin m) :
    Function.Surjective (auditMergeProjection j) := by
  intro i
  exact ⟨i.castSucc, Fin.snoc_castSucc _ _ _⟩

def auditMerge {m : ℕ} (r : Setoid (Fin m)) (j : Fin m) : Setoid (Fin (m + 1)) :=
  r.comap (auditMergeProjection j)

theorem audit_merge_numClasses {m : ℕ} (r : Setoid (Fin m)) (j : Fin m) :
    numClasses (auditMerge r j) = numClasses r :=
  audit_numClasses_comap _ (audit_merge_projection_surjective j) r

theorem audit_merge_pullback {m : ℕ} (j : Fin m) (B : Finset (Fin m)) :
    auditPullback (auditMergeProjection j) B =
      if j ∈ B then insert (Fin.last m) (B.image Fin.castSucc) else B.image Fin.castSucc := by
  classical
  ext i
  induction i using Fin.lastCases with
  | last =>
    simp only [audit_mem_pullback, auditMergeProjection, Fin.snoc_last]
    split_ifs <;> simp_all [Finset.mem_image, Fin.castSucc_ne_last]
  | cast i =>
    simp only [audit_mem_pullback, auditMergeProjection, Fin.snoc_castSucc, id_eq]
    split_ifs <;> simp [Fin.castSucc_ne_last]

theorem audit_merge_pullback_card {m : ℕ} (j : Fin m) (B : Finset (Fin m)) :
    (auditPullback (auditMergeProjection j) B).card = B.card + if j ∈ B then 1 else 0 := by
  classical
  rw [audit_merge_pullback]
  have hn : Fin.last m ∉ B.image Fin.castSucc := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro i hi
    exact Fin.castSucc_ne_last i
  split_ifs <;> simp [Finset.card_insert_of_notMem hn,
    Finset.card_image_of_injective _ (Fin.castSucc_injective m)]

theorem audit_sum_omegaLe_merge {m : ℕ} {G : Type*} [Fintype G]
    (r : Setoid (Fin m)) (j : Fin m) (f : (Fin (m + 1) → G) → ℂ) :
    (∑ w ∈ omegaLe (auditMerge r j), f w) =
      ∑ v ∈ omegaLe r, f (Fin.snoc v (v j)) := by
  classical
  symm
  apply Finset.sum_bij (fun (v : Fin m → G) _ => Fin.snoc v (v j))
  · intro v hv
    simp only [omegaLe, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    intro a b hab
    have hh : ∀ i, (Fin.snoc v (v j) : Fin (m + 1) → G) i =
        v (auditMergeProjection j i) := by
      intro i
      induction i using Fin.lastCases <;> simp [auditMergeProjection]
    rw [hh, hh]
    exact hv _ _ hab
  · intro v hv t ht heq
    exact (Fin.snoc_injective2 heq).1
  · intro w hw
    have hh : ∀ a b, (auditMerge r j).r a b → w a = w b := by
      simpa only [omegaLe, Finset.mem_filter, Finset.mem_univ, true_and] using hw
    let v : Fin m → G := fun i => w i.castSucc
    refine ⟨v, ?_, ?_⟩
    · simp only [omegaLe, Finset.mem_filter, Finset.mem_univ, true_and]
      intro a b hab
      apply hh
      change r.r (auditMergeProjection j a.castSucc) (auditMergeProjection j b.castSucc)
      simpa [auditMergeProjection] using hab
    · funext i
      induction i using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last]
        apply hh
        change r.r (auditMergeProjection j j.castSucc) (auditMergeProjection j (Fin.last m))
        simp [auditMergeProjection]
      | cast i => simp [v]
  · intro v hv
    rfl

theorem audit_merge_product {m : ℕ} (r : Setoid (Fin m)) (j : Fin m) :
    (∏ B ∈ blocks (auditMerge r j), ((B.card - 1).factorial : ℂ)) =
      ((auditBlock r j).card : ℂ) *
        ∏ B ∈ blocks r, ((B.card - 1).factorial : ℂ) := by
  classical
  change (∏ B ∈ blocks (r.comap (auditMergeProjection j)),
    ((B.card - 1).factorial : ℂ)) = _
  rw [audit_blocks_comap _ (audit_merge_projection_surjective j), Finset.prod_image]
  · calc
      _ = ∏ B ∈ blocks r, (if j ∈ B then (B.card : ℂ) else 1) *
          ((B.card - 1).factorial : ℂ) := by
        apply Finset.prod_congr rfl
        intro B hB
        rw [audit_merge_pullback_card]
        split_ifs with hj
        · simp only [Nat.add_sub_cancel]
          have hpos : B.card ≠ 0 := Nat.ne_of_gt (Finset.card_pos.mpr ⟨j, hj⟩)
          exact_mod_cast (Nat.mul_factorial_pred hpos).symm
        · simp
      _ = (∏ B ∈ blocks r, if j ∈ B then (B.card : ℂ) else 1) *
          ∏ B ∈ blocks r, ((B.card - 1).factorial : ℂ) := Finset.prod_mul_distrib
      _ = _ := by
        congr 1
        rw [Finset.prod_eq_single (auditBlock r j)]
        · simp [auditBlock]
        · intro B hB hne
          have hn : j ∉ B := by
            intro hj
            exact hne ((audit_block_member_unique r j B hB).mp hj)
          simp [hn]
        · intro hn
          exact (hn ((audit_mem_blocks r _).mpr ⟨j, rfl⟩)).elim
  · exact (audit_pullback_injective _ (audit_merge_projection_surjective j)).injOn

theorem audit_merge_sign {m : ℕ} (r : Setoid (Fin m)) (j : Fin m) :
    (-1 : ℂ) ^ ((m + 1) - numClasses (auditMerge r j)) =
      -(-1 : ℂ) ^ (m - numClasses r) := by
  rw [audit_merge_numClasses]
  have hn : numClasses r ≤ m := by simpa using audit_numClasses_le_card r
  rw [show m + 1 - numClasses r = m - numClasses r + 1 by omega, pow_succ]
  ring

noncomputable def auditSingletonProjection {m : ℕ} (r : Setoid (Fin m)) :
    Fin (m + 1) → Option (Quotient r) :=
  Fin.snoc (fun i => some (Quotient.mk r i)) none

noncomputable def auditSingleton {m : ℕ} (r : Setoid (Fin m)) :
    Setoid (Fin (m + 1)) :=
  (⊥ : Setoid (Option (Quotient r))).comap (auditSingletonProjection r)

theorem audit_singleton_cast {m : ℕ} (r : Setoid (Fin m)) (i j : Fin m) :
    (auditSingleton r).r i.castSucc j.castSucc ↔ r.r i j := by
  change auditSingletonProjection r i.castSucc = auditSingletonProjection r j.castSucc ↔ _
  simp [auditSingletonProjection, Quotient.eq]

theorem audit_singleton_last {m : ℕ} (r : Setoid (Fin m)) (i : Fin m) :
    ¬ (auditSingleton r).r i.castSucc (Fin.last m) := by
  change ¬ auditSingletonProjection r i.castSucc = auditSingletonProjection r (Fin.last m)
  simp [auditSingletonProjection]

theorem audit_singleton_block_cast {m : ℕ} (r : Setoid (Fin m)) (i : Fin m) :
    auditBlock (auditSingleton r) i.castSucc = (auditBlock r i).image Fin.castSucc := by
  classical
  ext j
  induction j using Fin.lastCases with
  | last => simp [auditBlock, audit_singleton_last, Finset.mem_image, Fin.castSucc_ne_last]
  | cast j => simp [auditBlock, audit_singleton_cast]

theorem audit_singleton_block_last {m : ℕ} (r : Setoid (Fin m)) :
    auditBlock (auditSingleton r) (Fin.last m) = {Fin.last m} := by
  classical
  ext j
  induction j using Fin.lastCases with
  | last => simp [auditBlock]
  | cast j =>
    have hn := audit_singleton_last r j
    have hn' : ¬ (auditSingleton r).r (Fin.last m) j.castSucc :=
      fun h => hn ((auditSingleton r).symm h)
    simp [auditBlock, hn', Fin.castSucc_ne_last]

theorem audit_singleton_blocks {m : ℕ} (r : Setoid (Fin m)) :
    blocks (auditSingleton r) =
      insert {Fin.last m} ((blocks r).image (fun B => B.image Fin.castSucc)) := by
  classical
  ext B
  rw [audit_mem_blocks]
  simp only [Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.lastCases with
    | last => exact Or.inl (audit_singleton_block_last r)
    | cast i =>
      exact Or.inr ⟨auditBlock r i, (audit_mem_blocks r _).mpr ⟨i, rfl⟩,
        (audit_singleton_block_cast r i).symm⟩
  · rintro (rfl | ⟨C, hC, rfl⟩)
    · exact ⟨Fin.last m, (audit_singleton_block_last r).symm⟩
    · obtain ⟨i, rfl⟩ := (audit_mem_blocks r C).mp hC
      exact ⟨i.castSucc, (audit_singleton_block_cast r i).symm⟩

theorem audit_singleton_block_not_image {m : ℕ} (r : Setoid (Fin m)) :
    {Fin.last m} ∉ (blocks r).image (fun B => B.image Fin.castSucc) := by
  classical
  rintro h
  obtain ⟨B, hB, heq⟩ := Finset.mem_image.mp h
  have hh : Fin.last m ∈ B.image Fin.castSucc := by rw [heq]; simp
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hh
  exact Fin.castSucc_ne_last i he

theorem audit_singleton_numClasses {m : ℕ} (r : Setoid (Fin m)) :
    numClasses (auditSingleton r) = numClasses r + 1 := by
  classical
  unfold numClasses
  rw [audit_singleton_blocks, Finset.card_insert_of_notMem (audit_singleton_block_not_image r),
    Finset.card_image_of_injective _ (Finset.image_injective (Fin.castSucc_injective m))]

theorem audit_singleton_product {m : ℕ} (r : Setoid (Fin m)) :
    (∏ B ∈ blocks (auditSingleton r), ((B.card - 1).factorial : ℂ)) =
      ∏ B ∈ blocks r, ((B.card - 1).factorial : ℂ) := by
  classical
  rw [audit_singleton_blocks, Finset.prod_insert (audit_singleton_block_not_image r),
    Finset.prod_image]
  · simp only [Finset.card_singleton, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul]
    apply Finset.prod_congr rfl
    intro B hB
    rw [Finset.card_image_of_injective _ (Fin.castSucc_injective m)]
  · exact (Finset.image_injective (Fin.castSucc_injective m)).injOn

theorem audit_sum_omegaLe_singleton {m : ℕ} {G : Type*} [Fintype G]
    (r : Setoid (Fin m)) (f : (Fin (m + 1) → G) → ℂ) :
    (∑ w ∈ omegaLe (auditSingleton r), f w) =
      ∑ v ∈ omegaLe r, ∑ x : G, f (Fin.snoc v x) := by
  classical
  rw [Finset.sum_sigma']
  symm
  apply Finset.sum_bij (fun (p : Σ _ : Fin m → G, G) _ => Fin.snoc p.1 p.2)
  · intro p hp
    have hv := (Finset.mem_sigma.mp hp).1
    simp only [omegaLe, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast b => exact ((audit_singleton_last r b) ((auditSingleton r).symm hab)).elim
    | cast a =>
      induction b using Fin.lastCases with
      | last => exact ((audit_singleton_last r a) hab).elim
      | cast b => simpa using hv a b ((audit_singleton_cast r a b).mp hab)
  · intro p hp q hq heq
    obtain ⟨h₁, h₂⟩ := Fin.snoc_injective2 heq
    exact Sigma.ext h₁ (heq_of_eq h₂)
  · intro w hw
    have hh : ∀ a b, (auditSingleton r).r a b → w a = w b := by
      simpa only [omegaLe, Finset.mem_filter, Finset.mem_univ, true_and] using hw
    refine ⟨⟨Fin.init w, w (Fin.last m)⟩, ?_, Fin.snoc_init_self w⟩
    apply Finset.mem_sigma.mpr
    constructor
    · simp only [omegaLe, Finset.mem_filter, Finset.mem_univ, true_and]
      intro a b hab
      exact hh a.castSucc b.castSucc ((audit_singleton_cast r a b).mpr hab)
    · exact Finset.mem_univ _
  · intro p hp
    rfl



def auditRestrict {m : ℕ} (s : Setoid (Fin (m + 1))) : Setoid (Fin m) :=
  s.comap Fin.castSucc

theorem audit_restrict_singleton {m : ℕ} (r : Setoid (Fin m)) :
    auditRestrict (auditSingleton r) = r := by
  apply Setoid.ext
  exact audit_singleton_cast r

theorem audit_restrict_merge {m : ℕ} (r : Setoid (Fin m)) (j : Fin m) :
    auditRestrict (auditMerge r j) = r := by
  apply Setoid.ext
  intro a b
  change r.r (auditMergeProjection j a.castSucc) (auditMergeProjection j b.castSucc) ↔ r.r a b
  simp [auditMergeProjection]

theorem audit_setoid_eq_singleton {m : ℕ} (s : Setoid (Fin (m + 1)))
    (h : ∀ j : Fin m, ¬ s.r j.castSucc (Fin.last m)) :
    s = auditSingleton (auditRestrict s) := by
  apply Setoid.ext
  intro a b
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last => simp
    | cast b =>
      exact iff_of_false (fun hab => h b (s.symm hab))
        (fun hab => audit_singleton_last _ b ((auditSingleton _).symm hab))
  | cast a =>
    induction b using Fin.lastCases with
    | last => exact iff_of_false (h a) (audit_singleton_last _ a)
    | cast b => exact (audit_singleton_cast (auditRestrict s) a b).symm

theorem audit_setoid_eq_merge {m : ℕ} (s : Setoid (Fin (m + 1))) (j : Fin m)
    (h : s.r j.castSucc (Fin.last m)) : s = auditMerge (auditRestrict s) j := by
  apply Setoid.ext
  intro a b
  change s.r a b ↔ s.r (auditMergeProjection j a).castSucc (auditMergeProjection j b).castSucc
  have hh : ∀ a, s.r a (auditMergeProjection j a).castSucc := by
    intro a
    induction a using Fin.lastCases with
    | last => simpa [auditMergeProjection] using s.symm h
    | cast a => simp [auditMergeProjection]
  exact ⟨fun hab => s.trans (s.symm (hh a)) (s.trans hab (hh b)),
    fun hab => s.trans (hh a) (s.trans hab (s.symm (hh b)))⟩

noncomputable def auditExtend {m : ℕ}
    (p : Σ r : Setoid (Fin m), Option (Quotient r)) : Setoid (Fin (m + 1)) :=
  p.2.elim (auditSingleton p.1) (fun q => auditMerge p.1 q.out)

theorem audit_extend_restrict {m : ℕ}
    (p : Σ r : Setoid (Fin m), Option (Quotient r)) :
    auditRestrict (auditExtend p) = p.1 := by
  rcases p with ⟨r, o⟩
  cases o with
  | none => exact audit_restrict_singleton r
  | some q => exact audit_restrict_merge r q.out

theorem audit_extend_injective {m : ℕ} :
    Function.Injective (@auditExtend m) := by
  rintro ⟨r, o⟩ ⟨s, p⟩ h
  have he : r = s := (audit_extend_restrict ⟨r, o⟩).symm.trans
    ((congrArg auditRestrict h).trans (audit_extend_restrict ⟨s, p⟩))
  subst s
  congr 1
  cases o with
  | none =>
    cases p with
    | none => rfl
    | some q =>
      have hh : (auditSingleton r).r q.out.castSucc (Fin.last m) := by
        change auditSingleton r = auditMerge r q.out at h
        rw [h]
        change r.r (auditMergeProjection q.out q.out.castSucc)
          (auditMergeProjection q.out (Fin.last m))
        simp [auditMergeProjection]
      exact (audit_singleton_last r q.out hh).elim
  | some q =>
    cases p with
    | none =>
      have hh : (auditSingleton r).r q.out.castSucc (Fin.last m) := by
        change auditMerge r q.out = auditSingleton r at h
        rw [← h]
        change r.r (auditMergeProjection q.out q.out.castSucc)
          (auditMergeProjection q.out (Fin.last m))
        simp [auditMergeProjection]
      exact (audit_singleton_last r q.out hh).elim
    | some t =>
      congr 1
      apply Quotient.out_equiv_out.mp
      have hh : (auditMerge r q.out).r t.out.castSucc (Fin.last m) := by
        change auditMerge r q.out = auditMerge r t.out at h
        rw [h]
        change r.r (auditMergeProjection t.out t.out.castSucc)
          (auditMergeProjection t.out (Fin.last m))
        simp [auditMergeProjection]
      change r.r (auditMergeProjection q.out t.out.castSucc)
        (auditMergeProjection q.out (Fin.last m)) at hh
      exact r.symm (by simpa [auditMergeProjection] using hh)

theorem audit_extend_surjective {m : ℕ} :
    Function.Surjective (@auditExtend m) := by
  classical
  intro s
  by_cases h : ∃ j : Fin m, s.r j.castSucc (Fin.last m)
  · obtain ⟨j, hj⟩ := h
    let q : Quotient (auditRestrict s) := Quotient.mk _ j
    refine ⟨⟨auditRestrict s, some q⟩, ?_⟩
    change auditMerge (auditRestrict s) q.out = s
    symm
    apply audit_setoid_eq_merge
    have hr : (auditRestrict s).r q.out j := Quotient.exact q.out_eq
    exact s.trans hr hj
  · refine ⟨⟨auditRestrict s, none⟩, ?_⟩
    exact (audit_setoid_eq_singleton s (fun j hj => h ⟨j, hj⟩)).symm

theorem audit_sum_quotient_card {A : Type*} [Fintype A] [DecidableEq A]
    (r : Setoid A) (g : A → ℂ) (hg : ∀ a b, r.r a b → g a = g b) :
    (∑ q : Quotient r, ((auditBlock r q.out).card : ℂ) * g q.out) = ∑ a, g a := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (Quotient.mk r) g]
  apply Finset.sum_congr rfl
  intro q hq
  have hb : Finset.univ.filter (fun a => Quotient.mk r a = q) = auditBlock r q.out := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, auditBlock]
    constructor
    · intro ha
      exact Quotient.exact (q.out_eq.trans ha.symm)
    · intro ha
      exact (Quotient.sound (r.symm ha)).trans q.out_eq
  rw [hb]
  calc
    _ = ∑ a ∈ auditBlock r q.out, g q.out := by simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      exact hg q.out a (by simpa [auditBlock] using ha)

theorem audit_snoc_sum_constant {m : ℕ} {G : Type*} [Fintype G]
    (r : Setoid (Fin m)) (f : (Fin (m + 1) → G) → ℂ)
    (a b : Fin m) (hab : r.r a b) :
    (∑ v ∈ omegaLe r, f (Fin.snoc v (v a))) =
      ∑ v ∈ omegaLe r, f (Fin.snoc v (v b)) := by
  classical
  apply Finset.sum_congr rfl
  intro v hv
  have hh : ∀ a b, r.r a b → v a = v b := by
    simpa only [omegaLe, Finset.mem_filter, Finset.mem_univ, true_and] using hv
  rw [hh a b hab]

noncomputable def auditWeight {A : Type*} [Fintype A] [DecidableEq A]
    (r : Setoid A) : ℂ :=
  (-1 : ℂ) ^ (Fintype.card A - numClasses r) *
    ∏ B ∈ blocks r, ((B.card - 1).factorial : ℂ)

theorem audit_weight_singleton {m : ℕ} (r : Setoid (Fin m)) :
    auditWeight (auditSingleton r) = auditWeight r := by
  simp only [auditWeight, Fintype.card_fin, audit_singleton_numClasses,
    Nat.add_sub_add_right, audit_singleton_product]

theorem audit_weight_merge {m : ℕ} (r : Setoid (Fin m)) (j : Fin m) :
    auditWeight (auditMerge r j) =
      -auditWeight r * ((auditBlock r j).card : ℂ) := by
  simp only [auditWeight, Fintype.card_fin, audit_merge_sign, audit_merge_product]
  ring

theorem audit_sum_extend {m : ℕ} (k : Setoid (Fin (m + 1)) → ℂ) :
    (∑ s, k s) = ∑ r : Setoid (Fin m),
      (k (auditSingleton r) + ∑ q : Quotient r, k (auditMerge r q.out)) := by
  classical
  let e := Equiv.ofBijective (@auditExtend m) ⟨audit_extend_injective, audit_extend_surjective⟩
  rw [← e.sum_comp k, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro r hr
  change (∑ o : Option (Quotient r),
    k (o.elim (auditSingleton r) (fun q => auditMerge r q.out))) = _
  simp [Fintype.sum_option]

theorem audit_rhs_snoc_recurrence {m : ℕ} {G : Type*} [Fintype G]
    (f : (Fin (m + 1) → G) → ℂ) :
    (∑ s : Setoid (Fin (m + 1)), auditWeight s * ∑ w ∈ omegaLe s, f w) =
      ∑ r : Setoid (Fin m), auditWeight r *
        ((∑ v ∈ omegaLe r, ∑ x : G, f (Fin.snoc v x)) -
          ∑ j : Fin m, ∑ v ∈ omegaLe r, f (Fin.snoc v (v j))) := by
  classical
  rw [audit_sum_extend]
  apply Finset.sum_congr rfl
  intro r hr
  simp only [audit_weight_singleton, audit_weight_merge,
    audit_sum_omegaLe_singleton, audit_sum_omegaLe_merge]
  have hh := audit_sum_quotient_card r
    (fun j => ∑ v ∈ omegaLe r, f (Fin.snoc v (v j)))
    (audit_snoc_sum_constant r f)
  have he : (∑ q : Quotient r, -auditWeight r * ((auditBlock r q.out).card : ℂ) *
      ∑ v ∈ omegaLe r, f (Fin.snoc v (v q.out))) =
      -auditWeight r * ∑ j : Fin m, ∑ v ∈ omegaLe r, f (Fin.snoc v (v j)) := by
    rw [← hh, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    ring
  rw [he]
  ring

theorem audit_discrete_fin (m : ℕ) (hm : 1 ≤ m) {G : Type*}
    [Fintype G] [Nonempty G] [DecidableEq G] (f : (Fin m → G) → ℂ) :
    (∑ w ∈ omegaExact (⊥ : Setoid (Fin m)), f w) =
      ∑ r : Setoid (Fin m), (-1 : ℂ) ^ (m - numClasses r) *
        (∏ B ∈ blocks r, ((B.card - 1).factorial : ℂ)) *
        ∑ w ∈ omegaLe r, f w := by
  classical
  induction m, hm using Nat.le_induction with
  | base => exact audit_discrete_one f
  | succ m hm ih =>
    have ih' (g : (Fin m → G) → ℂ) :
        (∑ v ∈ omegaExact (⊥ : Setoid (Fin m)), g v) =
          ∑ r : Setoid (Fin m), auditWeight r * ∑ v ∈ omegaLe r, g v := by
      simpa only [auditWeight, Fintype.card_fin] using ih g
    suffices h : (∑ w ∈ omegaExact (⊥ : Setoid (Fin (m + 1))), f w) =
        ∑ r : Setoid (Fin (m + 1)), auditWeight r * ∑ w ∈ omegaLe r, f w by
      simpa only [auditWeight, Fintype.card_fin] using h
    rw [audit_discrete_snoc_recurrence, audit_rhs_snoc_recurrence, ih']
    simp_rw [ih']
    rw [Finset.sum_comm (s := Finset.univ), ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    simp only [mul_sub, Finset.mul_sum]

theorem prove_claim_3 : claim_3 := by
  apply audit_claim3_of_fin
  intro m hm G _ _ _ f
  exact audit_discrete_fin m hm f

noncomputable def idft (N : ℕ) [NeZero N] (f : ZMod N → ℂ) (t : ZMod N) : ℂ :=
  ((N : ℂ)⁻¹) * ∑ k, f k * Complex.exp
    (2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (t.val : ℂ) / (N : ℂ))

noncomputable def restrictedIDFT (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N))
    (f : T → ℂ) : Ω → ℂ := by
  classical
  exact fun k => idft N (fun t => if h : t ∈ T then f ⟨t, h⟩ else 0) k

def claim_13 : Prop :=
  ∀ (N : ℕ) [NeZero N], Nat.Prime N → ∀ (T Ω : Finset (ZMod N)),
    (T.card = Ω.card → Function.Bijective (restrictedDFT N T Ω)) ∧
    (T.card ≤ Ω.card → Function.Injective (restrictedDFT N T Ω)) ∧
    (Ω.card ≤ T.card → Function.Surjective (restrictedDFT N T Ω)) ∧
    (T.card = Ω.card → Function.Bijective (restrictedIDFT N T Ω)) ∧
    (T.card ≤ Ω.card → Function.Injective (restrictedIDFT N T Ω)) ∧
    (Ω.card ≤ T.card → Function.Surjective (restrictedIDFT N T Ω))

def claim_14 : Prop :=
  ∀ (N : ℕ) [NeZero N], Nat.Prime N → ∀ (Ω : Finset (ZMod N)),
    (∀ f g : ZMod N → ℂ,
      2 * (supp f).card ≤ Ω.card → 2 * (supp g).card ≤ Ω.card →
      (∀ k ∈ Ω, dft N f k = dft N g k) → f = g) ∧
    (Ω ≠ Finset.univ → ∃ f g : ZMod N → ℂ,
      f ≠ g ∧ 2 * (supp f).card ≤ Ω.card + 2 ∧
      2 * (supp g).card ≤ Ω.card + 2 ∧
      ∀ k ∈ Ω, dft N f k = dft N g k)

theorem audit_dft_sub {N : ℕ} [NeZero N] (f g : ZMod N → ℂ) (k : ZMod N) :
    dft N (fun t => f t - g t) k = dft N f k - dft N g k := by
  simp only [dft, sub_mul, Finset.sum_sub_distrib]

theorem audit_fourier_extend_restrict {N : ℕ} [NeZero N] (T : Finset (ZMod N))
    (f : ZMod N → ℂ) (hf : supp f ⊆ T) :
    (fun t => if h : t ∈ T then f (⟨t, h⟩ : T) else 0) = f := by
  classical
  funext t
  by_cases ht : t ∈ T
  · simp [ht]
  · have hz : f t = 0 := by
      by_contra hn
      exact ht (hf (by simpa [supp] using hn))
    simp [ht, hz]

theorem audit_claim14_of_claim13 (hc : claim_13) : claim_14 := by
  classical
  intro N _ hN Ω
  constructor
  · intro f g hf hg hfg
    let T := supp f ∪ supp g
    have hTc : T.card ≤ Ω.card := by
      have hu := Finset.card_union_le (supp f) (supp g)
      dsimp [T]
      omega
    have hi := (hc N hN T Ω).2.1 hTc
    have he : restrictedDFT N T Ω (fun t => f t) =
        restrictedDFT N T Ω (fun t => g t) := by
      funext k
      simp only [restrictedDFT,
        audit_fourier_extend_restrict T f Finset.subset_union_left,
        audit_fourier_extend_restrict T g Finset.subset_union_right]
      exact hfg k k.property
    have h := hi he
    funext t
    by_cases ht : t ∈ T
    · exact congrFun h ⟨t, ht⟩
    · have hft : f t = 0 := by
        by_contra hn
        exact ht (Finset.mem_union_left _ (by simpa [supp] using hn))
      have hgt : g t = 0 := by
        by_contra hn
        exact ht (Finset.mem_union_right _ (by simpa [supp] using hn))
      rw [hft, hgt]
  · intro hΩ
    obtain ⟨k₀, hk₀⟩ : ∃ k : ZMod N, k ∉ Ω := by
      by_contra hn
      apply hΩ
      apply Finset.eq_univ_of_forall
      simpa only [not_exists, not_not] using hn
    have hΩc : Ω.card + 1 ≤ (Finset.univ : Finset (ZMod N)).card := by
      have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hΩ)
      omega
    obtain ⟨U, _, hUc⟩ := Finset.exists_subset_card_eq hΩc
    obtain ⟨T, hTU, hTc⟩ := Finset.exists_subset_card_eq
      (show (Ω.card + 1) / 2 ≤ U.card by omega)
    let S := U \ T
    have hSc : S.card = U.card - T.card := Finset.card_sdiff_of_subset hTU
    let Ω' := insert k₀ Ω
    have hcard : U.card = Ω'.card := by simp [Ω', hk₀, hUc]
    obtain ⟨v, hv⟩ := (hc N hN U Ω').1 hcard |>.surjective
      (fun k => if (k : ZMod N) = k₀ then 1 else 0)
    let h : ZMod N → ℂ := fun t => if ht : t ∈ U then v ⟨t, ht⟩ else 0
    have hh (k : Ω') : dft N h k = if (k : ZMod N) = k₀ then 1 else 0 :=
      congrFun hv k
    have hh₀ : dft N h k₀ = 1 := by
      simpa using hh ⟨k₀, Finset.mem_insert_self _ _⟩
    have hhΩ (k : ZMod N) (hk : k ∈ Ω) : dft N h k = 0 := by
      have hne : k ≠ k₀ := by intro he; exact hk₀ (he ▸ hk)
      simpa [hne] using hh ⟨k, Finset.mem_insert_of_mem hk⟩
    let f : ZMod N → ℂ := fun t => if t ∈ T then h t else 0
    let g : ZMod N → ℂ := fun t => if t ∈ S then -h t else 0
    have hfg : (fun t => f t - g t) = h := by
      funext t
      by_cases ht : t ∈ T
      · have hs : t ∉ S := by simp [S, ht]
        simp [f, g, ht, hs]
      · by_cases hu : t ∈ U
        · have hs : t ∈ S := Finset.mem_sdiff.mpr ⟨hu, ht⟩
          simp [f, g, ht, hs]
        · have hs : t ∉ S := by simp [S, hu]
          simp [f, g, h, ht, hs, hu]
    have hfs : supp f ⊆ T := by
      intro t ht
      by_contra hn
      simp [supp, f, hn] at ht
    have hgs : supp g ⊆ S := by
      intro t ht
      by_contra hn
      simp [supp, g, hn] at ht
    refine ⟨f, g, ?_, ?_, ?_, ?_⟩
    · intro he
      have hz : h = 0 := by
        rw [← hfg, he]
        funext t
        simp
      have : dft N h k₀ = 0 := by simp [hz, dft]
      exact one_ne_zero (hh₀.symm.trans this)
    · have := Finset.card_le_card hfs
      omega
    · have := Finset.card_le_card hgs
      omega
    · intro k hk
      have he := hhΩ k hk
      rw [← hfg, audit_dft_sub] at he
      exact sub_eq_zero.mp he

theorem audit_subst_difference_dvd {m : ℕ} (i j : Fin m)
    (P : MvPolynomial (Fin m) ℤ) :
    (MvPolynomial.X j - MvPolynomial.X i) ∣
      P - MvPolynomial.rename (fun k => if k = j then i else k) P := by
  classical
  let s := MvPolynomial.rename (R := ℤ) (fun k : Fin m => if k = j then i else k)
  change (MvPolynomial.X j - MvPolynomial.X i) ∣ P - s P
  induction P using MvPolynomial.induction_on with
  | C c => simp [s]
  | add P Q hP hQ =>
      simpa only [map_add, add_sub_add_comm] using dvd_add hP hQ
  | mul_X P k hP =>
      have hk : (MvPolynomial.X j - MvPolynomial.X i) ∣
          MvPolynomial.X k - s (MvPolynomial.X k) := by
        by_cases h : k = j
        · subst k; simp [s]
        · simp [s, h]
      have h := dvd_add (hP.mul_right (MvPolynomial.X k)) (hk.mul_left (s P))
      convert h using 1; simp only [map_mul]; ring

noncomputable def audit_upperPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun e => e.1 < e.2)

noncomputable def audit_alternant {m : ℕ} (b : Fin m → ℕ) :
    MvPolynomial (Fin m) ℤ :=
  Matrix.det (fun i j : Fin m => MvPolynomial.X i ^ b j)

noncomputable def audit_vandermondeFactor {m : ℕ} (S : Finset (Fin m × Fin m)) :
    MvPolynomial (Fin m) ℤ :=
  ∏ e ∈ S, (MvPolynomial.X e.2 - MvPolynomial.X e.1)

theorem audit_subst_alternant_zero {m : ℕ} (b : Fin m → ℕ)
    (i j : Fin m) (hij : i < j) :
    MvPolynomial.rename (fun k => if k = j then i else k) (audit_alternant b) = 0 := by
  classical
  change (MvPolynomial.rename (R := ℤ) (fun k => if k = j then i else k)).toRingHom
    (Matrix.det (Matrix.of fun i j : Fin m => MvPolynomial.X i ^ b j)) = 0
  rw [RingHom.map_det]
  apply Matrix.det_zero_of_row_eq (ne_of_lt hij)
  funext k
  simp [MvPolynomial.rename_X, ne_of_lt hij, Matrix.map_apply]

theorem audit_subst_factor_ne_zero {m : ℕ} (i j : Fin m) (hij : i < j)
    (S : Finset (Fin m × Fin m)) (hS : S ⊆ audit_upperPairs m)
    (hnot : (i, j) ∉ S) :
    MvPolynomial.rename (fun k => if k = j then i else k)
      (audit_vandermondeFactor S) ≠ 0 := by
  classical
  simp only [audit_vandermondeFactor, map_prod, map_sub, MvPolynomial.rename_X]
  apply Finset.prod_ne_zero_iff.mpr
  intro e he
  have hel : e.1 < e.2 := (Finset.mem_filter.mp (hS he)).2
  apply sub_ne_zero.mpr
  intro hx
  have h := MvPolynomial.X_injective hx
  split_ifs at h with h2 h1 h1
  · exact (ne_of_lt hel) (h1.trans h2.symm)
  · have heq : e = (i, j) := Prod.ext h.symm h2
    exact hnot (heq ▸ he)
  · exact (ne_of_lt (hij.trans (h1 ▸ hel))) h.symm
  · exact (ne_of_lt hel) h.symm

theorem audit_vandermondeFactor_dvd_alternant {m : ℕ} (b : Fin m → ℕ)
    (S : Finset (Fin m × Fin m)) (hS : S ⊆ audit_upperPairs m) :
    audit_vandermondeFactor S ∣ audit_alternant b := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [audit_vandermondeFactor]
  | @insert e S he ih =>
      have hsub : S ⊆ audit_upperPairs m := fun x hx => hS (Finset.mem_insert_of_mem hx)
      obtain ⟨R, hR⟩ := ih hsub
      have hel : e.1 < e.2 := (Finset.mem_filter.mp (hS (Finset.mem_insert_self e S))).2
      let s := MvPolynomial.rename (R := ℤ)
        (fun k : Fin m => if k = e.2 then e.1 else k)
      have hz : s R = 0 := by
        have hz := audit_subst_alternant_zero b e.1 e.2 hel
        rw [hR, map_mul] at hz
        exact (mul_eq_zero.mp hz).resolve_left
          (audit_subst_factor_ne_zero e.1 e.2 hel S hsub he)
      have hd := audit_subst_difference_dvd e.1 e.2 R
      change (MvPolynomial.X e.2 - MvPolynomial.X e.1) ∣ R - s R at hd
      rw [hz, sub_zero] at hd
      obtain ⟨Q, hQ⟩ := hd
      refine ⟨Q, ?_⟩
      rw [hR, hQ]
      simp [audit_vandermondeFactor, he, mul_assoc, mul_left_comm]

theorem audit_alternant_has_quotient {m : ℕ} (b : Fin m → ℕ) :
    ∃ Q : MvPolynomial (Fin m) ℤ,
      audit_alternant b = audit_vandermondeFactor (audit_upperPairs m) * Q :=
  audit_vandermondeFactor_dvd_alternant b (audit_upperPairs m) (fun _ h => h)

set_option maxHeartbeats 800000 in
theorem audit_cyclotomic_obstruction {p : ℕ} (hp : p.Prime) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) {m : ℕ} (a : Fin m → ℕ)
    (Q : MvPolynomial (Fin m) ℤ)
    (hz : MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (fun i => ζ ^ a i) Q = 0) :
    (p : ℤ) ∣ MvPolynomial.eval (fun _ => (1 : ℤ)) Q := by
  let q := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin m => (Polynomial.X : Polynomial ℤ) ^ a i) Q
  have hc (R : MvPolynomial (Fin m) ℤ) :
      Polynomial.aeval ζ (MvPolynomial.eval₂Hom Polynomial.C
        (fun i : Fin m => (Polynomial.X : Polynomial ℤ) ^ a i) R) =
        MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (fun i => ζ ^ a i) R := by
    induction R using MvPolynomial.induction_on with
    | C c => simp
    | add R S hR hS => simp only [map_add, hR, hS]
    | mul_X R i hR =>
        simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_X', Polynomial.aeval_X, hR]
  have hq : Polynomial.aeval ζ q = 0 := (hc Q).trans hz
  have hd : Polynomial.cyclotomic p ℤ ∣ q := by
    rw [Polynomial.cyclotomic_eq_minpoly hζ hp.pos]
    exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hp.pos) hq
  have h1 (R : MvPolynomial (Fin m) ℤ) :
      Polynomial.eval 1 (MvPolynomial.eval₂Hom Polynomial.C
        (fun i : Fin m => (Polynomial.X : Polynomial ℤ) ^ a i) R) =
        MvPolynomial.eval (fun _ => (1 : ℤ)) R := by
    induction R using MvPolynomial.induction_on with
    | C c => simp
    | add R S hR hS => simp only [map_add, Polynomial.eval_add, hR, hS]
    | mul_X R i hR =>
        simp only [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, one_pow, hR]
  have : Fact p.Prime := ⟨hp⟩
  have he := map_dvd (Polynomial.evalRingHom (1 : ℤ)) hd
  change Polynomial.eval 1 (Polynomial.cyclotomic p ℤ) ∣ Polynomial.eval 1 q at he
  rw [Polynomial.eval_one_cyclotomic_prime] at he
  exact (h1 Q) ▸ he

theorem audit_eval_vandermondeFactor_ne_zero {p m : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (a : Fin m → ℕ) (ha : StrictMono a)
    (hap : ∀ i, a i < p) :
    MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (fun i => ζ ^ a i)
      (audit_vandermondeFactor (audit_upperPairs m)) ≠ 0 := by
  classical
  simp only [audit_vandermondeFactor, map_prod, map_sub, MvPolynomial.eval₂Hom_X']
  apply Finset.prod_ne_zero_iff.mpr
  intro e he
  have hel := (Finset.mem_filter.mp he).2
  apply sub_ne_zero.mpr
  intro h
  exact (ne_of_lt (ha hel)) (hζ.pow_inj (hap e.2) (hap e.1) h).symm

theorem audit_chebotarev_of_quotient {p m : ℕ} (hp : p.Prime) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (a b : Fin m → ℕ) (ha : StrictMono a)
    (hap : ∀ i, a i < p) (Q : MvPolynomial (Fin m) ℤ)
    (hQ : audit_alternant b = audit_vandermondeFactor (audit_upperPairs m) * Q)
    (hunit : ¬ (p : ℤ) ∣ MvPolynomial.eval (fun _ => (1 : ℤ)) Q) :
    Matrix.det (fun i j : Fin m => ζ ^ (a i * b j)) ≠ 0 := by
  intro hz
  have he : MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (fun i => ζ ^ a i)
      (audit_alternant b) = 0 := by
    change (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (fun i => ζ ^ a i))
      (Matrix.det (Matrix.of fun i j : Fin m => MvPolynomial.X i ^ b j)) = 0
    rw [RingHom.map_det]
    have hmat : (Matrix.of (fun i j : Fin m => (MvPolynomial.X i : MvPolynomial (Fin m) ℤ) ^ b j)).map
        (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (fun i => ζ ^ a i)) =
        Matrix.of (fun i j : Fin m => ζ ^ (a i * b j)) := by
      ext i j
      simp [pow_mul]
    change Matrix.det ((Matrix.of (fun i j : Fin m =>
      (MvPolynomial.X i : MvPolynomial (Fin m) ℤ) ^ b j)).map
      (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (fun i => ζ ^ a i))) = 0
    rw [hmat]
    exact hz
  rw [hQ, map_mul] at he
  have hzero := (mul_eq_zero.mp he).resolve_left
    (audit_eval_vandermondeFactor_ne_zero hζ a ha hap)
  exact hunit (audit_cyclotomic_obstruction hp hζ a Q hzero)

theorem audit_binomial_det_identity {m : ℕ} (b : Fin m → ℕ) :
    (∏ i : Fin m, (i.val.factorial : ℤ)) *
      Matrix.det (fun i j : Fin m => (Nat.choose (b j) i.val : ℤ)) =
      (Matrix.vandermonde (fun i : Fin m => (b i : ℤ))).det := by
  classical
  change (∏ i : Fin m, (i.val.factorial : ℤ)) *
    (Matrix.of (fun i j : Fin m => (Nat.choose (b j) i.val : ℤ))).det = _
  have hv := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
    (fun i : Fin m => (b i : ℤ)) (fun i : Fin m => descPochhammer ℤ i.val)
    (fun i => descPochhammer_natDegree ℤ i.val)
    (fun i => monic_descPochhammer ℤ i.val)
  rw [hv]
  have hm : (Matrix.of (fun i j : Fin m =>
      (descPochhammer ℤ j.val).eval (b i : ℤ))) =
      Matrix.of (fun i j : Fin m => (j.val.factorial : ℤ) *
        (Nat.choose (b i) j.val : ℤ)) := by
    ext i j
    simp only [Matrix.of_apply, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hh := Matrix.det_mul_row (fun j : Fin m => (j.val.factorial : ℤ))
    (Matrix.of fun i j : Fin m => (Nat.choose (b i) j.val : ℤ))
  simp only [Matrix.of_apply] at hh
  rw [hm, hh]
  congr 1
  exact (Matrix.det_transpose (Matrix.of (fun i j : Fin m =>
    (Nat.choose (b i) j.val : ℤ))))

theorem audit_binomial_det_not_dvd {p m : ℕ} (hp : p.Prime)
    (b : Fin m → ℕ) (hb : StrictMono b) (hbp : ∀ i, b i < p) :
    ¬ (p : ℤ) ∣ Matrix.det (fun i j : Fin m => (Nat.choose (b j) i.val : ℤ)) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  intro hd
  have hh := hd.mul_left (∏ i : Fin m, (i.val.factorial : ℤ))
  rw [audit_binomial_det_identity b] at hh
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd
    (Matrix.vandermonde (fun i : Fin m => (b i : ℤ))).det p).mpr hh
  have hm : (Int.castRingHom (ZMod p)).mapMatrix
      (Matrix.vandermonde (fun i : Fin m => (b i : ℤ))) =
      Matrix.vandermonde (fun i : Fin m => (b i : ZMod p)) := by
    ext i j
    simp [Matrix.vandermonde]
  change (Int.castRingHom (ZMod p))
    (Matrix.vandermonde (fun i : Fin m => (b i : ℤ))).det = 0 at hz
  rw [RingHom.map_det, hm] at hz
  have hi : Function.Injective (fun i : Fin m => (b i : ZMod p)) := by
    intro i j he
    apply hb.injective
    have he' := congrArg ZMod.val he
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (hbp i),
      Nat.mod_eq_of_lt (hbp j)] using he'
  exact (Matrix.det_vandermonde_ne_zero_iff.mpr hi) hz

theorem audit_chebotarev_of_quotient_value {p m : ℕ} (hp : p.Prime) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (a b : Fin m → ℕ)
    (ha : StrictMono a) (hb : StrictMono b)
    (hap : ∀ i, a i < p) (hbp : ∀ i, b i < p)
    (hvalue : ∀ Q : MvPolynomial (Fin m) ℤ,
      audit_alternant b = audit_vandermondeFactor (audit_upperPairs m) * Q →
      MvPolynomial.eval (fun _ => (1 : ℤ)) Q =
        Matrix.det (fun i j : Fin m => (Nat.choose (b j) i.val : ℤ))) :
    Matrix.det (fun i j : Fin m => ζ ^ (a i * b j)) ≠ 0 := by
  obtain ⟨Q, hQ⟩ := audit_alternant_has_quotient b
  apply audit_chebotarev_of_quotient hp hζ a b ha hap Q hQ
  rw [hvalue Q hQ]
  exact audit_binomial_det_not_dvd hp b hb hbp

theorem audit_box_expansion {m : ℕ} (b : Fin m → ℕ) :
    (∏ i : Fin m, (1 + MvPolynomial.X i : MvPolynomial (Fin m) ℤ) ^ b i) =
    ∑ r : (∀ i : Fin m, Fin (b i + 1)),
      MvPolynomial.C (∏ i : Fin m, (Nat.choose (b i) (r i).val : ℤ)) *
        ∏ i : Fin m, MvPolynomial.X i ^ (r i).val := by
  classical
  calc
    _ = ∏ i : Fin m, ∑ k : Fin (b i + 1),
        MvPolynomial.C (Nat.choose (b i) k.val : ℤ) * MvPolynomial.X i ^ k.val := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [add_comm, add_pow, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro k hk
      simp [mul_comm, map_natCast]
    _ = _ := by
      rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl
      intro r hr
      simp only [Finset.prod_mul_distrib, map_prod]

theorem audit_box_coeff {m : ℕ} (b : Fin m → ℕ) (d : Fin m →₀ ℕ) :
    (∏ i : Fin m, (1 + MvPolynomial.X i : MvPolynomial (Fin m) ℤ) ^ b i).coeff d =
      ∏ i : Fin m, (Nat.choose (b i) (d i) : ℤ) := by
  classical
  rw [audit_box_expansion, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_prod_X_pow]
  by_cases h : ∀ i, d i ≤ b i
  · let r : ∀ i : Fin m, Fin (b i + 1) := fun i => ⟨d i, by have := h i; omega⟩
    rw [Finset.sum_eq_single r]
    · have he : d = Finsupp.indicator Finset.univ (fun i _ => (r i).val) := by
        ext i
        simp [r]
      rw [ite_eq_left he, mul_one]
    · intro q hq hqr
      have hn : d ≠ Finsupp.indicator Finset.univ (fun i _ => (q i).val) := by
        intro he
        apply hqr
        funext i
        apply Fin.ext
        simpa [r] using (congrArg (fun f : Fin m →₀ ℕ => f i) he).symm
      simp [hn]
    · simp
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hz : (Nat.choose (b i) (d i) : ℤ) = 0 := by
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hi), Int.natCast_zero]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz]
    apply Finset.sum_eq_zero
    intro r hr
    have hn : d ≠ Finsupp.indicator Finset.univ (fun j _ => (r j).val) := by
      intro he
      have he' := congrArg (fun f : Fin m →₀ ℕ => f i) he
      have hr := (r i).isLt
      simp only [Finsupp.indicator_of_mem, Finset.mem_univ] at he'
      omega
    simp [hn]

noncomputable def audit_stair (m : ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm Fin.val

theorem audit_stair_apply {m : ℕ} (i : Fin m) : audit_stair m i = i.val := by
  simp [audit_stair]

theorem audit_perm_le_identity {m : ℕ} (σ : Equiv.Perm (Fin m))
    (h : ∀ i, (σ i).val ≤ i.val) : σ = 1 := by
  have hs : ∑ i : Fin m, (σ i).val = ∑ i : Fin m, i.val :=
    Equiv.sum_comp σ Fin.val
  have he := (Finset.sum_eq_sum_iff_of_le (fun i (_ : i ∈ Finset.univ) => h i)).mp hs
  apply Equiv.ext
  intro i
  exact Fin.ext (he i (Finset.mem_univ i))

theorem audit_vandermonde_as_det (m : ℕ) :
    audit_vandermondeFactor (audit_upperPairs m) =
      (Matrix.vandermonde (fun i : Fin m => (MvPolynomial.X i : MvPolynomial (Fin m) ℤ))).det := by
  classical
  rw [Matrix.det_vandermonde]
  simp only [audit_vandermondeFactor, audit_upperPairs, Finset.prod_filter]
  rw [← Finset.univ_product_univ, Finset.prod_product]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← Finset.prod_filter]
  congr 1
  ext j
  simp

theorem audit_permuted_power_product {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (∏ i : Fin m, (MvPolynomial.X (σ i) : MvPolynomial (Fin m) ℤ) ^ i.val) =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm (fun i => (σ.symm i).val)) 1 := by
  classical
  have he := Equiv.prod_comp σ (fun i => (MvPolynomial.X i : MvPolynomial (Fin m) ℤ) ^ (σ.symm i).val)
  simp only [Equiv.symm_apply_apply] at he
  rw [he]
  rw [MvPolynomial.prod_X_pow]
  have hf : Finsupp.indicator Finset.univ (fun i _ => (σ.symm i).val) =
      Finsupp.equivFunOnFinite.symm (fun i => (σ.symm i).val) := by
    ext i
    simp
  rw [hf]

theorem audit_stair_vandermonde_mul {m : ℕ} (P : MvPolynomial (Fin m) ℤ) :
    (audit_vandermondeFactor (audit_upperPairs m) * P).coeff (audit_stair m) =
      P.coeff 0 := by
  classical
  rw [audit_vandermonde_as_det, Matrix.det_apply, Finset.sum_mul, MvPolynomial.coeff_sum]
  simp_rw [Matrix.vandermonde_apply, audit_permuted_power_product]
  rw [Finset.sum_eq_single 1]
  · simp only [map_one, one_smul]
    change (MvPolynomial.monomial (audit_stair m) 1 * P).coeff (audit_stair m) = _
    simp [MvPolynomial.coeff_monomial_mul']
  · intro σ hσ hσ1
    simp only [smul_mul_assoc,
      MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial_mul']
    have hn : ¬ Finsupp.equivFunOnFinite.symm (fun i => (σ.symm i).val) ≤ audit_stair m := by
      intro hh
      apply hσ1
      have he : σ.symm = 1 := audit_perm_le_identity σ.symm (fun i => by
        have := hh i
        simpa [audit_stair] using this)
      exact inv_eq_one.mp he
    simp [hn]
  · simp

theorem audit_permuted_box_coeff {m : ℕ} (σ : Equiv.Perm (Fin m))
    (b : Fin m → ℕ) (d : Fin m →₀ ℕ) :
    (∏ i : Fin m, (1 + MvPolynomial.X (σ i) : MvPolynomial (Fin m) ℤ) ^ b i).coeff d =
      ∏ i : Fin m, (Nat.choose (b i) (d (σ i)) : ℤ) := by
  classical
  have he := Equiv.prod_comp σ (fun i =>
    (1 + MvPolynomial.X i : MvPolynomial (Fin m) ℤ) ^ b (σ.symm i))
  simp only [Equiv.symm_apply_apply] at he
  rw [he, audit_box_coeff]
  have he' := Equiv.prod_comp σ (fun i => (Nat.choose (b (σ.symm i)) (d i) : ℤ))
  simpa only [Equiv.symm_apply_apply] using he'.symm

noncomputable def audit_translate {m : ℕ} :
    MvPolynomial (Fin m) ℤ →+* MvPolynomial (Fin m) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => 1 + MvPolynomial.X i)

theorem audit_translate_vandermonde (m : ℕ) :
    audit_translate (audit_vandermondeFactor (audit_upperPairs m)) =
      audit_vandermondeFactor (audit_upperPairs m) := by
  classical
  simp [audit_vandermondeFactor, audit_translate]

theorem audit_translate_constant {m : ℕ} (P : MvPolynomial (Fin m) ℤ) :
    (audit_translate P).coeff 0 = MvPolynomial.eval (fun _ => (1 : ℤ)) P := by
  change MvPolynomial.constantCoeff (audit_translate P) = _
  induction P using MvPolynomial.induction_on with
  | C c => simp [audit_translate]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP =>
      simp only [map_mul, audit_translate, MvPolynomial.eval₂Hom_X', map_add,
        map_one, MvPolynomial.constantCoeff_X, add_zero, mul_one, MvPolynomial.eval_X]
      exact hP

theorem audit_translate_alternant_coeff {m : ℕ} (b : Fin m → ℕ) :
    (audit_translate (audit_alternant b)).coeff (audit_stair m) =
      Matrix.det (fun i j : Fin m => (Nat.choose (b j) i.val : ℤ)) := by
  classical
  change (audit_translate (Matrix.det (Matrix.of (fun i j : Fin m =>
    (MvPolynomial.X i : MvPolynomial (Fin m) ℤ) ^ b j)))).coeff (audit_stair m) =
      Matrix.det (Matrix.of (fun i j : Fin m => (Nat.choose (b j) i.val : ℤ)))
  rw [Matrix.det_apply, Matrix.det_apply]
  simp only [Units.smul_def, map_sum, map_zsmul, map_prod, map_pow,
    audit_translate, Matrix.of_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.coeff_sum,
    MvPolynomial.coeff_smul, audit_permuted_box_coeff, audit_stair_apply]

theorem audit_quotient_eval_one {m : ℕ} (b : Fin m → ℕ)
    (Q : MvPolynomial (Fin m) ℤ)
    (hQ : audit_alternant b = audit_vandermondeFactor (audit_upperPairs m) * Q) :
    MvPolynomial.eval (fun _ => (1 : ℤ)) Q =
      Matrix.det (fun i j : Fin m => (Nat.choose (b j) i.val : ℤ)) := by
  have h := congrArg (fun P : MvPolynomial (Fin m) ℤ =>
    (audit_translate P).coeff (audit_stair m)) hQ
  rw [audit_translate_alternant_coeff, map_mul, audit_translate_vandermonde,
    audit_stair_vandermonde_mul, audit_translate_constant] at h
  exact h.symm

theorem chebotarev_det_ne_zero {p m : ℕ} (hp : p.Prime) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (a b : Fin m → ℕ)
    (ha : StrictMono a) (hb : StrictMono b)
    (hap : ∀ i, a i < p) (hbp : ∀ i, b i < p) :
    Matrix.det (fun i j : Fin m => ζ ^ (a i * b j)) ≠ 0 :=
  audit_chebotarev_of_quotient_value hp hζ a b ha hb hap hbp
    (audit_quotient_eval_one b)

noncomputable def audit_kernel {α : Type*} (K : α → α → ℂ)
    (T Ω : Finset α) (f : T → ℂ) : Ω → ℂ :=
  fun k => ∑ t : T, K k t * f t

theorem audit_chebotarev_square {p : ℕ} [NeZero p] (hp : p.Prime) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (T Ω : Finset (ZMod p)) (hcard : T.card = Ω.card) :
    Function.Bijective (audit_kernel (fun k t : ZMod p => ζ ^ (k.val * t.val)) T Ω) := by
  classical
  let : LinearOrder (ZMod p) := LinearOrder.lift' ZMod.val (ZMod.val_injective p)
  let eT : Fin T.card ≃ T := (T.orderIsoOfFin rfl).toEquiv
  let eΩ : Fin T.card ≃ Ω := (Ω.orderIsoOfFin hcard.symm).toEquiv
  let a : Fin T.card → ℕ := fun i => (eΩ i).val.val
  let b : Fin T.card → ℕ := fun i => (eT i).val.val
  have ha : StrictMono a := (Ω.orderEmbOfFin hcard.symm).strictMono
  have hb : StrictMono b := (T.orderEmbOfFin rfl).strictMono
  let M : Matrix (Fin T.card) (Fin T.card) ℂ := fun i j => ζ ^ (a i * b j)
  have hd : M.det ≠ 0 := chebotarev_det_ne_zero hp hζ a b ha hb
    (fun i => ZMod.val_lt _) (fun i => ZMod.val_lt _)
  have hi : Function.Injective M.mulVec := Matrix.mulVec_injective_of_det_ne_zero hd
  have hs : Function.Surjective M.mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr
    (M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd))
  have he (f : T → ℂ) (i : Fin T.card) :
      M.mulVec (fun j => f (eT j)) i =
        audit_kernel (fun k t : ZMod p => ζ ^ (k.val * t.val)) T Ω f (eΩ i) := by
    exact Equiv.sum_comp eT (fun t : T => ζ ^ ((eΩ i).val.val * t.val.val) * f t)
  constructor
  · intro f g hfg
    have hh : (fun j => f (eT j)) = (fun j => g (eT j)) := hi (by
      funext i
      rw [he, he, hfg])
    funext t
    simpa using congrFun hh (eT.symm t)
  · intro g
    obtain ⟨f, hf⟩ := hs (fun i => g (eΩ i))
    refine ⟨fun t => f (eT.symm t), ?_⟩
    funext k
    have hh := he (fun t => f (eT.symm t)) (eΩ.symm k)
    simpa only [Equiv.symm_apply_apply, Equiv.apply_symm_apply, hf] using hh.symm

theorem audit_kernel_ambient {α : Type*} [Fintype α] [DecidableEq α] (K : α → α → ℂ)
    (T Ω : Finset α) (f : T → ℂ) (k : Ω) :
    audit_kernel K T Ω f k = ∑ t, if h : t ∈ T then K k t * f ⟨t, h⟩ else 0 := by
  classical
  exact Finset.sum_attach_eq_sum_dite T (fun t => K k t * f t)

theorem audit_kernel_extend {α : Type*} [Fintype α] [DecidableEq α] (K : α → α → ℂ)
    (S T Ω : Finset α) (hST : S ⊆ T) (f : S → ℂ) :
    audit_kernel K T Ω (fun t => if h : t.val ∈ S then f ⟨t.val, h⟩ else 0) =
      audit_kernel K S Ω f := by
  classical
  funext k
  rw [audit_kernel_ambient, audit_kernel_ambient]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases hS : t ∈ S
  · simp [hS, hST hS]
  · by_cases hT : t ∈ T <;> simp [hS, hT]

theorem audit_kernel_rank {α : Type*} [Fintype α] [DecidableEq α] (K : α → α → ℂ)
    (hK : ∀ T Ω : Finset α, T.card = Ω.card → Function.Bijective (audit_kernel K T Ω))
    (T Ω : Finset α) :
    (T.card = Ω.card → Function.Bijective (audit_kernel K T Ω)) ∧
    (T.card ≤ Ω.card → Function.Injective (audit_kernel K T Ω)) ∧
    (Ω.card ≤ T.card → Function.Surjective (audit_kernel K T Ω)) := by
  classical
  refine ⟨hK T Ω, ?_, ?_⟩
  · intro hc f g hfg
    obtain ⟨S, hSΩ, hSc⟩ := Finset.exists_subset_card_eq hc
    apply (hK T S hSc.symm).1
    funext k
    exact congrFun hfg ⟨k.val, hSΩ k.property⟩
  · intro hc g
    obtain ⟨S, hST, hSc⟩ := Finset.exists_subset_card_eq hc
    obtain ⟨f, hf⟩ := (hK S Ω hSc).2 g
    refine ⟨fun t => if h : t.val ∈ S then f ⟨t.val, h⟩ else 0, ?_⟩
    rw [audit_kernel_extend K S T Ω hST f, hf]

theorem audit_kernel_scaled_square {α : Type*} [Fintype α] (K : α → α → ℂ)
    (T Ω : Finset α) (hK : Function.Bijective (audit_kernel K T Ω))
    (c : ℂ) (hc : c ≠ 0) :
    Function.Bijective (audit_kernel (fun k t => c * K k t) T Ω) := by
  classical
  have hscale : Function.Bijective (fun f : Ω → ℂ => fun k => c * f k) := by
    constructor
    · intro f g h
      funext k
      exact mul_left_cancel₀ hc (congrFun h k)
    · intro g
      refine ⟨fun k => c⁻¹ * g k, ?_⟩
      funext k
      simp [hc]
  convert hscale.comp hK using 1
  funext f k
  simp [audit_kernel, Finset.mul_sum, mul_assoc]

theorem audit_exp_kernel (z : ℂ) (p : ℕ) (k t : ZMod p) :
    Complex.exp (z * (k.val : ℂ) * (t.val : ℂ) / (p : ℂ)) =
      Complex.exp (z / (p : ℂ)) ^ (k.val * t.val) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem audit_restrictedDFT_kernel (p : ℕ) [NeZero p] (T Ω : Finset (ZMod p)) :
    restrictedDFT p T Ω = audit_kernel (fun k t : ZMod p =>
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I / (p : ℂ)) ^ (k.val * t.val)) T Ω := by
  classical
  funext f k
  rw [audit_kernel_ambient]
  unfold restrictedDFT dft
  apply Finset.sum_congr rfl
  intro t ht
  by_cases h : t ∈ T
  · simp only [dite_eq_left h]
    rw [audit_exp_kernel (-2 * (Real.pi : ℂ) * Complex.I) p (k : ZMod p) t]
    exact mul_comm _ _
  · simp [h]

theorem audit_restrictedIDFT_kernel (p : ℕ) [NeZero p] (T Ω : Finset (ZMod p)) :
    restrictedIDFT p T Ω = audit_kernel (fun k t : ZMod p =>
      (p : ℂ)⁻¹ * Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ)) ^
        (k.val * t.val)) T Ω := by
  classical
  funext f k
  rw [audit_kernel_ambient]
  unfold restrictedIDFT idft
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases h : t ∈ T
  · simp only [dite_eq_left h]
    rw [audit_exp_kernel (2 * (Real.pi : ℂ) * Complex.I) p t (k : ZMod p), Nat.mul_comm t.val]
    ring
  · simp [h]

theorem audit_fourier_primitive_pos {p : ℕ} [NeZero p] :
    IsPrimitiveRoot (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ))) p :=
  Complex.isPrimitiveRoot_exp p (NeZero.ne p)

theorem audit_fourier_primitive_neg {p : ℕ} [NeZero p] :
    IsPrimitiveRoot (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I / (p : ℂ))) p := by
  have h := (audit_fourier_primitive_pos (p := p)).inv
  rw [← Complex.exp_neg] at h
  convert h using 1; congr 1; ring

theorem prove_claim_13 : claim_13 := by
  classical
  intro p _ hp T Ω
  have hn := audit_kernel_rank
    (fun k t : ZMod p => Complex.exp (-2 * (Real.pi : ℂ) * Complex.I / (p : ℂ)) ^
      (k.val * t.val))
    (audit_chebotarev_square hp audit_fourier_primitive_neg) T Ω
  have hp' := audit_kernel_rank
    (fun k t : ZMod p => (p : ℂ)⁻¹ *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ)) ^ (k.val * t.val))
    (fun S U hc => audit_kernel_scaled_square _ S U
      (audit_chebotarev_square hp audit_fourier_primitive_pos S U hc)
      (p : ℂ)⁻¹ (inv_ne_zero (by exact_mod_cast (NeZero.ne p)))) T Ω
  rw [audit_restrictedDFT_kernel, audit_restrictedIDFT_kernel]
  exact ⟨hn.1, hn.2.1, hn.2.2, hp'.1, hp'.2.1, hp'.2.2⟩


theorem prove_claim_14 : claim_14 :=
  audit_claim14_of_claim13 prove_claim_13


noncomputable def bernoulliProbabilityGeneric {G : Type*} [Fintype G]
    (τ : ℝ) (E : Finset G → Prop) : ℝ := by
  classical
  exact ∑ Ω : Finset G,
    if E Ω then τ ^ Ω.card * (1 - τ) ^ (Fintype.card G - Ω.card) else 0

noncomputable def periodicDifference {N : ℕ} [NeZero N]
    (f : ZMod N → ℂ) (t : ZMod N) : ℂ := f t - f (t - 1)

noncomputable def isUniqueTVMinimizer (N : ℕ) [NeZero N]
    (Ω : Finset (ZMod N)) (f : ZMod N → ℂ) : Prop :=
  ∀ g : ZMod N → ℂ,
    (∀ k ∈ Ω, dft N g k = dft N f k) →
    (∑ t, g t) = dft N f 0 →
    l1_norm (periodicDifference f) ≤ l1_norm (periodicDifference g) ∧
      (l1_norm (periodicDifference g) = l1_norm (periodicDifference f) → g = f)

noncomputable def claim_15 : Prop :=
  ∀ M : ℝ, 0 < M → ∃ α : ℝ, 0 < α ∧ ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ τ : ℝ, 0 < τ → τ < 1 →
    ∀ f : ZMod N → ℂ,
    ((supp f).card : ℝ) ≤ α * (Real.log (N : ℝ))⁻¹ * (τ * (N : ℝ)) →
      1 - C * (N : ℝ) ^ (-M) ≤
        bernoulliProbabilityGeneric τ (fun Ω => isUniqueL1Minimizer N Ω f)

noncomputable def claim_16 : Prop :=
  ∀ M : ℝ, 0 < M → ∃ α : ℝ, 0 < α ∧ ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ τ : ℝ, 0 < τ → τ < 1 →
    ∀ f : ZMod N → ℂ,
    ((supp (periodicDifference f)).card : ℝ) ≤
      α * (Real.log (N : ℝ))⁻¹ * (τ * (N : ℝ)) →
      1 - C * (N : ℝ) ^ (-M) ≤
        bernoulliProbabilityGeneric τ (fun Ω => isUniqueTVMinimizer N Ω f)

noncomputable def dft2 (n : ℕ) [NeZero n]
    (f : ZMod n × ZMod n → ℂ) (k : ZMod n × ZMod n) : ℂ :=
  ∑ t, f t * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
    ((k.1.val : ℂ) * (t.1.val : ℂ) + (k.2.val : ℂ) * (t.2.val : ℂ)) / (n : ℂ))

noncomputable def supp2 {n : ℕ} [NeZero n]
    (f : ZMod n × ZMod n → ℂ) : Finset (ZMod n × ZMod n) := by
  classical
  exact Finset.univ.filter (fun t => f t ≠ 0)

noncomputable def isUniqueL1Minimizer2 (n : ℕ) [NeZero n]
    (Ω : Finset (ZMod n × ZMod n)) (f : ZMod n × ZMod n → ℂ) : Prop :=
  ∀ g : ZMod n × ZMod n → ℂ, (∀ k ∈ Ω, dft2 n g k = dft2 n f k) →
    (∑ t, ‖f t‖) ≤ ∑ t, ‖g t‖ ∧
      ((∑ t, ‖g t‖) = ∑ t, ‖f t‖ → g = f)

noncomputable def claim_17 : Prop :=
  ∀ M : ℝ, 0 < M → ∃ α : ℝ, 0 < α ∧ ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ τ : ℝ, 0 < τ → τ < 1 →
    ∀ f : ZMod n × ZMod n → ℂ,
    ((supp2 f).card : ℝ) ≤ α * (Real.log ((n : ℝ) ^ 2))⁻¹ * (τ * (n : ℝ) ^ 2) →
      1 - C * ((n : ℝ) ^ 2) ^ (-M) ≤
        bernoulliProbabilityGeneric τ (fun Ω => isUniqueL1Minimizer2 n Ω f)

noncomputable def euclideanOperatorNorm {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) : ℝ := ‖Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) A‖

noncomputable def claim_18 : Prop :=
  ∀ (Ns : ℕ → ℕ) [∀ j, NeZero (Ns j)]
    (Ts : ∀ j, Finset (ZMod (Ns j))) (τs : ℕ → ℝ),
    (∀ j, 2 ≤ Ns j ∧ 0 < τs j ∧ τs j < 1 ∧
      ((Ts j).card : ℝ) ≤ (Real.log (τs j * (Ns j : ℝ)))⁻¹ * (τs j * (Ns j : ℝ))) →
    Filter.Tendsto (fun j => ((Ts j).card : ℝ)) Filter.atTop Filter.atTop →
    Filter.Tendsto (fun j => τs j * (Ns j : ℝ)) Filter.atTop Filter.atTop →
    ∀ ε : ℝ, 0 < ε →
    Filter.Tendsto (fun j => bernoulliProbabilityGeneric (τs j) (fun Ω =>
      (1 + ε) * Real.sqrt (gamma_sq (τs j)) * Real.sqrt (Real.log ((Ts j).card : ℝ)) *
        Real.sqrt (((Ts j).card : ℝ) * (τs j * (Ns j : ℝ))) <
          euclideanOperatorNorm (H0_mat (Ns j) (Ts j) Ω)))
      Filter.atTop (nhds 0)

noncomputable def epsilonM (N : ℕ) (τ M : ℝ) : ℝ :=
  Real.sqrt (2 * M * Real.log (N : ℝ) / (τ * (N : ℝ)))

noncomputable def neumannMatrix (N : ℕ) [NeZero N]
    (T Ω : Finset (ZMod N)) : Matrix T T ℂ := by
  classical
  exact 1 - ((Ω.card : ℂ)⁻¹ • H0_mat N T Ω)

noncomputable def claim_19 : Prop :=
  ∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ (T : Finset (ZMod N)) (τ M α : ℝ),
  0 < τ → τ ≤ 44 / 100 → 0 < M → 0 < α → α < 1 →
  4 ≤ (M + 1) * Real.log (N : ℝ) → M * Real.log (N : ℝ) < τ * (N : ℝ) →
  ((T.card : ℝ) ≤ (α * (1 - epsilonM N τ M)) ^ 2 / gamma_sq τ *
    (τ * (N : ℝ) / ((M + 1) * Real.log (N : ℝ)))) →
  ((α * (1 - epsilonM N τ M)) ^ 2 / gamma_sq τ *
    (τ * (N : ℝ) / ((M + 1) * Real.log (N : ℝ))) < (T.card : ℝ) + 1) →
    1 - (1 + 2 / gamma_sq τ) * (N : ℝ) ^ (-M) ≤
      bernoulliProbabilityGeneric τ (fun Ω => Ω.Nonempty ∧
        ∃ B : Matrix T T ℂ, neumannMatrix N T Ω * B = 1 ∧ B * neumannMatrix N T Ω = 1)


noncomputable def Hextend (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N)) :
    Matrix (ZMod N) T ℂ := by
  classical
  exact fun t s => if t = s.val then 0 else -∑ w ∈ Ω, Complex.exp
    (2 * (Real.pi : ℂ) * Complex.I * (w.val : ℂ) *
      ((t.val : ℂ) - (s.val.val : ℂ)) / (N : ℂ))

noncomputable def X_value (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N))
    (f : ZMod N → ℂ) : ℕ → ZMod N → ℂ
  | 0 => sgn_vec f
  | m + 1 => fun t => ∑ s : T, Hextend N T Ω t s * X_value N T Ω f m s.val

noncomputable def truncated_value (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N))
    (f : ZMod N → ℂ) (n : ℕ) (t : ZMod N) : ℂ :=
  ∑ m ∈ Finset.range n, ((Ω.card : ℂ)⁻¹) ^ (m + 1) * X_value N T Ω f (m + 1) t

noncomputable def P0_value (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N))
    (f : ZMod N → ℂ) (n : ℕ) (t : ZMod N) : ℂ :=
  truncated_value N T Ω f n t

noncomputable def Q0_value (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N))
    (f : ZMod N → ℂ) (n : ℕ) (t : ZMod N) : ℂ :=
  truncated_value N T Ω f (n - 1) t

noncomputable def bernoulliProbability (N : ℕ) [NeZero N] (τ : ℝ)
    (event : Finset (ZMod N) → Prop) : ℝ := by
  classical
  exact (E_bernoulli N τ (fun Ω => if event Ω then 1 else 0)).re

noncomputable def moment_X (N : ℕ) [NeZero N] (T : Finset (ZMod N))
    (f : ZMod N → ℂ) (m k : ℕ) (t : ZMod N) (τ : ℝ) : ℝ :=
  (E_bernoulli N τ (fun Ω => (‖X_value N T Ω f m t‖ ^ (2 * k) : ℝ))).re

noncomputable def claim_20 : Prop :=
  ∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ (f : ZMod N → ℂ),
  ∀ (T : Finset (ZMod N)), T = supp f → T.Nonempty →
  ∀ (t₀ : ZMod N), t₀ ∉ T → ∀ (k m : ℕ), 1 ≤ k → 1 ≤ m →
  ∀ (τ : ℝ), 0 < τ → τ < 1 →
  let n := k * m
  moment_X N T f m k t₀ τ ≤ (T.card : ℝ)⁻¹ * (n : ℝ) *
    ((1 + Real.sqrt 5) / 2) ^ (2 * n) * max (a_n N T.card n τ) (b_n N T.card n τ) ∧
  (eq_n_small N T.card n τ →
    moment_X N T f m k t₀ τ ≤ 2 * Real.exp (-(n : ℝ)) * gamma_sq τ ^ n *
      (n : ℝ) ^ (n + 1) * (T.card : ℝ) ^ n * (τ * (N : ℝ)) ^ n)

noncomputable def epsilon_M (N : ℕ) (τ M : ℝ) : ℝ :=
  Real.sqrt (2 * M * Real.log (N : ℝ) / (τ * (N : ℝ)))

noncomputable def epsilon_n (N n : ℕ) (τ M α : ℝ) : ℝ :=
  2 * (1 - epsilon_M N τ M)⁻¹ ^ (2 * n) * (n : ℝ) ^ 2 *
    Real.exp (-(n : ℝ)) * α ^ (2 * n) * (42 / 100 : ℝ)⁻¹ ^ (2 * n)

noncomputable def B_event (N : ℕ) [NeZero N] (τ M : ℝ)
    (Ω : Finset (ZMod N)) : Prop :=
  (Ω.card : ℝ) < (1 - epsilon_M N τ M) * (τ * (N : ℝ))



def eq_goodE_printed (N T_card n : ℕ) (τ α : ℝ) : Prop :=
  ∃ αM : ℝ, αM ≤ α ∧
    (T_card : ℝ) ≤ αM ^ 2 / gamma_sq τ * (τ * (N : ℝ) / (n : ℝ)) ∧
    αM ^ 2 / gamma_sq τ * (τ * (N : ℝ) / (n : ℝ)) < (T_card : ℝ) + 1

noncomputable def claim_21 : Prop :=
  ∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ (f : ZMod N → ℂ),
  ∀ (T : Finset (ZMod N)), T = supp f →
  ∀ (n : ℕ), 1 ≤ n → ∀ (τ M α : ℝ),
  0 < τ → τ < 1 → 0 < M → 0 < α → α < 1 →
  M * Real.log (N : ℝ) < τ * (N : ℝ) →
  epsilon_M N τ M ≠ 1 → eq_goodE_printed N T.card n τ α →
  (∀ t : ZMod N, ∃ A_t : Finset (ZMod N) → Prop,
    bernoulliProbability N τ A_t > 1 - epsilon_n N n τ M α ∧
    ∀ Ω, A_t Ω → ¬ B_event N τ M Ω →
      ‖P0_value N T Ω f n t‖ < 91 / 100 ∧
      ‖Q0_value N T Ω f n t‖ < 91 / 100) ∧
  bernoulliProbability N τ (fun Ω => ∃ t, 91 / 100 < ‖P0_value N T Ω f n t‖) ≤
    Real.rpow (N : ℝ) (-M) + (N : ℝ) * epsilon_n N n τ M α ∧
  bernoulliProbability N τ (fun Ω => ∃ t, 91 / 100 < ‖Q0_value N T Ω f n t‖) ≤
    Real.rpow (N : ℝ) (-M) + (N : ℝ) * epsilon_n N n τ M α

 theorem audit21_goodE : eq_goodE_printed 4 4 1 (1 / 4) (1 / 1000000) := by
  have hg : 0 < gamma_sq (1 / 4) := by
    unfold gamma_sq
    norm_num
    positivity
  have hs : (-Real.sqrt (4 * gamma_sq (1 / 4))) ^ 2 = 4 * gamma_sq (1 / 4) := by
    rw [neg_sq, Real.sq_sqrt (by positivity)]
  refine ⟨-Real.sqrt (4 * gamma_sq (1 / 4)), ?_, ?_, ?_⟩
  · nlinarith [Real.sqrt_nonneg (4 * gamma_sq (1 / 4))]
  · rw [hs]
    norm_num
    field_simp
    norm_num
  · rw [hs]
    norm_num
    field_simp
    nlinarith

theorem audit21_four_univ : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide

theorem audit21_four_exp (w s : ZMod 4) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (w.val : ℂ) *
      ((0 : ℂ) - (s.val : ℂ)) / (4 : ℂ)) = (-Complex.I) ^ (w.val * s.val) := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (w.val : ℂ) *
      ((0 : ℂ) - (s.val : ℂ)) / 4 =
      ((w.val * s.val : ℕ) : ℂ) * (-(Real.pi : ℂ) / 2 * Complex.I) by push_cast; ring]
  rw [Complex.exp_nat_mul, Complex.exp_neg_pi_div_two_mul_I]

theorem audit21_four_X (Ω : Finset (ZMod 4)) :
    X_value 4 Finset.univ Ω (fun _ => 1) 1 0 =
      ∑ w ∈ Ω, (if w = 0 then (-3 : ℂ) else 1) := by
  classical
  simp only [X_value, Hextend, sgn_vec, one_ne_zero, ↓reduceIte, norm_one,
    Complex.ofReal_one, div_one, mul_one]
  simp only [show (0 : ZMod 4).val = 0 from rfl, Nat.cast_zero, Nat.cast_ofNat, audit21_four_exp]
  rw [Finset.sum_coe_sort_eq_attach, Finset.sum_attach_univ]
  change (∑ s : ZMod 4, if (0 : ZMod 4) = s then 0 else
    -∑ w ∈ Ω, (-Complex.I) ^ (w.val * s.val)) = _
  rw [audit21_four_univ]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have h01 : (0 : ZMod 4) ≠ 1 := by decide
  have h02 : (0 : ZMod 4) ≠ 2 := by decide
  have h03 : (0 : ZMod 4) ≠ 3 := by decide
  simp only [ite_true, ite_eq_right h01, ite_eq_right h02, ite_eq_right h03, zero_add]
  simp only [← Finset.sum_neg_distrib]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w hw
  have hc : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by
    have hm : w ∈ ({0,1,2,3} : Finset (ZMod 4)) := by rw [← audit21_four_univ]; simp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  rcases hc with rfl | rfl | rfl | rfl <;>
    norm_num [show (0 : ZMod 4).val = 0 from rfl,
      show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
      show (3 : ZMod 4).val = 3 from rfl, Ne.symm h01, Ne.symm h02, Ne.symm h03,
      pow_succ, Complex.I_sq] <;> ring

def audit21_small_sets : Finset (Finset (ZMod 4)) :=
  {{0}, {1}, {2}, {3}, {0,1}, {0,2}, {0,3}}

def audit21_small_event (Ω : Finset (ZMod 4)) : Prop := Ω ∈ audit21_small_sets

theorem audit21_small_bad (Ω : Finset (ZMod 4)) (h : audit21_small_event Ω) :
    ∃ t, (91 / 100 : ℝ) < ‖P0_value 4 Finset.univ Ω (fun _ => 1) 1 t‖ := by
  classical
  refine ⟨0, ?_⟩
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h30 : (3 : ZMod 4) ≠ 0 := by decide
  simp only [audit21_small_event, audit21_small_sets, Finset.mem_insert,
    Finset.mem_singleton] at h
  simp only [P0_value, truncated_value, Finset.range_one, Finset.sum_singleton,
    zero_add, pow_one, audit21_four_X]
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Finset.sum_insert, Finset.sum_singleton, h10, h20, h30,
      Ne.symm h10, Ne.symm h20, Ne.symm h30]

theorem audit21_probability_real (E : Finset (ZMod 4) → Prop) [DecidablePred E] :
    bernoulliProbability 4 (1 / 4) E =
      ∑ Ω : Finset (ZMod 4), (1 / 4 : ℝ) ^ Ω.card * (3 / 4 : ℝ) ^ (4 - Ω.card) *
        (if E Ω then 1 else 0) := by
  classical
  unfold bernoulliProbability E_bernoulli
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro Ω hΩ
  by_cases he : E Ω <;> simp only [he, ite_true, ite_false, mul_one, mul_zero,
    Complex.ofReal_re]
  norm_num only
  rfl

theorem audit21_small_probability :
    bernoulliProbability 4 (1 / 4) audit21_small_event = 135 / 256 := by
  classical
  rw [audit21_probability_real]
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have hf : Finset.univ.filter audit21_small_event =
      audit21_small_sets := by ext Ω; simp [audit21_small_event]
  rw [hf]
  unfold audit21_small_sets
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h30 : (3 : ZMod 4) ≠ 0 := by decide
  norm_num [h10, h20, h30, Ne.symm h10, Ne.symm h20, Ne.symm h30]

theorem audit21_probability_mono (E F : Finset (ZMod 4) → Prop)
    (h : ∀ Ω, E Ω → F Ω) :
    bernoulliProbability 4 (1 / 4) E ≤ bernoulliProbability 4 (1 / 4) F := by
  classical
  rw [audit21_probability_real, audit21_probability_real]
  apply Finset.sum_le_sum
  intro Ω hΩ
  by_cases he : E Ω
  · have hf := h Ω he
    simp [he, hf]
  · by_cases hf : F Ω
    · simp [he, hf]
      positivity
    · simp [he, hf]

theorem audit21_epsilon_bounds :
    epsilon_M 4 (1 / 4) (1 / 2) ≠ 1 ∧
    epsilon_n 4 1 (1 / 4) (1 / 2) (1 / 1000000) < 1 / 10000 := by
  have hl : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlo : (121 / 100 : ℝ) < Real.log 4 := by
    rw [hl]
    linarith [Real.log_two_gt_d9]
  have hhi : Real.log (4 : ℝ) < 2 := by
    rw [hl]
    linarith [Real.log_two_lt_d9]
  have hs := Real.sq_sqrt (by linarith : 0 ≤ Real.log (4 : ℝ))
  have hp := Real.sqrt_nonneg (Real.log (4 : ℝ))
  have hroot : (11 / 10 : ℝ) < Real.sqrt (Real.log 4) := by nlinarith
  have hε : epsilon_M 4 (1 / 4) (1 / 2) = Real.sqrt (Real.log 4) := by
    norm_num [epsilon_M]
  have hinv : (1 - epsilon_M 4 (1 / 4) (1 / 2))⁻¹ ^ 2 < (100 : ℝ) := by
    rw [hε]
    have hz : (1 : ℝ) / 10 < Real.sqrt (Real.log 4) - 1 := by linarith
    have hi : (Real.sqrt (Real.log 4) - 1)⁻¹ < (10 : ℝ) := by
      apply (inv_lt_iff_one_lt_mul₀ (by linarith)).mpr
      linarith
    have hi0 : 0 ≤ (Real.sqrt (Real.log 4) - 1)⁻¹ := by positivity
    have heq : 1 - Real.sqrt (Real.log 4) = -(Real.sqrt (Real.log 4) - 1) := by ring
    rw [heq, inv_neg, neg_sq]
    nlinarith
  constructor
  · rw [hε]
    linarith
  · have he : Real.exp (-1 : ℝ) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by norm_num)
    have hep : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
    have hm := mul_le_mul hinv.le he hep.le (by norm_num : (0 : ℝ) ≤ 100)
    norm_num [epsilon_n, ← inv_pow]
    nlinarith [sq_nonneg ((1 - epsilon_M 4 (1 / 4) (1 / 2))⁻¹)]

theorem refute_claim_21 : ¬ claim_21 := by
  intro h
  have harch : (1 / 2 : ℝ) * Real.log 4 < (1 / 4 : ℝ) * 4 := by
    have hlog : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [hlog]
    linarith [Real.log_two_lt_d9]
  have hsupp : (Finset.univ : Finset (ZMod 4)) = supp (fun _ : ZMod 4 => (1 : ℂ)) := by
    ext t
    simp [supp]
  have hh := h 4 (by norm_num) (fun _ => 1) Finset.univ hsupp 1 (by norm_num)
    (1 / 4) (1 / 2) (1 / 1000000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) harch audit21_epsilon_bounds.1
  have hgood : eq_goodE_printed 4 (Finset.univ : Finset (ZMod 4)).card 1
      (1 / 4) (1 / 1000000) := by
    simpa using audit21_goodE
  have hup := (hh hgood).2.1
  have hlow := audit21_probability_mono audit21_small_event
    (fun Ω => ∃ t, 91 / 100 < ‖P0_value 4 Finset.univ Ω (fun _ => 1) 1 t‖)
    audit21_small_bad
  rw [audit21_small_probability] at hlow
  have hpow : (4 : ℝ) ^ (-(1 / 2) : ℝ) = 1 / 2 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    norm_num
  norm_num only [Nat.cast_ofNat, Real.rpow_eq_pow] at hup
  linarith [audit21_epsilon_bounds.2]


theorem audit22_probability_true (N : ℕ) [NeZero N] (τ : ℝ) :
    bernoulliProbability N τ (fun _ => True) = 1 := by
  classical
  simp only [bernoulliProbability, E_bernoulli, ite_true, mul_one, Complex.re_sum,
    Complex.ofReal_re]
  have h := Fintype.sum_pow_mul_eq_add_pow (ZMod N) τ (1 - τ)
  simpa only [ZMod.card, add_sub_cancel, one_pow] using h


open scoped Matrix.Norms.Frobenius

noncomputable def scaled_H0 (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N)) : Matrix T T ℂ :=
  (Ω.card : ℂ)⁻¹ • H0_mat N T Ω

noncomputable def remainder22 (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N)) (n : ℕ) : Matrix T T ℂ :=
  (1 - scaled_H0 N T Ω ^ n)⁻¹ - 1

noncomputable def sign_col22 (N : ℕ) [NeZero N] (T : Finset (ZMod N))
    (f : ZMod N → ℂ) : Matrix T Unit ℂ := fun t _ => sgn_vec f t.val

noncomputable def neumann_col22 (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N))
    (f : ZMod N → ℂ) (n : ℕ) : Matrix T Unit ℂ :=
  ∑ m ∈ Finset.range n, scaled_H0 N T Ω ^ m * sign_col22 N T f

noncomputable def Hrow22 (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N))
    (t : ZMod N) : Matrix Unit T ℂ := fun _ s => Hextend N T Ω t s

noncomputable def P1_value (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N))
    (f : ZMod N → ℂ) (n : ℕ) (t : ZMod N) : ℂ :=
  ((Ω.card : ℂ)⁻¹ • (Hrow22 N T Ω t * remainder22 N T Ω n * neumann_col22 N T Ω f n)) () ()

theorem audit22_sign_le_one (N : ℕ) [NeZero N] (f : ZMod N → ℂ) (t : ZMod N) :
    ‖sgn_vec f t‖ ≤ 1 := by
  classical
  by_cases h : f t = 0
  · simp [sgn_vec, h]
  · simp [sgn_vec, h, Complex.norm_real]

theorem audit22_sign_col_bound (N : ℕ) [NeZero N] (T : Finset (ZMod N))
    (f : ZMod N → ℂ) : ‖sign_col22 N T f‖ ≤ Real.sqrt (T.card : ℝ) := by
  classical
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ t : T, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro t ht
      simp only [Fintype.sum_unique, sign_col22, Real.rpow_two]
      nlinarith [audit22_sign_le_one N f t.val, norm_nonneg (sgn_vec f t.val)]
    _ = _ := by simp

set_option maxHeartbeats 2000000 in
theorem audit22_Hentry_bound (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N))
    (t : ZMod N) (s : T) : ‖Hextend N T Ω t s‖ ≤ (Ω.card : ℝ) := by
  classical
  unfold Hextend
  split
  · simp
  · rw [norm_neg]
    calc
      _ ≤ ∑ w ∈ Ω, ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (w.val : ℂ) *
        ((t.val : ℂ) - (s.val.val : ℂ)) / (N : ℂ))‖ := norm_sum_le _ _
      _ = _ := by
        have hnorm (w : ZMod N) : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (w.val : ℂ) *
            ((t.val : ℂ) - (s.val.val : ℂ)) / (N : ℂ))‖ = 1 := by
          rw [Complex.norm_exp]
          simp only [Complex.div_natCast_re, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
            Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im,
            Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, sub_zero,
            Real.exp_zero, zero_div, zero_add, add_zero, mul_one]
        simp only [hnorm, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem audit22_Hrow_bound (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N))
    (t : ZMod N) : ‖Hrow22 N T Ω t‖ ≤ (Ω.card : ℝ) * Real.sqrt (T.card : ℝ) := by
  classical
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Fintype.sum_unique]
  calc
    _ ≤ Real.sqrt (∑ s : T, (Ω.card : ℝ)^2) := by
      apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro s hs
      simp only [Hrow22, Real.rpow_two]
      nlinarith [audit22_Hentry_bound N T Ω t s, norm_nonneg (Hextend N T Ω t s)]
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      rw [mul_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]

theorem audit22_neumann_col_bound (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N))
    (f : ZMod N → ℂ) (n : ℕ) (α : ℝ) (hα : 0 ≤ α) (hα1 : α < 1)
    (hM : ‖scaled_H0 N T Ω‖ ≤ α) :
    ‖neumann_col22 N T Ω f n‖ ≤ (n : ℝ) * Real.sqrt (T.card : ℝ) := by
  classical
  unfold neumann_col22
  calc
    _ ≤ ∑ m ∈ Finset.range n, ‖scaled_H0 N T Ω ^ m * sign_col22 N T f‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range n, Real.sqrt (T.card : ℝ) := by
      apply Finset.sum_le_sum
      intro m hm
      by_cases hz : m = 0
      · subst m
        simpa using audit22_sign_col_bound N T f
      · calc
          _ ≤ ‖scaled_H0 N T Ω ^ m‖ * ‖sign_col22 N T f‖ := Matrix.frobenius_norm_mul _ _
          _ ≤ α ^ m * Real.sqrt (T.card : ℝ) := by
            gcongr
            exact (norm_pow_le' _ (Nat.pos_of_ne_zero hz)).trans (pow_le_pow_left₀ (norm_nonneg _) hM _)
            exact audit22_sign_col_bound N T f
          _ ≤ _ := mul_le_of_le_one_left (Real.sqrt_nonneg _) (pow_le_one₀ hα hα1.le)
    _ = _ := by simp


theorem audit22_remainder_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (α : ℝ) (n : ℕ)
    (hα : 0 ≤ α) (hα1 : α < 1) (hn : 0 < n) (hM : ‖M‖ ≤ α) :
    ‖((1 - M ^ n)⁻¹ - 1)‖ ≤ α ^ n / (1 - α ^ n) := by
  have hp : ‖M ^ n‖ ≤ α ^ n :=
    (norm_pow_le' M hn).trans (pow_le_pow_left₀ (norm_nonneg M) hM n)
  have hαn : α ^ n < 1 := pow_lt_one₀ hα hα1 (Nat.ne_of_gt hn)
  have hMn : ‖M ^ n‖ < 1 := hp.trans_lt hαn
  rw [Matrix.nonsing_inv_eq_ringInverse, ← geom_series_eq_inverse _ hMn,
    ← geom_series_succ _ hMn]
  have hbound := tsum_iterate_mul_le_of_norm_lt_one (M ^ n) hMn
  simp only [mul_right_iterate_apply_self] at hbound
  exact hbound.trans (div_le_div₀ (pow_nonneg hα n) hp (sub_pos.mpr hαn)
    (sub_le_sub_left hp 1))


theorem audit22_scaled_bound (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N))
    (α : ℝ) (hΩ : 0 < Ω.card)
    (hH : frobeniusNorm N T (H0_mat N T Ω) ≤ α * (Ω.card : ℝ)) :
    ‖scaled_H0 N T Ω‖ ≤ α := by
  have hpos : (0 : ℝ) < Ω.card := by exact_mod_cast hΩ
  have he : ‖H0_mat N T Ω‖ = frobeniusNorm N T (H0_mat N T Ω) := by
    rw [Matrix.frobenius_norm_def, frobeniusNorm, Real.sqrt_eq_rpow]
    simp only [Real.rpow_two]
  rw [scaled_H0, norm_smul, norm_inv, Complex.norm_natCast, he]
  exact (inv_mul_le_iff₀ hpos).mpr (by simpa only [mul_comm] using hH)

theorem audit22_size_bound (N d n : ℕ) (τ α : ℝ) (hn : 1 ≤ n)
    (hτ : 0 < τ) (hτ1 : τ < 1) (hα : 0 < α) (hα1 : α < 1)
    (hgood : eq_goodE N d n τ α) :
    (n : ℝ) * (d : ℝ) ≤ Real.rpow (τ * (N : ℝ)) (3 / 2 : ℝ) := by
  rcases hgood with ⟨αM, hαM, hαMα, hd, _⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx : 0 ≤ τ * (N : ℝ) := mul_nonneg hτ.le (Nat.cast_nonneg _)
  have hg : 1 ≤ gamma_sq τ := by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    have hs0 := Real.sqrt_nonneg (5 : ℝ)
    have hs1 : 1 ≤ Real.sqrt (5 : ℝ) := by nlinarith
    unfold gamma_sq
    apply (le_div_iff₀ (by linarith : 0 < 1 - τ)).mpr
    nlinarith
  have hm : αM ^ 2 ≤ gamma_sq τ := by nlinarith
  have hc : αM ^ 2 / gamma_sq τ ≤ 1 := (div_le_one (by linarith)).mpr hm
  have hd' : (d : ℝ) ≤ τ * (N : ℝ) / (n : ℝ) :=
    hd.trans (mul_le_of_le_one_left (div_nonneg hx hnpos.le) hc)
  have hnd : (n : ℝ) * (d : ℝ) ≤ τ * (N : ℝ) := by
    simpa only [mul_comm] using (le_div_iff₀ hnpos).mp hd'
  by_cases hz : d = 0
  · simp only [hz, Nat.cast_zero, mul_zero]
    exact Real.rpow_nonneg hx _
  · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hx1 : 1 ≤ τ * (N : ℝ) := by nlinarith
    exact hnd.trans (Real.self_le_rpow_of_one_le hx1 (by norm_num))


theorem audit22_P1_bound (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N))
    (f : ZMod N → ℂ) (n : ℕ) (τ α : ℝ) (hn : 1 ≤ n)
    (hτ : 0 < τ) (hτ1 : τ < 1) (hα : 0 < α) (hα1 : α < 1)
    (hgood : eq_goodE N T.card n τ α)
    (hsmall : Real.rpow (τ * (N : ℝ)) (3 / 2 : ℝ) *
      (α ^ n / (1 - α ^ n)) ≤ (9 / 100 : ℝ) / 2)
    (hH : frobeniusNorm N T (H0_mat N T Ω) ≤ α * (Ω.card : ℝ))
    (t : ZMod N) : ‖P1_value N T Ω f n t‖ ≤ 9 / 100 := by
  classical
  by_cases hz : Ω.card = 0
  · norm_num [P1_value, hz]
  have hΩ : 0 < Ω.card := Nat.pos_of_ne_zero hz
  have hM := audit22_scaled_bound N T Ω α hΩ hH
  have hnpos : 0 < n := by omega
  have hden : 0 < 1 - α ^ n := sub_pos.mpr (pow_lt_one₀ hα.le hα1 (Nat.ne_of_gt hnpos))
  have hR : ‖remainder22 N T Ω n‖ ≤ α ^ n / (1 - α ^ n) :=
    audit22_remainder_bound (scaled_H0 N T Ω) α n hα.le hα1 hnpos hM
  have hq := audit22_neumann_col_bound N T Ω f n α hα.le hα1 hM
  have hrow := audit22_Hrow_bound N T Ω t
  have hpos : (0 : ℝ) < Ω.card := by exact_mod_cast hΩ
  have hsqrt : Real.sqrt (T.card : ℝ) * Real.sqrt (T.card : ℝ) = (T.card : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  calc
    ‖P1_value N T Ω f n t‖ ≤
        ‖(Ω.card : ℂ)⁻¹ • (Hrow22 N T Ω t * remainder22 N T Ω n * neumann_col22 N T Ω f n)‖ :=
      Matrix.norm_apply_le_frobenius_norm _ () ()
    _ = (Ω.card : ℝ)⁻¹ *
        ‖Hrow22 N T Ω t * remainder22 N T Ω n * neumann_col22 N T Ω f n‖ := by
      rw [norm_smul, norm_inv, Complex.norm_natCast]
    _ ≤ (Ω.card : ℝ)⁻¹ *
        ((‖Hrow22 N T Ω t‖ * ‖remainder22 N T Ω n‖) * ‖neumann_col22 N T Ω f n‖) := by
      gcongr
      exact (Matrix.frobenius_norm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
    _ ≤ (Ω.card : ℝ)⁻¹ *
        (((Ω.card : ℝ) * Real.sqrt (T.card : ℝ)) *
          (α ^ n / (1 - α ^ n)) * ((n : ℝ) * Real.sqrt (T.card : ℝ))) := by
      gcongr
    _ = ((n : ℝ) * (T.card : ℝ)) * (α ^ n / (1 - α ^ n)) := by
      rw [show (Ω.card : ℝ)⁻¹ *
        (((Ω.card : ℝ) * Real.sqrt (T.card : ℝ)) *
          (α ^ n / (1 - α ^ n)) * ((n : ℝ) * Real.sqrt (T.card : ℝ))) =
        ((Ω.card : ℝ)⁻¹ * (Ω.card : ℝ)) *
          ((n : ℝ) * (Real.sqrt (T.card : ℝ) * Real.sqrt (T.card : ℝ))) *
            (α ^ n / (1 - α ^ n)) by ring,
        inv_mul_cancel₀ (ne_of_gt hpos), one_mul, hsqrt]
    _ ≤ Real.rpow (τ * (N : ℝ)) (3 / 2 : ℝ) * (α ^ n / (1 - α ^ n)) :=
      mul_le_mul_of_nonneg_right (audit22_size_bound N T.card n τ α hn hτ hτ1 hα hα1 hgood)
        (div_nonneg (pow_nonneg hα.le _) hden.le)
    _ ≤ _ := hsmall.trans (by norm_num)


theorem audit22_H0_entry (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N)) (t s : T) :
    H0_mat N T Ω t s = Hextend N T Ω t.val s := by
  classical
  have he : (t = s) ↔ (t.val = s.val) := Subtype.ext_iff
  simp only [H0_mat, Hextend, he]

theorem audit22_X_column (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N))
    (f : ZMod N → ℂ) (m : ℕ) (t : T) :
    (H0_mat N T Ω ^ m * sign_col22 N T f) t () = X_value N T Ω f m t.val := by
  classical
  induction m generalizing t with
  | zero => simp [X_value, sign_col22]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_assoc, Matrix.mul_apply]
    simp only [X_value]
    apply Finset.sum_congr rfl
    intro s hs
    rw [audit22_H0_entry, ih]

theorem audit22_scaled_X_column (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N))
    (f : ZMod N → ℂ) (m : ℕ) (t : T) :
    (scaled_H0 N T Ω ^ m * sign_col22 N T f) t () =
      (Ω.card : ℂ)⁻¹ ^ m * X_value N T Ω f m t.val := by
  classical
  rw [scaled_H0, smul_pow, Matrix.mul_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  rw [← Matrix.mul_apply, audit22_X_column]

theorem audit22_neumann_column_formula (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N))
    (f : ZMod N → ℂ) (n : ℕ) (hn : 1 ≤ n) (t : T) :
    neumann_col22 N T Ω f n t () = sgn_vec f t.val + Q0_value N T Ω f n t.val := by
  classical
  simp only [neumann_col22, Matrix.sum_apply, audit22_scaled_X_column]
  rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ']
  simp only [pow_zero, X_value, one_mul]
  rw [add_comm]
  congr 1


noncomputable def claim22_positive_parameter_version : Prop :=
  ∀ (M : ℝ), 0 < M → ∃ C : ℝ, 0 < C ∧
  ∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ (f : ZMod N → ℂ),
  ∀ (T : Finset (ZMod N)), T = supp f → ∀ (n : ℕ), 1 ≤ n →
  ∀ (τ α : ℝ), 0 < τ → τ < 1 → 0 < α → α < 1 →
  eq_goodE N T.card n τ α →
  Real.rpow (τ * (N : ℝ)) (3 / 2 : ℝ) *
    (α ^ n / (1 - α ^ n)) ≤ (9 / 100 : ℝ) / 2 →
  ∃ A : Finset (ZMod N) → Prop,
    bernoulliProbability N τ A ≥ 1 - C * Real.rpow (N : ℝ) (-M) ∧
    ∀ Ω : Finset (ZMod N), Ω.Nonempty → A Ω →
      frobeniusNorm N T (H0_mat N T Ω) ≤ α * (Ω.card : ℝ) →
      ∀ t : ZMod N, ‖P1_value N T Ω f n t‖ ≤ 9 / 100

theorem audit22_positive_parameter_version : claim22_positive_parameter_version := by
  intro M hM
  refine ⟨1, by norm_num, ?_⟩
  intro N inst hN f T hT n hn τ α hτ hτ1 hα hα1 hgood hsmall
  refine ⟨fun _ => True, ?_, ?_⟩
  · rw [audit22_probability_true]
    have hpow : 0 ≤ Real.rpow (N : ℝ) (-M) := Real.rpow_nonneg (Nat.cast_nonneg N) (-M)
    linarith
  · intro Ω hΩ hA hH t
    exact audit22_P1_bound N T Ω f n τ α hn hτ hτ1 hα hα1 hgood hsmall hH t


noncomputable def claim_22 : Prop :=
  ∀ (M : ℝ), 0 < M → ∃ C : ℝ, 0 < C ∧
  ∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ (f : ZMod N → ℂ),
  ∀ (T : Finset (ZMod N)), T = supp f → ∀ (n : ℕ), 1 ≤ n →
  ∀ (τ α : ℝ), 0 < τ → τ < 1 → 0 < α → α < 1 →
  M * Real.log (N : ℝ) < τ * (N : ℝ) →
  eq_goodE_printed N T.card n τ α →
  Real.rpow (τ * (N : ℝ)) (3 / 2 : ℝ) *
    (α ^ n / (1 - α ^ n)) ≤ (9 / 100 : ℝ) / 2 →
  ∃ A : Finset (ZMod N) → Prop,
    bernoulliProbability N τ A ≥ 1 - C * Real.rpow (N : ℝ) (-M) ∧
    ∀ Ω : Finset (ZMod N), Ω.Nonempty → A Ω →
      frobeniusNorm N T (H0_mat N T Ω) ≤ α * (Ω.card : ℝ) →
      ∀ t : ZMod N, ‖P1_value N T Ω f n t‖ ≤ 9 / 100




noncomputable def sprint22_K (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N)) : Matrix Ω T ℂ :=
  fun w t => Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
    (w.val.val : ℂ) * (t.val.val : ℂ) / (N : ℂ))

set_option maxHeartbeats 2000000 in
theorem sprint22_gram_identity (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N)) :
    (sprint22_K N T Ω).conjTranspose * sprint22_K N T Ω =
      (Ω.card : ℂ) • 1 - H0_mat N T Ω := by
  classical
  ext t s
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, sprint22_K, Complex.star_def,
    ← Complex.exp_conj]
  have he (w : Ω) :
      Complex.exp (starRingEnd ℂ (-2 * (Real.pi : ℂ) * Complex.I *
        (w.val.val : ℂ) * (t.val.val : ℂ) / (N : ℂ))) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (w.val.val : ℂ) * (s.val.val : ℂ) / (N : ℂ)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (w.val.val : ℂ) *
        ((t.val.val : ℂ) - (s.val.val : ℂ)) / (N : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    simp only [map_div₀, map_mul, map_neg, map_ofNat, map_natCast,
      Complex.conj_ofReal, Complex.conj_I]
    ring
  simp_rw [he]
  by_cases h : t = s
  · subst s
    simp [H0_mat, Matrix.one_apply]
  · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne h,
      smul_zero, H0_mat, if_neg h, zero_sub, neg_neg]
    exact Finset.sum_coe_sort Ω (fun w : ZMod N => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (w.val : ℂ) * ((t.val.val : ℂ) - (s.val.val : ℂ)) / (N : ℂ)))

theorem sprint19_rank_of_factor {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℂ)
    (L : Matrix ι κ ℂ) (K : Matrix κ ι ℂ)
    (hA : ‖A‖ < 1) (hfactor : 1 - A = L * K) :
    Fintype.card ι ≤ Fintype.card κ := by
  have hu : IsUnit (1 - A) := isUnit_one_sub_of_norm_lt_one hA
  calc
    Fintype.card ι = (1 - A).rank := (Matrix.rank_of_isUnit _ hu).symm
    _ = (L * K).rank := congrArg Matrix.rank hfactor
    _ ≤ L.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card κ := Matrix.rank_le_card_width _

theorem sprint19_card_of_gram {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℂ)
    (K : Matrix κ ι ℂ) (c : ℂ) (hc : c ≠ 0)
    (hA : ‖c⁻¹ • A‖ < 1)
    (hgram : K.conjTranspose * K = c • 1 - A) :
    Fintype.card ι ≤ Fintype.card κ := by
  apply sprint19_rank_of_factor (c⁻¹ • A) (c⁻¹ • K.conjTranspose) K hA
  rw [Matrix.smul_mul, hgram, smul_sub, smul_smul, inv_mul_cancel₀ hc, one_smul]


theorem sprint19_card_bound_of_gram (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N))
    (α : ℝ) (hΩ : Ω.Nonempty) (hα1 : α < 1)
    (hH : frobeniusNorm N T (H0_mat N T Ω) ≤ α * (Ω.card : ℝ))
    (K : Matrix Ω T ℂ)
    (hgram : K.conjTranspose * K = (Ω.card : ℂ) • 1 - H0_mat N T Ω) :
    T.card ≤ Ω.card := by
  have hc : (Ω.card : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hΩ.card_pos)
  have hA : ‖(Ω.card : ℂ)⁻¹ • H0_mat N T Ω‖ < 1 :=
    (audit22_scaled_bound N T Ω α hΩ.card_pos hH).trans_lt hα1
  simpa only [Fintype.card_coe] using
    sprint19_card_of_gram (H0_mat N T Ω) K (Ω.card : ℂ) hc hA hgram


theorem sprint19_card_bound (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N))
    (α : ℝ) (hΩ : Ω.Nonempty) (hα1 : α < 1)
    (hH : frobeniusNorm N T (H0_mat N T Ω) ≤ α * (Ω.card : ℝ)) :
    T.card ≤ Ω.card :=
  sprint19_card_bound_of_gram N T Ω α hΩ hα1 hH
    (sprint22_K N T Ω) (sprint22_gram_identity N T Ω)

theorem sprint19_trace_zero_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ℝ) (α : ℝ) (hα : 0 ≤ α)
    (hsum : ∑ j, v j = 0) (hsq : ∑ j, (v j)^2 ≤ α^2) (i : ι) :
    |v i| ≤ α * Real.sqrt (((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ)) := by
  classical
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hdpos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hd
  have hdm : (0 : ℝ) ≤ (Fintype.card ι : ℝ) - 1 := by
    have hh : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hd
    linarith
  have hcard : ((Finset.univ.erase i).card : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Nat.cast_sub hd]
    norm_num
  have hsum' : ∑ j ∈ Finset.univ.erase i, v j = -v i := by
    have he := Finset.sum_erase_add Finset.univ v (Finset.mem_univ i)
    simp only [hsum] at he
    linarith
  have hsq' : ∑ j ∈ Finset.univ.erase i, (v j)^2 ≤ α^2 - (v i)^2 := by
    have he := Finset.sum_erase_add Finset.univ (fun j => (v j)^2) (Finset.mem_univ i)
    linarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase i) (f := v)
  rw [hsum', hcard, neg_sq] at hcs
  have hmul := mul_le_mul_of_nonneg_left hsq' hdm
  have hb : (v i)^2 ≤ α^2 * (((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ)) := by
    rw [← mul_div_assoc, le_div_iff₀ hdpos]
    nlinarith
  calc
    |v i| = Real.sqrt ((v i)^2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (α^2 * (((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ))) :=
      Real.sqrt_le_sqrt hb
    _ = α * Real.sqrt (((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ)) := by
      rw [Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα]


theorem sprint19_gap_lower (d : ℕ) (hd : 0 < d) (α : ℝ) (hα : α ≤ 1) :
    (2 * (d : ℝ))⁻¹ ≤ 1 - α * Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) := by
  have hdp : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hr : 0 ≤ ((d : ℝ) - 1) / (d : ℝ) := div_nonneg (by linarith) hdp.le
  have hs := Real.sq_sqrt hr
  have hsq : (d : ℝ) * (Real.sqrt (((d : ℝ) - 1) / (d : ℝ)))^2 = (d : ℝ) - 1 := by
    rw [hs, mul_div_cancel₀ _ hdp.ne']
  have hmul : α * Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) ≤
      Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) :=
    mul_le_of_le_one_left (Real.sqrt_nonneg _) hα
  rw [inv_eq_one_div]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))).mpr
  have hc := mul_nonneg hdp.le (sq_nonneg (1 - Real.sqrt (((d : ℝ) - 1) / (d : ℝ))))
  have hm := mul_le_mul_of_nonneg_left hmul hdp.le
  nlinarith


theorem sprint19_l2_le_frobenius {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) :
    ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  have he : Matrix.replicateCol Unit ((Matrix.toEuclideanLin A) x).ofLp =
      A * Matrix.replicateCol Unit x.ofLp := by
    ext i j
    rfl
  have hh := Matrix.frobenius_norm_mul A (Matrix.replicateCol Unit x.ofLp)
  rw [← he, Matrix.frobenius_norm_replicateCol, Matrix.frobenius_norm_replicateCol] at hh
  simpa only [WithLp.toLp_ofLp, LinearMap.coe_toContinuousLinearMap'] using hh

theorem sprint19_square_l2_le_frobenius {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix n n ℂ) :
    ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A‖ ≤ ‖A‖ :=
  sprint19_l2_le_frobenius A


theorem sprint22_trace_pow_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (A ^ 2).trace = ∑ i, ((hA.eigenvalues i : ℂ) ^ 2) := by
  have hspec : A ^ 2 = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
      (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ) ^ 2)) := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [← map_pow]
    congr 1
    simp [pow_two, Matrix.diagonal_mul_diagonal]
  rw [hspec, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]

theorem sprint22_trace_square_frobenius {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (A ^ 2).trace.re = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [pow_two, Matrix.trace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change ((A * A) i i).re = _
  rw [Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← hA.apply j i]
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.norm_def, Complex.normSq_apply]
  rw [Real.sq_sqrt (by nlinarith [sq_nonneg (A j i).re, sq_nonneg (A j i).im])]
  ring

theorem sprint22_eigenvalues_frobenius {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ∑ i, (hA.eigenvalues i) ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  have h := congrArg Complex.re (sprint22_trace_pow_two hA)
  rw [sprint22_trace_square_frobenius hA] at h
  simpa only [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re, RCLike.ofReal_re] using h.symm

theorem sprint22_eigenvalues_sum_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hdiag : ∀ i, A i i = 0) :
    ∑ i, hA.eigenvalues i = 0 := by
  have h := congrArg Complex.re hA.trace_eq_sum_eigenvalues
  simpa [Matrix.trace, Matrix.diag_apply, hdiag] using h.symm

open scoped Matrix.Norms.L2Operator in
theorem sprint22_l2_norm_eq_eigenvalue_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ‖A‖ = ‖fun i => (hA.eigenvalues i : ℂ)‖ := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  rfl

open scoped Matrix.Norms.L2Operator in
theorem sprint22_operator_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hdiag : ∀ i, A i i = 0)
    (α : ℝ) (hα : 0 ≤ α) (hF : ∑ i, ∑ j, ‖A i j‖ ^ 2 ≤ α ^ 2) :
    ‖A‖ ≤ α * Real.sqrt (((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ)) := by
  rw [sprint22_l2_norm_eq_eigenvalue_norm hA]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hα (Real.sqrt_nonneg _))).mpr
  intro i
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact sprint19_trace_zero_bound hA.eigenvalues α hα
    (sprint22_eigenvalues_sum_zero hA hdiag)
    ((sprint22_eigenvalues_frobenius hA).trans_le hF) i

theorem sprint22_scaled_hermitian (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N)) :
    (scaled_H0 N T Ω).IsHermitian := by
  have hh : (H0_mat N T Ω).IsHermitian := Matrix.IsHermitian.ext (H0_conjugate N T Ω)
  apply hh.smul
  simp [IsSelfAdjoint]

theorem sprint22_scaled_diag (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N)) (i : T) :
    scaled_H0 N T Ω i i = 0 := by
  simp [scaled_H0, H0_mat]

theorem sprint22_scaled_sum_sq (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N))
    (α : ℝ) (hα : 0 ≤ α) (hΩ : Ω.Nonempty)
    (hH : frobeniusNorm N T (H0_mat N T Ω) ≤ α * (Ω.card : ℝ)) :
    ∑ i : T, ∑ j : T, ‖scaled_H0 N T Ω i j‖ ^ 2 ≤ α ^ 2 := by
  have hb := audit22_scaled_bound N T Ω α hΩ.card_pos hH
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow] at hb
  simp only [Real.rpow_two] at hb
  exact (Real.sqrt_le_iff).mp hb |>.2

open scoped Matrix.Norms.L2Operator in
theorem sprint22_scaled_operator_bound (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N))
    (hT : T.Nonempty) (α : ℝ) (hα : 0 ≤ α) (hΩ : Ω.Nonempty)
    (hH : frobeniusNorm N T (H0_mat N T Ω) ≤ α * (Ω.card : ℝ)) :
    ‖scaled_H0 N T Ω‖ ≤ α * Real.sqrt (((T.card : ℝ) - 1) / (T.card : ℝ)) := by
  haveI : Nonempty T := hT.to_subtype
  simpa only [Fintype.card_coe] using sprint22_operator_bound
    (sprint22_scaled_hermitian N T Ω) (sprint22_scaled_diag N T Ω) α hα
    (sprint22_scaled_sum_sq N T Ω α hα hΩ hH)

open scoped Matrix.Norms.L2Operator in
theorem sprint22_sign_operator_bound (N : ℕ) [NeZero N] (T : Finset (ZMod N))
    (f : ZMod N → ℂ) : ‖sign_col22 N T f‖ ≤ Real.sqrt (T.card : ℝ) := by
  exact (sprint19_l2_le_frobenius (sign_col22 N T f)).trans (audit22_sign_col_bound N T f)


theorem sprint22_cubic (t : ℝ) (ht : 0 ≤ t) :
    (7 / 2 : ℝ) * t ≤ (1 + t ^ 2) * (1 + t) := by
  by_cases h : t ≤ 2 / 3
  · have h1 : 0 ≤ (t - 1 / 2) ^ 2 * (2 * t + 4) := by positivity
    nlinarith
  · have hz : 0 ≤ t - 2 / 3 := by linarith
    have h1 : 0 ≤ (t - 2 / 3) ^ 3 := by positivity
    have h2 : 0 ≤ (t - 2 / 3) ^ 2 := sq_nonneg _
    nlinarith

theorem sprint22_poly (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (49 / 4 : ℝ) * (x * y) ≤ (x + y) * (1 + x) ^ 2 * (1 + y) := by
  let t := Real.sqrt x
  have ht : 0 ≤ t := Real.sqrt_nonneg x
  have ht2 : t ^ 2 = x := Real.sq_sqrt hx
  have hc := sprint22_cubic t ht
  have hs : ((7 / 2 : ℝ) * t) ^ 2 ≤ ((1 + t ^ 2) * (1 + t)) ^ 2 :=
    sq_le_sq₀ (by positivity) (by positivity) |>.2 hc
  have hA : y * (1 + t) ^ 2 ≤ (x + y) * (1 + y) := by
    nlinarith [sq_nonneg (y - t)]
  have hB := mul_le_mul_of_nonneg_left hs hy
  have hC := mul_le_mul_of_nonneg_left hA (sq_nonneg (1 + x))
  calc
    (49 / 4 : ℝ) * (x * y) = y * ((7 / 2 : ℝ) * t) ^ 2 := by
      rw [mul_pow, ht2]
      ring
    _ ≤ y * ((1 + t ^ 2) * (1 + t)) ^ 2 := hB
    _ = (1 + x) ^ 2 * (y * (1 + t) ^ 2) := by rw [mul_pow, ht2]; ring
    _ ≤ (1 + x) ^ 2 * ((x + y) * (1 + y)) := hC
    _ = _ := by ring

theorem sprint22_exp_square (p : ℝ) (hp : 0 ≤ p) :
    (1 + p / 2) ^ 2 ≤ Real.exp p := by
  have h := Real.add_one_le_exp (p / 2)
  have hs : (1 + p / 2) ^ 2 ≤ (Real.exp (p / 2)) ^ 2 :=
    (sq_le_sq₀ (by positivity) (Real.exp_nonneg _)).2 (by linarith)
  simpa only [pow_two, ← Real.exp_add, add_halves] using hs

theorem sprint22_exp_pade (q : ℝ) (hq : 0 ≤ q) :
    (1 + q / 2) * (1 - Real.exp (-q)) ≤ q := by
  let f : ℝ → ℝ := fun x => x / 2 - 1 + (1 + x / 2) * Real.exp (-x)
  have hd (x : ℝ) : HasDerivAt f
      ((1 - (1 + x) * Real.exp (-x)) / 2) x := by
    dsimp only [f]
    convert (((hasDerivAt_id x).div_const 2).sub_const 1).add
      ((((hasDerivAt_id x).div_const 2).const_add 1).mul
        ((Real.hasDerivAt_exp (-x)).comp x ((hasDerivAt_id x).neg))) using 1 <;>
      (try funext z) <;> simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, id_eq] <;> ring
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (show Continuous f by fun_prop).continuousOn
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x).deriv]
      have hx0 : 0 ≤ x := by simpa using (interior_subset hx : x ∈ Set.Ici 0)
      have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x)
        (Real.exp_nonneg (-x))
      rw [← Real.exp_add] at he
      simp only [add_neg_cancel, Real.exp_zero] at he
      linarith
  have hh := hm (by simp : (0 : ℝ) ∈ Set.Ici 0) hq hq
  dsimp only [f] at hh
  norm_num only [neg_zero, Real.exp_zero, zero_div, zero_sub, add_zero, one_mul] at hh
  nlinarith

theorem sprint22_exp_kernel (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    2 * p / (p + q) * Real.exp (-p) * (1 - Real.exp (-q)) ≤ (16 / 49 : ℝ) := by
  have he := sprint22_exp_square p hp.le
  have hf := sprint22_exp_pade q hq.le
  have hg := sprint22_poly (p / 2) (q / 2) (by positivity) (by positivity)
  have hpp : 0 < 1 + p / 2 := by positivity
  have hqq : 0 < 1 + q / 2 := by positivity
  have hsum : 0 < p + q := by positivity
  have hex : Real.exp (-p) * (1 + p / 2) ^ 2 ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left he (Real.exp_nonneg (-p))
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hh
  have hneg : 0 ≤ 1 - Real.exp (-q) := sub_nonneg.mpr
    ((Real.exp_le_exp).2 (by linarith) |>.trans_eq Real.exp_zero)
  have ha : Real.exp (-p) ≤ ((1 + p / 2) ^ 2)⁻¹ :=
    by rw [inv_eq_one_div]; exact (le_div_iff₀ (pow_pos hpp 2)).2 hex
  have hb : 1 - Real.exp (-q) ≤ q / (1 + q / 2) :=
    (le_div_iff₀ hqq).2 (by nlinarith [hf])
  calc
    _ ≤ 2 * p / (p + q) * ((1 + p / 2) ^ 2)⁻¹ * (q / (1 + q / 2)) := by
      gcongr
    _ = (2 * p * q) / ((p + q) * (1 + p / 2) ^ 2 * (1 + q / 2)) := by
      rw [inv_eq_one_div]
      field_simp
    _ ≤ 16 / 49 := by
      apply (div_le_iff₀ (by positivity : (0 : ℝ) <
        (p + q) * (1 + p / 2) ^ 2 * (1 + q / 2))).2
      nlinarith [hg]

theorem sprint22_scalar_kernel (a r : ℝ) (n : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hr : 0 < r) (hr1 : r < 1) (hn : 1 ≤ n) :
    a * r ^ (n + 1) * (1 - a ^ n) * (1 - r ^ 2) / (1 - a * r) ≤ (16 / 49 : ℝ) := by
  let u := -Real.log a
  let v := -Real.log r
  let p := (n : ℝ) * v
  let q := (n : ℝ) * u
  have hu : 0 < u := neg_pos.mpr (Real.log_neg ha ha1)
  have hv : 0 < v := neg_pos.mpr (Real.log_neg hr hr1)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp : 0 < p := mul_pos hn0 hv
  have hq : 0 < q := mul_pos hn0 hu
  have hs : 0 < u + v := add_pos hu hv
  have heA : Real.exp (-u) = a := by simp [u, Real.exp_log ha]
  have heR : Real.exp (-v) = r := by simp [v, Real.exp_log hr]
  have heP : Real.exp (-p) = r ^ n := by
    dsimp only [p]
    rw [show -((n : ℝ) * v) = (n : ℝ) * (-v) by ring, Real.exp_nat_mul, heR]
  have heQ : Real.exp (-q) = a ^ n := by
    dsimp only [q]
    rw [show -((n : ℝ) * u) = (n : ℝ) * (-u) by ring, Real.exp_nat_mul, heA]
  have heS : Real.exp (-(u + v)) = a * r := by
    rw [neg_add, Real.exp_add, heA, heR]
  have he2 : Real.exp (-(2 * v)) = r ^ 2 := by
    rw [show -(2 * v) = (2 : ℕ) * (-v) by push_cast; ring, Real.exp_nat_mul, heR]
  have har : a * r < 1 := (mul_lt_mul_of_pos_right ha1 hr).trans (by simpa using hr1)
  have hd : 0 < 1 - a * r := sub_pos.mpr har
  have hprod : Real.exp (u + v) * (a * r) = 1 := by
    rw [← heS, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hratio : a * r / (1 - a * r) ≤ 1 / (u + v) := by
    rw [div_le_div_iff₀ hd hs]
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (u + v))
      (mul_nonneg ha.le hr.le)
    rw [hprod] at he
    nlinarith [he]
  have hsq : 1 - r ^ 2 ≤ 2 * v := by
    have he := Real.add_one_le_exp (-(2 * v))
    rw [he2] at he
    linarith
  have haN : 0 ≤ 1 - a ^ n := sub_nonneg.mpr (pow_le_one₀ ha.le ha1.le)
  have hrN : 0 ≤ 1 - r ^ 2 := sub_nonneg.mpr (pow_le_one₀ hr.le hr1.le)
  calc
    _ = (a * r / (1 - a * r)) * r ^ n * (1 - a ^ n) * (1 - r ^ 2) := by
      rw [pow_succ]
      ring
    _ ≤ (1 / (u + v)) * r ^ n * (1 - a ^ n) * (2 * v) := by gcongr
    _ = 2 * p / (p + q) * Real.exp (-p) * (1 - Real.exp (-q)) := by
      rw [heP, heQ]
      dsimp only [p, q]
      field_simp
      ring
    _ ≤ _ := sprint22_exp_kernel p q hp hq

theorem sprint22_scalar_target (d a r : ℝ) (n : ℕ)
    (hd : 0 < d) (hdr : d * (1 - r ^ 2) = 1)
    (ha : 0 < a) (ha1 : a < 1) (hr : 0 < r) (hr1 : r < 1) (hn : 1 ≤ n) :
    a * r ^ (n + 1) * (1 - a ^ n) / (d * (1 - a * r)) ≤ (1 / 3 : ℝ) := by
  have h := sprint22_scalar_kernel a r n ha ha1 hr hr1 hn
  have heq : a * r ^ (n + 1) * (1 - a ^ n) / (d * (1 - a * r)) =
      a * r ^ (n + 1) * (1 - a ^ n) * (1 - r ^ 2) / (1 - a * r) := by
    have hi : 1 / d = 1 - r ^ 2 := (div_eq_iff hd.ne').2 (by nlinarith [hdr])
    calc
      _ = (a * r ^ (n + 1) * (1 - a ^ n) * (1 / d)) / (1 - a * r) := by
        simp only [div_eq_mul_inv, mul_inv, one_mul]
        ring
      _ = _ := by rw [hi]
  rw [heq]
  exact h.trans (by norm_num)

theorem sprint22_scalar_sqrt (d a : ℝ) (n : ℕ) (hd : 2 ≤ d)
    (ha : 0 < a) (ha1 : a < 1) (hn : 1 ≤ n) :
    a * (Real.sqrt ((d - 1) / d)) ^ (n + 1) * (1 - a ^ n) /
      (d * (1 - a * Real.sqrt ((d - 1) / d))) ≤ (1 / 3 : ℝ) := by
  have hd0 : 0 < d := by linarith
  have hx0 : 0 < (d - 1) / d := div_pos (by linarith) hd0
  have hx1 : (d - 1) / d < 1 := (div_lt_one hd0).2 (by linarith)
  have hr0 : 0 < Real.sqrt ((d - 1) / d) := Real.sqrt_pos.2 hx0
  have hr1 : Real.sqrt ((d - 1) / d) < 1 := by
    simpa using Real.sqrt_lt_sqrt hx0.le hx1
  have he : d * (1 - (Real.sqrt ((d - 1) / d)) ^ 2) = 1 := by
    rw [Real.sq_sqrt hx0.le]
    field_simp
    ring
  exact sprint22_scalar_target d a _ n hd0 he ha ha1 hr0 hr1 hn



open scoped BigOperators

theorem sprint_remainder_times_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (n : ℕ)
    (hu : IsUnit (1 - A)) (hun : IsUnit (1 - A ^ n)) :
    (((1 - A ^ n)⁻¹ - 1) * ∑ m ∈ Finset.range n, A ^ m) =
      A ^ n * (1 - A)⁻¹ := by
  have hd : IsUnit (1 - A).det := hu.map Matrix.detMonoidHom
  have hdn : IsUnit (1 - A ^ n).det := hun.map Matrix.detMonoidHom
  have hsum : (∑ m ∈ Finset.range n, A ^ m) * (1 - A) = 1 - A ^ n := by
    exact geom_sum_mul_neg A n
  calc
    _ = ((((1 - A ^ n)⁻¹ - 1) * ∑ m ∈ Finset.range n, A ^ m) *
        (1 - A)) * (1 - A)⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd, Matrix.mul_one]
    _ = (((1 - A ^ n)⁻¹ - 1) * (1 - A ^ n)) * (1 - A)⁻¹ := by
      rw [Matrix.mul_assoc _ _ (1 - A), hsum]
    _ = _ := by
      rw [sub_mul, Matrix.nonsing_inv_mul _ hdn, one_mul]
      congr 1
      abel

theorem sprint_P1_formula (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N))
    (f : ZMod N → ℂ) (n : ℕ) (t : ZMod N)
    (hu : IsUnit (1 - scaled_H0 N T Ω))
    (hun : IsUnit (1 - scaled_H0 N T Ω ^ n)) :
    P1_value N T Ω f n t =
      ((Ω.card : ℂ)⁻¹ • (Hrow22 N T Ω t * scaled_H0 N T Ω ^ n *
        (1 - scaled_H0 N T Ω)⁻¹ * sign_col22 N T f)) () () := by
  have hs : neumann_col22 N T Ω f n =
      (∑ m ∈ Finset.range n, scaled_H0 N T Ω ^ m) * sign_col22 N T f := by
    unfold neumann_col22
    rw [Matrix.sum_mul]
  have he : Hrow22 N T Ω t * remainder22 N T Ω n * neumann_col22 N T Ω f n =
      Hrow22 N T Ω t * scaled_H0 N T Ω ^ n *
        (1 - scaled_H0 N T Ω)⁻¹ * sign_col22 N T f := by
    rw [hs, remainder22]
    calc
      _ = Hrow22 N T Ω t *
          (((1 - scaled_H0 N T Ω ^ n)⁻¹ - 1) *
            (∑ m ∈ Finset.range n, scaled_H0 N T Ω ^ m)) * sign_col22 N T f := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [sprint_remainder_times_sum _ _ hu hun]
        simp only [Matrix.mul_assoc]
  unfold P1_value
  rw [he]

noncomputable def sprint_Rrow (N : ℕ) [NeZero N] (Ω : Finset (ZMod N))
    (t : ZMod N) : Matrix Unit Ω ℂ :=
  fun _ w => Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
    (w.val.val : ℂ) * (t.val : ℂ) / (N : ℂ))

set_option maxHeartbeats 2000000 in
theorem sprint_Hrow_factor (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N))
    (t : ZMod N) (ht : t ∉ T) :
    Hrow22 N T Ω t = -(sprint_Rrow N Ω t * sprint22_K N T Ω) := by
  classical
  ext u s
  simp only [Matrix.neg_apply, Matrix.mul_apply, Hrow22, Hextend, sprint_Rrow, sprint22_K]
  have ht' : t ≠ s.val := by intro h; exact ht (h ▸ s.property)
  rw [if_neg ht']
  congr 1
  rw [← Finset.sum_coe_sort Ω]
  apply Finset.sum_congr rfl
  intro w hw
  rw [← Complex.exp_add]
  congr 1
  ring

theorem sprint_Rrow_norm (N : ℕ) [NeZero N] (Ω : Finset (ZMod N))
    (t : ZMod N) : ‖sprint_Rrow N Ω t‖ = Real.sqrt (Ω.card : ℝ) := by
  classical
  have he (w : Ω) : ‖sprint_Rrow N Ω t () w‖ = 1 := by
    rw [sprint_Rrow, Complex.norm_exp]
    simp only [Complex.div_natCast_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
      mul_zero, zero_mul, sub_zero, Real.exp_zero, zero_div, zero_add,
      add_zero, mul_one]
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Fintype.sum_unique]
  simp only [he, Real.rpow_two, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, nsmul_eq_mul, mul_one]

open scoped Matrix.Norms.L2Operator in
theorem sprint19_inverse_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℂ) (q : ℝ) (hA : ‖A‖ ≤ q) (hq : q < 1) :
    ‖(1 - A)⁻¹‖ ≤ (1 - q)⁻¹ := by
  have hlt : ‖A‖ < 1 := hA.trans_lt hq
  rw [Matrix.nonsing_inv_eq_ringInverse, ← geom_series_eq_inverse A hlt]
  have hg := tsum_geometric_le_of_norm_lt_one A hlt
  simp only [norm_one, sub_self, zero_add] at hg
  exact hg.trans (inv_anti₀ (sub_pos.mpr hq) (sub_le_sub_left hA 1))

open scoped Matrix.Norms.L2Operator in
theorem sprint19_gram_inverse_bound {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (hHerm : A.IsHermitian)
    (L : Matrix κ ι ℂ) (q : ℝ) (hA : ‖A‖ ≤ q) (hq : q < 1)
    (hGram : L.conjTranspose * L = 1 - A) :
    ‖L * (1 - A)⁻¹‖ ≤ Real.sqrt ((1 - q)⁻¹) := by
  have hu : IsUnit (1 - A) := isUnit_one_sub_of_norm_lt_one (hA.trans_lt hq)
  have hud : IsUnit (1 - A).det := ((1 - A).isUnit_iff_isUnit_det).mp hu
  have hJ : ((1 - A)⁻¹).IsHermitian := (Matrix.isHermitian_one.sub hHerm).inv
  have he : (L * (1 - A)⁻¹).conjTranspose * (L * (1 - A)⁻¹) = (1 - A)⁻¹ := by
    rw [Matrix.conjTranspose_mul, hJ.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc L.conjTranspose L, hGram,
      ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hud, one_mul]
  have hn : ‖L * (1 - A)⁻¹‖^2 = ‖(1 - A)⁻¹‖ := by
    rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self, he]
  calc
    ‖L * (1 - A)⁻¹‖ = Real.sqrt (‖L * (1 - A)⁻¹‖^2) :=
      by rw [Real.sqrt_sq (show 0 ≤ ‖L * (1 - A)⁻¹‖ from @norm_nonneg (Matrix κ ι ℂ) Matrix.instL2OpNormedAddCommGroup.toSeminormedAddCommGroup.toSeminormedAddGroup (L * (1 - A)⁻¹))]
    _ ≤ Real.sqrt ((1 - q)⁻¹) := by
      rw [hn]
      exact Real.sqrt_le_sqrt (sprint19_inverse_bound A q hA hq)


open scoped Matrix.Norms.L2Operator in
theorem sprint19_l2_nonneg {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) : 0 ≤ ‖A‖ :=
  @norm_nonneg (Matrix m n ℂ)
    Matrix.instL2OpNormedAddCommGroup.toSeminormedAddCommGroup.toSeminormedAddGroup A

open scoped Matrix.Norms.L2Operator in
theorem sprint19_outside_bound {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (hHerm : A.IsHermitian)
    (L : Matrix κ ι ℂ) (R : Matrix Unit κ ℂ) (S : Matrix ι Unit ℂ)
    (q : ℝ) (hA : ‖A‖ ≤ q) (hq : q < 1)
    (hGram : L.conjTranspose * L = 1 - A)
    (hR : ‖R‖ ≤ 1) (hS : ‖S‖ ≤ Real.sqrt (Fintype.card ι : ℝ)) (n : ℕ) :
    ‖R * L * (1 - A)⁻¹ * A^n * S‖ ≤
      Real.sqrt ((Fintype.card ι : ℝ) / (1 - q)) * q^n := by
  have hq0 : 0 ≤ q := (sprint19_l2_nonneg A).trans hA
  have hp : ‖A^n‖ ≤ q^n := (norm_pow_le A n).trans (pow_le_pow_left₀ (sprint19_l2_nonneg A) hA n)
  have hL := sprint19_gram_inverse_bound A hHerm L q hA hq hGram
  have hRJ := Matrix.l2_opNorm_mul R (L * (1 - A)⁻¹)
  have hAS := Matrix.l2_opNorm_mul (A^n) S
  have hR0 := sprint19_l2_nonneg R
  have hL0 := sprint19_l2_nonneg (L * (1 - A)⁻¹)
  have hS0 := sprint19_l2_nonneg S
  have hAn0 := sprint19_l2_nonneg (A^n)
  have hJ0 := sprint19_l2_nonneg (R * (L * (1 - A)⁻¹))
  have hP0 := sprint19_l2_nonneg (A^n * S)
  calc
    ‖R * L * (1 - A)⁻¹ * A^n * S‖ =
        ‖(R * (L * (1 - A)⁻¹)) * (A^n * S)‖ := by simp only [Matrix.mul_assoc]
    _ ≤ ‖R * (L * (1 - A)⁻¹)‖ * ‖A^n * S‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖R‖ * ‖L * (1 - A)⁻¹‖) * (‖A^n‖ * ‖S‖) :=
      mul_le_mul hRJ hAS hP0 (mul_nonneg hR0 hL0)
    _ ≤ (1 * Real.sqrt ((1 - q)⁻¹)) * (q^n * Real.sqrt (Fintype.card ι : ℝ)) := by
      gcongr
    _ = Real.sqrt ((Fintype.card ι : ℝ) / (1 - q)) * q^n := by
      rw [one_mul]
      calc
        Real.sqrt ((1 - q)⁻¹) * (q^n * Real.sqrt (Fintype.card ι : ℝ)) =
          (Real.sqrt (Fintype.card ι : ℝ) * Real.sqrt ((1 - q)⁻¹)) * q^n := by ring
        _ = _ := by rw [← Real.sqrt_mul (Nat.cast_nonneg _), div_eq_mul_inv]


open scoped Matrix.Norms.L2Operator in
theorem sprint19_outside_bound_of_gap {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (hHerm : A.IsHermitian)
    (L : Matrix κ ι ℂ) (R : Matrix Unit κ ℂ) (S : Matrix ι Unit ℂ)
    (q : ℝ) (hA : ‖A‖ ≤ q) (hq : q < 1)
    (hgap : (2 * (Fintype.card ι : ℝ))⁻¹ ≤ 1 - q)
    (hGram : L.conjTranspose * L = 1 - A)
    (hR : ‖R‖ ≤ 1) (hS : ‖S‖ ≤ Real.sqrt (Fintype.card ι : ℝ)) (n : ℕ) :
    ‖R * L * (1 - A)⁻¹ * A^n * S‖ ≤
      Real.sqrt 2 * (Fintype.card ι : ℝ) * q^n := by
  have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  have hInv : (1 - q)⁻¹ ≤ 2 * (Fintype.card ι : ℝ) := by
    have hi := inv_anti₀ (by positivity : 0 < (2 * (Fintype.card ι : ℝ))⁻¹) hgap
    simpa only [inv_inv] using hi
  have hc : Real.sqrt ((Fintype.card ι : ℝ) / (1 - q)) ≤
      Real.sqrt 2 * (Fintype.card ι : ℝ) := by
    calc
      _ ≤ Real.sqrt (2 * (Fintype.card ι : ℝ)^2) := by
        apply Real.sqrt_le_sqrt
        rw [div_eq_mul_inv]
        have hh := mul_le_mul_of_nonneg_left hInv hd.le
        nlinarith
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hd.le]
  exact (sprint19_outside_bound A hHerm L R S q hA hq hGram hR hS n).trans
    (mul_le_mul_of_nonneg_right hc (pow_nonneg ((sprint19_l2_nonneg A).trans hA) n))


open scoped Matrix.Norms.L2Operator in
theorem sprint22_entry_le_l2 {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (i : m) (j : n) : ‖A i j‖ ≤ ‖A‖ := by
  let v : EuclideanSpace ℂ n := WithLp.toLp 2 (Pi.single j 1)
  have h := Matrix.l2_opNorm_mulVec A v
  have hh := PiLp.norm_apply_le ((EuclideanSpace.equiv m ℂ).symm (A.mulVec v)) i
  have hv : ‖v‖ = 1 := by simp [v]
  rw [hv, mul_one] at h
  apply le_trans _ h
  simpa [v, Matrix.mulVec_single_one] using hh

set_option maxHeartbeats 2000000 in
open scoped Matrix.Norms.L2Operator in
theorem sprint22_generic_inner {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℂ) (S : Matrix ι Unit ℂ) (n : ℕ) (q d : ℝ)
    (hq : 0 ≤ q) (hq1 : q < 1) (hA : ‖A‖ ≤ q) (hS : ‖S‖ ≤ Real.sqrt d)
    (hJ : ‖(1 - A)⁻¹‖ ≤ (1 - q)⁻¹) :
    ‖A ^ (n + 1) * (1 - A)⁻¹ * S‖ ≤
      Real.sqrt d * q ^ (n + 1) / (1 - q) := by
  letI := Matrix.instL2OpNormedRing (n := ι) (𝕜 := ℂ)
  have hp : ‖A ^ (n + 1)‖ ≤ q ^ (n + 1) :=
    (norm_pow_le A _).trans (pow_le_pow_left₀ (sprint19_l2_nonneg A) hA _)
  have hj0 := sprint19_l2_nonneg ((1 - A)⁻¹)
  have hs0 := sprint19_l2_nonneg S
  have hmul : ‖A ^ (n + 1)‖ * ‖(1 - A)⁻¹‖ ≤ q ^ (n + 1) * (1 - q)⁻¹ :=
    mul_le_mul hp hJ hj0 (pow_nonneg hq _)
  calc
    _ ≤ (‖A ^ (n + 1)‖ * ‖(1 - A)⁻¹‖) * ‖S‖ := by
      exact (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (sprint19_l2_nonneg S))
    _ ≤ (q ^ (n + 1) * (1 - q)⁻¹) * Real.sqrt d := by
      exact mul_le_mul hmul hS hs0 (mul_nonneg (pow_nonneg hq _) (inv_nonneg.mpr (sub_pos.mpr hq1).le))
    _ = _ := by ring

theorem sprint22_inner_numeric (d a : ℝ) (n : ℕ) (hd : 2 ≤ d)
    (ha : 0 < a) (ha1 : a < 1) (hn : 1 ≤ n) :
    Real.sqrt d * (a * Real.sqrt ((d - 1) / d)) ^ (n + 1) /
      (1 - a * Real.sqrt ((d - 1) / d)) ≤
      (1 / 3 : ℝ) * d * Real.sqrt d * (a ^ n / (1 - a ^ n)) := by
  have hs := sprint22_scalar_sqrt d a n hd ha ha1 hn
  have hd0 : 0 < d := by linarith
  have hn0 : 0 < n := by omega
  have hden : 0 < 1 - a ^ n := sub_pos.mpr (pow_lt_one₀ ha.le ha1 hn0.ne')
  have hscale : 0 ≤ Real.sqrt d * d * a ^ n / (1 - a ^ n) := by positivity
  calc
    _ = (Real.sqrt d * d * a ^ n / (1 - a ^ n)) *
        (a * (Real.sqrt ((d - 1) / d)) ^ (n + 1) * (1 - a ^ n) /
          (d * (1 - a * Real.sqrt ((d - 1) / d)))) := by
      rw [mul_pow, pow_succ a]
      field_simp
      <;> ring
    _ ≤ (Real.sqrt d * d * a ^ n / (1 - a ^ n)) * (1 / 3) :=
      mul_le_mul_of_nonneg_left hs hscale
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
theorem sprint22_P1_inside_formula (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N))
    (f : ZMod N → ℂ) (n : ℕ) (t : T)
    (hu : IsUnit (1 - scaled_H0 N T Ω))
    (hun : IsUnit (1 - scaled_H0 N T Ω ^ n)) :
    P1_value N T Ω f n t.val =
      (scaled_H0 N T Ω ^ (n + 1) * (1 - scaled_H0 N T Ω)⁻¹ *
        sign_col22 N T f) t () := by
  rw [sprint_P1_formula N T Ω f n t.val hu hun]
  have he : (Ω.card : ℂ)⁻¹ • Hrow22 N T Ω t.val =
      fun (_ : Unit) s => scaled_H0 N T Ω t s := by
    ext u s
    simp only [Matrix.smul_apply, smul_eq_mul, Hrow22, scaled_H0]
    rw [audit22_H0_entry]
  rw [← Matrix.smul_mul, ← Matrix.smul_mul, ← Matrix.smul_mul, he]
  rw [pow_succ']
  simp only [Matrix.mul_apply]
  rfl

open scoped Matrix.Norms.L2Operator in
theorem sprint22_inside_bound (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N))
    (f : ZMod N → ℂ) (n : ℕ) (α : ℝ) (hn : 1 ≤ n)
    (hα : 0 < α) (hα1 : α < 1) (hΩ : Ω.Nonempty)
    (hH : frobeniusNorm N T (H0_mat N T Ω) ≤ α * (Ω.card : ℝ))
    (t : T) : ‖P1_value N T Ω f n t.val‖ ≤
      (1 / 3 : ℝ) * (T.card : ℝ) * Real.sqrt (T.card : ℝ) *
        (α ^ n / (1 - α ^ n)) := by
  classical
  letI := Matrix.instL2OpNormedRing (n := T) (𝕜 := ℂ)
  have hT : T.Nonempty := ⟨t.val, t.property⟩
  haveI : Nonempty T := hT.to_subtype
  let d : ℝ := T.card
  let r : ℝ := Real.sqrt ((d - 1) / d)
  let q : ℝ := α * r
  have hd1 : (1 : ℝ) ≤ d := by
    change (1 : ℝ) ≤ (T.card : ℝ)
    exact_mod_cast (show 1 ≤ T.card from hT.card_pos)
  have hd0 : 0 < d := by linarith
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r ≤ 1 := by
    apply (Real.sqrt_le_iff).2
    constructor
    · norm_num
    · norm_num only [one_pow]
      apply (div_le_one hd0).2
      linarith
  have hq : 0 ≤ q := mul_nonneg hα.le hr
  have hq1 : q < 1 := (mul_le_of_le_one_right hα.le hr1).trans_lt hα1
  have hA : ‖scaled_H0 N T Ω‖ ≤ q :=
    sprint22_scaled_operator_bound N T Ω hT α hα.le hΩ hH
  have hA1 : ‖scaled_H0 N T Ω‖ < 1 := hA.trans_lt hq1
  have hu := isUnit_one_sub_of_norm_lt_one hA1
  have hun := isUnit_one_sub_of_norm_lt_one
    ((norm_pow_le (scaled_H0 N T Ω) n).trans_lt
      (pow_lt_one₀ (sprint19_l2_nonneg (scaled_H0 N T Ω)) hA1 (by omega : n ≠ 0)))
  rw [sprint22_P1_inside_formula N T Ω f n t hu hun]
  have hg := sprint22_generic_inner (scaled_H0 N T Ω) (sign_col22 N T f) n q d
    hq hq1 hA (sprint22_sign_operator_bound N T f)
    (sprint19_inverse_bound (scaled_H0 N T Ω) q hA hq1)
  have hentry := sprint22_entry_le_l2
    (scaled_H0 N T Ω ^ (n + 1) * (1 - scaled_H0 N T Ω)⁻¹ * sign_col22 N T f) t ()
  have hden : 0 < 1 - α ^ n := sub_pos.mpr (pow_lt_one₀ hα.le hα1 (by omega : n ≠ 0))
  have hnum : Real.sqrt d * q ^ (n + 1) / (1 - q) ≤
      (1 / 3 : ℝ) * d * Real.sqrt d * (α ^ n / (1 - α ^ n)) := by
    by_cases hd2 : 2 ≤ d
    · exact sprint22_inner_numeric d α n hd2 hα hα1 hn
    · have hdcard : T.card = 1 := by
        have hreal : (T.card : ℝ) < 2 := lt_of_not_ge hd2
        have hh : T.card < 2 := by exact_mod_cast hreal
        exact Nat.le_antisymm (by omega) hT.card_pos
      have hd : d = 1 := by simp [d, hdcard]
      have hzero : q = 0 := by simp [q, r, hd]
      rw [hzero]
      simp only [zero_pow (by omega : n + 1 ≠ 0), mul_zero, sub_zero, zero_div]
      positivity
  exact hentry.trans (hg.trans hnum)


theorem sprint19_power_inv_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (n : ℕ) (hu : IsUnit (1 - A)) :
    A^n * (1 - A)⁻¹ = (1 - A)⁻¹ * A^n := by
  have hud : IsUnit (1 - A).det := hu.map Matrix.detMonoidHom
  have hc : (1 - A) * A^n = A^n * (1 - A) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, ← pow_succ', ← pow_succ]
  calc
    A^n * (1 - A)⁻¹ = (1 - A)⁻¹ * ((1 - A) * (A^n * (1 - A)⁻¹)) :=
      (Matrix.nonsing_inv_mul_cancel_left _ _ hud).symm
    _ = (1 - A)⁻¹ * A^n := by
      rw [← Matrix.mul_assoc (1 - A) (A^n), hc, Matrix.mul_assoc (A^n) (1 - A),
        Matrix.mul_nonsing_inv _ hud, Matrix.mul_one]

theorem sprint19_Rrow_normalized_norm (N : ℕ) [NeZero N] (Ω : Finset (ZMod N))
    (t : ZMod N) (hΩ : Ω.Nonempty) :
    ‖(Real.sqrt (Ω.card : ℝ) : ℂ)⁻¹ • sprint_Rrow N Ω t‖ = 1 := by
  have hc : (0 : ℝ) < Ω.card := by exact_mod_cast hΩ.card_pos
  have hs : 0 < Real.sqrt (Ω.card : ℝ) := Real.sqrt_pos.mpr hc
  rw [norm_smul, sprint_Rrow_norm]
  simp [Complex.norm_real, abs_of_pos hs, hs.ne']

open scoped Matrix.Norms.L2Operator in
theorem sprint22_outside_bound (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N))
    (f : ZMod N → ℂ) (n : ℕ) (α : ℝ) (hn : 1 ≤ n)
    (hα : 0 < α) (hα1 : α < 1) (hΩ : Ω.Nonempty)
    (hH : frobeniusNorm N T (H0_mat N T Ω) ≤ α * (Ω.card : ℝ))
    (t : ZMod N) (ht : t ∉ T) : ‖P1_value N T Ω f n t‖ ≤
      2 * (T.card : ℝ) * (α^n / (1 - α^n)) := by
  classical
  letI := Matrix.instL2OpNormedRing (n := T) (𝕜 := ℂ)
  by_cases hT : T.Nonempty
  swap
  · have he : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    subst T
    simp [P1_value, Matrix.mul_apply]
  haveI : Nonempty T := hT.to_subtype
  let A := scaled_H0 N T Ω
  let d : ℝ := T.card
  let q : ℝ := α * Real.sqrt ((d - 1) / d)
  let z : ℂ := (Real.sqrt (Ω.card : ℝ) : ℂ)⁻¹
  let L : Matrix Ω T ℂ := z • sprint22_K N T Ω
  let R : Matrix Unit Ω ℂ := z • sprint_Rrow N Ω t
  have hc : (0 : ℝ) < Ω.card := by exact_mod_cast hΩ.card_pos
  have hcc : (Ω.card : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hΩ.card_pos)
  have hsqrt : 0 < Real.sqrt (Ω.card : ℝ) := Real.sqrt_pos.mpr hc
  have hz : z*z = (Ω.card : ℂ)⁻¹ := by
    dsimp [z]
    rw [← mul_inv, ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt hc.le, Complex.ofReal_natCast]
  have hGram : L.conjTranspose * L = 1 - A := by
    dsimp [L]
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hs : star z = z := by simp [z, Complex.star_def]
    rw [hs, hz, sprint22_gram_identity, smul_sub, smul_smul, inv_mul_cancel₀ hcc, one_smul]
    rfl
  have hRF : ‖(Matrix.toEuclideanLin R).toContinuousLinearMap‖ ≤ 1 := by
    apply (sprint19_l2_le_frobenius R).trans
    exact (sprint19_Rrow_normalized_norm N Ω t hΩ).le
  have hR : ‖R‖ ≤ 1 := hRF
  have hd : (0 : ℝ) < d := by dsimp [d]; exact_mod_cast hT.card_pos
  have hr1 : Real.sqrt ((d-1)/d) ≤ 1 := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by norm_num, ?_⟩
    norm_num only [one_pow]
    apply (div_le_one hd).2
    linarith
  have hq0 : 0 ≤ q := mul_nonneg hα.le (Real.sqrt_nonneg _)
  have hq1 : q < 1 := (mul_le_of_le_one_right hα.le hr1).trans_lt hα1
  have hA : ‖A‖ ≤ q := sprint22_scaled_operator_bound N T Ω hT α hα.le hΩ hH
  have hgap : (2 * (Fintype.card T : ℝ))⁻¹ ≤ 1 - q := by
    simpa only [Fintype.card_coe] using sprint19_gap_lower T.card hT.card_pos α hα1.le
  have hu := isUnit_one_sub_of_norm_lt_one (hA.trans_lt hq1)
  have hun := isUnit_one_sub_of_norm_lt_one
    ((norm_pow_le A n).trans_lt (pow_lt_one₀ (sprint19_l2_nonneg A) (hA.trans_lt hq1) (by omega : n ≠ 0)))
  have hRL : R * L = (Ω.card : ℂ)⁻¹ • (sprint_Rrow N Ω t * sprint22_K N T Ω) := by
    dsimp [R, L]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hz]
  have hHR : (Ω.card : ℂ)⁻¹ • Hrow22 N T Ω t = -(R * L) := by
    rw [sprint_Hrow_factor N T Ω t ht, smul_neg, hRL]
  have hcommS : A^n * ((1-A)⁻¹ * sign_col22 N T f) =
      (1-A)⁻¹ * (A^n * sign_col22 N T f) := by
    rw [← Matrix.mul_assoc, sprint19_power_inv_commute A n hu, Matrix.mul_assoc]
  have hform : P1_value N T Ω f n t =
      -(R * L * (1 - A)⁻¹ * A^n * sign_col22 N T f) () () := by
    rw [sprint_P1_formula N T Ω f n t hu hun]
    change ((Ω.card : ℂ)⁻¹ • (Hrow22 N T Ω t * A^n * (1-A)⁻¹ * sign_col22 N T f)) () () = _
    rw [← Matrix.smul_mul, ← Matrix.smul_mul, ← Matrix.smul_mul, hHR,
      Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_apply]
    simp only [Matrix.mul_assoc, hcommS]
  have hb := sprint19_outside_bound_of_gap A (sprint22_scaled_hermitian N T Ω)
    L R (sign_col22 N T f) q hA hq1 hgap hGram hR (by simpa only [Fintype.card_coe] using sprint22_sign_operator_bound N T f) n
  have he := sprint22_entry_le_l2 (R * L * (1-A)⁻¹ * A^n * sign_col22 N T f) () ()
  rw [hform, norm_neg]
  apply (he.trans hb).trans
  have hden : 0 < 1 - α^n := sub_pos.mpr (pow_lt_one₀ hα.le hα1 (by omega : n ≠ 0))
  have hpow : q^n ≤ α^n := pow_le_pow_left₀ hq0 (mul_le_of_le_one_right hα.le hr1) n
  have hrho : α^n ≤ α^n / (1 - α^n) := by
    apply (le_div_iff₀ hden).2
    nlinarith [sq_nonneg (α^n)]
  have hsq2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  simpa only [Fintype.card_coe] using
    mul_le_mul (mul_le_mul_of_nonneg_right hsq2 (Nat.cast_nonneg T.card))
      (hpow.trans hrho) (pow_nonneg hq0 n) (by positivity : 0 ≤ 2 * (T.card : ℝ))

theorem sprint_probability_sum (N : ℕ) [NeZero N] (τ : ℝ)
    (A : Finset (ZMod N) → Prop) [DecidablePred A] :
    bernoulliProbability N τ A = ∑ Ω : Finset (ZMod N),
      if A Ω then τ ^ Ω.card * (1 - τ) ^ (N - Ω.card) else 0 := by
  classical
  simp only [bernoulliProbability, E_bernoulli, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro Ω hΩ
  split_ifs <;> simp_all only [mul_one, mul_zero,
    ← Complex.ofReal_mul, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.zero_re]

theorem sprint_probability_nonneg (N : ℕ) [NeZero N] (τ : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (A : Finset (ZMod N) → Prop) :
    0 ≤ bernoulliProbability N τ A := by
  classical
  rw [sprint_probability_sum]
  apply Finset.sum_nonneg
  intro Ω hΩ
  split_ifs <;> positivity

theorem sprint_exp_moment (N : ℕ) [NeZero N] (τ : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    (∑ Ω : Finset (ZMod N),
      τ ^ Ω.card * (1 - τ) ^ (N - Ω.card) * Real.exp (Ω.card : ℝ)) ≤
      Real.exp (2 * (τ * (N : ℝ))) := by
  have hid : (∑ Ω : Finset (ZMod N),
      τ ^ Ω.card * (1 - τ) ^ (N - Ω.card) * Real.exp (Ω.card : ℝ)) =
      (τ * Real.exp 1 + (1 - τ)) ^ N := by
    have h := Fintype.sum_pow_mul_eq_add_pow (ZMod N) (τ * Real.exp 1) (1 - τ)
    simp only [ZMod.card, mul_pow] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro Ω hΩ
    rw [show Real.exp (Ω.card : ℝ) = Real.exp 1 ^ Ω.card by
      simpa using (Real.exp_nat_mul 1 Ω.card)]
    ring
  rw [hid]
  calc
    _ ≤ (Real.exp (2 * τ)) ^ N := by
      apply pow_le_pow_left₀ (by positivity)
      have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
      have hx := Real.add_one_le_exp (2 * τ)
      nlinarith
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

theorem sprint_probability_card_upper (N : ℕ) [NeZero N] (τ : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    1 - Real.exp (-(τ * (N : ℝ))) ≤
      bernoulliProbability N τ (fun Ω => (Ω.card : ℝ) ≤ 3 * (τ * (N : ℝ))) := by
  classical
  let x := τ * (N : ℝ)
  let w := fun Ω : Finset (ZMod N) => τ ^ Ω.card * (1 - τ) ^ (N - Ω.card)
  have hw (Ω : Finset (ZMod N)) : 0 ≤ w Ω := by dsimp [w]; positivity
  have hmass : ∑ Ω : Finset (ZMod N), w Ω = 1 := by
    simpa [w, ZMod.card] using Fintype.sum_pow_mul_eq_add_pow (ZMod N) τ (1 - τ)
  have hbad : (∑ Ω : Finset (ZMod N), if 3 * x < (Ω.card : ℝ) then w Ω else 0) ≤
      Real.exp (-x) := by
    calc
      _ ≤ ∑ Ω : Finset (ZMod N), Real.exp (-(3 * x)) * (w Ω * Real.exp (Ω.card : ℝ)) := by
        apply Finset.sum_le_sum
        intro Ω hΩ
        split_ifs with h
        · have he : 1 ≤ Real.exp (-(3 * x)) * Real.exp (Ω.card : ℝ) := by
            rw [← Real.exp_add, Real.one_le_exp_iff]
            linarith
          nlinarith [hw Ω]
        · positivity
      _ = Real.exp (-(3 * x)) *
          (∑ Ω : Finset (ZMod N), w Ω * Real.exp (Ω.card : ℝ)) := by rw [Finset.mul_sum]
      _ ≤ Real.exp (-(3 * x)) * Real.exp (2 * x) := by
        apply mul_le_mul_of_nonneg_left (sprint_exp_moment N τ hτ hτ1) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hsplit : bernoulliProbability N τ (fun Ω => (Ω.card : ℝ) ≤ 3 * x) +
      (∑ Ω : Finset (ZMod N), if 3 * x < (Ω.card : ℝ) then w Ω else 0) = 1 := by
    rw [sprint_probability_sum, ← Finset.sum_add_distrib]
    calc
      _ = ∑ Ω : Finset (ZMod N), w Ω := ?_
      _ = 1 := hmass
    apply Finset.sum_congr rfl
    intro Ω hΩ
    change (if (Ω.card : ℝ) ≤ 3 * x then w Ω else 0) +
      (if 3 * x < (Ω.card : ℝ) then w Ω else 0) = w Ω
    by_cases h : (Ω.card : ℝ) ≤ 3 * x
    · rw [if_pos h, if_neg (not_lt.mpr h), add_zero]
    · rw [if_neg h, if_pos (lt_of_not_ge h), zero_add]
  dsimp [x] at *
  linarith

theorem sprint_probability_card_large (N : ℕ) [NeZero N] (τ M : ℝ)
    (hN : 0 < (N : ℝ)) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hx : M * Real.log (N : ℝ) < τ * (N : ℝ)) :
    1 - (N : ℝ) ^ (-M) ≤
      bernoulliProbability N τ (fun Ω => (Ω.card : ℝ) ≤ 3 * (τ * (N : ℝ))) := by
  have he : Real.exp (-(τ * (N : ℝ))) ≤ (N : ℝ) ^ (-M) := by
    rw [Real.rpow_def_of_pos hN]
    apply Real.exp_le_exp.mpr
    nlinarith
  exact (sub_le_sub_left he 1).trans (sprint_probability_card_upper N τ hτ hτ1)

theorem sprint_size_comparison (d : ℕ) (x : ℝ) (hx : 9 ≤ x)
    (hd : (d : ℝ) ≤ 3 * x) :
    max (2 * (d : ℝ)) ((d : ℝ) * Real.sqrt (d : ℝ) / 3) ≤
      2 * Real.rpow x (3 / 2 : ℝ) := by
  have hx0 : 0 ≤ x := by linarith
  have hsx : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx0
  have hsx0 := Real.sqrt_nonneg x
  have hsx3 : 3 ≤ Real.sqrt x := by nlinarith
  have hsd0 := Real.sqrt_nonneg (d : ℝ)
  have hsd : Real.sqrt (d : ℝ) ≤ 2 * Real.sqrt x := by
    have hsq := Real.sq_sqrt (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
    nlinarith
  have hp : Real.rpow x (3 / 2 : ℝ) = x * Real.sqrt x := by
    rw [Real.rpow_eq_pow, show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add (by linarith : 0 < x), Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hp]
  apply max_le
  · nlinarith
  · have h1 : (d : ℝ) * Real.sqrt (d : ℝ) ≤ (3 * x) * (2 * Real.sqrt x) :=
      mul_le_mul hd hsd hsd0 (by linarith)
    nlinarith

theorem sprint_small_size_probability (N : ℕ) (M x : ℝ)
    (hN : 0 < (N : ℝ)) (hx : x < 9)
    (hl : M * Real.log (N : ℝ) < x) :
    1 - Real.exp 9 * (N : ℝ) ^ (-M) ≤ 0 := by
  have hh : 1 ≤ Real.exp 9 * (N : ℝ) ^ (-M) := by
    rw [Real.rpow_def_of_pos hN, ← Real.exp_add, Real.one_le_exp_iff]
    nlinarith
  linarith


theorem sprint_claim22_of_deterministic
    (hrank : ∀ (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N)) (α : ℝ),
      Ω.Nonempty → α < 1 →
      frobeniusNorm N T (H0_mat N T Ω) ≤ α * (Ω.card : ℝ) → T.card ≤ Ω.card)
    (hdet : ∀ (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N))
      (f : ZMod N → ℂ) (n : ℕ) (α : ℝ),
      1 ≤ n → 0 < α → α < 1 → Ω.Nonempty →
      frobeniusNorm N T (H0_mat N T Ω) ≤ α * (Ω.card : ℝ) →
      ∀ t : ZMod N, ‖P1_value N T Ω f n t‖ ≤
        max (2 * (T.card : ℝ)) ((T.card : ℝ) * Real.sqrt (T.card : ℝ) / 3) *
          (α ^ n / (1 - α ^ n))) : claim_22 := by
  classical
  intro M hM
  refine ⟨Real.exp 9, Real.exp_pos _, ?_⟩
  intro N inst hN f T hT n hn τ α hτ hτ1 hα hα1 hlog hgood hsmall
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  by_cases hx : 9 ≤ τ * (N : ℝ)
  · refine ⟨fun Ω => (Ω.card : ℝ) ≤ 3 * (τ * (N : ℝ)), ?_, ?_⟩
    · have hprob := sprint_probability_card_large N τ M hNpos hτ.le hτ1.le hlog
      have hc : 1 ≤ Real.exp 9 := Real.one_le_exp_iff.mpr (by norm_num)
      have hp := Real.rpow_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) (-M)
      change 1 - Real.exp 9 * (N : ℝ) ^ (-M) ≤ _
      nlinarith
    · intro Ω hΩ hA hH t
      have hcard0 : (T.card : ℝ) ≤ (Ω.card : ℝ) := by
        exact_mod_cast hrank N T Ω α hΩ hα1 hH
      have hcard : (T.card : ℝ) ≤ 3 * (τ * (N : ℝ)) := hcard0.trans hA
      have hs := sprint_size_comparison T.card (τ * (N : ℝ)) hx hcard
      have hρ : 0 ≤ α ^ n / (1 - α ^ n) := by
        apply div_nonneg (pow_nonneg hα.le n)
        have : α ^ n ≤ 1 := pow_le_one₀ hα.le hα1.le
        linarith
      calc
        _ ≤ _ := hdet N T Ω f n α hn hα hα1 hΩ hH t
        _ ≤ 2 * Real.rpow (τ * (N : ℝ)) (3 / 2 : ℝ) *
            (α ^ n / (1 - α ^ n)) := mul_le_mul_of_nonneg_right hs hρ
        _ ≤ 9 / 100 := by nlinarith
  · refine ⟨fun _ => False, ?_, ?_⟩
    · exact (sprint_small_size_probability N M (τ * (N : ℝ)) hNpos
        (lt_of_not_ge hx) hlog).trans (sprint_probability_nonneg N τ hτ.le hτ1.le _)
    · intro Ω hΩ hFalse
      exact hFalse.elim


theorem sprint22_deterministic_bound (N : ℕ) [NeZero N] (T Ω : Finset (ZMod N))
    (f : ZMod N → ℂ) (n : ℕ) (α : ℝ) (hn : 1 ≤ n)
    (hα : 0 < α) (hα1 : α < 1) (hΩ : Ω.Nonempty)
    (hH : frobeniusNorm N T (H0_mat N T Ω) ≤ α * (Ω.card : ℝ))
    (t : ZMod N) : ‖P1_value N T Ω f n t‖ ≤
      max (2 * (T.card : ℝ)) ((T.card : ℝ) * Real.sqrt (T.card : ℝ) / 3) *
        (α ^ n / (1 - α ^ n)) := by
  classical
  have hρ : 0 ≤ α ^ n / (1 - α ^ n) := by
    have hp := pow_le_one₀ hα.le hα1.le (n := n)
    exact div_nonneg (pow_nonneg hα.le n) (sub_nonneg.mpr hp)
  by_cases ht : t ∈ T
  · have hb := sprint22_inside_bound N T Ω f n α hn hα hα1 hΩ hH ⟨t, ht⟩
    calc
      _ ≤ ((T.card : ℝ) * Real.sqrt (T.card : ℝ) / 3) *
          (α ^ n / (1 - α ^ n)) := by convert hb using 1 <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hρ
  · have hb := sprint22_outside_bound N T Ω f n α hn hα hα1 hΩ hH t ht
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hρ)

theorem prove_claim_22 : claim_22 := by
  apply sprint_claim22_of_deterministic
  · exact sprint19_card_bound
  · exact sprint22_deterministic_bound

end Audit.A3370
