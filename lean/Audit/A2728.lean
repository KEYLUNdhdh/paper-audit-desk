import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Algebra.Notation.Indicator
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Log.InvLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factors
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Choose
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Probability.Distributions.Gamma
import Mathlib.NumberTheory.LSeries.RiemannZetaLogDeriv
import Mathlib.NumberTheory.LSeries.Positivity
import Mathlib.NumberTheory.LSeries.PrimesInAP

set_option autoImplicit false

namespace Audit.A2728

-- Adapted from plby/Erdos1196, revision 66fa61583508ff44be533b1fbb0b9e40b5b46c5e.
-- Apache 2.0. Selected results, adjusted imports, arithmetic, induction and cancellation steps for 4.36.
-- The submission metadata contains the license and complete credits.
open scoped ComplexOrder

noncomputable def erdos_weight (n : ℕ) : ℝ :=
  1 / ((n : ℝ) * Real.log (n : ℝ))

noncomputable def erdos_sum (A : Set ℕ) : ℝ :=
  ∑' n : ℕ, A.indicator erdos_weight n

abbrev primitive_set (A : Set ℕ) : Prop :=
  IsAntichain (fun a b : ℕ => a ∣ b) A

lemma primitive_set_of_subset {A B : Set ℕ} (hA : primitive_set A) (hBA : B ⊆ A) :
    primitive_set B :=
  hA.subset hBA

abbrev supported_above (A : Set ℕ) (x : ℝ) : Prop :=
  ∀ n : ℕ, n ∈ A -> x ≤ (n : ℝ)

abbrev supported_in_interval (A : Set ℕ) (x X : ℝ) : Prop :=
  ∀ n : ℕ, n ∈ A -> x ≤ (n : ℝ) ∧ (n : ℝ) ≤ X

noncomputable def mangoldt_reciprocal_partial_sum (t : ℝ) : ℝ :=
  ∑' q : ℕ,
    if 1 ≤ q ∧ (q : ℝ) ≤ t then ArithmeticFunction.vonMangoldt q / (q : ℝ) else 0

noncomputable def mangoldt_dirichlet_series (u : ℝ) : ℝ :=
  ∑' q : ℕ, ArithmeticFunction.vonMangoldt q / Real.rpow (q : ℝ) (1 + u)

noncomputable def mangoldt_tail_term (m q : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt q /
    ((q : ℝ) * (Real.log (((m * q : ℕ) : ℝ))) ^ 2)

noncomputable def mangoldt_tail_sum (m : ℕ) (y : ℝ) : ℝ :=
  ∑' q : ℕ, if y ≤ (q : ℝ) then mangoldt_tail_term m q else 0

noncomputable def tail_majorant (x : ℝ) : ℝ :=
  ∑' n : ℕ,
    if 1 ≤ n ∧ (n : ℝ) < x then
      (1 / (n : ℝ)) * mangoldt_tail_sum n (max (2 : ℝ) (x / (n : ℝ)))
    else 0

noncomputable def cut_capacity (x X : ℝ) : ℝ :=
  ∑' r : ℕ,
    if x ≤ (r : ℝ) ∧ (r : ℝ) ≤ X then
      (1 / ((r : ℝ) * (Real.log (r : ℝ)) ^ 2)) *
        (∑ q ∈ r.divisors,
          if (((r / q : ℕ) : ℝ) < x) then ArithmeticFunction.vonMangoldt q else 0)
    else 0

structure erdos1196_bound (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  bound :
    ∀ x : ℝ, 2 ≤ x -> ∀ A : Set ℕ,
      primitive_set A -> supported_above A x ->
        Summable (fun n : ℕ => A.indicator erdos_weight n) ∧
          erdos_sum A ≤ 1 + C / Real.log x

structure erdos1196_finite_bound (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  bound :
    ∀ x X : ℝ, 2 ≤ x -> x ≤ X -> ∀ A : Set ℕ,
      primitive_set A -> supported_in_interval A x X ->
        erdos_sum A ≤ 1 + C / Real.log x

lemma von_mangoldt_divisor_sum (n : ℕ) :
    (∑ q ∈ n.divisors, ArithmeticFunction.vonMangoldt q) = Real.log (n : ℝ) := by
  simpa using (ArithmeticFunction.vonMangoldt_sum (n := n))

lemma mertens_von_mangoldt_reciprocal :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t ->
      |mangoldt_reciprocal_partial_sum t - Real.log t| ≤ C := by
  classical
  let c0 : ℝ := Real.log (2 * Real.pi) / 2
  have htsum : ∀ t : ℝ, 0 ≤ t ->
      mangoldt_reciprocal_partial_sum t =
        ∑ q ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt q / (q : ℝ) := by
    intro t ht
    rw [mangoldt_reciprocal_partial_sum]
    calc
      (∑' q : ℕ,
          if 1 ≤ q ∧ (q : ℝ) ≤ t then ArithmeticFunction.vonMangoldt q / (q : ℝ) else 0)
          = ∑ q ∈ Finset.Icc 1 ⌊t⌋₊,
              if 1 ≤ q ∧ (q : ℝ) ≤ t then ArithmeticFunction.vonMangoldt q / (q : ℝ) else 0 := by
            refine tsum_eq_sum (L := SummationFilter.unconditional ℕ)
              (s := Finset.Icc 1 ⌊t⌋₊)
              (f := fun q : ℕ =>
                if 1 ≤ q ∧ (q : ℝ) ≤ t then ArithmeticFunction.vonMangoldt q / (q : ℝ) else 0) ?_
            intro q hq
            by_cases hcond : 1 ≤ q ∧ (q : ℝ) ≤ t
            · exfalso
              exact hq (Finset.mem_Icc.mpr ⟨hcond.1, Nat.le_floor hcond.2⟩)
            · simp [hcond]
      _ = ∑ q ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt q / (q : ℝ) := by
            refine Finset.sum_congr rfl ?_
            intro q hq
            rcases Finset.mem_Icc.mp hq with ⟨hq1, hqfloor⟩
            have hqt : (q : ℝ) ≤ t := by
              exact (Nat.cast_le.mpr hqfloor).trans (Nat.floor_le ht)
            simp [hq1, hqt]
  have hsumlog : ∀ n : ℕ,
      (∑ m ∈ Finset.Ioc 0 n, Real.log (m : ℝ)) = Real.log (n.factorial : ℝ) := by
    intro n
    rw [← Real.log_prod]
    · congr 1
      rw [← Finset.Ico_succ_succ_eq_Ioc (0 : ℕ) n]
      simpa [Order.succ_eq_add_one] using
        (show (∏ x ∈ Finset.Ico 1 (n + 1), (x : ℝ)) = (n.factorial : ℝ) by
          rw [← Nat.cast_prod]
          norm_num [Finset.prod_Ico_id_eq_factorial])
    · intro m hm
      have hmpos : 0 < m := (Finset.mem_Ioc.mp hm).1
      exact_mod_cast (ne_of_gt hmpos)
  have hB : ∀ n : ℕ,
      (∑ m ∈ Finset.Ioc 0 n, Real.log (m : ℝ)) =
        ∑ q ∈ Finset.Ioc 0 n, ArithmeticFunction.vonMangoldt q * ((n / q : ℕ) : ℝ) := by
    intro n
    simpa [ArithmeticFunction.vonMangoldt_mul_zeta] using
      (ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum
        (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) n)
  have hfloor_upper : ∀ n q : ℕ, ((n / q : ℕ) : ℝ) ≤ (n : ℝ) / (q : ℝ) := by
    intro n q
    exact Nat.cast_div_le
  have hfloor_lower : ∀ n q : ℕ, (n : ℝ) / (q : ℝ) - 1 ≤ ((n / q : ℕ) : ℝ) := by
    intro n q
    by_cases hq : q = 0
    · subst q
      norm_num
    · have hlt : (n : ℝ) / (q : ℝ) < (⌊(n : ℝ) / (q : ℝ)⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one ((n : ℝ) / (q : ℝ))
      rw [Nat.floor_div_natCast] at hlt
      rw [Nat.floor_natCast] at hlt
      linarith
  have hpsi_le : ∀ n : ℕ,
      (∑ q ∈ Finset.Ioc 0 n, ArithmeticFunction.vonMangoldt q) ≤
        (Real.log 4 + 4) * (n : ℝ) := by
    intro n
    simpa [Chebyshev.psi, Nat.floor_natCast] using
      (Chebyshev.psi_le_const_mul_self (x := (n : ℝ)) (by positivity))
  have hlogfac_upper : ∀ n : ℕ,
      Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
    intro n
    by_cases hn : n = 0
    · subst n
      norm_num
    · have hfac : (n.factorial : ℝ) ≤ (n ^ n : ℕ) := by
        exact_mod_cast (Nat.factorial_le_pow n)
      have hpos : 0 < (n.factorial : ℝ) := by positivity
      have hlog := Real.log_le_log hpos hfac
      simpa [Nat.cast_pow, Real.log_pow] using hlog
  have hlogfac_lower : ∀ n : ℕ, 1 ≤ n ->
      (n : ℝ) * Real.log (n : ℝ) - (1 + |c0|) * (n : ℝ) ≤
        Real.log (n.factorial : ℝ) := by
    intro n hn
    have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have hs := Stirling.le_log_factorial_stirling (n := n) hn0
    have hlognonneg : 0 ≤ Real.log (n : ℝ) := by
      exact Real.log_nonneg (by exact_mod_cast hn)
    have hnnonneg : 0 ≤ (n : ℝ) := by positivity
    have hc : -|c0| * (n : ℝ) ≤ c0 := by
      by_cases hc0 : 0 ≤ c0
      · have hleft : -|c0| * (n : ℝ) ≤ 0 := by
          nlinarith [abs_nonneg c0, hnnonneg]
        exact hleft.trans hc0
      · have hc0lt : c0 < 0 := lt_of_not_ge hc0
        have habs : |c0| = -c0 := abs_of_neg hc0lt
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        rw [habs]
        nlinarith
    have hc' : -|Real.log (2 * Real.pi) / 2| * (n : ℝ) ≤ Real.log (2 * Real.pi) / 2 := by
      simpa [c0] using hc
    nlinarith
  have hB_le_nA : ∀ n : ℕ,
      (∑ q ∈ Finset.Ioc 0 n, ArithmeticFunction.vonMangoldt q * ((n / q : ℕ) : ℝ)) ≤
        (n : ℝ) * (∑ q ∈ Finset.Ioc 0 n, ArithmeticFunction.vonMangoldt q / (q : ℝ)) := by
    intro n
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro q hq
    have hqpos_nat : 0 < q := (Finset.mem_Ioc.mp hq).1
    have hqpos : 0 < (q : ℝ) := by exact_mod_cast hqpos_nat
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt q := ArithmeticFunction.vonMangoldt_nonneg
    calc
      ArithmeticFunction.vonMangoldt q * ((n / q : ℕ) : ℝ)
          ≤ ArithmeticFunction.vonMangoldt q * ((n : ℝ) / (q : ℝ)) := by
            exact mul_le_mul_of_nonneg_left (hfloor_upper n q) hΛ
      _ = (n : ℝ) * (ArithmeticFunction.vonMangoldt q / (q : ℝ)) := by
            field_simp [hqpos.ne']
  have hnA_le_B_psi : ∀ n : ℕ,
      (n : ℝ) * (∑ q ∈ Finset.Ioc 0 n, ArithmeticFunction.vonMangoldt q / (q : ℝ)) ≤
        (∑ q ∈ Finset.Ioc 0 n, ArithmeticFunction.vonMangoldt q * ((n / q : ℕ) : ℝ)) +
          ∑ q ∈ Finset.Ioc 0 n, ArithmeticFunction.vonMangoldt q := by
    intro n
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum ?_
    intro q hq
    have hqpos_nat : 0 < q := (Finset.mem_Ioc.mp hq).1
    have hqpos : 0 < (q : ℝ) := by exact_mod_cast hqpos_nat
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt q := ArithmeticFunction.vonMangoldt_nonneg
    have hdiv_le : (n : ℝ) / (q : ℝ) ≤ ((n / q : ℕ) : ℝ) + 1 := by
      linarith [hfloor_lower n q]
    calc
      (n : ℝ) * (ArithmeticFunction.vonMangoldt q / (q : ℝ))
          = ArithmeticFunction.vonMangoldt q * ((n : ℝ) / (q : ℝ)) := by
            field_simp [hqpos.ne']
      _ ≤ ArithmeticFunction.vonMangoldt q * (((n / q : ℕ) : ℝ) + 1) := by
            exact mul_le_mul_of_nonneg_left hdiv_le hΛ
      _ = ArithmeticFunction.vonMangoldt q * ((n / q : ℕ) : ℝ) +
            ArithmeticFunction.vonMangoldt q := by
            ring
  let K1 : ℝ := 1 + |c0|
  let K2 : ℝ := Real.log 4 + 4
  let Cnat : ℝ := max K1 K2
  have hK1_nonneg : 0 ≤ K1 := by
    dsimp [K1]
    positivity
  have hK2_nonneg : 0 ≤ K2 := by
    dsimp [K2]
    have hlog4 : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
    nlinarith
  have hCnat_nonneg : 0 ≤ Cnat := by
    exact hK1_nonneg.trans (le_max_left K1 K2)
  have hK1_le_Cnat : K1 ≤ Cnat := le_max_left K1 K2
  have hK2_le_Cnat : K2 ≤ Cnat := le_max_right K1 K2
  have hnat_ioc : ∀ n : ℕ, 1 ≤ n ->
      |(∑ q ∈ Finset.Ioc 0 n, ArithmeticFunction.vonMangoldt q / (q : ℝ)) -
        Real.log (n : ℝ)| ≤ Cnat := by
    intro n hn
    set A : ℝ := ∑ q ∈ Finset.Ioc 0 n, ArithmeticFunction.vonMangoldt q / (q : ℝ)
    set B : ℝ := ∑ q ∈ Finset.Ioc 0 n, ArithmeticFunction.vonMangoldt q * ((n / q : ℕ) : ℝ)
    set P : ℝ := ∑ q ∈ Finset.Ioc 0 n, ArithmeticFunction.vonMangoldt q
    have hnpos_nat : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast hnpos_nat
    have hB_eq : B = Real.log (n.factorial : ℝ) := by
      dsimp [B]
      exact (hB n).symm.trans (hsumlog n)
    have hB_le : B ≤ (n : ℝ) * A := by
      simpa [A, B] using hB_le_nA n
    have hnA_le : (n : ℝ) * A ≤ B + P := by
      simpa [A, B, P] using hnA_le_B_psi n
    have hP_le : P ≤ K2 * (n : ℝ) := by
      dsimp [P, K2]
      exact hpsi_le n
    have hA_upper : A - Real.log (n : ℝ) ≤ Cnat := by
      have hmul : (n : ℝ) * A ≤ (n : ℝ) * (Real.log (n : ℝ) + K2) := by
        have hfac := hlogfac_upper n
        rw [hB_eq] at hnA_le
        nlinarith
      have hA_le : A ≤ Real.log (n : ℝ) + K2 := le_of_mul_le_mul_left hmul hnpos
      nlinarith
    have hA_lower : -Cnat ≤ A - Real.log (n : ℝ) := by
      have hmul : (n : ℝ) * (Real.log (n : ℝ) - K1) ≤ (n : ℝ) * A := by
        have hfac := hlogfac_lower n hn
        rw [hB_eq] at hB_le
        dsimp [K1]
        nlinarith
      have hlower : Real.log (n : ℝ) - K1 ≤ A := le_of_mul_le_mul_left hmul hnpos
      nlinarith
    exact abs_le.mpr ⟨hA_lower, hA_upper⟩
  have hIoc_eq_Icc : ∀ n : ℕ, Finset.Ioc 0 n = Finset.Icc 1 n := by
    intro n
    ext q
    simp [Finset.mem_Ioc, Finset.mem_Icc, Nat.succ_le_iff]
  refine ⟨Cnat + Real.log 2, ?_, ?_⟩
  · have hlog2_nonneg : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    nlinarith
  · intro t ht
    have ht0 : 0 ≤ t := by linarith
    let N : ℕ := ⌊t⌋₊
    have hN : 1 ≤ N := by
      dsimp [N]
      exact (Nat.one_le_floor_iff t).mpr ht
    have hpartial := htsum t ht0
    have hnat := hnat_ioc N hN
    have hnat' :
        |(∑ q ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt q / (q : ℝ)) -
          Real.log (N : ℝ)| ≤ Cnat := by
      simpa [hIoc_eq_Icc N] using hnat
    have hNpos_nat : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_one hN
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast hNpos_nat
    have htpos : 0 < t := by linarith
    have hN_le_t : (N : ℝ) ≤ t := by
      dsimp [N]
      exact Nat.floor_le ht0
    have ht_lt_N_add_one : t < (N : ℝ) + 1 := by
      dsimp [N]
      simpa using (Nat.lt_floor_add_one t)
    have ht_le_twoN : t ≤ 2 * (N : ℝ) := by
      have hN_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hlogN_le_logt : Real.log (N : ℝ) ≤ Real.log t := Real.log_le_log hNpos hN_le_t
    have hlogt_le_log2N : Real.log t ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log htpos ht_le_twoN
    have hlog2N : Real.log (2 * (N : ℝ)) = Real.log (2 : ℝ) + Real.log (N : ℝ) := by
      rw [Real.log_mul] <;> positivity
    have hlogdiff : |Real.log (N : ℝ) - Real.log t| ≤ Real.log (2 : ℝ) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hlogN_le_logt), neg_sub]
      rw [hlog2N] at hlogt_le_log2N
      linarith
    rw [hpartial]
    calc
      |(∑ q ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt q / (q : ℝ)) - Real.log t|
          = |((∑ q ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt q / (q : ℝ)) -
                Real.log (N : ℝ)) + (Real.log (N : ℝ) - Real.log t)| := by
            dsimp [N]
            ring_nf
      _ ≤ |(∑ q ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt q / (q : ℝ)) - Real.log (N : ℝ)| +
            |Real.log (N : ℝ) - Real.log t| := abs_add_le _ _
      _ ≤ Cnat + Real.log (2 : ℝ) := add_le_add hnat' hlogdiff

noncomputable def dirichlet_eta_real (s : ℝ) : ℝ :=
  (((1 : ℂ) - (2 : ℂ) ^ ((1 : ℂ) - (s : ℂ))) * riemannZeta (s : ℂ)).re

lemma riemannZeta_pos_of_one_lt {s : ℝ} (hs : 1 < s) :
    0 < riemannZeta (s : ℂ) := by
  rw [← LSeries_one_eq_riemannZeta (s := (s : ℂ)) (by simpa using hs)]
  apply LSeries.positive
  · intro n
    norm_num
  · norm_num
  · rw [LSeries.abscissaOfAbsConv_one]
    exact_mod_cast hs

lemma riemannZeta_re_pos_of_one_lt {s : ℝ} (hs : 1 < s) :
    0 < (riemannZeta (s : ℂ)).re :=
  (Complex.pos_iff.mp (riemannZeta_pos_of_one_lt hs)).1

lemma riemannZeta_im_eq_zero_of_one_lt {s : ℝ} (hs : 1 < s) :
    (riemannZeta (s : ℂ)).im = 0 :=
  (Complex.pos_iff.mp (riemannZeta_pos_of_one_lt hs)).2.symm

lemma dirichlet_eta_positive :
    ∀ s : ℝ, 1 < s -> 0 < dirichlet_eta_real s := by
  intro s hs
  unfold dirichlet_eta_real
  have hpow : (2 : ℂ) ^ ((1 : ℂ) - (s : ℂ)) = (((2 : ℝ) ^ (1 - s) : ℝ) : ℂ) := by
    symm
    simpa using (Complex.ofReal_cpow (x := (2 : ℝ)) (by norm_num) (1 - s))
  have hfactor_pos : 0 < (1 : ℝ) - (2 : ℝ) ^ (1 - s) := by
    have hlt : (2 : ℝ) ^ (1 - s) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    linarith
  have hzeta_pos : 0 < (riemannZeta (s : ℂ)).re := riemannZeta_re_pos_of_one_lt hs
  rw [hpow]
  simpa [Complex.mul_re] using mul_pos hfactor_pos hzeta_pos

lemma dirichlet_eta_mellin_transform :
    ∀ s : ℝ, 1 < s ->
      dirichlet_eta_real s =
        (1 / Real.Gamma s) *
          ∫ x : ℝ in Set.Ioi (0 : ℝ), x ^ (s - 1) / (Real.exp x + 1) := by
  intro s hs
  let S : ℂ := s
  have hgeom :
      ∀ t ∈ Set.Ioi (0 : ℝ),
        HasSum (fun n : ℕ => ((-1 : ℂ) ^ n) * Real.exp (-(n + 1 : ℝ) * t))
          ((1 : ℂ) / (Real.exp t + 1)) := by
    intro t ht
    have htpos : 0 < t := ht
    have hnorm : ‖(-((Real.exp (-t) : ℝ) : ℂ))‖ < 1 := by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, Real.exp_neg]
      bound
    convert
      ((hasSum_geometric_of_norm_lt_one (ξ := -((Real.exp (-t) : ℝ) : ℂ)) hnorm).mul_left
        ((Real.exp (-t) : ℝ) : ℂ)) using 1

    · ext n
      rw [show -((n : ℝ) + 1) * t = -t + (n : ℝ) * (-t) by ring]
      simp only [mul_neg, Complex.ofReal_exp, Complex.ofReal_add, Complex.ofReal_neg,
        Complex.ofReal_mul, Complex.ofReal_natCast, Complex.exp_add]
      rw [show -(↑n * ↑t : ℂ) = ↑n * (-↑t) by ring, Complex.exp_nat_mul]
      ring
    · rw [Real.exp_neg]
      let E : ℂ := ↑(Real.exp t)
      have hE : E ≠ 0 := by
        dsimp [E]
        exact_mod_cast Real.exp_ne_zero t
      have hE1 : E + 1 ≠ 0 := by
        dsimp [E]
        norm_cast
        positivity
      have halg : 1 / (E + 1) = E⁻¹ * (1 - -E⁻¹)⁻¹ := by
        rw [sub_neg_eq_add]
        field_simp [hE, hE1]
      simpa [E] using halg
  have hsum :
      Summable (fun n : ℕ => ‖((-1 : ℂ) ^ n)‖ / ((n + 1 : ℝ)) ^ S.re) := by
    convert (Real.summable_one_div_nat_add_rpow 1 s).2 hs using 1
    ext n
    simp [S, abs_of_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity)]
  have hs0 : 0 < S.re := by
    dsimp [S]
    exact lt_trans zero_lt_one hs
  have hp : ∀ n : ℕ, ((-1 : ℂ) ^ n) = 0 ∨ 0 < (n + 1 : ℝ) := by
    intro n
    right
    positivity
  have hmellin :
      HasSum
        (fun n : ℕ => Complex.Gamma S * ((-1 : ℂ) ^ n) / ((n + 1 : ℝ) : ℂ) ^ S)
        (mellin (fun t : ℝ => (1 : ℂ) / (Real.exp t + 1)) S) := by
    exact hasSum_mellin hp hs0 hgeom hsum
  have hmellin_real :
      mellin (fun t : ℝ => (1 : ℂ) / (Real.exp t + 1)) S =
        ((∫ x : ℝ in Set.Ioi (0 : ℝ), x ^ (s - 1) / (Real.exp x + 1) : ℝ) : ℂ) := by
    rw [mellin]
    simp only [smul_eq_mul]
    rw [← integral_complex_ofReal]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi ?_
    intro x hx
    have hxpos : 0 < x := hx
    have hpow : (x : ℂ) ^ (S - 1) = ((x ^ (s - 1) : ℝ) : ℂ) := by
      dsimp [S]
      symm
      simpa using (Complex.ofReal_cpow (x := x) hxpos.le (s - 1))
    simp [hpow, div_eq_mul_inv]
  have hcomplex :
      mellin (fun t : ℝ => (1 : ℂ) / (Real.exp t + 1)) S =
        Complex.Gamma S * (((1 : ℂ) - (2 : ℂ) ^ ((1 : ℂ) - S)) * riemannZeta S) := by
    have hs1 : 1 < S.re := by
      simpa [S] using hs
    have hf : Summable (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℂ) ^ S)) := by
      simpa using
        (summable_nat_add_iff (f := fun n : ℕ => 1 / ((n : ℂ) ^ S)) 1).2
          (Complex.summable_one_div_nat_cpow.mpr hs1)
    have hzeta_nat : riemannZeta S = ∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) ^ S) := by
      simpa using zeta_eq_tsum_one_div_nat_add_one_cpow (s := S) hs1
    have hg : Summable (fun n : ℕ => ((-1 : ℂ) ^ n) / (((n + 1 : ℕ) : ℂ) ^ S)) := by
      apply Summable.of_norm
      convert hsum using 1
      ext n
      have hbase : (((n + 1 : ℕ) : ℂ)) = ((((n + 1 : ℕ) : ℝ) : ℂ)) := by
        norm_num
      rw [hbase, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (x := ((n + 1 : ℕ) : ℝ))
        (by positivity) S]
      simp [S, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
    have hinj_even : Function.Injective (fun n : ℕ => 2 * n) := by
      exact mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0)
    have hinj_odd : Function.Injective (fun n : ℕ => 2 * n + 1) := by
      intro a b h
      exact hinj_even (Nat.succ.inj h)
    have heven_scaled :
        (∑' n : ℕ, 1 / (((2 * n + 2 : ℕ) : ℂ) ^ S)) =
          (2 : ℂ) ^ (-S) * riemannZeta S := by
      rw [hzeta_nat]
      rw [← tsum_mul_left]
      congr 1
      ext n
      rw [show (2 * n + 2 : ℕ) = 2 * (n + 1) by ring]
      rw [show (((2 * (n + 1) : ℕ) : ℂ) ^ S) =
          (2 : ℂ) ^ S * (((n + 1 : ℕ) : ℂ) ^ S) by
        simpa using (Complex.natCast_mul_natCast_cpow 2 (n + 1) S)]
      rw [Complex.cpow_neg]
      field_simp [Complex.natCast_add_one_cpow_ne_zero 1 S,
        Complex.natCast_add_one_cpow_ne_zero n S]
    have hzeta_split :
        (∑' n : ℕ, 1 / (((2 * n + 1 : ℕ) : ℂ) ^ S)) +
          (∑' n : ℕ, 1 / (((2 * n + 2 : ℕ) : ℂ) ^ S)) = riemannZeta S := by
      rw [hzeta_nat]
      simpa [Nat.add_assoc] using
        (tsum_even_add_odd
          (f := fun k : ℕ => 1 / (((k + 1 : ℕ) : ℂ) ^ S))
          (hf.comp_injective hinj_even) (hf.comp_injective hinj_odd))
    have heta_split :
        (∑' n : ℕ, ((-1 : ℂ) ^ n) / (((n + 1 : ℕ) : ℂ) ^ S)) =
          (∑' n : ℕ, 1 / (((2 * n + 1 : ℕ) : ℂ) ^ S)) -
            (∑' n : ℕ, 1 / (((2 * n + 2 : ℕ) : ℂ) ^ S)) := by
      rw [← tsum_even_add_odd
        (f := fun k : ℕ => ((-1 : ℂ) ^ k) / (((k + 1 : ℕ) : ℂ) ^ S))
        (hg.comp_injective hinj_even) (hg.comp_injective hinj_odd)]
      rw [sub_eq_add_neg, ← tsum_neg]
      congr 1
      · apply tsum_congr
        intro n
        simp [pow_mul]
      · apply tsum_congr
        intro n
        rw [show (2 * n + 1 + 1 : ℕ) = 2 * n + 2 by ring]
        simp [pow_succ, pow_mul, div_eq_mul_inv]
    have htwo : (2 : ℂ) ^ ((1 : ℂ) - S) = 2 * (2 : ℂ) ^ (-S) := by
      rw [show ((1 : ℂ) - S) = 1 + (-S) by ring]
      rw [Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_one]
    have heta_tsum :
        (∑' n : ℕ, ((-1 : ℂ) ^ n) / (((n + 1 : ℕ) : ℂ) ^ S)) =
          ((1 : ℂ) - (2 : ℂ) ^ ((1 : ℂ) - S)) * riemannZeta S := by
      rw [heta_split]
      rw [show (∑' n : ℕ, 1 / (((2 * n + 1 : ℕ) : ℂ) ^ S)) -
          (∑' n : ℕ, 1 / (((2 * n + 2 : ℕ) : ℂ) ^ S)) =
          ((∑' n : ℕ, 1 / (((2 * n + 1 : ℕ) : ℂ) ^ S)) +
            (∑' n : ℕ, 1 / (((2 * n + 2 : ℕ) : ℂ) ^ S))) -
            2 * (∑' n : ℕ, 1 / (((2 * n + 2 : ℕ) : ℂ) ^ S)) by ring]
      rw [hzeta_split, heven_scaled, htwo]
      ring
    rw [← hmellin.tsum_eq]
    rw [← heta_tsum]
    rw [← tsum_mul_left]
    congr 1
    ext n
    simp [div_eq_mul_inv]
    ring
  have hInt :
      (∫ x : ℝ in Set.Ioi (0 : ℝ), x ^ (s - 1) / (Real.exp x + 1)) =
        Real.Gamma s * dirichlet_eta_real s := by
    have hcomplex' :
        ((∫ x : ℝ in Set.Ioi (0 : ℝ), x ^ (s - 1) / (Real.exp x + 1) : ℝ) : ℂ) =
          Complex.Gamma S * (((1 : ℂ) - (2 : ℂ) ^ ((1 : ℂ) - S)) * riemannZeta S) := by
      exact hmellin_real.symm.trans hcomplex
    have hre := congrArg Complex.re hcomplex'
    rw [dirichlet_eta_real]
    simp [S, Complex.Gamma_ofReal, Complex.mul_re] at hre ⊢
    linarith
  have hγ : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos (lt_trans zero_lt_one hs)).ne'
  rw [hInt]
  field_simp [hγ]

lemma gamma_logistic_expectation_eq_mellin_integral :
    ∀ s : ℝ, 1 < s ->
      (∫ x : ℝ, (1 / (1 + Real.exp (-x))) ∂(ProbabilityTheory.gammaMeasure s 1)) =
        (1 / Real.Gamma s) *
          ∫ x : ℝ in Set.Ioi (0 : ℝ), x ^ (s - 1) / (Real.exp x + 1) := by
  intro s hs
  rw [ProbabilityTheory.gammaMeasure, integral_withDensity_eq_integral_toReal_smul]
  · rw [← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_indicator (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with x
    by_cases hx : 0 < x
    · have hnonneg :
          0 ≤ 1 ^ s / Real.Gamma s * x ^ (s - 1) * Real.exp (-(1 * x)) := by
        simpa [ProbabilityTheory.gammaPDFReal, if_pos hx.le] using
          ProbabilityTheory.gammaPDFReal_nonneg (a := s) (r := 1) (by linarith) (by norm_num) x
      have hpdf :
          (ProbabilityTheory.gammaPDF s 1 x).toReal =
            1 ^ s / Real.Gamma s * x ^ (s - 1) * Real.exp (-(1 * x)) := by
        rw [ProbabilityTheory.gammaPDF_of_nonneg hx.le]
        exact ENNReal.toReal_ofReal hnonneg
      have hGamma_ne : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos (by linarith : 0 < s)).ne'
      rw [hpdf]
      simp [Set.mem_Ioi, hx, Real.exp_neg, div_eq_mul_inv]
      field_simp [hGamma_ne, Real.exp_ne_zero]
    · have hxle : x ≤ 0 := le_of_not_gt hx
      rcases lt_or_eq_of_le hxle with hxlt | hxeq
      · have hpdf : ProbabilityTheory.gammaPDF s 1 x = 0 := ProbabilityTheory.gammaPDF_of_neg hxlt
        simp [hpdf, Set.mem_Ioi, hx]
      · subst x
        have hsne : s - 1 ≠ 0 := by linarith
        have hnonneg :
            0 ≤ 1 ^ s / Real.Gamma s * (0 : ℝ) ^ (s - 1) * Real.exp (-(1 * 0)) := by
          simp [Real.zero_rpow hsne]
        have hpdf :
            (ProbabilityTheory.gammaPDF s 1 0).toReal =
              1 ^ s / Real.Gamma s * (0 : ℝ) ^ (s - 1) * Real.exp (-(1 * 0)) := by
          rw [ProbabilityTheory.gammaPDF_of_nonneg le_rfl]
          exact ENNReal.toReal_ofReal hnonneg
        simp [hpdf, Set.mem_Ioi, Real.zero_rpow hsne]
  · change Measurable (fun x : ℝ =>
      ENNReal.ofReal (ProbabilityTheory.gammaPDFReal s 1 x))
    exact ENNReal.measurable_ofReal.comp (ProbabilityTheory.measurable_gammaPDFReal s 1)
  · filter_upwards with x
    simp [ProbabilityTheory.gammaPDF]

lemma dirichlet_eta_gamma_expectation :
    ∀ s : ℝ, 1 < s ->
      dirichlet_eta_real s =
        ∫ x : ℝ, (1 / (1 + Real.exp (-x))) ∂(ProbabilityTheory.gammaMeasure s 1) := by
  intro s hs
  exact (dirichlet_eta_mellin_transform s hs).trans
    (gamma_logistic_expectation_eq_mellin_integral s hs).symm

lemma gamma_logistic_expectation_mono_of_shape_le :
    ∀ ⦃a b : ℝ⦄, 0 < a -> a ≤ b ->
      (∫ x : ℝ, (1 / (1 + Real.exp (-x))) ∂(ProbabilityTheory.gammaMeasure a 1)) ≤
        ∫ x : ℝ, (1 / (1 + Real.exp (-x))) ∂(ProbabilityTheory.gammaMeasure b 1) := by
  intro a b ha hab
  have hb : 0 < b := lt_of_lt_of_le ha hab
  let c : ℝ := b - a
  let K : ℝ := Real.Gamma a / Real.Gamma b
  have hc : 0 ≤ c := by
    dsimp [c]
    linarith
  have hgamma_meas : AEMeasurable (ProbabilityTheory.gammaPDF a 1) MeasureTheory.volume :=
    (ENNReal.measurable_ofReal.comp (ProbabilityTheory.measurable_gammaPDFReal a 1)).aemeasurable
  have hratio_meas :
      AEMeasurable (fun x : ℝ => ENNReal.ofReal (K * (max x 0) ^ c)) MeasureTheory.volume := by
    dsimp [K, c]
    fun_prop
  have htilt :
      ProbabilityTheory.gammaMeasure b 1 =
        (ProbabilityTheory.gammaMeasure a 1).withDensity
          (fun x : ℝ => ENNReal.ofReal (K * (max x 0) ^ c)) := by
    rw [ProbabilityTheory.gammaMeasure, ProbabilityTheory.gammaMeasure]
    rw [← MeasureTheory.withDensity_mul₀ hgamma_meas hratio_meas]
    apply MeasureTheory.withDensity_congr_ae
    have hne_zero : ∀ᵐ x : ℝ ∂MeasureTheory.volume, x ≠ 0 := by
      simp [MeasureTheory.ae_iff, MeasureTheory.measure_singleton]
    filter_upwards [hne_zero] with x hx0
    by_cases hx : 0 < x
    · have hxle : 0 ≤ x := hx.le
      rw [ProbabilityTheory.gammaPDF_of_nonneg hxle]
      rw [Pi.mul_apply, ProbabilityTheory.gammaPDF_of_nonneg hxle]
      dsimp [K, c]
      rw [max_eq_left hxle]
      rw [← ENNReal.ofReal_mul]
      · congr 1
        have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
        have hGb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
        rw [Real.one_rpow, Real.one_rpow]
        field_simp [hGa, hGb]
        rw [← Real.rpow_add hx]
        congr 1
        ring
      · positivity
    · have hxlt : x < 0 := lt_of_le_of_ne (le_of_not_gt hx) hx0
      rw [ProbabilityTheory.gammaPDF_of_neg hxlt]
      rw [Pi.mul_apply, ProbabilityTheory.gammaPDF_of_neg hxlt]
      simp
  by_cases hba : b = a
  · subst b
    exact le_rfl
  have hcpos : 0 < c := by
    refine lt_of_le_of_ne' hc ?_
    intro hc0
    apply hba
    dsimp [c] at hc0
    linarith
  have hKpos : 0 < K := by
    dsimp [K]
    positivity
  let t : ℝ := (1 / K) ^ (c⁻¹)
  have ht_nonneg : 0 ≤ t := by
    dsimp [t]
    positivity
  have ht_cross : K * (max t 0) ^ c = 1 := by
    have ht_eq : max t 0 = t := max_eq_left ht_nonneg
    rw [ht_eq]
    dsimp [t]
    rw [Real.rpow_inv_rpow (by positivity : 0 ≤ 1 / K) hcpos.ne']
    field_simp [hKpos.ne']
  have hpoint :
      ∀ x : ℝ,
        0 ≤ (Real.sigmoid x - Real.sigmoid t) * (K * (max x 0) ^ c - 1) := by
    intro x
    by_cases hxt : x ≤ t
    · have hsig : Real.sigmoid x ≤ Real.sigmoid t := Real.sigmoid_monotone hxt
      have hmax : max x 0 ≤ max t 0 := max_le_max hxt le_rfl
      have hpow : (max x 0) ^ c ≤ (max t 0) ^ c := by
        exact Real.rpow_le_rpow (le_max_right x 0) hmax hc
      have hw : K * (max x 0) ^ c ≤ 1 := by
        calc
          K * (max x 0) ^ c ≤ K * (max t 0) ^ c := by gcongr
          _ = 1 := ht_cross
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hsig) (sub_nonpos.mpr hw)
    · have htx : t ≤ x := le_of_not_ge hxt
      have hsig : Real.sigmoid t ≤ Real.sigmoid x := Real.sigmoid_monotone htx
      have hmax : max t 0 ≤ max x 0 := max_le_max htx le_rfl
      have hpow : (max t 0) ^ c ≤ (max x 0) ^ c := by
        exact Real.rpow_le_rpow (le_max_right t 0) hmax hc
      have hw : 1 ≤ K * (max x 0) ^ c := by
        calc
          1 = K * (max t 0) ^ c := ht_cross.symm
          _ ≤ K * (max x 0) ^ c := by gcongr
      exact mul_nonneg (sub_nonneg.mpr hsig) (sub_nonneg.mpr hw)
  have hdens_real :
      ∀ x : ℝ, (ENNReal.ofReal (K * (max x 0) ^ c)).toReal = K * (max x 0) ^ c := by
    intro x
    rw [ENNReal.toReal_ofReal]
    positivity
  have hmass :
      ∫ x : ℝ, K * (max x 0) ^ c ∂(ProbabilityTheory.gammaMeasure a 1) = 1 := by
    calc
      ∫ x : ℝ, K * (max x 0) ^ c ∂(ProbabilityTheory.gammaMeasure a 1)
          = ∫ x : ℝ,
              (ENNReal.ofReal (K * (max x 0) ^ c)).toReal
                ∂(ProbabilityTheory.gammaMeasure a 1) := by
            simp_rw [hdens_real]
      _ = ∫ x : ℝ, (1 : ℝ) ∂((ProbabilityTheory.gammaMeasure a 1).withDensity
            (fun x : ℝ => ENNReal.ofReal (K * (max x 0) ^ c))) := by
            rw [integral_withDensity_eq_integral_toReal_smul₀ (f_meas := by fun_prop)
              (hf_lt_top := by simp) (fun _ : ℝ => (1 : ℝ))]
            simp
      _ = ∫ x : ℝ, (1 : ℝ) ∂(ProbabilityTheory.gammaMeasure b 1) := by
            rw [← htilt]
      _ = 1 := by
            haveI : MeasureTheory.IsProbabilityMeasure (ProbabilityTheory.gammaMeasure b 1) :=
              ProbabilityTheory.isProbabilityMeasure_gammaMeasure hb (by norm_num)
            simp
  haveI : MeasureTheory.IsProbabilityMeasure (ProbabilityTheory.gammaMeasure a 1) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure ha (by norm_num)
  have hmu_one : ∫ x : ℝ, (1 : ℝ) ∂(ProbabilityTheory.gammaMeasure a 1) = 1 := by
    simp
  have hf_int : MeasureTheory.Integrable Real.sigmoid (ProbabilityTheory.gammaMeasure a 1) :=
    MeasureTheory.Integrable.of_mem_Icc 0 1 (by fun_prop)
      (Filter.Eventually.of_forall fun x => ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩)
  have hlintegral :
      (∫⁻ x, ENNReal.ofReal (K * (max x 0) ^ c) ∂(ProbabilityTheory.gammaMeasure a 1)) ≠
        (⊤ : ENNReal) := by
    haveI : MeasureTheory.IsProbabilityMeasure (ProbabilityTheory.gammaMeasure b 1) :=
      ProbabilityTheory.isProbabilityMeasure_gammaMeasure hb (by norm_num)
    have hfinite : ((ProbabilityTheory.gammaMeasure b 1) Set.univ) < (⊤ : ENNReal) :=
      MeasureTheory.measure_lt_top (ProbabilityTheory.gammaMeasure b 1) Set.univ
    rw [htilt, MeasureTheory.withDensity_apply _ MeasurableSet.univ] at hfinite
    simpa using (ne_of_lt hfinite)
  have hw_int :
      MeasureTheory.Integrable (fun x : ℝ => K * (max x 0) ^ c)
        (ProbabilityTheory.gammaMeasure a 1) := by
    refine (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable ?_ ?_).mp hlintegral
    · fun_prop (disch := positivity)
    · exact Filter.Eventually.of_forall fun x => by positivity
  have hwf_int :
      MeasureTheory.Integrable (fun x : ℝ => K * (max x 0) ^ c * Real.sigmoid x)
        (ProbabilityTheory.gammaMeasure a 1) := by
    refine MeasureTheory.Integrable.mono' hw_int ?_ ?_
    · fun_prop (disch := positivity)
    · exact Filter.Eventually.of_forall fun x => by
        have hw0 : 0 ≤ K * (max x 0) ^ c := by positivity
        have hprod0 : 0 ≤ K * (max x 0) ^ c * Real.sigmoid x :=
          mul_nonneg hw0 (Real.sigmoid_nonneg x)
        rw [Real.norm_of_nonneg hprod0]
        exact mul_le_of_le_one_right hw0 (Real.sigmoid_le_one x)
  have hwt_int :
      MeasureTheory.Integrable (fun x : ℝ => Real.sigmoid t * (K * (max x 0) ^ c))
        (ProbabilityTheory.gammaMeasure a 1) :=
    hw_int.const_mul (Real.sigmoid t)
  have hconst_int :
      MeasureTheory.Integrable (fun _ : ℝ => Real.sigmoid t)
        (ProbabilityTheory.gammaMeasure a 1) := by
    fun_prop
  have hcov_nonneg :
      0 ≤ ∫ x : ℝ,
          (Real.sigmoid x - Real.sigmoid t) * (K * (max x 0) ^ c - 1)
            ∂(ProbabilityTheory.gammaMeasure a 1) := by
    exact MeasureTheory.integral_nonneg
      (μ := ProbabilityTheory.gammaMeasure a 1)
      (f := fun x : ℝ => (Real.sigmoid x - Real.sigmoid t) * (K * (max x 0) ^ c - 1))
      hpoint
  have hcov_eq :
      ∫ x : ℝ, (Real.sigmoid x - Real.sigmoid t) * (K * (max x 0) ^ c - 1)
          ∂(ProbabilityTheory.gammaMeasure a 1)
        = ∫ x : ℝ, K * (max x 0) ^ c * Real.sigmoid x
            ∂(ProbabilityTheory.gammaMeasure a 1)
          - ∫ x : ℝ, Real.sigmoid x ∂(ProbabilityTheory.gammaMeasure a 1) := by
    calc
      ∫ x : ℝ, (Real.sigmoid x - Real.sigmoid t) * (K * (max x 0) ^ c - 1)
          ∂(ProbabilityTheory.gammaMeasure a 1)
          = ∫ x : ℝ,
              (K * (max x 0) ^ c * Real.sigmoid x - Real.sigmoid x) -
                (Real.sigmoid t * (K * (max x 0) ^ c) - Real.sigmoid t)
              ∂(ProbabilityTheory.gammaMeasure a 1) := by
            apply MeasureTheory.integral_congr_ae
            exact Filter.Eventually.of_forall fun x => by ring
      _ = (∫ x : ℝ, K * (max x 0) ^ c * Real.sigmoid x
              ∂(ProbabilityTheory.gammaMeasure a 1) -
            ∫ x : ℝ, Real.sigmoid x ∂(ProbabilityTheory.gammaMeasure a 1)) -
          (∫ x : ℝ, Real.sigmoid t * (K * (max x 0) ^ c)
              ∂(ProbabilityTheory.gammaMeasure a 1) -
            ∫ x : ℝ, Real.sigmoid t ∂(ProbabilityTheory.gammaMeasure a 1)) := by
            rw [MeasureTheory.integral_sub]
            · rw [MeasureTheory.integral_sub hwf_int hf_int]
              rw [MeasureTheory.integral_sub hwt_int hconst_int]
            · exact hwf_int.sub hf_int
            · exact hwt_int.sub hconst_int
      _ = ∫ x : ℝ, K * (max x 0) ^ c * Real.sigmoid x
            ∂(ProbabilityTheory.gammaMeasure a 1) -
          ∫ x : ℝ, Real.sigmoid x ∂(ProbabilityTheory.gammaMeasure a 1) := by
            rw [MeasureTheory.integral_const_mul, hmass]
            simp
  simp only [one_div, ← Real.sigmoid_def]
  rw [htilt]
  rw [integral_withDensity_eq_integral_toReal_smul₀ (f_meas := by fun_prop)
    (hf_lt_top := by simp) Real.sigmoid]
  simp_rw [hdens_real, smul_eq_mul]
  have hdiff_nonneg := hcov_nonneg
  rw [hcov_eq] at hdiff_nonneg
  linarith

lemma dirichlet_eta_monotone :
    MonotoneOn dirichlet_eta_real (Set.Ioi (1 : ℝ)) := by
  intro s hs t ht hst
  rw [dirichlet_eta_gamma_expectation s hs, dirichlet_eta_gamma_expectation t ht]
  exact gamma_logistic_expectation_mono_of_shape_le (lt_trans zero_lt_one hs) hst

lemma dirichlet_eta_log_derivative_nonnegative :
    ∀ s : ℝ, 1 < s -> 0 ≤ deriv dirichlet_eta_real s / dirichlet_eta_real s := by
  intro s hs
  refine div_nonneg ?_ (le_of_lt (dirichlet_eta_positive s hs))
  simpa [derivWithin_of_isOpen isOpen_Ioi (show s ∈ Set.Ioi (1 : ℝ) from hs)] using
    (dirichlet_eta_monotone.derivWithin_nonneg (x := s))

lemma dirichlet_eta_zeta_log_derivative :
    ∀ u : ℝ, 0 < u ->
      deriv dirichlet_eta_real (1 + u) / dirichlet_eta_real (1 + u) =
        ((deriv riemannZeta ((1 + u : ℝ) : ℂ) /
          riemannZeta ((1 + u : ℝ) : ℂ)).re +
        Real.log (2 : ℝ) / (Real.rpow (2 : ℝ) u - 1)) := by
  intro u hu
  have hfactor_deriv :
      deriv (fun z : ℂ => (1 : ℂ) - (2 : ℂ) ^ ((1 : ℂ) - z))
          ((1 + u : ℝ) : ℂ) =
        (2 : ℂ) ^ (-(u : ℂ)) * Complex.log (2 : ℂ) := by
    have hinner :
        HasDerivAt (fun z : ℂ => (1 : ℂ) - z) (-1 : ℂ) ((1 + u : ℝ) : ℂ) := by
      exact (hasDerivAt_id ((1 + u : ℝ) : ℂ)).const_sub (1 : ℂ)
    have hpow :
        HasDerivAt (fun z : ℂ => (2 : ℂ) ^ ((1 : ℂ) - z))
          ((2 : ℂ) ^ ((1 : ℂ) - (((1 + u : ℝ) : ℂ))) *
            Complex.log (2 : ℂ) * (-1 : ℂ)) ((1 + u : ℝ) : ℂ) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        hinner.const_cpow (c := (2 : ℂ)) (Or.inl (by norm_num : (2 : ℂ) ≠ 0))
    have hfactor :
        HasDerivAt (fun z : ℂ => (1 : ℂ) - (2 : ℂ) ^ ((1 : ℂ) - z))
          (-((2 : ℂ) ^ ((1 : ℂ) - (((1 + u : ℝ) : ℂ))) *
            Complex.log (2 : ℂ) * (-1 : ℂ))) ((1 + u : ℝ) : ℂ) := by
      exact hpow.const_sub (1 : ℂ)
    simpa [mul_comm, mul_left_comm, mul_assoc] using hfactor.deriv
  have hfactor_log :
      (logDeriv (fun z : ℂ => (1 : ℂ) - (2 : ℂ) ^ ((1 : ℂ) - z))
          ((1 + u : ℝ) : ℂ)).re =
        Real.log (2 : ℝ) / (Real.rpow (2 : ℝ) u - 1) := by
    have hfactor_deriv_real :
        deriv (fun z : ℂ => (1 : ℂ) - (2 : ℂ) ^ ((1 : ℂ) - z))
            ((1 + u : ℝ) : ℂ) =
          ((Real.rpow (2 : ℝ) (-u) * Real.log (2 : ℝ) : ℝ) : ℂ) := by
      simpa [Complex.ofReal_cpow, mul_comm, mul_left_comm, mul_assoc] using hfactor_deriv
    have hpow_gt_one : 1 < Real.rpow (2 : ℝ) u := by
      exact (Real.one_lt_rpow_iff (by norm_num : 0 ≤ (2 : ℝ))).2
        (Or.inl ⟨by norm_num, hu⟩)
    have hden_ne : Real.rpow (2 : ℝ) u - 1 ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt hpow_gt_one)
    have hfactor_val :
        ((1 : ℂ) - (2 : ℂ) ^ ((1 : ℂ) - (((1 + u : ℝ) : ℂ)))) =
          ((1 - Real.rpow (2 : ℝ) (-u) : ℝ) : ℂ) := by
      simp [Complex.ofReal_cpow]
    rw [logDeriv]
    change (deriv (fun z : ℂ => (1 : ℂ) - (2 : ℂ) ^ ((1 : ℂ) - z))
        ((1 + u : ℝ) : ℂ) /
          ((1 : ℂ) - (2 : ℂ) ^ ((1 : ℂ) - (((1 + u : ℝ) : ℂ))))).re =
      Real.log (2 : ℝ) / (Real.rpow (2 : ℝ) u - 1)
    rw [hfactor_deriv_real, hfactor_val]
    rw [← Complex.ofReal_div]
    norm_cast
    rw [show Real.rpow (2 : ℝ) (-u) = (Real.rpow (2 : ℝ) u)⁻¹ by
      exact Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)) u]
    field_simp [hden_ne]
  have hpow_lt : Real.rpow (2 : ℝ) (-u) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hfactor_ne :
      ((1 : ℂ) - (2 : ℂ) ^ ((1 : ℂ) - (((1 + u : ℝ) : ℂ)))) ≠ 0 := by
    have hpow_ne : (2 : ℂ) ^ (-(u : ℂ)) ≠ 1 := by
      simpa [Complex.ofReal_cpow] using
        (show ((Real.rpow (2 : ℝ) (-u) : ℝ) : ℂ) ≠ 1 by
          exact_mod_cast hpow_lt.ne)
    simpa using sub_ne_zero.mpr (Ne.symm hpow_ne)
  have hz_ne : riemannZeta ((1 + u : ℝ) : ℂ) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)
  have hf_diff :
      DifferentiableAt ℂ (fun z : ℂ => (1 : ℂ) - (2 : ℂ) ^ ((1 : ℂ) - z))
        ((1 + u : ℝ) : ℂ) := by
    fun_prop
  have hz_diff : DifferentiableAt ℂ riemannZeta ((1 + u : ℝ) : ℂ) :=
    differentiableAt_riemannZeta (by norm_num [Complex.ext_iff]; linarith)
  have hprod_log :
      (logDeriv (fun z : ℂ =>
          ((1 : ℂ) - (2 : ℂ) ^ ((1 : ℂ) - z)) * riemannZeta z)
          ((1 + u : ℝ) : ℂ)).re =
        (deriv riemannZeta ((1 + u : ℝ) : ℂ) /
            riemannZeta ((1 + u : ℝ) : ℂ)).re +
          Real.log (2 : ℝ) / (Real.rpow (2 : ℝ) u - 1) := by
    have h := logDeriv_mul
      (f := fun z : ℂ => (1 : ℂ) - (2 : ℂ) ^ ((1 : ℂ) - z))
      (g := riemannZeta) ((1 + u : ℝ) : ℂ) hfactor_ne hz_ne hf_diff hz_diff
    calc
      (logDeriv (fun z : ℂ =>
          ((1 : ℂ) - (2 : ℂ) ^ ((1 : ℂ) - z)) * riemannZeta z)
          ((1 + u : ℝ) : ℂ)).re
          = (logDeriv (fun z : ℂ => (1 : ℂ) - (2 : ℂ) ^ ((1 : ℂ) - z))
              ((1 + u : ℝ) : ℂ) + logDeriv riemannZeta ((1 + u : ℝ) : ℂ)).re := by
            exact congrArg Complex.re h
      _ = Real.log (2 : ℝ) / (Real.rpow (2 : ℝ) u - 1) +
            (logDeriv riemannZeta ((1 + u : ℝ) : ℂ)).re := by
            rw [Complex.add_re]
            rw [hfactor_log]
      _ = Real.log (2 : ℝ) / (Real.rpow (2 : ℝ) u - 1) +
            (deriv riemannZeta ((1 + u : ℝ) : ℂ) /
              riemannZeta ((1 + u : ℝ) : ℂ)).re := by
            simp [logDeriv]
      _ = (deriv riemannZeta ((1 + u : ℝ) : ℂ) /
            riemannZeta ((1 + u : ℝ) : ℂ)).re +
          Real.log (2 : ℝ) / (Real.rpow (2 : ℝ) u - 1) := by
            ring
  have hE_diff :
      DifferentiableAt ℂ (fun z : ℂ =>
        ((1 : ℂ) - (2 : ℂ) ^ ((1 : ℂ) - z)) * riemannZeta z)
        ((1 + u : ℝ) : ℂ) :=
    hf_diff.mul hz_diff
  have hderiv_eta :
      deriv dirichlet_eta_real (1 + u) =
        (deriv (fun z : ℂ =>
          ((1 : ℂ) - (2 : ℂ) ^ ((1 : ℂ) - z)) * riemannZeta z)
          ((1 + u : ℝ) : ℂ)).re := by
    change deriv (fun x : ℝ =>
      ((((1 : ℂ) - (2 : ℂ) ^ ((1 : ℂ) - (x : ℂ))) *
        riemannZeta (x : ℂ)).re)) (1 + u) = _
    exact hE_diff.hasDerivAt.real_of_complex.deriv
  have hfactor_val2 :
      ((1 : ℂ) - (2 : ℂ) ^ ((1 : ℂ) - (((1 + u : ℝ) : ℂ)))) =
        ((1 - Real.rpow (2 : ℝ) (-u) : ℝ) : ℂ) := by
    simp [Complex.ofReal_cpow]
  have hz_im : (riemannZeta ((1 + u : ℝ) : ℂ)).im = 0 := by
    simpa using riemannZeta_im_eq_zero_of_one_lt (by linarith : 1 < 1 + u)
  have hE_im :
      (((1 : ℂ) - (2 : ℂ) ^ ((1 : ℂ) - (((1 + u : ℝ) : ℂ)))) *
        riemannZeta ((1 + u : ℝ) : ℂ)).im = 0 := by
    rw [hfactor_val2]
    have hz_im' : (riemannZeta (1 + (u : ℂ))).im = 0 := by
      simpa [add_comm] using hz_im
    simp [hz_im']
  rw [← hprod_log]
  rw [logDeriv, hderiv_eta]
  unfold dirichlet_eta_real
  let A : ℂ := deriv (fun z : ℂ =>
    ((1 : ℂ) - (2 : ℂ) ^ ((1 : ℂ) - z)) * riemannZeta z) ((1 + u : ℝ) : ℂ)
  let B : ℂ :=
    ((1 : ℂ) - (2 : ℂ) ^ ((1 : ℂ) - (((1 + u : ℝ) : ℂ)))) *
      riemannZeta ((1 + u : ℝ) : ℂ)
  have hB_im : B.im = 0 := by
    simpa [B] using hE_im
  have hB_ne : B ≠ 0 := by
    dsimp [B]
    exact mul_ne_zero hfactor_ne hz_ne
  have hB_re_ne : B.re ≠ 0 := by
    intro hB_re
    apply hB_ne
    exact Complex.ext hB_re hB_im
  change A.re / B.re = (A / B).re
  rw [Complex.div_re]
  simp [hB_im]
  field_simp [Complex.normSq, hB_im, hB_re_ne]
  rw [Complex.normSq_apply, hB_im]
  ring

lemma eta_log_derivative_nonnegative :
    ∀ u : ℝ, 0 < u ->
      0 ≤ ((deriv riemannZeta ((1 + u : ℝ) : ℂ) /
          riemannZeta ((1 + u : ℝ) : ℂ)).re +
        Real.log (2 : ℝ) / (Real.rpow (2 : ℝ) u - 1)) := by
  intro u hu
  rw [← dirichlet_eta_zeta_log_derivative u hu]
  exact dirichlet_eta_log_derivative_nonnegative (1 + u) (by linarith)

lemma zeta_log_derivative_geometric_bound :
    ∀ u : ℝ, 0 < u ->
      ((- deriv riemannZeta ((1 + u : ℝ) : ℂ) /
          riemannZeta ((1 + u : ℝ) : ℂ)).re) ≤
        Real.log (2 : ℝ) / (Real.rpow (2 : ℝ) u - 1) := by
  intro u hu
  have h := eta_log_derivative_nonnegative u hu
  rw [neg_div, Complex.neg_re]
  linarith

lemma mangoldt_dirichlet_series_eq_zeta_log_derivative :
    ∀ u : ℝ, 0 < u ->
      (mangoldt_dirichlet_series u : ℂ) =
        - deriv riemannZeta ((1 + u : ℝ) : ℂ) /
          riemannZeta ((1 + u : ℝ) : ℂ) := by
  intro u hu
  have hs : 1 < (((1 + u : ℝ) : ℂ).re) := by
    simp
    linarith
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
    (s := ((1 + u : ℝ) : ℂ)) hs]
  change (mangoldt_dirichlet_series u : ℂ) =
    LSeries (fun q : ℕ => (ArithmeticFunction.vonMangoldt q : ℂ)) ((1 + u : ℝ) : ℂ)
  rw [mangoldt_dirichlet_series, LSeries, Complex.ofReal_tsum]
  apply tsum_congr
  intro q
  by_cases hq : q = 0
  · subst q
    simp [Real.zero_rpow (by linarith : (1 : ℝ) + u ≠ 0)]
  · rw [LSeries.term_of_ne_zero hq]
    rw [Complex.ofReal_div]
    congr 1
    exact Complex.ofReal_cpow (Nat.cast_nonneg q) (1 + u)

lemma zeta_geometric_bound_le_inv :
    ∀ u : ℝ, 0 < u ->
      Real.log (2 : ℝ) / (Real.rpow (2 : ℝ) u - 1) ≤ 1 / u := by
  intro u hu
  have hpow_gt_one : 1 < Real.rpow (2 : ℝ) u := by
    exact (Real.one_lt_rpow_iff (by norm_num : 0 ≤ (2 : ℝ))).2
      (Or.inl ⟨by norm_num, hu⟩)
  have hden_pos : 0 < Real.rpow (2 : ℝ) u - 1 := by
    linarith
  have hmul : Real.log (2 : ℝ) * u ≤ Real.rpow (2 : ℝ) u - 1 := by
    have h := Real.add_one_le_exp (Real.log (2 : ℝ) * u)
    have h' : Real.log (2 : ℝ) * u + 1 ≤ Real.rpow (2 : ℝ) u := by
      simpa [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) u] using h
    linarith
  rw [div_le_div_iff₀ hden_pos hu]
  simpa [one_mul, mul_comm, mul_left_comm, mul_assoc] using hmul

lemma von_mangoldt_dirichlet_series_upper_bound :
    ∀ u : ℝ, 0 < u -> mangoldt_dirichlet_series u ≤ 1 / u := by
  intro u hu
  have hseries :
      mangoldt_dirichlet_series u =
        ((- deriv riemannZeta ((1 + u : ℝ) : ℂ) /
          riemannZeta ((1 + u : ℝ) : ℂ)).re) := by
    simpa using congrArg Complex.re
      (mangoldt_dirichlet_series_eq_zeta_log_derivative u hu)
  calc
    mangoldt_dirichlet_series u
        = ((- deriv riemannZeta ((1 + u : ℝ) : ℂ) /
          riemannZeta ((1 + u : ℝ) : ℂ)).re) := hseries
    _ ≤ Real.log (2 : ℝ) / (Real.rpow (2 : ℝ) u - 1) :=
      zeta_log_derivative_geometric_bound u hu
    _ ≤ 1 / u := zeta_geometric_bound_le_inv u hu

lemma mangoldt_tail_range_eq_ico (m N : ℕ) (y : ℝ) :
    (∑ q ∈ Finset.range N,
      if y ≤ (q : ℝ) then mangoldt_tail_term m q else 0) =
      ∑ q ∈ Finset.Ico ⌈y⌉₊ N, mangoldt_tail_term m q := by
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext q
    simp [Nat.ceil_le, and_comm]
  · intro q hq
    rfl

lemma mangoldt_reciprocal_partial_sum_nat (n : ℕ) :
    mangoldt_reciprocal_partial_sum (n : ℝ) =
      ∑ q ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt q / (q : ℝ) := by
  rw [mangoldt_reciprocal_partial_sum]
  calc
    (∑' q : ℕ,
        if 1 ≤ q ∧ (q : ℝ) ≤ (n : ℝ) then
          ArithmeticFunction.vonMangoldt q / (q : ℝ)
        else 0) =
        ∑ q ∈ Finset.Icc 1 n,
          if 1 ≤ q ∧ (q : ℝ) ≤ (n : ℝ) then
            ArithmeticFunction.vonMangoldt q / (q : ℝ)
          else 0 := by
      refine tsum_eq_sum (L := SummationFilter.unconditional ℕ)
        (s := Finset.Icc 1 n)
        (f := fun q : ℕ =>
          if 1 ≤ q ∧ (q : ℝ) ≤ (n : ℝ) then
            ArithmeticFunction.vonMangoldt q / (q : ℝ)
          else 0) ?_
      intro q hq
      by_cases hcond : 1 ≤ q ∧ (q : ℝ) ≤ (n : ℝ)
      · exfalso
        exact hq (Finset.mem_Icc.mpr ⟨hcond.1, Nat.cast_le.mp hcond.2⟩)
      · exact if_neg hcond
    _ = ∑ q ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt q / (q : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro q hq
      rcases Finset.mem_Icc.mp hq with ⟨hq1, hqn⟩
      have hqr : (q : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hqn
      simp [hq1, hqr]

lemma real_sub_div_square_le_inv_sub_inv {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) / b ^ 2 ≤ 1 / a - 1 / b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  field_simp [ha.ne', hb.ne']
  nlinarith

lemma mangoldt_log_increment_pointwise_le (m r : ℕ) (hm : 1 ≤ m) (hr : 2 ≤ r) :
    (Real.log ((r + 1 : ℕ) : ℝ) - Real.log (r : ℝ)) /
        (Real.log (((m * (r + 1) : ℕ) : ℝ))) ^ 2 ≤
      1 / Real.log (((m * r : ℕ) : ℝ)) -
        1 / Real.log (((m * (r + 1) : ℕ) : ℝ)) := by
  have hmr_two : 2 ≤ m * r := by
    exact Nat.mul_le_mul hm hr
  have hmr_pos_log : 0 < Real.log (((m * r : ℕ) : ℝ)) := by
    apply Real.log_pos
    exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hmr_two)
  have hmr_le : (m * r : ℕ) ≤ m * (r + 1) := by
    exact Nat.mul_le_mul_left m (Nat.le_succ r)
  have hlog_le : Real.log (((m * r : ℕ) : ℝ)) ≤
      Real.log (((m * (r + 1) : ℕ) : ℝ)) := by
    apply Real.log_le_log
    · exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hmr_two)
    · exact_mod_cast hmr_le
  have hm_pos : 0 < (m : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hr_pos : 0 < (r : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hr)
  have hr_succ_pos : 0 < ((r + 1 : ℕ) : ℝ) := by positivity
  have hlogdiff :
      Real.log (((m * (r + 1) : ℕ) : ℝ)) - Real.log (((m * r : ℕ) : ℝ)) =
        Real.log ((r + 1 : ℕ) : ℝ) - Real.log (r : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul]
    rw [Real.log_mul hm_pos.ne' hr_succ_pos.ne', Real.log_mul hm_pos.ne' hr_pos.ne']
    ring
  have hcore := real_sub_div_square_le_inv_sub_inv hmr_pos_log hlog_le
  rw [hlogdiff] at hcore
  simpa [Nat.cast_mul] using hcore

lemma log_increment_sum_ico_two (r : ℕ) (hr : 1 ≤ r) :
    (∑ q ∈ Finset.Ico 2 (r + 1),
      (Real.log (q : ℝ) - Real.log ((q - 1 : ℕ) : ℝ))) = Real.log (r : ℝ) := by
  rw [show (2 : ℕ) = 1 + 1 by rfl]
  rw [← Finset.sum_Ico_add
    (f := fun q : ℕ => Real.log (q : ℝ) - Real.log ((q - 1 : ℕ) : ℝ))
    (a := 1) (b := r) (c := 1)]
  have hsum := Finset.sum_Ico_sub (m := 1) (n := r)
    (f := fun i : ℕ => Real.log (i : ℝ)) hr
  simpa [Nat.add_comm, Nat.add_assoc, Nat.sub_add_cancel, Real.log_one] using hsum

lemma mangoldt_reciprocal_sum_ico_two (r : ℕ) (hr : 1 ≤ r) :
    (∑ q ∈ Finset.Ico 2 (r + 1), ArithmeticFunction.vonMangoldt q / (q : ℝ)) =
      mangoldt_reciprocal_partial_sum (r : ℝ) := by
  rw [mangoldt_reciprocal_partial_sum_nat]
  have hI : Finset.Ico 2 (r + 1) = Finset.Ioc 1 r := by
    simpa [Nat.succ_eq_add_one] using (Finset.Ico_succ_succ_eq_Ioc (1 : ℕ) r)
  rw [hI]
  rw [Finset.Icc_eq_cons_Ioc hr]
  simp

lemma mangoldt_mertens_error_partial_bound (D : ℝ) (hD_nonneg : 0 ≤ D)
    (hD : ∀ t : ℝ, 1 ≤ t ->
      |mangoldt_reciprocal_partial_sum t - Real.log t| ≤ D)
    (n k : ℕ) (hn : 2 ≤ n) :
    |∑ q ∈ Finset.Ico n k,
      (ArithmeticFunction.vonMangoldt q / (q : ℝ) -
        (Real.log (q : ℝ) - Real.log ((q - 1 : ℕ) : ℝ)))| ≤ 2 * D := by
  let e : ℕ → ℝ := fun q =>
    ArithmeticFunction.vonMangoldt q / (q : ℝ) -
      (Real.log (q : ℝ) - Real.log ((q - 1 : ℕ) : ℝ))
  have hendpoint : ∀ r : ℕ, 1 ≤ r -> |∑ q ∈ Finset.Ico 2 (r + 1), e q| ≤ D := by
    intro r hr
    have hrec := mangoldt_reciprocal_sum_ico_two r hr
    have hlog := log_increment_sum_ico_two r hr
    have hsum : (∑ q ∈ Finset.Ico 2 (r + 1), e q) =
        mangoldt_reciprocal_partial_sum (r : ℝ) - Real.log (r : ℝ) := by
      dsimp [e]
      rw [Finset.sum_sub_distrib]
      rw [hrec, hlog]
    rw [hsum]
    exact hD (r : ℝ) (by exact_mod_cast hr)
  by_cases hkn : k ≤ n
  · rw [Finset.Ico_eq_empty_of_le hkn]
    simp
    nlinarith
  · have hnk : n < k := not_le.mp hkn
    have hk_pred_one : 1 ≤ k - 1 := by omega
    have hn_pred_one : 1 ≤ n - 1 := by omega
    have hk_sum := hendpoint (k - 1) hk_pred_one
    have hn_sum := hendpoint (n - 1) hn_pred_one
    have hk_sum' : |∑ q ∈ Finset.Ico 2 k, e q| ≤ D := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using hk_sum
    have hn_sum' : |∑ q ∈ Finset.Ico 2 n, e q| ≤ D := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hn_sum
    have hconsec := Finset.sum_Ico_consecutive (f := e) (m := 2) (n := n) (k := k) hn hnk.le
    have hinterval : (∑ q ∈ Finset.Ico n k, e q) =
        (∑ q ∈ Finset.Ico 2 k, e q) - (∑ q ∈ Finset.Ico 2 n, e q) := by
      linarith
    rw [show (∑ q ∈ Finset.Ico n k,
      (ArithmeticFunction.vonMangoldt q / (q : ℝ) -
        (Real.log (q : ℝ) - Real.log ((q - 1 : ℕ) : ℝ)))) =
        ∑ q ∈ Finset.Ico n k, e q by rfl]
    rw [hinterval]
    calc
      |(∑ q ∈ Finset.Ico 2 k, e q) - (∑ q ∈ Finset.Ico 2 n, e q)| ≤
          |∑ q ∈ Finset.Ico 2 k, e q| + |∑ q ∈ Finset.Ico 2 n, e q| := by
        simpa [sub_eq_add_neg] using
          abs_add_le (∑ q ∈ Finset.Ico 2 k, e q) (-(∑ q ∈ Finset.Ico 2 n, e q))
      _ ≤ D + D := by linarith
      _ = 2 * D := by ring

lemma mangoldt_mertens_error_weighted_bound (D : ℝ) (hD_nonneg : 0 ≤ D)
    (hD : ∀ t : ℝ, 1 ≤ t ->
      |mangoldt_reciprocal_partial_sum t - Real.log t| ≤ D)
    (m N : ℕ) (hm : 1 ≤ m) (y : ℝ) (hy : 2 ≤ y) :
    (∑ q ∈ Finset.Ico ⌈y⌉₊ N,
      (ArithmeticFunction.vonMangoldt q / (q : ℝ) -
        (Real.log (q : ℝ) - Real.log ((q - 1 : ℕ) : ℝ))) /
          (Real.log (((m * q : ℕ) : ℝ))) ^ 2) ≤
      4 * D / (Real.log ((m : ℝ) * y)) ^ 2 := by
  let n : ℕ := ⌈y⌉₊
  let e : ℕ → ℝ := fun q =>
    ArithmeticFunction.vonMangoldt q / (q : ℝ) -
      (Real.log (q : ℝ) - Real.log ((q - 1 : ℕ) : ℝ))
  let w : ℕ → ℝ := fun q => 1 / (Real.log (((m * q : ℕ) : ℝ))) ^ 2
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast hm
  have hy_nonneg : 0 ≤ y := by linarith
  have hmy_two : (2 : ℝ) ≤ (m : ℝ) * y := by
    calc
      (2 : ℝ) ≤ 1 * y := by simpa using hy
      _ ≤ (m : ℝ) * y := by
        exact mul_le_mul_of_nonneg_right hm_real hy_nonneg
  have hLpos : 0 < Real.log ((m : ℝ) * y) := by
    exact Real.log_pos (by linarith)
  have hyn : y ≤ (n : ℝ) := by
    simpa [n] using Nat.le_ceil y
  have hn : 2 ≤ n := by
    have h2n : (2 : ℝ) ≤ (n : ℝ) := hy.trans hyn
    exact_mod_cast h2n
  rw [show ⌈y⌉₊ = n by rfl]
  by_cases hN : n < N
  · let g : ℕ → ℝ := fun q => if n ≤ q then e q else 0
    have hG_eq : ∀ k : ℕ, (∑ q ∈ Finset.range k, g q) = ∑ q ∈ Finset.Ico n k, e q := by
      intro k
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      · ext q
        simp [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, and_comm]
      · intro q hq
        simp
    have hG_bound : ∀ k : ℕ, |∑ q ∈ Finset.range k, g q| ≤ 2 * D := by
      intro k
      rw [hG_eq k]
      exact mangoldt_mertens_error_partial_bound D hD_nonneg hD n k hn
    have htarget :
        (∑ q ∈ Finset.Ico n N,
          (ArithmeticFunction.vonMangoldt q / (q : ℝ) -
            (Real.log (q : ℝ) - Real.log ((q - 1 : ℕ) : ℝ))) /
              (Real.log (((m * q : ℕ) : ℝ))) ^ 2) =
          ∑ q ∈ Finset.range N, w q * g q := by
      symm
      dsimp [g]
      simp_rw [mul_ite, mul_zero]
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      · ext q
        simp [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, and_comm]
      · intro q hq
        dsimp [w, e]
        ring
    rw [htarget]
    have hbp := Finset.sum_range_by_parts (f := w) (g := g) (n := N)
    have hbp' : ∑ i ∈ Finset.range N, w i * g i =
        w (N - 1) * (∑ i ∈ Finset.range N, g i) -
          ∑ i ∈ Finset.range (N - 1),
            (w (i + 1) - w i) * (∑ j ∈ Finset.range (i + 1), g j) := by
      simpa only [smul_eq_mul] using hbp
    rw [hbp']
    have hLsq_pos : 0 < (Real.log ((m : ℝ) * y)) ^ 2 := sq_pos_of_pos hLpos
    have htwoD_nonneg : 0 ≤ 2 * D := by positivity
    have hfourD_nonneg : 0 ≤ 4 * D := by positivity
    have hN_pred_ge : n ≤ N - 1 := Nat.le_pred_of_lt hN
    have hN_pred_two : 2 ≤ N - 1 := hn.trans hN_pred_ge
    have hw_le_L : ∀ q : ℕ, n ≤ q -> w q ≤ 1 / (Real.log ((m : ℝ) * y)) ^ 2 := by
      intro q hnq
      have hq_real : y ≤ (q : ℝ) := hyn.trans (by exact_mod_cast hnq)
      have harg : (m : ℝ) * y ≤ (((m * q : ℕ) : ℝ)) := by
        rw [Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left hq_real (by positivity)
      have hlog : Real.log ((m : ℝ) * y) ≤ Real.log (((m * q : ℕ) : ℝ)) :=
        Real.log_le_log (by linarith) harg
      dsimp [w]
      gcongr
    have hw_nonneg : ∀ q : ℕ, n ≤ q -> 0 ≤ w q := by
      intro q hnq
      dsimp [w]
      positivity
    have hboundary : w (N - 1) * (∑ i ∈ Finset.range N, g i) ≤
        2 * D / (Real.log ((m : ℝ) * y)) ^ 2 := by
      have hG_le : (∑ i ∈ Finset.range N, g i) ≤ 2 * D :=
        (le_abs_self _).trans (hG_bound N)
      have hwN_nonneg : 0 ≤ w (N - 1) := hw_nonneg (N - 1) hN_pred_ge
      have hwN_le := hw_le_L (N - 1) hN_pred_ge
      calc
        w (N - 1) * (∑ i ∈ Finset.range N, g i) ≤ w (N - 1) * (2 * D) := by
          exact mul_le_mul_of_nonneg_left hG_le hwN_nonneg
        _ ≤ (1 / (Real.log ((m : ℝ) * y)) ^ 2) * (2 * D) := by
          exact mul_le_mul_of_nonneg_right hwN_le htwoD_nonneg
        _ = 2 * D / (Real.log ((m : ℝ) * y)) ^ 2 := by ring
    have hvar_point : ∀ i ∈ Finset.range (N - 1),
        -((w (i + 1) - w i) * (∑ j ∈ Finset.range (i + 1), g j)) ≤
          2 * D * (if n ≤ i then w i - w (i + 1) else 0) := by
      intro i hi
      by_cases hni : n ≤ i
      · have hi_tail : n ≤ i + 1 := hni.trans (Nat.le_succ i)
        have hG_le : (∑ j ∈ Finset.range (i + 1), g j) ≤ 2 * D :=
          (le_abs_self _).trans (hG_bound (i + 1))
        have hw_mono : w (i + 1) ≤ w i := by
          have harg : (((m * i : ℕ) : ℝ)) ≤ (((m * (i + 1) : ℕ) : ℝ)) := by
            exact_mod_cast Nat.mul_le_mul_left m (Nat.le_succ i)
          have hi_two : 2 ≤ i := hn.trans hni
          have hlog_pos_i : 0 < Real.log (((m * i : ℕ) : ℝ)) := by
            have htwo : 2 ≤ m * i := Nat.mul_le_mul hm hi_two
            apply Real.log_pos
            exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two htwo)
          have hlog_le : Real.log (((m * i : ℕ) : ℝ)) ≤
              Real.log (((m * (i + 1) : ℕ) : ℝ)) :=
            Real.log_le_log
              (by
                exact_mod_cast
                  (lt_of_lt_of_le Nat.zero_lt_two (Nat.mul_le_mul hm hi_two)))
              harg
          dsimp [w]
          gcongr
        have hdiff_nonneg : 0 ≤ w i - w (i + 1) := sub_nonneg.mpr hw_mono
        calc
          -((w (i + 1) - w i) * (∑ j ∈ Finset.range (i + 1), g j)) =
              (w i - w (i + 1)) * (∑ j ∈ Finset.range (i + 1), g j) := by ring
          _ ≤ (w i - w (i + 1)) * (2 * D) := by
            exact mul_le_mul_of_nonneg_left hG_le hdiff_nonneg
          _ = 2 * D * (if n ≤ i then w i - w (i + 1) else 0) := by simp [hni, mul_comm, mul_assoc]
      · have hG_zero : (∑ j ∈ Finset.range (i + 1), g j) = 0 := by
          rw [hG_eq (i + 1)]
          rw [Finset.Ico_eq_empty_of_le]
          · simp
          · omega
        simp [hni, hG_zero]
    have hvariation :
        -∑ i ∈ Finset.range (N - 1),
          (w (i + 1) - w i) * (∑ j ∈ Finset.range (i + 1), g j) ≤
          2 * D / (Real.log ((m : ℝ) * y)) ^ 2 := by
      calc
        -∑ i ∈ Finset.range (N - 1),
          (w (i + 1) - w i) * (∑ j ∈ Finset.range (i + 1), g j) =
            ∑ i ∈ Finset.range (N - 1),
              -((w (i + 1) - w i) * (∑ j ∈ Finset.range (i + 1), g j)) := by
          rw [Finset.sum_neg_distrib]
        _ ≤ ∑ i ∈ Finset.range (N - 1),
              2 * D * (if n ≤ i then w i - w (i + 1) else 0) := by
          exact Finset.sum_le_sum hvar_point
        _ = 2 * D * (∑ i ∈ Finset.Ico n (N - 1), (w i - w (i + 1))) := by
          rw [← Finset.mul_sum]
          congr 1
          rw [← Finset.sum_filter]
          apply Finset.sum_congr
          · ext i
            simp [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, and_comm]
          · intro i hi
            simp
        _ = 2 * D * (w n - w (N - 1)) := by
          have hsum := Finset.sum_Ico_sub (m := n) (n := N - 1) (f := w) hN_pred_ge
          have hsum' : (∑ i ∈ Finset.Ico n (N - 1), (w i - w (i + 1))) = w n - w (N - 1) := by
            calc
              (∑ i ∈ Finset.Ico n (N - 1), (w i - w (i + 1))) =
                  - (∑ i ∈ Finset.Ico n (N - 1), (w (i + 1) - w i)) := by
                rw [← Finset.sum_neg_distrib]
                apply Finset.sum_congr rfl
                intro i hi
                ring
              _ = -(w (N - 1) - w n) := by rw [hsum]
              _ = w n - w (N - 1) := by ring
          rw [hsum']
        _ ≤ 2 * D * w n := by
          have hwN_nonneg : 0 ≤ w (N - 1) := hw_nonneg (N - 1) hN_pred_ge
          nlinarith [htwoD_nonneg]
        _ ≤ 2 * D / (Real.log ((m : ℝ) * y)) ^ 2 := by
          have hwn_le := hw_le_L n le_rfl
          calc
            2 * D * w n ≤ 2 * D * (1 / (Real.log ((m : ℝ) * y)) ^ 2) := by
              exact mul_le_mul_of_nonneg_left hwn_le htwoD_nonneg
            _ = 2 * D / (Real.log ((m : ℝ) * y)) ^ 2 := by ring
    calc
      w (N - 1) * (∑ i ∈ Finset.range N, g i) -
          ∑ i ∈ Finset.range (N - 1),
            (w (i + 1) - w i) * (∑ j ∈ Finset.range (i + 1), g j) ≤
          2 * D / (Real.log ((m : ℝ) * y)) ^ 2 +
            2 * D / (Real.log ((m : ℝ) * y)) ^ 2 := by
        linarith
      _ = 4 * D / (Real.log ((m : ℝ) * y)) ^ 2 := by ring
  · rw [Finset.Ico_eq_empty_of_le (not_lt.mp hN)]
    simp only [Nat.cast_mul, Finset.sum_empty, ge_iff_le]
    positivity

lemma mangoldt_log_increment_weighted_bound (m N : ℕ) (hm : 1 ≤ m) (y : ℝ)
    (hy : 2 ≤ y) :
    (∑ q ∈ Finset.Ico ⌈y⌉₊ N,
      (Real.log (q : ℝ) - Real.log ((q - 1 : ℕ) : ℝ)) /
        (Real.log (((m * q : ℕ) : ℝ))) ^ 2) ≤
      1 / Real.log ((m : ℝ) * y) +
        Real.log 2 / (Real.log ((m : ℝ) * y)) ^ 2 := by
  let n : ℕ := ⌈y⌉₊
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast hm
  have hy_nonneg : 0 ≤ y := by linarith
  have hmy_two : (2 : ℝ) ≤ (m : ℝ) * y := by
    calc
      (2 : ℝ) ≤ 1 * y := by simpa using hy
      _ ≤ (m : ℝ) * y := by
        exact mul_le_mul_of_nonneg_right hm_real hy_nonneg
  have hLpos : 0 < Real.log ((m : ℝ) * y) := by
    exact Real.log_pos (by linarith)
  have hyn : y ≤ (n : ℝ) := by
    simpa [n] using Nat.le_ceil y
  have hn : 2 ≤ n := by
    have h2n : (2 : ℝ) ≤ (n : ℝ) := hy.trans hyn
    exact_mod_cast h2n
  by_cases hN : n < N
  · rw [show ⌈y⌉₊ = n by rfl]
    rw [← Finset.add_sum_Ioo_eq_sum_Ico
      (f := fun q : ℕ =>
        (Real.log (q : ℝ) - Real.log ((q - 1 : ℕ) : ℝ)) /
          (Real.log (((m * q : ℕ) : ℝ))) ^ 2) hN]
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hn
    have hnum : Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ) ≤ Real.log 2 := by
      have hnpos : 0 < n := by omega
      have hn1pos : 0 < n - 1 := by omega
      have hn_ne : (n : ℝ) ≠ 0 := by
        exact_mod_cast (ne_of_gt hnpos)
      have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (ne_of_gt hn1pos)
      rw [← Real.log_div hn_ne hn1_ne]
      apply Real.log_le_log
      · positivity
      · field_simp [hn1_ne]
        rw [Nat.cast_sub (by omega : 1 ≤ n)] at *
        norm_num at *
        nlinarith
    have hlog_mn : Real.log ((m : ℝ) * y) ≤ Real.log (((m * n : ℕ) : ℝ)) := by
      have hm_nonneg : 0 ≤ (m : ℝ) := by positivity
      have harg : (m : ℝ) * y ≤ (((m * n : ℕ) : ℝ)) := by
        rw [Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left hyn hm_nonneg
      exact Real.log_le_log (by linarith) harg
    have hlog_mn_pos : 0 < Real.log (((m * n : ℕ) : ℝ)) := hLpos.trans_le hlog_mn
    have hfirst :
        (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) /
            (Real.log (((m * n : ℕ) : ℝ))) ^ 2 ≤
          Real.log 2 / (Real.log ((m : ℝ) * y)) ^ 2 := by
      have hstep₁ :
          (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) /
              (Real.log (((m * n : ℕ) : ℝ))) ^ 2 ≤
            Real.log 2 / (Real.log (((m * n : ℕ) : ℝ))) ^ 2 := by
        gcongr
      have hstep₂ :
          Real.log 2 / (Real.log (((m * n : ℕ) : ℝ))) ^ 2 ≤
            Real.log 2 / (Real.log ((m : ℝ) * y)) ^ 2 := by
        gcongr
      exact hstep₁.trans hstep₂
    let F : ℕ → ℝ := fun r => 1 / Real.log (((m * r : ℕ) : ℝ))
    have htel :
        (∑ x ∈ Finset.Ioo n N, (F (x - 1) - F x)) = F n - F (N - 1) := by
      rw [← Finset.Ico_succ_left_eq_Ioo]
      rw [show Order.succ n = n + 1 by rfl]
      rw [show N = N - 1 + 1 by omega]
      rw [← Finset.sum_Ico_add
        (f := fun x : ℕ => F (x - 1) - F x) (a := n) (b := N - 1) (c := 1)]
      have hsum := Finset.sum_Ico_sub (m := n) (n := N - 1) (f := F)
        (Nat.le_pred_of_lt hN)
      have hsum' :
          (∑ i ∈ Finset.Ico n (N - 1), (F i - F (i + 1))) = F n - F (N - 1) := by
        calc
          (∑ i ∈ Finset.Ico n (N - 1), (F i - F (i + 1))) =
              - (∑ i ∈ Finset.Ico n (N - 1), (F (i + 1) - F i)) := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro i hi
            ring
          _ = -(F (N - 1) - F n) := by rw [hsum]
          _ = F n - F (N - 1) := by ring
      simpa [Nat.add_comm, Nat.add_assoc, Nat.sub_add_cancel] using hsum'
    have htail_point : ∀ x ∈ Finset.Ioo n N,
        (Real.log (x : ℝ) - Real.log ((x - 1 : ℕ) : ℝ)) /
            (Real.log (((m * x : ℕ) : ℝ))) ^ 2 ≤ F (x - 1) - F x := by
      intro x hx
      have hx_left : n < x := (Finset.mem_Ioo.mp hx).1
      have hx_pred_ge : 2 ≤ x - 1 := by omega
      have hx_one_le : 1 ≤ x := by omega
      have h := mangoldt_log_increment_pointwise_le m (x - 1) hm hx_pred_ge
      dsimp [F]
      simpa [Nat.sub_add_cancel hx_one_le] using h
    have htail_le :
        (∑ x ∈ Finset.Ioo n N,
          (Real.log (x : ℝ) - Real.log ((x - 1 : ℕ) : ℝ)) /
            (Real.log (((m * x : ℕ) : ℝ))) ^ 2) ≤ F n - F (N - 1) := by
      calc
        (∑ x ∈ Finset.Ioo n N,
          (Real.log (x : ℝ) - Real.log ((x - 1 : ℕ) : ℝ)) /
            (Real.log (((m * x : ℕ) : ℝ))) ^ 2) ≤
            ∑ x ∈ Finset.Ioo n N, (F (x - 1) - F x) := by
          exact Finset.sum_le_sum htail_point
        _ = F n - F (N - 1) := htel
    have hN_pred_ge : n ≤ N - 1 := Nat.le_pred_of_lt hN
    have hN_pred_two : 2 ≤ N - 1 := hn.trans hN_pred_ge
    have hlog_N_pred_pos : 0 < Real.log (((m * (N - 1) : ℕ) : ℝ)) := by
      have htwo : 2 ≤ m * (N - 1) := Nat.mul_le_mul hm hN_pred_two
      apply Real.log_pos
      exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two htwo)
    have hF_N_nonneg : 0 ≤ F (N - 1) := by
      dsimp [F]
      positivity
    have htail :
        (∑ x ∈ Finset.Ioo n N,
          (Real.log (x : ℝ) - Real.log ((x - 1 : ℕ) : ℝ)) /
            (Real.log (((m * x : ℕ) : ℝ))) ^ 2) ≤
          1 / Real.log ((m : ℝ) * y) := by
      have hFn : F n ≤ 1 / Real.log ((m : ℝ) * y) := by
        dsimp [F]
        gcongr
      linarith
    linarith
  · rw [show ⌈y⌉₊ = n by rfl]
    rw [Finset.Ico_eq_empty_of_le (not_lt.mp hN)]
    simp only [Nat.cast_mul, Finset.sum_empty, one_div, ge_iff_le]
    positivity

lemma mangoldt_tail_range_sum_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m -> ∀ y : ℝ, 2 ≤ y -> ∀ N : ℕ,
      (∑ q ∈ Finset.range N,
        if y ≤ (q : ℝ) then mangoldt_tail_term m q else 0) ≤
        1 / Real.log ((m : ℝ) * y) + C / (Real.log ((m : ℝ) * y)) ^ 2 := by
  obtain ⟨D, hD_nonneg, hD⟩ := mertens_von_mangoldt_reciprocal
  refine ⟨Real.log 2 + 4 * D, by positivity, ?_⟩
  intro m hm y hy N
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast hm
  have hy_nonneg : 0 ≤ y := by linarith
  have hmy_two : (2 : ℝ) ≤ (m : ℝ) * y := by
    calc
      (2 : ℝ) ≤ 1 * y := by simpa using hy
      _ ≤ (m : ℝ) * y := by
        exact mul_le_mul_of_nonneg_right hm_real hy_nonneg
  have hLpos : 0 < Real.log ((m : ℝ) * y) := by
    exact Real.log_pos (by linarith)
  rw [mangoldt_tail_range_eq_ico]
  let n : ℕ := ⌈y⌉₊
  have hn : 2 ≤ n := by
    have hyn : y ≤ (n : ℝ) := by
      simpa [n] using Nat.le_ceil y
    have h2n : (2 : ℝ) ≤ (n : ℝ) := hy.trans hyn
    exact_mod_cast h2n
  have hsplit :
      (∑ q ∈ Finset.Ico ⌈y⌉₊ N, mangoldt_tail_term m q) =
        (∑ q ∈ Finset.Ico ⌈y⌉₊ N,
          (Real.log (q : ℝ) - Real.log ((q - 1 : ℕ) : ℝ)) /
            (Real.log (((m * q : ℕ) : ℝ))) ^ 2) +
        (∑ q ∈ Finset.Ico ⌈y⌉₊ N,
          (ArithmeticFunction.vonMangoldt q / (q : ℝ) -
            (Real.log (q : ℝ) - Real.log ((q - 1 : ℕ) : ℝ))) /
              (Real.log (((m * q : ℕ) : ℝ))) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    rw [mangoldt_tail_term]
    ring
  have hmain := mangoldt_log_increment_weighted_bound m N hm y hy
  have herror := mangoldt_mertens_error_weighted_bound D hD_nonneg hD m N hm y hy
  rw [hsplit]
  calc
    (∑ q ∈ Finset.Ico ⌈y⌉₊ N,
        (Real.log (q : ℝ) - Real.log ((q - 1 : ℕ) : ℝ)) /
          (Real.log (((m * q : ℕ) : ℝ))) ^ 2) +
      (∑ q ∈ Finset.Ico ⌈y⌉₊ N,
        (ArithmeticFunction.vonMangoldt q / (q : ℝ) -
          (Real.log (q : ℝ) - Real.log ((q - 1 : ℕ) : ℝ))) /
            (Real.log (((m * q : ℕ) : ℝ))) ^ 2) ≤
        (1 / Real.log ((m : ℝ) * y) +
          Real.log 2 / (Real.log ((m : ℝ) * y)) ^ 2) +
          4 * D / (Real.log ((m : ℝ) * y)) ^ 2 := by
      exact add_le_add hmain herror
    _ = 1 / Real.log ((m : ℝ) * y) +
        (Real.log 2 + 4 * D) / (Real.log ((m : ℝ) * y)) ^ 2 := by
      ring

lemma mangoldt_tail_upper_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m -> ∀ y : ℝ, 2 ≤ y ->
      Summable (fun q : ℕ => if y ≤ (q : ℝ) then mangoldt_tail_term m q else 0) ∧
        mangoldt_tail_sum m y ≤
          1 / Real.log ((m : ℝ) * y) + C / (Real.log ((m : ℝ) * y)) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := mangoldt_tail_range_sum_bound
  refine ⟨C, hC, ?_⟩
  intro m hm y hy
  have hnonneg : ∀ q : ℕ, 0 ≤
      (if y ≤ (q : ℝ) then mangoldt_tail_term m q else 0) := by
    intro q
    split_ifs
    · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
    · norm_num
  have hsumm : Summable (fun q : ℕ =>
      if y ≤ (q : ℝ) then mangoldt_tail_term m q else 0) :=
    summable_of_sum_range_le hnonneg (hbound m hm y hy)
  refine ⟨hsumm, ?_⟩
  simpa [mangoldt_tail_sum] using
    hsumm.tsum_le_of_sum_range_le (hbound m hm y hy)

lemma mangoldt_tail_finite_sum_le (m : ℕ) (hm : 1 ≤ m) (y : ℝ) (hy : 2 ≤ y)
    (s : Finset ℕ) :
    (∑ q ∈ s, if y ≤ (q : ℝ) then mangoldt_tail_term m q else 0) ≤
      mangoldt_tail_sum m y := by
  obtain ⟨_, _, hbound⟩ := mangoldt_tail_upper_bound
  have hsumm : Summable (fun q : ℕ =>
      if y ≤ (q : ℝ) then mangoldt_tail_term m q else 0) :=
    (hbound m hm y hy).1
  have hnonneg : ∀ q : ℕ, 0 ≤
      (if y ≤ (q : ℝ) then mangoldt_tail_term m q else 0) := by
    intro q
    split_ifs
    · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
    · norm_num
  simpa [mangoldt_tail_sum] using hsumm.sum_le_tsum s (fun q _ => hnonneg q)

lemma mangoldt_dirichlet_series_summable_local :
    ∀ u : ℝ, 0 < u ->
      Summable (fun q : ℕ =>
        ArithmeticFunction.vonMangoldt q / Real.rpow (q : ℝ) (1 + u)) := by
  intro u hu
  have hs : 1 < (((1 + u : ℝ) : ℂ).re) := by
    simp
    linarith
  have hcomplex := ArithmeticFunction.LSeriesSummable_vonMangoldt
    (s := ((1 + u : ℝ) : ℂ)) hs
  rw [LSeriesSummable] at hcomplex
  have hcomplex' : Summable (fun q : ℕ =>
      ((ArithmeticFunction.vonMangoldt q /
        Real.rpow (q : ℝ) (1 + u) : ℝ) : ℂ)) := by
    refine hcomplex.congr ?_
    intro q
    by_cases hq : q = 0
    · subst q
      simp [LSeries.term_def, Real.zero_rpow (by linarith : (1 : ℝ) + u ≠ 0)]
    · rw [LSeries.term_of_ne_zero hq]
      rw [Complex.ofReal_div]
      congr 1
      exact (Complex.ofReal_cpow (Nat.cast_nonneg q) (1 + u)).symm
  exact Complex.summable_ofReal.mp hcomplex'

lemma mangoldt_dirichlet_series_finite_threshold_bound_local :
    ∀ u : ℝ, 0 < u -> ∀ N : ℕ,
      (∑ q ∈ Finset.range N,
        if (2 : ℝ) ≤ (q : ℝ) then
          ArithmeticFunction.vonMangoldt q / Real.rpow (q : ℝ) (1 + u)
        else 0) ≤ 1 / u := by
  intro u hu N
  have hsumm := mangoldt_dirichlet_series_summable_local u hu
  have hnonneg : ∀ q : ℕ,
      0 ≤ ArithmeticFunction.vonMangoldt q / Real.rpow (q : ℝ) (1 + u) := by
    intro q
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg q) (1 + u))
  calc
    (∑ q ∈ Finset.range N,
        if (2 : ℝ) ≤ (q : ℝ) then
          ArithmeticFunction.vonMangoldt q / Real.rpow (q : ℝ) (1 + u)
        else 0) ≤
        ∑ q ∈ Finset.range N,
          ArithmeticFunction.vonMangoldt q / Real.rpow (q : ℝ) (1 + u) := by
      refine Finset.sum_le_sum ?_
      intro q hq
      split_ifs
      · rfl
      · exact hnonneg q
    _ ≤ mangoldt_dirichlet_series u := by
      simpa [mangoldt_dirichlet_series] using
        hsumm.sum_le_tsum (Finset.range N) (fun q _ => hnonneg q)
    _ ≤ 1 / u := von_mangoldt_dirichlet_series_upper_bound u hu

lemma log_square_integral_kernel_local (r : ℝ) (hr : 0 < r) :
    (∫ t : ℝ in Set.Ioi 0, t * Real.exp (-(r * t))) = 1 / r ^ 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (2 : ℝ)) (r := r) (by norm_num) hr
  calc
    (∫ t : ℝ in Set.Ioi 0, t * Real.exp (-(r * t))) =
        ∫ t : ℝ in Set.Ioi 0,
          t ^ ((2 : ℝ) - 1) * Real.exp (-(r * t)) := by
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      norm_num [Real.rpow_one]
    _ = (1 / r) ^ (2 : ℝ) * Real.Gamma 2 := h
    _ = 1 / r ^ 2 := by
      rw [Real.Gamma_two, Real.rpow_two]
      field_simp [hr.ne']

lemma log_square_integral_kernel_integrable_local (r : ℝ) (hr : 0 < r) :
    MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.exp (-(r * t)))
      (Set.Ioi 0) := by
  have hhalf_ne : r / 2 ≠ 0 := by positivity
  have hrate_pos : -r + r / 2 < 0 := by linarith
  have hrate_neg : -r - r / 2 < 0 := by linarith
  have hint_pos : MeasureTheory.Integrable
      (fun t : ℝ => Real.exp ((-r + r / 2) * t))
      (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
    integrableOn_exp_mul_Ioi hrate_pos 0
  have hint_neg : MeasureTheory.Integrable
      (fun t : ℝ => Real.exp ((-r - r / 2) * t))
      (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
    integrableOn_exp_mul_Ioi hrate_neg 0
  have h := ProbabilityTheory.integrable_pow_mul_exp_of_integrable_exp_mul
    (μ := MeasureTheory.volume.restrict (Set.Ioi 0))
    (X := fun t : ℝ => t) (v := -r) (t := r / 2)
    hhalf_ne hint_pos hint_neg 1
  change MeasureTheory.Integrable
    (fun t : ℝ => t * Real.exp (-(r * t)))
    (MeasureTheory.volume.restrict (Set.Ioi 0))
  simpa [pow_one, mul_comm, mul_left_comm, mul_assoc] using h

lemma mangoldt_tail_term_integral_local (m q : ℕ) (hm : 1 ≤ m) (hq : 2 ≤ q) :
    mangoldt_tail_term m q =
      ∫ t : ℝ in Set.Ioi 0,
        (ArithmeticFunction.vonMangoldt q / (q : ℝ)) *
          (t * Real.rpow (((m * q : ℕ) : ℝ)) (-t)) := by
  have hmq_two : 2 ≤ m * q := Nat.mul_le_mul hm hq
  have hmq_pos : 0 < (((m * q : ℕ) : ℝ)) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hmq_two)
  have hlog_pos : 0 < Real.log (((m * q : ℕ) : ℝ)) := by
    apply Real.log_pos
    exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hmq_two)
  have hkernel :
      (∫ t : ℝ in Set.Ioi 0,
        t * Real.rpow (((m * q : ℕ) : ℝ)) (-t)) =
        1 / Real.log (((m * q : ℕ) : ℝ)) ^ 2 := by
    have hfun : (fun t : ℝ => t * Real.rpow (((m * q : ℕ) : ℝ)) (-t)) =
        fun t : ℝ => t * Real.exp (-(Real.log (((m * q : ℕ) : ℝ)) * t)) := by
      funext t
      change t * (((m * q : ℕ) : ℝ) ^ (-t)) =
        t * Real.exp (-(Real.log (((m * q : ℕ) : ℝ)) * t))
      rw [Real.rpow_def_of_pos hmq_pos]
      ring_nf
    rw [hfun]
    exact log_square_integral_kernel_local
      (Real.log (((m * q : ℕ) : ℝ))) hlog_pos
  calc
    mangoldt_tail_term m q =
        (ArithmeticFunction.vonMangoldt q / (q : ℝ)) *
          (1 / Real.log (((m * q : ℕ) : ℝ)) ^ 2) := by
      rw [mangoldt_tail_term]
      ring
    _ = (ArithmeticFunction.vonMangoldt q / (q : ℝ)) *
        (∫ t : ℝ in Set.Ioi 0,
          t * Real.rpow (((m * q : ℕ) : ℝ)) (-t)) := by
      rw [hkernel]
    _ = ∫ t : ℝ in Set.Ioi 0,
        (ArithmeticFunction.vonMangoldt q / (q : ℝ)) *
          (t * Real.rpow (((m * q : ℕ) : ℝ)) (-t)) := by
      rw [MeasureTheory.integral_const_mul]

lemma mangoldt_tail_integrand_factor_local (n N : ℕ) (t : ℝ) (hn : 2 ≤ n) :
    (∑ q ∈ Finset.range N,
      if (2 : ℝ) ≤ (q : ℝ) then
        (ArithmeticFunction.vonMangoldt q / (q : ℝ)) *
          (t * Real.rpow (((n * q : ℕ) : ℝ)) (-t))
      else 0) =
      t * Real.rpow (n : ℝ) (-t) *
        (∑ q ∈ Finset.range N,
          if (2 : ℝ) ≤ (q : ℝ) then
            ArithmeticFunction.vonMangoldt q / Real.rpow (q : ℝ) (1 + t)
          else 0) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases hqcond : (2 : ℝ) ≤ (q : ℝ)
  · have hn_pos : 0 < (n : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hn)
    have hq_nat : 2 ≤ q := by
      exact_mod_cast hqcond
    have hq_pos : 0 < (q : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hq_nat)
    simp only [Nat.ofNat_le_cast, Nat.cast_mul, Real.rpow_eq_pow, mul_ite, mul_zero]
    rw [Real.mul_rpow hn_pos.le hq_pos.le]
    rw [Real.rpow_add hq_pos (1 : ℝ) t, Real.rpow_one]
    rw [Real.rpow_neg hq_pos.le t]
    field_simp [hq_pos.ne', (Real.rpow_pos_of_pos hq_pos t).ne']
  · simp [hqcond]

lemma mangoldt_tail_range_subinvariant_local (n N : ℕ) (hn : 2 ≤ n) :
    (∑ q ∈ Finset.range N,
      if (2 : ℝ) ≤ (q : ℝ) then mangoldt_tail_term n q else 0) ≤
      1 / Real.log (n : ℝ) := by
  have hm : 1 ≤ n := by omega
  have hn_pos : 0 < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hn)
  have hlog_pos : 0 < Real.log (n : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  let F : ℝ → ℝ := fun t =>
    ∑ q ∈ Finset.range N,
      if (2 : ℝ) ≤ (q : ℝ) then
        (ArithmeticFunction.vonMangoldt q / (q : ℝ)) *
          (t * Real.rpow (((n * q : ℕ) : ℝ)) (-t))
      else 0
  have hterm_int : ∀ q ∈ Finset.range N,
      MeasureTheory.Integrable
        (fun t : ℝ =>
          if (2 : ℝ) ≤ (q : ℝ) then
            (ArithmeticFunction.vonMangoldt q / (q : ℝ)) *
              (t * Real.rpow (((n * q : ℕ) : ℝ)) (-t))
          else 0)
        (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
    intro q hq
    by_cases hqcond : (2 : ℝ) ≤ (q : ℝ)
    · have hq_nat : 2 ≤ q := by
        exact_mod_cast hqcond
      have hnq_two : 2 ≤ n * q := Nat.mul_le_mul hm hq_nat
      have hnq_pos : 0 < (((n * q : ℕ) : ℝ)) := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hnq_two)
      have hlog_nq_pos : 0 < Real.log (((n * q : ℕ) : ℝ)) := by
        apply Real.log_pos
        exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hnq_two)
      have hbase_int : MeasureTheory.IntegrableOn
          (fun t : ℝ => t * Real.rpow (((n * q : ℕ) : ℝ)) (-t))
          (Set.Ioi 0) := by
        have h := log_square_integral_kernel_integrable_local
          (Real.log (((n * q : ℕ) : ℝ))) hlog_nq_pos
        have hfun : (fun t : ℝ => t * Real.rpow (((n * q : ℕ) : ℝ)) (-t)) =
            fun t : ℝ => t * Real.exp (-(Real.log (((n * q : ℕ) : ℝ)) * t)) := by
          funext t
          change t * (((n * q : ℕ) : ℝ) ^ (-t)) =
            t * Real.exp (-(Real.log (((n * q : ℕ) : ℝ)) * t))
          rw [Real.rpow_def_of_pos hnq_pos]
          ring_nf
        rw [hfun]
        exact h
      simpa [hqcond] using
        hbase_int.const_mul (ArithmeticFunction.vonMangoldt q / (q : ℝ))
    · simp [hqcond]
  have hF_int : MeasureTheory.IntegrableOn F (Set.Ioi 0) := by
    have hF_int' : MeasureTheory.Integrable
        (∑ q ∈ Finset.range N, fun t : ℝ =>
          if (2 : ℝ) ≤ (q : ℝ) then
            (ArithmeticFunction.vonMangoldt q / (q : ℝ)) *
              (t * Real.rpow (((n * q : ℕ) : ℝ)) (-t))
          else 0)
        (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
      MeasureTheory.integrable_finsetSum' (Finset.range N) hterm_int
    dsimp [F, MeasureTheory.IntegrableOn]
    convert hF_int' using 1
    funext t
    simp [Finset.sum_apply]
  have hG_int : MeasureTheory.IntegrableOn
      (fun t : ℝ => Real.exp (-(Real.log (n : ℝ) * t))) (Set.Ioi 0) := by
    have hrate : -Real.log (n : ℝ) < 0 := by linarith
    convert integrableOn_exp_mul_Ioi hrate 0 using 1
    funext t
    ring_nf
  have hsum_integral :
      (∑ q ∈ Finset.range N,
        if (2 : ℝ) ≤ (q : ℝ) then mangoldt_tail_term n q else 0) =
        ∫ t : ℝ in Set.Ioi 0, F t := by
    calc
      (∑ q ∈ Finset.range N,
        if (2 : ℝ) ≤ (q : ℝ) then mangoldt_tail_term n q else 0) =
          ∑ q ∈ Finset.range N,
            ∫ t : ℝ in Set.Ioi 0,
              if (2 : ℝ) ≤ (q : ℝ) then
                (ArithmeticFunction.vonMangoldt q / (q : ℝ)) *
                  (t * Real.rpow (((n * q : ℕ) : ℝ)) (-t))
              else 0 := by
        apply Finset.sum_congr rfl
        intro q hq
        by_cases hqcond : (2 : ℝ) ≤ (q : ℝ)
        · have hq_nat : 2 ≤ q := by
            exact_mod_cast hqcond
          simp [hqcond, mangoldt_tail_term_integral_local n q hm hq_nat]
        · simp [hqcond]
      _ = ∫ t : ℝ in Set.Ioi 0, F t := by
        symm
        dsimp [F]
        exact MeasureTheory.integral_finsetSum (Finset.range N) hterm_int
  have hpoint : ∀ t ∈ Set.Ioi (0 : ℝ),
      F t ≤ Real.exp (-(Real.log (n : ℝ) * t)) := by
    intro t ht
    have htpos : 0 < t := ht
    have hdir := mangoldt_dirichlet_series_finite_threshold_bound_local t htpos N
    have hrpow_nonneg : 0 ≤ Real.rpow (n : ℝ) (-t) :=
      Real.rpow_nonneg hn_pos.le (-t)
    have hcoef_nonneg : 0 ≤ t * Real.rpow (n : ℝ) (-t) := by positivity
    calc
      F t = t * Real.rpow (n : ℝ) (-t) *
          (∑ q ∈ Finset.range N,
            if (2 : ℝ) ≤ (q : ℝ) then
              ArithmeticFunction.vonMangoldt q / Real.rpow (q : ℝ) (1 + t)
            else 0) := by
        simpa [F] using mangoldt_tail_integrand_factor_local n N t hn
      _ ≤ t * Real.rpow (n : ℝ) (-t) * (1 / t) := by
        exact mul_le_mul_of_nonneg_left hdir hcoef_nonneg
      _ = Real.rpow (n : ℝ) (-t) := by
        field_simp [htpos.ne']
      _ = Real.exp (-(Real.log (n : ℝ) * t)) := by
        change ((n : ℝ) ^ (-t)) = Real.exp (-(Real.log (n : ℝ) * t))
        rw [Real.rpow_def_of_pos hn_pos]
        ring_nf
  have hintegral_le :
      (∫ t : ℝ in Set.Ioi 0, F t) ≤
        ∫ t : ℝ in Set.Ioi 0, Real.exp (-(Real.log (n : ℝ) * t)) := by
    exact MeasureTheory.setIntegral_mono_on hF_int hG_int measurableSet_Ioi hpoint
  have hG_integral :
      (∫ t : ℝ in Set.Ioi 0, Real.exp (-(Real.log (n : ℝ) * t))) =
        1 / Real.log (n : ℝ) := by
    have hrate : -Real.log (n : ℝ) < 0 := by linarith
    have h := integral_exp_mul_Ioi (a := -Real.log (n : ℝ)) hrate 0
    simpa [hlog_pos.ne'] using h
  calc
    (∑ q ∈ Finset.range N,
      if (2 : ℝ) ≤ (q : ℝ) then mangoldt_tail_term n q else 0) =
        ∫ t : ℝ in Set.Ioi 0, F t := hsum_integral
    _ ≤ ∫ t : ℝ in Set.Ioi 0, Real.exp (-(Real.log (n : ℝ) * t)) := hintegral_le
    _ = 1 / Real.log (n : ℝ) := hG_integral

lemma mangoldt_subinvariant_bound :
    ∀ n : ℕ, 2 ≤ n -> Real.log (n : ℝ) * mangoldt_tail_sum n 2 ≤ 1 := by
  intro n hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  have hnonneg : ∀ q : ℕ, 0 ≤
      (if (2 : ℝ) ≤ (q : ℝ) then mangoldt_tail_term n q else 0) := by
    intro q
    split_ifs
    · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
    · norm_num
  have hbound : ∀ N : ℕ,
      (∑ q ∈ Finset.range N,
        if (2 : ℝ) ≤ (q : ℝ) then mangoldt_tail_term n q else 0) ≤
        1 / Real.log (n : ℝ) := by
    intro N
    exact mangoldt_tail_range_subinvariant_local n N hn
  have hsumm : Summable (fun q : ℕ =>
      if (2 : ℝ) ≤ (q : ℝ) then mangoldt_tail_term n q else 0) :=
    summable_of_sum_range_le hnonneg hbound
  have htail : mangoldt_tail_sum n 2 ≤ 1 / Real.log (n : ℝ) := by
    simpa [mangoldt_tail_sum] using hsumm.tsum_le_of_sum_range_le hbound
  calc
    Real.log (n : ℝ) * mangoldt_tail_sum n 2 ≤
        Real.log (n : ℝ) * (1 / Real.log (n : ℝ)) := by
      exact mul_le_mul_of_nonneg_left htail hlog_pos.le
    _ = 1 := by
      field_simp [hlog_pos.ne']

noncomputable def finite_chain_initial_mass (x X : ℝ) (n : ℕ) : ℝ :=
  if x ≤ (n : ℝ) ∧ (n : ℝ) ≤ X then
    erdos_weight n -
      ∑' q : ℕ,
        if 2 ≤ q ∧ ((n * q : ℕ) : ℝ) ≤ X then
          erdos_weight (n * q) * ArithmeticFunction.vonMangoldt q /
            Real.log ((n * q : ℕ) : ℝ)
        else 0
  else 0

lemma finite_chain_erdos_le_initial_mass (A : Set ℕ) (x X : ℝ) (hx : 2 ≤ x)
    (hprim : primitive_set A) (hsupp : supported_in_interval A x X) :
    erdos_sum A ≤ ∑' n : ℕ, finite_chain_initial_mass x X n := by
  classical
  have hmass_nonneg : ∀ n : ℕ, 0 ≤ finite_chain_initial_mass x X n := by
    intro n
    rw [finite_chain_initial_mass]
    by_cases hnint : x ≤ (n : ℝ) ∧ (n : ℝ) ≤ X
    · rw [if_pos hnint]
      have hn_two : 2 ≤ n := by exact_mod_cast (le_trans hx hnint.1)
      have hn_one : 1 ≤ n := by omega
      have hlog_pos : 0 < Real.log (n : ℝ) := by
        apply Real.log_pos
        exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn_two)
      have hinner_le :
          (∑' q : ℕ,
            if 2 ≤ q ∧ ((n * q : ℕ) : ℝ) ≤ X then
              erdos_weight (n * q) * ArithmeticFunction.vonMangoldt q /
                Real.log ((n * q : ℕ) : ℝ)
            else 0) ≤ (1 / (n : ℝ)) * mangoldt_tail_sum n 2 := by
        apply tsum_le_of_sum_le'
        · apply mul_nonneg
          · positivity
          · rw [mangoldt_tail_sum]
            apply tsum_nonneg
            intro q
            split_ifs
            · rw [mangoldt_tail_term]
              exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
            · norm_num
        · intro s
          have hpoint : ∀ q : ℕ,
              (if 2 ≤ q ∧ ((n * q : ℕ) : ℝ) ≤ X then
                erdos_weight (n * q) * ArithmeticFunction.vonMangoldt q /
                  Real.log ((n * q : ℕ) : ℝ)
              else 0) ≤
                (1 / (n : ℝ)) *
                  (if (2 : ℝ) ≤ (q : ℝ) then mangoldt_tail_term n q else 0) := by
            intro q
            by_cases hqcond : 2 ≤ q ∧ ((n * q : ℕ) : ℝ) ≤ X
            · rw [if_pos hqcond]
              have hqreal : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqcond.1
              rw [if_pos hqreal]
              rw [erdos_weight, mangoldt_tail_term]
              rw [Nat.cast_mul]
              ring_nf
              exact le_rfl
            · rw [if_neg hqcond]
              apply mul_nonneg
              · positivity
              · split_ifs
                · rw [mangoldt_tail_term]
                  exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
                · norm_num
          calc
            (∑ q ∈ s,
              if 2 ≤ q ∧ ((n * q : ℕ) : ℝ) ≤ X then
                erdos_weight (n * q) * ArithmeticFunction.vonMangoldt q /
                  Real.log ((n * q : ℕ) : ℝ)
              else 0) ≤
                ∑ q ∈ s,
                  (1 / (n : ℝ)) *
                    (if (2 : ℝ) ≤ (q : ℝ) then mangoldt_tail_term n q else 0) := by
                apply Finset.sum_le_sum
                intro q _
                exact hpoint q
            _ = (1 / (n : ℝ)) *
                  ∑ q ∈ s,
                    (if (2 : ℝ) ≤ (q : ℝ) then mangoldt_tail_term n q else 0) := by
                rw [Finset.mul_sum]
            _ ≤ (1 / (n : ℝ)) * mangoldt_tail_sum n 2 := by
                exact mul_le_mul_of_nonneg_left
                  (mangoldt_tail_finite_sum_le n hn_one 2 (by norm_num) s) (by positivity)
      have htail_le : mangoldt_tail_sum n 2 ≤ 1 / Real.log (n : ℝ) := by
        rw [le_div_iff₀ hlog_pos]
        simpa [mul_comm] using mangoldt_subinvariant_bound n hn_two
      have hscaled_le : (1 / (n : ℝ)) * mangoldt_tail_sum n 2 ≤ erdos_weight n := by
        calc
          (1 / (n : ℝ)) * mangoldt_tail_sum n 2 ≤
              (1 / (n : ℝ)) * (1 / Real.log (n : ℝ)) := by
              exact mul_le_mul_of_nonneg_left htail_le (by positivity)
          _ = erdos_weight n := by
              rw [erdos_weight]
              ring_nf
      linarith
    · rw [if_neg hnint]
  rw [erdos_sum]
  apply tsum_le_of_sum_le'
  · exact tsum_nonneg hmass_nonneg
  · intro s
    let M : ℕ := ⌈X⌉₊ + 1
    let R : Finset ℕ := (Finset.range M).filter (fun n => x ≤ (n : ℝ) ∧ (n : ℝ) ≤ X)
    have hb_tsum_eq :
        (∑' n : ℕ, finite_chain_initial_mass x X n) =
          ∑ n ∈ R, finite_chain_initial_mass x X n := by
      exact tsum_eq_sum (s := R) (fun n hn => by
        have hnnot : ¬ (x ≤ (n : ℝ) ∧ (n : ℝ) ≤ X) := by
          intro hnx
          apply hn
          have hn_le_ceil : n ≤ ⌈X⌉₊ := by
            exact_mod_cast (le_trans hnx.2 (Nat.le_ceil X))
          have hn_lt_M : n < M := by
            dsimp [M]
            omega
          simp [R, hn_lt_M, hnx]
        rw [finite_chain_initial_mass, if_neg hnnot])
    have hleft_eq :
        (∑ i ∈ s, A.indicator erdos_weight i) =
          ∑ n ∈ R, if n ∈ s ∧ n ∈ A then erdos_weight n else 0 := by
      have hs_eq :
          (∑ i ∈ s, A.indicator erdos_weight i) =
            ∑ i ∈ s.filter (fun i => i ∈ A), erdos_weight i := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i hi
        by_cases hiA : i ∈ A
        · simp [hiA]
        · simp [hiA]
      have hR_eq :
          (∑ n ∈ R, if n ∈ s ∧ n ∈ A then erdos_weight n else 0) =
            ∑ n ∈ R.filter (fun n => n ∈ s ∧ n ∈ A), erdos_weight n := by
        exact (Finset.sum_filter (s := R)
          (p := fun n => n ∈ s ∧ n ∈ A) (f := erdos_weight)).symm
      rw [hs_eq, hR_eq]
      symm
      apply Finset.sum_bij (fun n hn => n)
      · intro n hn
        simp only [Finset.mem_filter] at hn ⊢
        exact ⟨hn.2.1, hn.2.2⟩
      · intro a ha b hb h
        exact h
      · intro b hb
        simp only [Finset.mem_filter] at hb
        have hB := hsupp b hb.2
        have hb_le_ceil : b ≤ ⌈X⌉₊ := by
          exact_mod_cast (le_trans hB.2 (Nat.le_ceil X))
        have hb_lt_M : b < M := by
          dsimp [M]
          omega
        refine ⟨b, ?_, rfl⟩
        simp [R, hb_lt_M, hB, hb]
      · intro n hn
        rfl
    have hmass_finite (n : ℕ) (hnR : n ∈ R) :
        finite_chain_initial_mass x X n = erdos_weight n -
          ∑ q ∈ Finset.range M,
            if 2 ≤ q ∧ ((n * q : ℕ) : ℝ) ≤ X then
              erdos_weight (n * q) * ArithmeticFunction.vonMangoldt q /
                Real.log ((n * q : ℕ) : ℝ)
            else 0 := by
      have hnR' : n < M ∧ x ≤ (n : ℝ) ∧ (n : ℝ) ≤ X := by
        simpa [R] using hnR
      have hnint : x ≤ (n : ℝ) ∧ (n : ℝ) ≤ X := hnR'.2
      rw [finite_chain_initial_mass, if_pos hnint]
      congr 1
      exact tsum_eq_sum (s := Finset.range M) (fun q hq => by
        have hqnot : ¬ (2 ≤ q ∧ ((n * q : ℕ) : ℝ) ≤ X) := by
          intro hcond
          apply hq
          have hq_le_prod : q ≤ n * q := by
            have hn_one : 1 ≤ n := by
              have hn_two : 2 ≤ n := by exact_mod_cast (le_trans hx hnint.1)
              omega
            exact Nat.le_mul_of_pos_left q hn_one
          have hq_le_X : (q : ℝ) ≤ X := by
            have : ((q : ℕ) : ℝ) ≤ ((n * q : ℕ) : ℝ) := by
              exact_mod_cast hq_le_prod
            exact le_trans this hcond.2
          have hq_le_ceil : q ≤ ⌈X⌉₊ := by
            exact_mod_cast (le_trans hq_le_X (Nat.le_ceil X))
          have hq_lt_M : q < M := by
            dsimp [M]
            omega
          exact Finset.mem_range.mpr hq_lt_M
        rw [if_neg hqnot])
    have hfinite :
        (∑ n ∈ R, if n ∈ s ∧ n ∈ A then erdos_weight n else 0) ≤
          ∑ n ∈ R, finite_chain_initial_mass x X n := by
      let shadow : ℕ → ℝ := fun n =>
        if ∃ a : ℕ, a ∈ s ∧ a ∈ A ∧ a ∣ n then 1 else 0
      let pairs : Finset (ℕ × ℕ) := R.product (Finset.range M)
      let pairTerm : ℕ × ℕ → ℝ := fun p =>
        if 2 ≤ p.2 ∧ (((p.1 * p.2 : ℕ) : ℝ) ≤ X) then
          shadow p.1 * (erdos_weight (p.1 * p.2) *
            ArithmeticFunction.vonMangoldt p.2 / Real.log ((p.1 * p.2 : ℕ) : ℝ))
        else 0
      have hshadow_le_one : ∀ n, shadow n ≤ 1 := by
        intro n
        dsimp [shadow]
        split_ifs <;> norm_num
      have hfiber_bound : ∀ r ∈ R,
          ∑ p ∈ pairs.filter (fun p => p.1 * p.2 = r), pairTerm p ≤ erdos_weight r := by
        intro r hr
        have hrR : r < M ∧ x ≤ (r : ℝ) ∧ (r : ℝ) ≤ X := by
          simpa [R] using hr
        have hr_two : 2 ≤ r := by exact_mod_cast (le_trans hx hrR.2.1)
        have hr_ne : r ≠ 0 := by omega
        have hlog_pos : 0 < Real.log (r : ℝ) := by
          apply Real.log_pos
          exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hr_two)
        let F : Finset (ℕ × ℕ) := pairs.filter (fun p => p.1 * p.2 = r)
        let boundTerm : ℕ → ℝ := fun q =>
          erdos_weight r * ArithmeticFunction.vonMangoldt q / Real.log (r : ℝ)
        have hbound_nonneg : ∀ q, 0 ≤ boundTerm q := by
          intro q
          dsimp [boundTerm]
          have hw : 0 ≤ erdos_weight r := by
            rw [erdos_weight]
            positivity
          exact div_nonneg (mul_nonneg hw ArithmeticFunction.vonMangoldt_nonneg) hlog_pos.le
        have hpoint : ∀ p ∈ F, pairTerm p ≤ boundTerm p.2 := by
          intro p hp
          have hp' := Finset.mem_filter.mp hp
          have hprod : p.1 * p.2 = r := hp'.2
          dsimp [pairTerm, boundTerm]
          by_cases hcond : 2 ≤ p.2 ∧ (((p.1 * p.2 : ℕ) : ℝ) ≤ X)
          · rw [if_pos hcond, hprod]
            simpa using
              mul_le_mul_of_nonneg_right (hshadow_le_one p.1) (hbound_nonneg p.2)
          · rw [if_neg hcond]
            exact hbound_nonneg p.2
        have hsum_le : (∑ p ∈ F, pairTerm p) ≤ ∑ p ∈ F, boundTerm p.2 := by
          apply Finset.sum_le_sum
          intro p hp
          exact hpoint p hp
        have hsum_image : (∑ p ∈ F, boundTerm p.2) =
            ∑ q ∈ F.image Prod.snd, boundTerm q := by
          symm
          rw [Finset.sum_image]
          intro a ha b hb hab
          have ha' := Finset.mem_filter.mp ha
          have hb' := Finset.mem_filter.mp hb
          have hpa : a.1 * a.2 = r := ha'.2
          have hpb : b.1 * b.2 = r := hb'.2
          have ha2_pos : 0 < a.2 := by
            by_contra hnot
            have ha2z : a.2 = 0 := Nat.eq_zero_of_not_pos hnot
            rw [ha2z] at hpa
            simp at hpa
            exact hr_ne hpa.symm
          have hfst : a.1 = b.1 := by
            apply Nat.mul_right_cancel ha2_pos
            rw [hpa, hab, hpb]
          exact Prod.ext hfst hab
        have himage_subset : F.image Prod.snd ⊆ r.divisors := by
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
          have hp' := Finset.mem_filter.mp hp
          have hprod : p.1 * p.2 = r := hp'.2
          have hqdiv : p.2 ∣ r := by
            refine ⟨p.1, ?_⟩
            rw [mul_comm, hprod]
          exact Nat.mem_divisors.mpr ⟨hqdiv, hr_ne⟩
        have himage_le : (∑ q ∈ F.image Prod.snd, boundTerm q) ≤
            ∑ q ∈ r.divisors, boundTerm q := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact himage_subset
          · intro q hq hqnot
            exact hbound_nonneg q
        have hdiv_eq : (∑ q ∈ r.divisors, boundTerm q) = erdos_weight r := by
          dsimp [boundTerm]
          calc
            (∑ q ∈ r.divisors,
              erdos_weight r * ArithmeticFunction.vonMangoldt q / Real.log (r : ℝ)) =
                (erdos_weight r / Real.log (r : ℝ)) *
                  ∑ q ∈ r.divisors, ArithmeticFunction.vonMangoldt q := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro q hq
                ring
            _ = (erdos_weight r / Real.log (r : ℝ)) * Real.log (r : ℝ) := by
                rw [von_mangoldt_divisor_sum]
            _ = erdos_weight r := by
                field_simp [hlog_pos.ne']
        calc
          (∑ p ∈ pairs.filter (fun p => p.1 * p.2 = r), pairTerm p) =
              ∑ p ∈ F, pairTerm p := rfl
          _ ≤ ∑ p ∈ F, boundTerm p.2 := hsum_le
          _ = ∑ q ∈ F.image Prod.snd, boundTerm q := hsum_image
          _ ≤ ∑ q ∈ r.divisors, boundTerm q := himage_le
          _ = erdos_weight r := hdiv_eq
      have hfiber_zero_active : ∀ r ∈ R, r ∈ s ∧ r ∈ A ->
          ∑ p ∈ pairs.filter (fun p => p.1 * p.2 = r), pairTerm p = 0 := by
        intro r hr hactive
        apply Finset.sum_eq_zero
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hprod : p.1 * p.2 = r := hp'.2
        dsimp [pairTerm]
        by_cases hcond : 2 ≤ p.2 ∧ (((p.1 * p.2 : ℕ) : ℝ) ≤ X)
        · rw [if_pos hcond]
          have hshadow_p1 : shadow p.1 = 0 := by
            dsimp [shadow]
            rw [if_neg]
            intro hex
            rcases hex with ⟨a, has, haA, hadiv⟩
            have hadivr : a ∣ r := by
              rcases hadiv with ⟨k, hk⟩
              refine ⟨k * p.2, ?_⟩
              rw [← hprod, hk, Nat.mul_assoc]
            have har : a = r := hprim.eq haA hactive.2 hadivr
            subst a
            have hrR : r < M ∧ x ≤ (r : ℝ) ∧ (r : ℝ) ≤ X := by
              simpa [R] using hr
            have hp2_gt_one : 1 < p.2 := by omega
            have hp1_pos : 0 < p.1 := by
              by_contra hp10
              have hp1z : p.1 = 0 := Nat.eq_zero_of_not_pos hp10
              rw [hp1z] at hprod
              simp at hprod
              have hr_two : 2 ≤ r := by exact_mod_cast (le_trans hx hrR.2.1)
              omega
            have hp1_lt_r : p.1 < r := by
              rw [← hprod]
              exact lt_mul_of_one_lt_right hp1_pos hp2_gt_one
            exact not_le_of_gt hp1_lt_r (Nat.le_of_dvd hp1_pos hadiv)
          rw [hshadow_p1]
          ring
        · rw [if_neg hcond]
      have hshadow_factor_zero : ∀ r ∈ R, shadow r = 0 ->
          ∑ p ∈ pairs.filter (fun p => p.1 * p.2 = r), pairTerm p = 0 := by
        intro r hr hsr
        apply Finset.sum_eq_zero
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hprod : p.1 * p.2 = r := hp'.2
        dsimp [pairTerm]
        by_cases hcond : 2 ≤ p.2 ∧ (((p.1 * p.2 : ℕ) : ℝ) ≤ X)
        · rw [if_pos hcond]
          have hshadow_p1 : shadow p.1 = 0 := by
            dsimp [shadow] at hsr ⊢
            by_cases hex : ∃ a : ℕ, a ∈ s ∧ a ∈ A ∧ a ∣ p.1
            · exfalso
              have hexr : ∃ a : ℕ, a ∈ s ∧ a ∈ A ∧ a ∣ r := by
                rcases hex with ⟨a, has, haA, hadiv⟩
                refine ⟨a, has, haA, ?_⟩
                rcases hadiv with ⟨k, hk⟩
                refine ⟨k * p.2, ?_⟩
                rw [← hprod, hk, Nat.mul_assoc]
              rw [if_pos hexr] at hsr
              norm_num at hsr
            · rw [if_neg hex]
          rw [hshadow_p1]
          ring
        · rw [if_neg hcond]
      have hfiber : ∀ r ∈ R,
          (if r ∈ s ∧ r ∈ A then erdos_weight r else 0) +
            ∑ p ∈ pairs.filter (fun p => p.1 * p.2 = r), pairTerm p ≤
              shadow r * erdos_weight r := by
        intro r hr
        by_cases hactive : r ∈ s ∧ r ∈ A
        · have hsh : shadow r = 1 := by
            dsimp [shadow]
            rw [if_pos]
            exact ⟨r, hactive.1, hactive.2, dvd_rfl⟩
          rw [if_pos hactive, hfiber_zero_active r hr hactive, hsh]
          linarith
        · rw [if_neg hactive]
          by_cases hshadow : shadow r = 0
          · rw [hshadow_factor_zero r hr hshadow, hshadow]
            norm_num
          · have hsh : shadow r = 1 := by
              dsimp [shadow] at hshadow ⊢
              by_cases hex : ∃ a : ℕ, a ∈ s ∧ a ∈ A ∧ a ∣ r
              · rw [if_pos hex]
              · rw [if_neg hex] at hshadow
                exfalso
                exact hshadow rfl
            rw [hsh]
            simpa using hfiber_bound r hr
      have hsum_fiber :
          (∑ r ∈ R, ∑ p ∈ pairs.filter (fun p => p.1 * p.2 = r), pairTerm p) =
            ∑ p ∈ pairs.filter (fun p => p.1 * p.2 ∈ R), pairTerm p := by
        exact Finset.sum_fiberwise_eq_sum_filter pairs R
          (fun p : ℕ × ℕ => p.1 * p.2) pairTerm
      have hupper :
          (∑ n ∈ R, if n ∈ s ∧ n ∈ A then erdos_weight n else 0) +
              ∑ p ∈ pairs.filter (fun p => p.1 * p.2 ∈ R), pairTerm p ≤
            ∑ n ∈ R, shadow n * erdos_weight n := by
        calc
          (∑ n ∈ R, if n ∈ s ∧ n ∈ A then erdos_weight n else 0) +
              ∑ p ∈ pairs.filter (fun p => p.1 * p.2 ∈ R), pairTerm p =
                ∑ n ∈ R,
                  ((if n ∈ s ∧ n ∈ A then erdos_weight n else 0) +
                    ∑ p ∈ pairs.filter (fun p => p.1 * p.2 = n), pairTerm p) := by
                rw [Finset.sum_add_distrib, hsum_fiber]
          _ ≤ ∑ n ∈ R, shadow n * erdos_weight n := by
                apply Finset.sum_le_sum
                intro n hn
                exact hfiber n hn
      have hpair_all_eq :
          (∑ p ∈ pairs.filter (fun p => p.1 * p.2 ∈ R), pairTerm p) =
            ∑ p ∈ pairs, pairTerm p := by
        apply Finset.sum_subset
        · intro p hp
          exact (Finset.mem_filter.mp hp).1
        · intro p hpairs hpnot
          have hprod_not : p.1 * p.2 ∉ R := by
            intro hpR
            apply hpnot
            simp [hpairs, hpR]
          have hp : p.1 ∈ R ∧ p.2 ∈ Finset.range M := by
            simpa [pairs] using hpairs
          dsimp [pairTerm]
          by_cases hcond : 2 ≤ p.2 ∧ (((p.1 * p.2 : ℕ) : ℝ) ≤ X)
          · exfalso
            apply hprod_not
            have hp1R : p.1 < M ∧ x ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ X := by
              simpa [R] using hp.1
            have hp2one : 1 ≤ p.2 := by omega
            have hp1_le_prod : p.1 ≤ p.1 * p.2 :=
              Nat.le_mul_of_pos_right p.1 hp2one
            have hxprod : x ≤ ((p.1 * p.2 : ℕ) : ℝ) := by
              have : (p.1 : ℝ) ≤ ((p.1 * p.2 : ℕ) : ℝ) := by
                exact_mod_cast hp1_le_prod
              exact le_trans hp1R.2.1 this
            have hprod_le_ceil : p.1 * p.2 ≤ ⌈X⌉₊ := by
              exact_mod_cast (le_trans hcond.2 (Nat.le_ceil X))
            have hprod_lt_M : p.1 * p.2 < M := by
              dsimp [M]
              omega
            simp only [R, Finset.mem_filter, Finset.mem_range]
            exact ⟨hprod_lt_M, by simpa [Nat.cast_mul] using hxprod,
              by simpa [Nat.cast_mul] using hcond.2⟩
          · rw [if_neg hcond]
      have hpair_product :
          (∑ p ∈ pairs, pairTerm p) =
            ∑ n ∈ R, shadow n *
              ∑ q ∈ Finset.range M,
                if 2 ≤ q ∧ ((n * q : ℕ) : ℝ) ≤ X then
                  erdos_weight (n * q) * ArithmeticFunction.vonMangoldt q /
                    Real.log ((n * q : ℕ) : ℝ)
                else 0 := by
        dsimp [pairs, pairTerm]
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl
        intro n hn
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q hq
        by_cases hcond : 2 ≤ q ∧ ((n * q : ℕ) : ℝ) ≤ X
        · simp
        · simp
      have hshadow_bound :
          (∑ n ∈ R, shadow n * erdos_weight n) ≤
            (∑ n ∈ R, finite_chain_initial_mass x X n) +
              ∑ p ∈ pairs.filter (fun p => p.1 * p.2 ∈ R), pairTerm p := by
        rw [hpair_all_eq, hpair_product]
        calc
          (∑ n ∈ R, shadow n * erdos_weight n) =
              ∑ n ∈ R, shadow n *
                (finite_chain_initial_mass x X n +
                  ∑ q ∈ Finset.range M,
                    if 2 ≤ q ∧ ((n * q : ℕ) : ℝ) ≤ X then
                      erdos_weight (n * q) * ArithmeticFunction.vonMangoldt q /
                        Real.log ((n * q : ℕ) : ℝ)
                    else 0) := by
                apply Finset.sum_congr rfl
                intro n hn
                rw [hmass_finite n hn]
                ring
          _ = (∑ n ∈ R, shadow n * finite_chain_initial_mass x X n) +
              ∑ n ∈ R, shadow n *
                ∑ q ∈ Finset.range M,
                  if 2 ≤ q ∧ ((n * q : ℕ) : ℝ) ≤ X then
                    erdos_weight (n * q) * ArithmeticFunction.vonMangoldt q /
                      Real.log ((n * q : ℕ) : ℝ)
                  else 0 := by
                rw [← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                intro n hn
                ring
          _ ≤ (∑ n ∈ R, finite_chain_initial_mass x X n) +
              ∑ n ∈ R, shadow n *
                ∑ q ∈ Finset.range M,
                  if 2 ≤ q ∧ ((n * q : ℕ) : ℝ) ≤ X then
                    erdos_weight (n * q) * ArithmeticFunction.vonMangoldt q /
                      Real.log ((n * q : ℕ) : ℝ)
                  else 0 := by
                have hsum_le :
                    (∑ n ∈ R, shadow n * finite_chain_initial_mass x X n) ≤
                      ∑ n ∈ R, finite_chain_initial_mass x X n := by
                  apply Finset.sum_le_sum
                  intro n hn
                  simpa using
                    mul_le_mul_of_nonneg_right (hshadow_le_one n) (hmass_nonneg n)
                linarith
      linarith
    rw [hb_tsum_eq, hleft_eq]
    exact hfinite

lemma finite_chain_initial_mass_sum_eq_cut_capacity (x X : ℝ) (hx : 2 ≤ x) :
    (∑' n : ℕ, finite_chain_initial_mass x X n) = cut_capacity x X := by
  classical
  let s : Finset ℕ := Finset.range (⌈X⌉₊ + 1)
  let coeff : ℕ → ℝ := fun r => 1 / ((r : ℝ) * Real.log (r : ℝ) ^ 2)
  let pairTerm : ℕ × ℕ → ℝ := fun p =>
    if x ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ X then
      if 2 ≤ p.2 ∧ (((p.1 * p.2 : ℕ) : ℝ) ≤ X) then
        coeff (p.1 * p.2) * ArithmeticFunction.vonMangoldt p.2
      else 0
    else 0
  have hincoming_point (n q : ℕ)
      (hnint : x ≤ (n : ℝ) ∧ (n : ℝ) ≤ X)
      (hqcond : 2 ≤ q ∧ ((n * q : ℕ) : ℝ) ≤ X) :
      erdos_weight (n * q) * ArithmeticFunction.vonMangoldt q /
          Real.log ((n * q : ℕ) : ℝ) =
        coeff (n * q) * ArithmeticFunction.vonMangoldt q := by
    have hprod_gt_one : (1 : ℝ) < ((n * q : ℕ) : ℝ) := by
      have hn_ge_two_real : (2 : ℝ) ≤ (n : ℝ) := le_trans hx hnint.1
      have hq_ge_two_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqcond.1
      rw [Nat.cast_mul]
      nlinarith
    have hlog_ne : Real.log ((n * q : ℕ) : ℝ) ≠ 0 :=
      (Real.log_pos hprod_gt_one).ne'
    rw [erdos_weight]
    dsimp [coeff]
    field_simp [hlog_ne]
  have hleft : (∑' n : ℕ, finite_chain_initial_mass x X n) =
      ∑ n ∈ s, finite_chain_initial_mass x X n := by
    exact tsum_eq_sum (s := s) (fun n hn => by
      rw [finite_chain_initial_mass]
      rw [if_neg]
      intro hnx
      apply hn
      simp only [s, Finset.mem_range]
      have hnleceil : n ≤ ⌈X⌉₊ := by
        exact_mod_cast (le_trans hnx.2 (Nat.le_ceil X))
      omega)
  have hinner (n : ℕ) (hnint : x ≤ (n : ℝ) ∧ (n : ℝ) ≤ X) :
      (∑' q : ℕ,
        if 2 ≤ q ∧ ((n * q : ℕ) : ℝ) ≤ X then
          erdos_weight (n * q) * ArithmeticFunction.vonMangoldt q /
            Real.log ((n * q : ℕ) : ℝ)
        else 0) =
      ∑ q ∈ s,
        if 2 ≤ q ∧ ((n * q : ℕ) : ℝ) ≤ X then
          erdos_weight (n * q) * ArithmeticFunction.vonMangoldt q /
            Real.log ((n * q : ℕ) : ℝ)
        else 0 := by
    refine tsum_eq_sum (s := s) ?_
    intro q hq
    rw [if_neg]
    intro hcond
    apply hq
    simp only [s, Finset.mem_range]
    have hn_ge_one : 1 ≤ n := by
      have hn_ge_two_real : (2 : ℝ) ≤ (n : ℝ) := le_trans hx hnint.1
      exact_mod_cast (show (1 : ℝ) ≤ (n : ℝ) by linarith)
    have hq_le_prod : q ≤ n * q := Nat.le_mul_of_pos_left q hn_ge_one
    have hq_le_X : (q : ℝ) ≤ X := by
      have : ((q : ℕ) : ℝ) ≤ ((n * q : ℕ) : ℝ) := by exact_mod_cast hq_le_prod
      exact le_trans this hcond.2
    have hq_le_ceil : q ≤ ⌈X⌉₊ := by
      exact_mod_cast (le_trans hq_le_X (Nat.le_ceil X))
    omega
  have hleft_expand :
      (∑' n : ℕ, finite_chain_initial_mass x X n) =
        (∑ n ∈ s, if x ≤ (n : ℝ) ∧ (n : ℝ) ≤ X then erdos_weight n else 0) -
          ∑ p ∈ s.product s, pairTerm p := by
    rw [hleft]
    calc
      (∑ n ∈ s, finite_chain_initial_mass x X n)
          = ∑ n ∈ s,
              ((if x ≤ (n : ℝ) ∧ (n : ℝ) ≤ X then erdos_weight n else 0) -
                ∑ q ∈ s, pairTerm (n, q)) := by
            apply Finset.sum_congr rfl
            intro n hn
            rw [finite_chain_initial_mass]
            by_cases hnint : x ≤ (n : ℝ) ∧ (n : ℝ) ≤ X
            · rw [if_pos hnint, hinner n hnint]
              simp only [if_pos hnint]
              congr 1
              apply Finset.sum_congr rfl
              intro q hq
              by_cases hqcond : 2 ≤ q ∧ ((n * q : ℕ) : ℝ) ≤ X
              · rw [if_pos hqcond, hincoming_point n q hnint hqcond]
                have hqcond' : 2 ≤ q ∧ (n : ℝ) * (q : ℝ) ≤ X := by
                  exact ⟨hqcond.1, by simpa [Nat.cast_mul] using hqcond.2⟩
                simp [pairTerm, hnint, hqcond, hqcond', Nat.cast_mul]
              · rw [if_neg hqcond]
                have hqcond' : ¬(2 ≤ q ∧ (n : ℝ) * (q : ℝ) ≤ X) := by
                  intro h
                  apply hqcond
                  exact ⟨h.1, by simpa [Nat.cast_mul] using h.2⟩
                simp [pairTerm, hnint, hqcond', Nat.cast_mul]
            · rw [if_neg hnint]
              simp [pairTerm, hnint]
      _ = (∑ n ∈ s, if x ≤ (n : ℝ) ∧ (n : ℝ) ≤ X then erdos_weight n else 0) -
            ∑ n ∈ s, ∑ q ∈ s, pairTerm (n, q) := by
          rw [Finset.sum_sub_distrib]
      _ = (∑ n ∈ s, if x ≤ (n : ℝ) ∧ (n : ℝ) ≤ X then erdos_weight n else 0) -
            ∑ p ∈ s.product s, pairTerm p := by
          simpa using congrArg
            (fun z => (∑ n ∈ s,
              if x ≤ (n : ℝ) ∧ (n : ℝ) ≤ X then erdos_weight n else 0) - z)
            (Finset.sum_product (s := s) (t := s)
              (f := fun p : ℕ × ℕ => pairTerm p)).symm
  have hright : cut_capacity x X =
      ∑ r ∈ s,
        if x ≤ (r : ℝ) ∧ (r : ℝ) ≤ X then
          coeff r * (∑ q ∈ r.divisors,
            if (((r / q : ℕ) : ℝ) < x) then ArithmeticFunction.vonMangoldt q else 0)
        else 0 := by
    rw [cut_capacity]
    calc
      (∑' r : ℕ,
        if x ≤ (r : ℝ) ∧ (r : ℝ) ≤ X then
          (1 / ((r : ℝ) * (Real.log (r : ℝ)) ^ 2)) *
            (∑ q ∈ r.divisors,
              if (((r / q : ℕ) : ℝ) < x) then ArithmeticFunction.vonMangoldt q else 0)
        else 0)
          = ∑ r ∈ s,
              if x ≤ (r : ℝ) ∧ (r : ℝ) ≤ X then
                (1 / ((r : ℝ) * (Real.log (r : ℝ)) ^ 2)) *
                  (∑ q ∈ r.divisors,
                    if (((r / q : ℕ) : ℝ) < x) then ArithmeticFunction.vonMangoldt q else 0)
              else 0 := by
            exact tsum_eq_sum (s := s) (fun r hr => by
              rw [if_neg]
              intro hrx
              apply hr
              simp only [s, Finset.mem_range]
              have hrleceil : r ≤ ⌈X⌉₊ := by
                exact_mod_cast (le_trans hrx.2 (Nat.le_ceil X))
              omega)
      _ = ∑ r ∈ s,
          if x ≤ (r : ℝ) ∧ (r : ℝ) ≤ X then
            coeff r * (∑ q ∈ r.divisors,
              if (((r / q : ℕ) : ℝ) < x) then ArithmeticFunction.vonMangoldt q else 0)
          else 0 := by
            apply Finset.sum_congr rfl
            intro r hr
            by_cases hrint : x ≤ (r : ℝ) ∧ (r : ℝ) ≤ X
            · simp [coeff, hrint]
            · simp [hrint]
  have hbase_point (r : ℕ) (hr : x ≤ (r : ℝ) ∧ (r : ℝ) ≤ X) :
      erdos_weight r = coeff r * (∑ q ∈ r.divisors, ArithmeticFunction.vonMangoldt q) := by
    have hr_gt_one : (1 : ℝ) < (r : ℝ) := by linarith [le_trans hx hr.1]
    have hlog_ne : Real.log (r : ℝ) ≠ 0 := (Real.log_pos hr_gt_one).ne'
    rw [von_mangoldt_divisor_sum, erdos_weight]
    dsimp [coeff]
    field_simp [hlog_ne]
  have hbase_sum :
      (∑ n ∈ s, if x ≤ (n : ℝ) ∧ (n : ℝ) ≤ X then erdos_weight n else 0) =
        ∑ r ∈ s,
          if x ≤ (r : ℝ) ∧ (r : ℝ) ≤ X then
            coeff r * (∑ q ∈ r.divisors, ArithmeticFunction.vonMangoldt q)
          else 0 := by
    apply Finset.sum_congr rfl
    intro r hr
    by_cases hrint : x ≤ (r : ℝ) ∧ (r : ℝ) ≤ X
    · rw [if_pos hrint, if_pos hrint, hbase_point r hrint]
    · simp [hrint]
  have hpair_fiber (r : ℕ) (hrint : x ≤ (r : ℝ) ∧ (r : ℝ) ≤ X)
      (p : ℕ × ℕ) (hp : p ∈ (s.product s).filter (fun p : ℕ × ℕ => p.1 * p.2 = r)) :
      pairTerm p =
        if 2 ≤ p.2 ∧ x ≤ (p.1 : ℝ) then coeff r * ArithmeticFunction.vonMangoldt p.2 else 0 := by
    have hprod : p.1 * p.2 = r := (Finset.mem_filter.mp hp).2
    by_cases hcond : 2 ≤ p.2 ∧ x ≤ (p.1 : ℝ)
    · have hp2_ge_one : 1 ≤ p.2 := by omega
      have hp1_le_prod : p.1 ≤ p.1 * p.2 := Nat.le_mul_of_pos_right p.1 hp2_ge_one
      have hp1_le_X : (p.1 : ℝ) ≤ X := by
        have : (p.1 : ℝ) ≤ ((p.1 * p.2 : ℕ) : ℝ) := by exact_mod_cast hp1_le_prod
        rw [hprod] at this
        exact le_trans this hrint.2
      have hprod_le_X : (((p.1 * p.2 : ℕ) : ℝ) ≤ X) := by simpa [hprod] using hrint.2
      have hprod_le_X' : (p.1 : ℝ) * (p.2 : ℝ) ≤ X := by
        simpa [Nat.cast_mul] using hprod_le_X
      have hcond' : 2 ≤ p.2 ∧ (((p.1 * p.2 : ℕ) : ℝ) ≤ X) := ⟨hcond.1, hprod_le_X⟩
      have hcond'' : 2 ≤ p.2 ∧ (p.1 : ℝ) * (p.2 : ℝ) ≤ X := ⟨hcond.1, hprod_le_X'⟩
      have houter : x ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ X := ⟨hcond.2, hp1_le_X⟩
      have hprod_coeff : coeff (p.1 * p.2) = coeff r := by rw [hprod]
      simp [pairTerm, houter, hcond', hcond'', hprod_coeff, Nat.cast_mul]
    · have hnot_outer_or_inner :
          ¬(x ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ X) ∨
            ¬(2 ≤ p.2 ∧ (((p.1 * p.2 : ℕ) : ℝ) ≤ X)) := by
        by_cases houter : x ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ X
        · right
          intro hinner
          apply hcond
          exact ⟨hinner.1, houter.1⟩
        · exact Or.inl houter
      rcases hnot_outer_or_inner with houter | hinner
      · simp [pairTerm, houter, hcond]
      · have hinner' : ¬(2 ≤ p.2 ∧ (p.1 : ℝ) * (p.2 : ℝ) ≤ X) := by
          intro h
          apply hinner
          exact ⟨h.1, by simpa [Nat.cast_mul] using h.2⟩
        simp [pairTerm, hinner', hcond, Nat.cast_mul]
  have hbij_sum (r : ℕ) (hrmem : r ∈ s) (hrint : x ≤ (r : ℝ) ∧ (r : ℝ) ≤ X) :
      (∑ p ∈ ((s.product s).filter (fun p : ℕ × ℕ => p.1 * p.2 = r)).filter
          (fun p : ℕ × ℕ => 2 ≤ p.2 ∧ x ≤ (p.1 : ℝ)),
          coeff r * ArithmeticFunction.vonMangoldt p.2) =
        ∑ q ∈ r.divisors.filter (fun q : ℕ => 2 ≤ q ∧ x ≤ ((r / q : ℕ) : ℝ)),
          coeff r * ArithmeticFunction.vonMangoldt q := by
    refine Finset.sum_bij' (fun p hp => p.2) (fun q hq => (r / q, q)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      rcases hp with ⟨hpfiber, hpcond⟩
      have hprod : p.1 * p.2 = r := hpfiber.2
      have hr_ne : r ≠ 0 := by
        have : (0 : ℝ) < (r : ℝ) := by linarith [hx, hrint.1]
        exact_mod_cast this.ne'
      have hp2pos : 0 < p.2 := by omega
      have hp2dvd : p.2 ∣ r := by
        refine ⟨p.1, ?_⟩
        rw [mul_comm, hprod]
      have hp1_eq : p.1 = r / p.2 := by
        rw [← hprod]
        simp [hp2pos]
      constructor
      · exact Nat.mem_divisors.mpr ⟨hp2dvd, hr_ne⟩
      · constructor
        · exact hpcond.1
        · simpa [← hp1_eq] using hpcond.2
    · intro q hq
      simp only [Finset.mem_filter] at hq ⊢
      rcases hq with ⟨hqdivmem, hqcond⟩
      have hqdiv : q ∣ r := (Nat.mem_divisors.mp hqdivmem).1
      have hr_ne : r ≠ 0 := (Nat.mem_divisors.mp hqdivmem).2
      have hprod : (r / q) * q = r := Nat.div_mul_cancel hqdiv
      have hqle : q ≤ r := Nat.le_of_dvd (Nat.pos_of_ne_zero hr_ne) hqdiv
      have hdivle : r / q ≤ r := Nat.div_le_self r q
      have hr_lt : r < ⌈X⌉₊ + 1 := by simpa [s, Finset.mem_range] using hrmem
      have hqmems : q ∈ s := by simp only [s, Finset.mem_range]; omega
      have hdivmems : r / q ∈ s := by simp only [s, Finset.mem_range]; omega
      constructor
      · constructor
        · exact Finset.mem_product.mpr ⟨hdivmems, hqmems⟩
        · exact hprod
      · exact hqcond
    · intro p hp
      simp only [Finset.mem_filter] at hp
      rcases hp with ⟨hpfiber, hpcond⟩
      have hprod : p.1 * p.2 = r := hpfiber.2
      have hp2pos : 0 < p.2 := by omega
      have hp1_eq : r / p.2 = p.1 := by rw [← hprod]; simp [hp2pos]
      ext
      · exact hp1_eq
      · rfl
    · intro q hq
      rfl
    · intro p hp
      rfl
  have hfiber_high (r : ℕ) (hrmem : r ∈ s) (hrint : x ≤ (r : ℝ) ∧ (r : ℝ) ≤ X) :
      (∑ p ∈ (s.product s).filter (fun p : ℕ × ℕ => p.1 * p.2 = r), pairTerm p) =
        coeff r * (∑ q ∈ r.divisors,
          if 2 ≤ q ∧ x ≤ ((r / q : ℕ) : ℝ) then ArithmeticFunction.vonMangoldt q else 0) := by
    calc
      (∑ p ∈ (s.product s).filter (fun p : ℕ × ℕ => p.1 * p.2 = r), pairTerm p)
          = ∑ p ∈ (s.product s).filter (fun p : ℕ × ℕ => p.1 * p.2 = r),
              if 2 ≤ p.2 ∧ x ≤ (p.1 : ℝ) then
                coeff r * ArithmeticFunction.vonMangoldt p.2
              else 0 := by
            apply Finset.sum_congr rfl
            intro p hp
            exact hpair_fiber r hrint p hp
      _ = ∑ p ∈ ((s.product s).filter (fun p : ℕ × ℕ => p.1 * p.2 = r)).filter
              (fun p : ℕ × ℕ => 2 ≤ p.2 ∧ x ≤ (p.1 : ℝ)),
              coeff r * ArithmeticFunction.vonMangoldt p.2 := by
            exact (Finset.sum_filter (s := (s.product s).filter (fun p : ℕ × ℕ => p.1 * p.2 = r))
              (p := fun p : ℕ × ℕ => 2 ≤ p.2 ∧ x ≤ (p.1 : ℝ))
              (f := fun p : ℕ × ℕ => coeff r * ArithmeticFunction.vonMangoldt p.2)).symm
      _ = ∑ q ∈ r.divisors.filter (fun q : ℕ => 2 ≤ q ∧ x ≤ ((r / q : ℕ) : ℝ)),
              coeff r * ArithmeticFunction.vonMangoldt q := hbij_sum r hrmem hrint
      _ = coeff r * (∑ q ∈ r.divisors,
          if 2 ≤ q ∧ x ≤ ((r / q : ℕ) : ℝ) then ArithmeticFunction.vonMangoldt q else 0) := by
            rw [Finset.mul_sum]
            simpa [mul_ite] using
              (Finset.sum_filter (s := r.divisors)
                (p := fun q : ℕ => 2 ≤ q ∧ x ≤ ((r / q : ℕ) : ℝ))
                (f := fun q : ℕ => coeff r * ArithmeticFunction.vonMangoldt q))
  have hfiber_zero (r : ℕ) (hrnot : ¬(x ≤ (r : ℝ) ∧ (r : ℝ) ≤ X)) :
      (∑ p ∈ (s.product s).filter (fun p : ℕ × ℕ => p.1 * p.2 = r), pairTerm p) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have hprod : p.1 * p.2 = r := (Finset.mem_filter.mp hp).2
    by_cases houter : x ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ X
    · by_cases hinner : 2 ≤ p.2 ∧ (((p.1 * p.2 : ℕ) : ℝ) ≤ X)
      · have hp2_ge_one : 1 ≤ p.2 := by omega
        have hp1_le_prod : p.1 ≤ p.1 * p.2 := Nat.le_mul_of_pos_right p.1 hp2_ge_one
        have hxle_r : x ≤ (r : ℝ) := by
          have : (p.1 : ℝ) ≤ ((p.1 * p.2 : ℕ) : ℝ) := by exact_mod_cast hp1_le_prod
          rw [hprod] at this
          exact le_trans houter.1 this
        have hrleX : (r : ℝ) ≤ X := by simpa [hprod] using hinner.2
        exact False.elim (hrnot ⟨hxle_r, hrleX⟩)
      · have hinner' : ¬(2 ≤ p.2 ∧ (p.1 : ℝ) * (p.2 : ℝ) ≤ X) := by
          intro h
          apply hinner
          exact ⟨h.1, by simpa [Nat.cast_mul] using h.2⟩
        simp [pairTerm, houter, hinner', Nat.cast_mul]
    · simp [pairTerm, houter]
  have hpair_zero_notmem (p : ℕ × ℕ) (hp : p ∈ s.product s)
      (hprodmem : ¬ p.1 * p.2 ∈ s) : pairTerm p = 0 := by
    by_cases houter : x ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ X
    · by_cases hinner : 2 ≤ p.2 ∧ (((p.1 * p.2 : ℕ) : ℝ) ≤ X)
      · apply False.elim
        apply hprodmem
        simp only [s, Finset.mem_range]
        have hleceil : p.1 * p.2 ≤ ⌈X⌉₊ := by
          exact_mod_cast (le_trans hinner.2 (Nat.le_ceil X))
        omega
      · have hinner' : ¬(2 ≤ p.2 ∧ (p.1 : ℝ) * (p.2 : ℝ) ≤ X) := by
          intro h
          apply hinner
          exact ⟨h.1, by simpa [Nat.cast_mul] using h.2⟩
        simp [pairTerm, houter, hinner', Nat.cast_mul]
    · simp [pairTerm, houter]
  have hpair_sum :
      (∑ p ∈ s.product s, pairTerm p) =
        ∑ r ∈ s,
          if x ≤ (r : ℝ) ∧ (r : ℝ) ≤ X then
            coeff r * (∑ q ∈ r.divisors,
              if 2 ≤ q ∧ x ≤ ((r / q : ℕ) : ℝ) then ArithmeticFunction.vonMangoldt q else 0)
          else 0 := by
    calc
      (∑ p ∈ s.product s, pairTerm p)
          = ∑ p ∈ s.product s, if p.1 * p.2 ∈ s then pairTerm p else 0 := by
            apply Finset.sum_congr rfl
            intro p hp
            by_cases hprodmem : p.1 * p.2 ∈ s
            · simp [hprodmem]
            · rw [if_neg hprodmem, hpair_zero_notmem p hp hprodmem]
      _ = ∑ p ∈ (s.product s).filter (fun p : ℕ × ℕ => p.1 * p.2 ∈ s), pairTerm p := by
            exact (Finset.sum_filter (s := s.product s)
              (p := fun p : ℕ × ℕ => p.1 * p.2 ∈ s) (f := pairTerm)).symm
      _ = ∑ r ∈ s, ∑ p ∈ (s.product s).filter (fun p : ℕ × ℕ => p.1 * p.2 = r),
              pairTerm p := by
            exact (Finset.sum_fiberwise_eq_sum_filter (s.product s) s
              (fun p : ℕ × ℕ => p.1 * p.2) pairTerm).symm
      _ = ∑ r ∈ s,
          if x ≤ (r : ℝ) ∧ (r : ℝ) ≤ X then
            coeff r * (∑ q ∈ r.divisors,
              if 2 ≤ q ∧ x ≤ ((r / q : ℕ) : ℝ) then ArithmeticFunction.vonMangoldt q else 0)
          else 0 := by
            apply Finset.sum_congr rfl
            intro r hrmem
            by_cases hrint : x ≤ (r : ℝ) ∧ (r : ℝ) ≤ X
            · rw [if_pos hrint, hfiber_high r hrmem hrint]
            · rw [if_neg hrint, hfiber_zero r hrint]
  have hfinal_point (r : ℕ) (hrint : x ≤ (r : ℝ) ∧ (r : ℝ) ≤ X) :
      coeff r * (∑ q ∈ r.divisors, ArithmeticFunction.vonMangoldt q) -
        coeff r * (∑ q ∈ r.divisors,
          if 2 ≤ q ∧ x ≤ ((r / q : ℕ) : ℝ) then ArithmeticFunction.vonMangoldt q else 0) =
        coeff r * (∑ q ∈ r.divisors,
          if ((r / q : ℕ) : ℝ) < x then ArithmeticFunction.vonMangoldt q else 0) := by
    have hdiv_split :
        (∑ q ∈ r.divisors, ArithmeticFunction.vonMangoldt q) -
          (∑ q ∈ r.divisors,
            if 2 ≤ q ∧ x ≤ ((r / q : ℕ) : ℝ) then ArithmeticFunction.vonMangoldt q else 0) =
          ∑ q ∈ r.divisors,
            if ((r / q : ℕ) : ℝ) < x then ArithmeticFunction.vonMangoldt q else 0 := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro q hq
      by_cases hlt : ((r / q : ℕ) : ℝ) < x
      · have hnle : ¬ x ≤ ((r / q : ℕ) : ℝ) := not_le_of_gt hlt
        simp [hlt, hnle]
      · have hge : x ≤ ((r / q : ℕ) : ℝ) := le_of_not_gt hlt
        by_cases hq2 : 2 ≤ q
        · simp [hlt, hge, hq2]
        · have hqpos : 0 < q := Nat.pos_of_mem_divisors hq
          have hqeq : q = 1 := by omega
          simp [hqeq]
    rw [← mul_sub, hdiv_split]
  rw [hleft_expand, hright, hbase_sum, hpair_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r hrmem
  by_cases hrint : x ≤ (r : ℝ) ∧ (r : ℝ) ≤ X
  · rw [if_pos hrint, if_pos hrint, if_pos hrint]
    exact hfinal_point r hrint
  · rw [if_neg hrint, if_neg hrint, if_neg hrint]
    ring

lemma finite_chain_cut_bound (A : Set ℕ) (x X : ℝ) (hx : 2 ≤ x)
    (hprim : primitive_set A) (hsupp : supported_in_interval A x X) :
    erdos_sum A ≤ cut_capacity x X := by
  calc
    erdos_sum A ≤ ∑' n : ℕ, finite_chain_initial_mass x X n :=
      finite_chain_erdos_le_initial_mass A x X hx hprim hsupp
    _ = cut_capacity x X :=
      finite_chain_initial_mass_sum_eq_cut_capacity x X hx

lemma cut_capacity_le_tail_majorant (x X : ℝ) (hx : 2 ≤ x) :
    cut_capacity x X ≤ tail_majorant x := by
  rw [cut_capacity]
  apply tsum_le_of_sum_le'
  · rw [tail_majorant]
    apply tsum_nonneg
    intro n
    split_ifs with hn
    · apply mul_nonneg
      · positivity
      · rw [mangoldt_tail_sum]
        apply tsum_nonneg
        intro q
        split_ifs
        · rw [mangoldt_tail_term]
          exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
        · norm_num
    · norm_num
  · intro s
    let M : ℕ := ⌈X⌉₊ + 1
    let ns : Finset ℕ := (Finset.range ⌈x⌉₊).filter (fun n => 1 ≤ n ∧ (n : ℝ) < x)
    let qs : Finset ℕ := Finset.range M
    let pairs : Finset (ℕ × ℕ) := ns.product qs
    let pairTerm : ℕ × ℕ → ℝ := fun p =>
      (1 / (p.1 : ℝ)) *
        (if max (2 : ℝ) (x / (p.1 : ℝ)) ≤ (p.2 : ℝ) then
          mangoldt_tail_term p.1 p.2 else 0)
    have hpair_nonneg : ∀ p, 0 ≤ pairTerm p := by
      intro p
      simp only [pairTerm]
      apply mul_nonneg
      · positivity
      · split_ifs
        · rw [mangoldt_tail_term]
          exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
        · norm_num
    have hD_sum (r : ℕ) :
        (Real.log (r : ℝ) ^ 2)⁻¹ * (r : ℝ)⁻¹ *
            (∑ q ∈ r.divisors,
              if ((r / q : ℕ) : ℝ) < x then ArithmeticFunction.vonMangoldt q else 0) =
          ∑ q ∈ r.divisors.filter (fun q => ((r / q : ℕ) : ℝ) < x),
            (Real.log (r : ℝ) ^ 2)⁻¹ * (r : ℝ)⁻¹ *
              ArithmeticFunction.vonMangoldt q := by
      rw [Finset.mul_sum]
      simpa [mul_ite] using
        (Finset.sum_filter (s := r.divisors)
          (p := fun q : ℕ => ((r / q : ℕ) : ℝ) < x)
          (f := fun q : ℕ =>
            (Real.log (r : ℝ) ^ 2)⁻¹ * (r : ℝ)⁻¹ *
              ArithmeticFunction.vonMangoldt q)).symm
    have hterm (r q : ℕ) (hrx : x ≤ (r : ℝ))
        (hq : q ∈ r.divisors.filter (fun q => ((r / q : ℕ) : ℝ) < x)) :
        (Real.log (r : ℝ) ^ 2)⁻¹ * (r : ℝ)⁻¹ *
            ArithmeticFunction.vonMangoldt q = pairTerm (r / q, q) := by
      have hqdiv : q ∣ r := (Nat.mem_divisors.mp (Finset.mem_filter.mp hq).1).1
      have hqpos : 0 < q := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hq).1
      have hprod : (r / q) * q = r := Nat.div_mul_cancel hqdiv
      have hcast : (((r / q) * q : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast hprod
      have hnlt : ((r / q : ℕ) : ℝ) < x := (Finset.mem_filter.mp hq).2
      have hrpos : 0 < r := by
        have : (0 : ℝ) < (r : ℝ) := by linarith
        exact_mod_cast this
      have hqle : q ≤ r := Nat.le_of_dvd hrpos hqdiv
      have hnpos : 0 < r / q := Nat.div_pos hqle hqpos
      have hqtwo : (2 : ℝ) ≤ (q : ℝ) := by
        by_contra hnot
        have hq_lt_two : q < 2 := by exact_mod_cast lt_of_not_ge hnot
        have hq_le_one : q ≤ 1 := Nat.lt_succ_iff.mp hq_lt_two
        have hq_eq_one : q = 1 := Nat.le_antisymm hq_le_one hqpos
        have hr_eq : r / q = r := by simp [hq_eq_one]
        rw [hr_eq] at hnlt
        linarith
      have hxdiv : x / ((r / q : ℕ) : ℝ) ≤ (q : ℝ) := by
        have hnpos_real : 0 < ((r / q : ℕ) : ℝ) := by exact_mod_cast hnpos
        rw [div_le_iff₀ hnpos_real]
        calc
          x ≤ (r : ℝ) := hrx
          _ = (q : ℝ) * ((r / q : ℕ) : ℝ) := by
            rw [← hcast]
            simp [Nat.cast_mul, mul_comm]
      have hthresh : max (2 : ℝ) (x / ((r / q : ℕ) : ℝ)) ≤ (q : ℝ) :=
        max_le hqtwo hxdiv
      simp only [pairTerm]
      rw [if_pos hthresh, mangoldt_tail_term]
      rw [← hcast]
      simp only [Nat.cast_mul]
      ring_nf
    have hmem_pair (r q : ℕ) (hr : x ≤ (r : ℝ) ∧ (r : ℝ) ≤ X)
        (hq : q ∈ r.divisors.filter (fun q => ((r / q : ℕ) : ℝ) < x)) :
        (r / q, q) ∈ pairs := by
      have hqdiv : q ∣ r := (Nat.mem_divisors.mp (Finset.mem_filter.mp hq).1).1
      have hqpos : 0 < q := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hq).1
      have hnlt : ((r / q : ℕ) : ℝ) < x := (Finset.mem_filter.mp hq).2
      have hrpos : 0 < r := by
        have : (0 : ℝ) < (r : ℝ) := by linarith
        exact_mod_cast this
      have hqle : q ≤ r := Nat.le_of_dvd hrpos hqdiv
      have hnpos : 0 < r / q := Nat.div_pos hqle hqpos
      have hnone : 1 ≤ r / q := Nat.succ_le_of_lt hnpos
      have hnltceil : r / q < ⌈x⌉₊ := by
        exact_mod_cast (lt_of_lt_of_le hnlt (Nat.le_ceil x))
      have hq_le_X : (q : ℝ) ≤ X := by
        have hqr : (q : ℝ) ≤ (r : ℝ) := by exact_mod_cast hqle
        linarith
      have hq_le_ceil : q ≤ ⌈X⌉₊ := by
        exact_mod_cast (le_trans hq_le_X (Nat.le_ceil X))
      have hq_lt_M : q < M := by
        dsimp [M]
        omega
      simp [pairs, ns, qs, hnltceil, hnone, hnlt, hq_lt_M]
    have hper (r : ℕ) :
        (if x ≤ (r : ℝ) ∧ (r : ℝ) ≤ X then
          1 / ((r : ℝ) * Real.log (r : ℝ) ^ 2) *
            ∑ q ∈ r.divisors,
              if ((r / q : ℕ) : ℝ) < x then ArithmeticFunction.vonMangoldt q else 0
        else 0) ≤
          ∑ p ∈ pairs.filter (fun p => p.1 * p.2 = r), pairTerm p := by
      by_cases hr : x ≤ (r : ℝ) ∧ (r : ℝ) ≤ X
      · rw [if_pos hr]
        calc
          1 / ((r : ℝ) * Real.log (r : ℝ) ^ 2) *
              (∑ q ∈ r.divisors,
                if ((r / q : ℕ) : ℝ) < x then ArithmeticFunction.vonMangoldt q else 0)
              = (Real.log (r : ℝ) ^ 2)⁻¹ * (r : ℝ)⁻¹ *
                  (∑ q ∈ r.divisors,
                    if ((r / q : ℕ) : ℝ) < x then ArithmeticFunction.vonMangoldt q else 0) := by
                ring_nf
          _ = ∑ q ∈ r.divisors.filter (fun q => ((r / q : ℕ) : ℝ) < x),
                (Real.log (r : ℝ) ^ 2)⁻¹ * (r : ℝ)⁻¹ *
                  ArithmeticFunction.vonMangoldt q := hD_sum r
          _ = ∑ q ∈ r.divisors.filter (fun q => ((r / q : ℕ) : ℝ) < x),
                pairTerm (r / q, q) := by
              apply Finset.sum_congr rfl
              intro q hq
              exact hterm r q hr.1 hq
          _ = ∑ p ∈ (r.divisors.filter (fun q => ((r / q : ℕ) : ℝ) < x)).image
                (fun q => (r / q, q)), pairTerm p := by
              rw [Finset.sum_image]
              intro a _ b _ hab
              exact Prod.ext_iff.mp hab |>.2
          _ ≤ ∑ p ∈ pairs.filter (fun p => p.1 * p.2 = r), pairTerm p := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro p hp
                rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
                have hqdiv : q ∣ r := (Nat.mem_divisors.mp (Finset.mem_filter.mp hq).1).1
                have hprod : (r / q) * q = r := Nat.div_mul_cancel hqdiv
                simp [hmem_pair r q hr hq, hprod]
              · intro p _ _
                exact hpair_nonneg p
      · rw [if_neg hr]
        exact Finset.sum_nonneg (fun p _ => hpair_nonneg p)
    have hsum_le :
        (∑ i ∈ s,
          if x ≤ (i : ℝ) ∧ (i : ℝ) ≤ X then
            1 / ((i : ℝ) * Real.log (i : ℝ) ^ 2) *
              ∑ q ∈ i.divisors,
                if ((i / q : ℕ) : ℝ) < x then ArithmeticFunction.vonMangoldt q else 0
          else 0) ≤ ∑ p ∈ pairs, pairTerm p := by
      calc
        (∑ i ∈ s,
          if x ≤ (i : ℝ) ∧ (i : ℝ) ≤ X then
            1 / ((i : ℝ) * Real.log (i : ℝ) ^ 2) *
              ∑ q ∈ i.divisors,
                if ((i / q : ℕ) : ℝ) < x then ArithmeticFunction.vonMangoldt q else 0
          else 0)
            ≤ ∑ i ∈ s, ∑ p ∈ pairs.filter (fun p => p.1 * p.2 = i), pairTerm p := by
              apply Finset.sum_le_sum
              intro i _
              exact hper i
        _ = ∑ p ∈ pairs.filter (fun p => p.1 * p.2 ∈ s), pairTerm p := by
          exact Finset.sum_fiberwise_eq_sum_filter pairs s
            (fun p : ℕ × ℕ => p.1 * p.2) pairTerm
        _ ≤ ∑ p ∈ pairs, pairTerm p := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            exact (Finset.mem_filter.mp hp).1
          · intro p _ _
            exact hpair_nonneg p
    have htail_eq : tail_majorant x =
        ∑ n ∈ ns,
          if 1 ≤ n ∧ (n : ℝ) < x then
            (1 / (n : ℝ)) * mangoldt_tail_sum n (max (2 : ℝ) (x / (n : ℝ)))
          else 0 := by
      rw [tail_majorant]
      exact tsum_eq_sum (s := ns) (fun n hn => by
        split_ifs with h
        · exfalso
          apply hn
          exact Finset.mem_filter.mpr
            ⟨by
              have hltceil : n < ⌈x⌉₊ := by
                exact_mod_cast (lt_of_lt_of_le h.2 (Nat.le_ceil x))
              simpa using hltceil, h⟩
        · rfl)
    have hfinite_tail_le : (∑ p ∈ pairs, pairTerm p) ≤ tail_majorant x := by
      rw [htail_eq]
      change (∑ p ∈ ns ×ˢ qs, pairTerm p) ≤
        ∑ n ∈ ns,
          if 1 ≤ n ∧ (n : ℝ) < x then
            (1 / (n : ℝ)) * mangoldt_tail_sum n (max (2 : ℝ) (x / (n : ℝ)))
          else 0
      rw [Finset.sum_product]
      apply Finset.sum_le_sum
      intro n hn
      have hnmem : n < ⌈x⌉₊ ∧ 1 ≤ n ∧ (n : ℝ) < x := by simpa [ns] using hn
      have hnprop : 1 ≤ n ∧ (n : ℝ) < x := hnmem.2
      rw [if_pos hnprop]
      simp only [pairTerm]
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (mangoldt_tail_finite_sum_le n hnprop.1 (max (2 : ℝ) (x / (n : ℝ)))
          (le_max_left _ _) qs) (by positivity)
    exact hsum_le.trans hfinite_tail_le

lemma tail_majorant_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x -> tail_majorant x ≤ 1 + C / Real.log x := by
  classical
  obtain ⟨D, hD_nonneg, hD_bound⟩ := mangoldt_tail_upper_bound
  let K : ℝ := 1 + Real.log (2 : ℝ)
  let C : ℝ := K + D + K * D / Real.log (2 : ℝ)
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hK_nonneg : 0 ≤ K := by
    dsimp [K]
    positivity
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC_nonneg, ?_⟩
  intro x hx
  let N : ℕ := ⌈x⌉₊
  let L : ℝ := Real.log x
  let A : ℝ := 1 / L + D / L ^ 2
  have hx_pos : 0 < x := by linarith
  have hL_pos : 0 < L := by
    dsimp [L]
    exact Real.log_pos (by linarith)
  have hlog2_le_L : Real.log (2 : ℝ) ≤ L := by
    dsimp [L]
    exact Real.log_le_log (by norm_num) hx
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    positivity
  have hfinite : tail_majorant x =
      ∑ n ∈ Finset.range N,
        if 1 ≤ n ∧ (n : ℝ) < x then
          (1 / (n : ℝ)) * mangoldt_tail_sum n (max (2 : ℝ) (x / (n : ℝ)))
        else 0 := by
    unfold tail_majorant
    dsimp [N]
    refine tsum_eq_sum (L := SummationFilter.unconditional ℕ)
      (s := Finset.range ⌈x⌉₊)
      (f := fun n : ℕ =>
        if 1 ≤ n ∧ (n : ℝ) < x then
          (1 / (n : ℝ)) * mangoldt_tail_sum n (max (2 : ℝ) (x / (n : ℝ)))
        else 0) ?_
    intro n hn
    have hn_not_lt_x : ¬ (n : ℝ) < x := by
      intro hnx
      have hn_lt_ceil : n < ⌈x⌉₊ := by
        by_contra hnot
        have hceil_le_n : ⌈x⌉₊ ≤ n := le_of_not_gt hnot
        have hx_le_n : x ≤ (n : ℝ) := by
          exact (Nat.le_ceil x).trans (Nat.cast_le.mpr hceil_le_n)
        exact (not_lt_of_ge hx_le_n) hnx
      exact hn (Finset.mem_range.mpr hn_lt_ceil)
    simp [hn_not_lt_x]
  have hterm_le : ∀ n : ℕ,
      (if 1 ≤ n ∧ (n : ℝ) < x then
        (1 / (n : ℝ)) * mangoldt_tail_sum n (max (2 : ℝ) (x / (n : ℝ)))
      else 0) ≤
      (if 1 ≤ n ∧ (n : ℝ) < x then (1 / (n : ℝ)) * A else 0) := by
    intro n
    by_cases hn : 1 ≤ n ∧ (n : ℝ) < x
    · have hn_pos_nat : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn.1
      have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn_pos_nat
      let y : ℝ := max (2 : ℝ) (x / (n : ℝ))
      have hy : 2 ≤ y := by
        dsimp [y]
        exact le_max_left _ _
      have hxy : x ≤ (n : ℝ) * y := by
        have hdiv_le : x / (n : ℝ) ≤ y := by
          dsimp [y]
          exact le_max_right _ _
        calc
          x = (n : ℝ) * (x / (n : ℝ)) := by
            field_simp [hn_pos.ne']
          _ ≤ (n : ℝ) * y := mul_le_mul_of_nonneg_left hdiv_le (le_of_lt hn_pos)
      have hlog_ge : L ≤ Real.log ((n : ℝ) * y) := by
        dsimp [L]
        exact Real.log_le_log hx_pos hxy
      have hlog_pos : 0 < Real.log ((n : ℝ) * y) := hL_pos.trans_le hlog_ge
      have htail := (hD_bound n hn.1 y hy).2
      have hone : 1 / Real.log ((n : ℝ) * y) ≤ 1 / L := by
        exact one_div_le_one_div_of_le hL_pos hlog_ge
      have hsquare : D / (Real.log ((n : ℝ) * y)) ^ 2 ≤ D / L ^ 2 := by
        have hsquares : L ^ 2 ≤ (Real.log ((n : ℝ) * y)) ^ 2 := by
          nlinarith [hlog_ge, le_of_lt hL_pos, le_of_lt hlog_pos]
        exact div_le_div_of_nonneg_left hD_nonneg (sq_pos_of_pos hL_pos) hsquares
      have htail_A : mangoldt_tail_sum n y ≤ A := by
        calc
          mangoldt_tail_sum n y ≤
              1 / Real.log ((n : ℝ) * y) + D / (Real.log ((n : ℝ) * y)) ^ 2 := htail
          _ ≤ 1 / L + D / L ^ 2 := add_le_add hone hsquare
          _ = A := by rfl
      have hmul := mul_le_mul_of_nonneg_left htail_A (by positivity : 0 ≤ 1 / (n : ℝ))
      simpa [hn, y, A] using hmul
    · simp [hn]
  have hsum_A :
      (∑ n ∈ Finset.range N,
        if 1 ≤ n ∧ (n : ℝ) < x then (1 / (n : ℝ)) * A else 0) ≤
        ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) * A := by
    calc
      (∑ n ∈ Finset.range N,
        if 1 ≤ n ∧ (n : ℝ) < x then (1 / (n : ℝ)) * A else 0) =
          ∑ n ∈ (Finset.range N).filter (fun n : ℕ => 1 ≤ n ∧ (n : ℝ) < x),
            (1 / (n : ℝ)) * A := by
            rw [Finset.sum_filter]
      _ ≤ ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) * A := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro n hn
          simp only [Finset.mem_filter, Finset.mem_range] at hn
          exact Finset.mem_Icc.mpr ⟨hn.2.1, Nat.le_of_lt hn.1⟩
        · intro n hnI hnnot
          positivity
  have hrecip_eq_harm :
      (∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ))) = (harmonic N : ℝ) := by
    simp [one_div, harmonic_eq_sum_Icc]
  have htail_le_HA : tail_majorant x ≤ (harmonic N : ℝ) * A := by
    calc
      tail_majorant x = ∑ n ∈ Finset.range N,
        if 1 ≤ n ∧ (n : ℝ) < x then
          (1 / (n : ℝ)) * mangoldt_tail_sum n (max (2 : ℝ) (x / (n : ℝ)))
        else 0 := hfinite
      _ ≤ ∑ n ∈ Finset.range N,
        if 1 ≤ n ∧ (n : ℝ) < x then (1 / (n : ℝ)) * A else 0 := by
          exact Finset.sum_le_sum (by intro n hn; exact hterm_le n)
      _ ≤ ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) * A := hsum_A
      _ = (harmonic N : ℝ) * A := by
        rw [← Finset.sum_mul, hrecip_eq_harm]
  have hN_lt_add_one : (N : ℝ) < x + 1 := by
    dsimp [N]
    exact Nat.ceil_lt_add_one (by linarith : 0 ≤ x)
  have hN_le_two_x : (N : ℝ) ≤ 2 * x := by
    nlinarith [hN_lt_add_one, hx]
  have hN_pos : 0 < (N : ℝ) := by
    have hx_le_N : x ≤ (N : ℝ) := by
      dsimp [N]
      exact Nat.le_ceil x
    linarith
  have hlogN_le : Real.log (N : ℝ) ≤ Real.log (2 : ℝ) + L := by
    have hlog_le := Real.log_le_log hN_pos hN_le_two_x
    have hlog_mul : Real.log (2 * x) = Real.log (2 : ℝ) + Real.log x := by
      rw [Real.log_mul] <;> positivity
    simpa [L, hlog_mul] using hlog_le
  have hH_le : (harmonic N : ℝ) ≤ L + K := by
    have hh := harmonic_le_one_add_log N
    calc
      (harmonic N : ℝ) ≤ 1 + Real.log (N : ℝ) := hh
      _ ≤ 1 + (Real.log (2 : ℝ) + L) := by linarith
      _ = L + K := by
        dsimp [K]
        ring
  have htail_le_main : tail_majorant x ≤ (L + K) * A :=
    le_trans htail_le_HA (mul_le_mul_of_nonneg_right hH_le hA_nonneg)
  have halg : (L + K) * A ≤ 1 + C / L := by
    have hKD_nonneg : 0 ≤ K * D := by positivity
    have hKD_div : K * D / L ≤ K * D / Real.log (2 : ℝ) := by
      exact div_le_div_of_nonneg_left hKD_nonneg hlog2_pos hlog2_le_L
    have hKD_sq : K * D / L ^ 2 ≤ (K * D / Real.log (2 : ℝ)) / L := by
      calc
        K * D / L ^ 2 = (K * D / L) / L := by
          field_simp [hL_pos.ne']
        _ ≤ (K * D / Real.log (2 : ℝ)) / L :=
          div_le_div_of_nonneg_right hKD_div (le_of_lt hL_pos)
    have hdecomp : (L + K) * A = 1 + (K + D) / L + K * D / L ^ 2 := by
      dsimp [A]
      field_simp [hL_pos.ne']
      ring
    have htarget : 1 + (K + D) / L + K * D / L ^ 2 ≤
        1 + (K + D) / L + (K * D / Real.log (2 : ℝ)) / L := by
      linarith
    have hcombine : 1 + (K + D) / L + (K * D / Real.log (2 : ℝ)) / L =
        1 + C / L := by
      dsimp [C]
      field_simp [hL_pos.ne']
      ring
    calc
      (L + K) * A = 1 + (K + D) / L + K * D / L ^ 2 := hdecomp
      _ ≤ 1 + (K + D) / L + (K * D / Real.log (2 : ℝ)) / L := htarget
      _ = 1 + C / L := hcombine
  exact le_trans htail_le_main halg

lemma finite_large_primitive_bound :
    ∃ C : ℝ, erdos1196_finite_bound C := by
  obtain ⟨C, hC_nonneg, hC_bound⟩ := tail_majorant_bound
  refine ⟨C, ⟨hC_nonneg, ?_⟩⟩
  intro x X hx _ A hprim hsupp
  calc
    erdos_sum A ≤ cut_capacity x X := finite_chain_cut_bound A x X hx hprim hsupp
    _ ≤ tail_majorant x := cut_capacity_le_tail_majorant x X hx
    _ ≤ 1 + C / Real.log x := hC_bound x hx

lemma finite_truncation_principle :
    (∃ C : ℝ, erdos1196_finite_bound C) -> ∃ C : ℝ, erdos1196_bound C := by
  rintro ⟨C, hC⟩
  refine ⟨C, ⟨hC.nonneg, ?_⟩⟩
  intro x hx A hprim hsupp
  have hnonneg : ∀ n : ℕ, 0 ≤ A.indicator erdos_weight n := by
    intro n
    by_cases hnA : n ∈ A
    · rw [Set.indicator_of_mem hnA]
      rw [erdos_weight]
      have hn_two : (2 : ℝ) ≤ (n : ℝ) := le_trans hx (hsupp n hnA)
      have hn_one : (1 : ℝ) ≤ (n : ℝ) := le_trans (by norm_num) hn_two
      exact div_nonneg zero_le_one
        (mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg hn_one))
    · rw [Set.indicator_of_notMem hnA]
  have hpartial_bound : ∀ N : ℕ,
      (∑ i ∈ Finset.range N, A.indicator erdos_weight i) ≤
        1 + C / Real.log x := by
    intro N
    let B : Set ℕ := A ∩ {n : ℕ | n < N}
    have hprimB : primitive_set B := by
      rw [primitive_set] at hprim ⊢
      exact hprim.subset (by intro n hn; exact hn.1)
    have hsuppB : supported_in_interval B x (max x (N : ℝ)) := by
      intro n hn
      refine ⟨hsupp n hn.1, ?_⟩
      exact le_trans (by exact_mod_cast Nat.le_of_lt hn.2) (le_max_right x (N : ℝ))
    have htsumB : erdos_sum B = ∑ i ∈ Finset.range N, B.indicator erdos_weight i := by
      rw [erdos_sum]
      exact tsum_eq_sum (s := Finset.range N) (fun n hn => by
        have hnB : n ∉ B := by
          intro h
          exact hn (Finset.mem_range.mpr h.2)
        simp [Set.indicator_of_notMem hnB])
    have hsum_eq :
        (∑ i ∈ Finset.range N, A.indicator erdos_weight i) = erdos_sum B := by
      rw [htsumB]
      apply Finset.sum_congr rfl
      intro i hi
      have hi_lt : i < N := Finset.mem_range.mp hi
      by_cases hiA : i ∈ A
      · have hiB : i ∈ B := ⟨hiA, hi_lt⟩
        simp [Set.indicator_of_mem hiA, Set.indicator_of_mem hiB]
      · have hiB : i ∉ B := by
          intro h
          exact hiA h.1
        simp [Set.indicator_of_notMem hiA, Set.indicator_of_notMem hiB]
    calc
      (∑ i ∈ Finset.range N, A.indicator erdos_weight i) = erdos_sum B := hsum_eq
      _ ≤ 1 + C / Real.log x :=
          hC.bound x (max x (N : ℝ)) hx (le_max_left x (N : ℝ)) B hprimB hsuppB
  have hsumm : Summable (fun n : ℕ => A.indicator erdos_weight n) :=
    summable_of_sum_range_le hnonneg hpartial_bound
  refine ⟨hsumm, ?_⟩
  simpa [erdos_sum] using hsumm.tsum_le_of_sum_range_le hpartial_bound

theorem erdos_sarkozy_szemeredi_1196 :
    ∃ C : ℝ, erdos1196_bound C :=
  finite_truncation_principle finite_large_primitive_bound

def prime_layer : Set ℕ :=
  {n : ℕ | Nat.Prime n}

noncomputable def modified_prime_power_redirected_finite (p : ℕ) (s : Finset ℕ) : ℝ :=
  ∑ k ∈ s, if 2 ≤ k then 1 / (((k : ℝ) ^ 2) * ((p : ℝ) ^ (k - 1))) else 0

noncomputable def modified_prime_power_redirected_sum (p : ℕ) : ℝ :=
  ∑' k : ℕ, if 2 ≤ k then 1 / (((k : ℝ) ^ 2) * ((p : ℝ) ^ (k - 1))) else 0

lemma mangoldt_dirichlet_series_finite_threshold_geometric_bound_local :
    ∀ u : ℝ, 0 < u -> ∀ N : ℕ,
      (∑ q ∈ Finset.range N,
        if (2 : ℝ) ≤ (q : ℝ) then
          ArithmeticFunction.vonMangoldt q / Real.rpow (q : ℝ) (1 + u)
        else 0) ≤ Real.log (2 : ℝ) / (Real.rpow (2 : ℝ) u - 1) := by
  intro u hu N
  have hsumm := mangoldt_dirichlet_series_summable_local u hu
  have hnonneg : ∀ q : ℕ,
      0 ≤ ArithmeticFunction.vonMangoldt q / Real.rpow (q : ℝ) (1 + u) := by
    intro q
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg q) (1 + u))
  have hseries :
      mangoldt_dirichlet_series u =
        ((- deriv riemannZeta ((1 + u : ℝ) : ℂ) /
          riemannZeta ((1 + u : ℝ) : ℂ)).re) := by
    simpa using congrArg Complex.re
      (mangoldt_dirichlet_series_eq_zeta_log_derivative u hu)
  calc
    (∑ q ∈ Finset.range N,
        if (2 : ℝ) ≤ (q : ℝ) then
          ArithmeticFunction.vonMangoldt q / Real.rpow (q : ℝ) (1 + u)
        else 0) ≤
        ∑ q ∈ Finset.range N,
          ArithmeticFunction.vonMangoldt q / Real.rpow (q : ℝ) (1 + u) := by
      refine Finset.sum_le_sum ?_
      intro q hq
      split_ifs
      · rfl
      · exact hnonneg q
    _ ≤ mangoldt_dirichlet_series u := by
      simpa [mangoldt_dirichlet_series] using
        hsumm.sum_le_tsum (Finset.range N) (fun q _ => hnonneg q)
    _ = ((- deriv riemannZeta ((1 + u : ℝ) : ℂ) /
          riemannZeta ((1 + u : ℝ) : ℂ)).re) := hseries
    _ ≤ Real.log (2 : ℝ) / (Real.rpow (2 : ℝ) u - 1) :=
      zeta_log_derivative_geometric_bound u hu

lemma two_power_kernel_midpoint_bound_local (t : ℝ) (ht : 0 < t) :
    t * Real.log (2 : ℝ) / (Real.rpow (2 : ℝ) t - 1) ≤
      Real.rpow (2 : ℝ) (-(t / 2)) := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let s : ℝ := Real.log (2 : ℝ) * t
  have hs_pos : 0 < s := by
    exact mul_pos hlog2_pos ht
  have hs_nonneg : 0 ≤ s := le_of_lt hs_pos
  have hden_pos : 0 < Real.rpow (2 : ℝ) t - 1 := by
    have hpow_gt_one : 1 < Real.rpow (2 : ℝ) t := by
      exact (Real.one_lt_rpow_iff (by norm_num : 0 ≤ (2 : ℝ))).2
        (Or.inl ⟨by norm_num, ht⟩)
    linarith
  have hs_le_exp : s ≤ Real.exp (s / 2) - Real.exp (-(s / 2)) := by
    have hhalf_nonneg : 0 ≤ s / 2 := by positivity
    have hsinh : s / 2 ≤ Real.sinh (s / 2) :=
      (Real.self_le_sinh_iff).2 hhalf_nonneg
    have hmul : 2 * (s / 2) ≤ 2 * Real.sinh (s / 2) := by
      exact mul_le_mul_of_nonneg_left hsinh (by norm_num)
    rw [Real.sinh_eq] at hmul
    linarith
  have hprod :
      Real.rpow (2 : ℝ) (-(t / 2)) * (Real.rpow (2 : ℝ) t - 1) =
        Real.exp (s / 2) - Real.exp (-(s / 2)) := by
    have hpow_t : Real.rpow (2 : ℝ) t = Real.exp s := by
      dsimp [s]
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) t]
    have hpow_half : Real.rpow (2 : ℝ) (-(t / 2)) = Real.exp (-(s / 2)) := by
      dsimp [s]
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) (-(t / 2))]
      ring_nf
    rw [hpow_t, hpow_half]
    calc
      Real.exp (-(s / 2)) * (Real.exp s - 1) =
          Real.exp (-(s / 2)) * Real.exp s - Real.exp (-(s / 2)) := by ring
      _ = Real.exp (s / 2) - Real.exp (-(s / 2)) := by
        rw [← Real.exp_add]
        ring_nf
  rw [div_le_iff₀ hden_pos]
  calc
    t * Real.log (2 : ℝ) = s := by
      dsimp [s]
      ring
    _ ≤ Real.exp (s / 2) - Real.exp (-(s / 2)) := hs_le_exp
    _ = Real.rpow (2 : ℝ) (-(t / 2)) * (Real.rpow (2 : ℝ) t - 1) := hprod.symm

lemma mangoldt_tail_prime_range_slack_local (p N : ℕ) (hp : 2 ≤ p) :
    (∑ q ∈ Finset.range N,
      if (2 : ℝ) ≤ (q : ℝ) then mangoldt_tail_term p q else 0) ≤
      1 / (Real.log (p : ℝ) + Real.log (2 : ℝ) / 2) := by
  have hm : 1 ≤ p := by omega
  have hp_pos : 0 < (p : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hp)
  have hlogp_pos : 0 < Real.log (p : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hp)
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hden_pos : 0 < Real.log (p : ℝ) + Real.log (2 : ℝ) / 2 := by positivity
  let F : ℝ → ℝ := fun t =>
    ∑ q ∈ Finset.range N,
      if (2 : ℝ) ≤ (q : ℝ) then
        (ArithmeticFunction.vonMangoldt q / (q : ℝ)) *
          (t * Real.rpow (((p * q : ℕ) : ℝ)) (-t))
      else 0
  have hterm_int : ∀ q ∈ Finset.range N,
      MeasureTheory.Integrable
        (fun t : ℝ =>
          if (2 : ℝ) ≤ (q : ℝ) then
            (ArithmeticFunction.vonMangoldt q / (q : ℝ)) *
              (t * Real.rpow (((p * q : ℕ) : ℝ)) (-t))
          else 0)
        (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
    intro q hq
    by_cases hqcond : (2 : ℝ) ≤ (q : ℝ)
    · have hq_nat : 2 ≤ q := by
        exact_mod_cast hqcond
      have hpq_two : 2 ≤ p * q := Nat.mul_le_mul hm hq_nat
      have hpq_pos : 0 < (((p * q : ℕ) : ℝ)) := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hpq_two)
      have hlog_pq_pos : 0 < Real.log (((p * q : ℕ) : ℝ)) := by
        apply Real.log_pos
        exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hpq_two)
      have hbase_int : MeasureTheory.IntegrableOn
          (fun t : ℝ => t * Real.rpow (((p * q : ℕ) : ℝ)) (-t))
          (Set.Ioi 0) := by
        have h := log_square_integral_kernel_integrable_local
          (Real.log (((p * q : ℕ) : ℝ))) hlog_pq_pos
        have hfun : (fun t : ℝ => t * Real.rpow (((p * q : ℕ) : ℝ)) (-t)) =
            fun t : ℝ => t * Real.exp (-(Real.log (((p * q : ℕ) : ℝ)) * t)) := by
          funext t
          change t * (((p * q : ℕ) : ℝ) ^ (-t)) =
            t * Real.exp (-(Real.log (((p * q : ℕ) : ℝ)) * t))
          rw [Real.rpow_def_of_pos hpq_pos]
          ring_nf
        rw [hfun]
        exact h
      simpa [hqcond] using
        hbase_int.const_mul (ArithmeticFunction.vonMangoldt q / (q : ℝ))
    · simp [hqcond]
  have hF_int : MeasureTheory.IntegrableOn F (Set.Ioi 0) := by
    have hF_int' : MeasureTheory.Integrable
        (∑ q ∈ Finset.range N, fun t : ℝ =>
          if (2 : ℝ) ≤ (q : ℝ) then
            (ArithmeticFunction.vonMangoldt q / (q : ℝ)) *
              (t * Real.rpow (((p * q : ℕ) : ℝ)) (-t))
          else 0)
        (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
      MeasureTheory.integrable_finsetSum' (Finset.range N) hterm_int
    dsimp [F, MeasureTheory.IntegrableOn]
    convert hF_int' using 1
    funext t
    simp [Finset.sum_apply]
  have hG_int : MeasureTheory.IntegrableOn
      (fun t : ℝ => Real.exp (-((Real.log (p : ℝ) + Real.log (2 : ℝ) / 2) * t)))
      (Set.Ioi 0) := by
    have hrate : -(Real.log (p : ℝ) + Real.log (2 : ℝ) / 2) < 0 := by linarith
    convert integrableOn_exp_mul_Ioi hrate 0 using 1
    funext t
    ring_nf
  have hsum_integral :
      (∑ q ∈ Finset.range N,
        if (2 : ℝ) ≤ (q : ℝ) then mangoldt_tail_term p q else 0) =
        ∫ t : ℝ in Set.Ioi 0, F t := by
    calc
      (∑ q ∈ Finset.range N,
        if (2 : ℝ) ≤ (q : ℝ) then mangoldt_tail_term p q else 0) =
          ∑ q ∈ Finset.range N,
            ∫ t : ℝ in Set.Ioi 0,
              if (2 : ℝ) ≤ (q : ℝ) then
                (ArithmeticFunction.vonMangoldt q / (q : ℝ)) *
                  (t * Real.rpow (((p * q : ℕ) : ℝ)) (-t))
              else 0 := by
        apply Finset.sum_congr rfl
        intro q hq
        by_cases hqcond : (2 : ℝ) ≤ (q : ℝ)
        · have hq_nat : 2 ≤ q := by
            exact_mod_cast hqcond
          simp [hqcond, mangoldt_tail_term_integral_local p q hm hq_nat]
        · simp [hqcond]
      _ = ∫ t : ℝ in Set.Ioi 0, F t := by
        symm
        dsimp [F]
        exact MeasureTheory.integral_finsetSum (Finset.range N) hterm_int
  have hpoint : ∀ t ∈ Set.Ioi (0 : ℝ),
      F t ≤ Real.exp (-((Real.log (p : ℝ) + Real.log (2 : ℝ) / 2) * t)) := by
    intro t ht
    have htpos : 0 < t := ht
    have hdir := mangoldt_dirichlet_series_finite_threshold_geometric_bound_local t htpos N
    have hp_rpow_nonneg : 0 ≤ Real.rpow (p : ℝ) (-t) :=
      Real.rpow_nonneg hp_pos.le (-t)
    have hcoef_nonneg : 0 ≤ t * Real.rpow (p : ℝ) (-t) := by positivity
    calc
      F t = t * Real.rpow (p : ℝ) (-t) *
          (∑ q ∈ Finset.range N,
            if (2 : ℝ) ≤ (q : ℝ) then
              ArithmeticFunction.vonMangoldt q / Real.rpow (q : ℝ) (1 + t)
            else 0) := by
        simpa [F] using mangoldt_tail_integrand_factor_local p N t hp
      _ ≤ t * Real.rpow (p : ℝ) (-t) *
          (Real.log (2 : ℝ) / (Real.rpow (2 : ℝ) t - 1)) := by
        exact mul_le_mul_of_nonneg_left hdir hcoef_nonneg
      _ = Real.rpow (p : ℝ) (-t) *
          (t * Real.log (2 : ℝ) / (Real.rpow (2 : ℝ) t - 1)) := by ring
      _ ≤ Real.rpow (p : ℝ) (-t) * Real.rpow (2 : ℝ) (-(t / 2)) := by
        exact mul_le_mul_of_nonneg_left
          (two_power_kernel_midpoint_bound_local t htpos) hp_rpow_nonneg
      _ = Real.exp (-((Real.log (p : ℝ) + Real.log (2 : ℝ) / 2) * t)) := by
        have hpow_p : Real.rpow (p : ℝ) (-t) =
            Real.exp (-(Real.log (p : ℝ) * t)) := by
          change ((p : ℝ) ^ (-t)) = Real.exp (-(Real.log (p : ℝ) * t))
          rw [Real.rpow_def_of_pos hp_pos]
          ring_nf
        have hpow_2 : Real.rpow (2 : ℝ) (-(t / 2)) =
            Real.exp (-(Real.log (2 : ℝ) / 2 * t)) := by
          change ((2 : ℝ) ^ (-(t / 2))) = Real.exp (-(Real.log (2 : ℝ) / 2 * t))
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) (-(t / 2))]
          ring_nf
        rw [hpow_p, hpow_2]
        rw [← Real.exp_add]
        ring_nf
  have hintegral_le :
      (∫ t : ℝ in Set.Ioi 0, F t) ≤
        ∫ t : ℝ in Set.Ioi 0,
          Real.exp (-((Real.log (p : ℝ) + Real.log (2 : ℝ) / 2) * t)) := by
    exact MeasureTheory.setIntegral_mono_on hF_int hG_int measurableSet_Ioi hpoint
  have hG_integral :
      (∫ t : ℝ in Set.Ioi 0,
        Real.exp (-((Real.log (p : ℝ) + Real.log (2 : ℝ) / 2) * t))) =
        1 / (Real.log (p : ℝ) + Real.log (2 : ℝ) / 2) := by
    have hrate : -(Real.log (p : ℝ) + Real.log (2 : ℝ) / 2) < 0 := by linarith
    have h := integral_exp_mul_Ioi
      (a := -(Real.log (p : ℝ) + Real.log (2 : ℝ) / 2)) hrate 0
    have hfun :
        (fun t : ℝ => Real.exp (-((Real.log (p : ℝ) + Real.log (2 : ℝ) / 2) * t))) =
          fun t : ℝ => Real.exp ((-(Real.log (p : ℝ) + Real.log (2 : ℝ) / 2)) * t) := by
      funext t
      ring_nf
    rw [hfun]
    calc
      (∫ t : ℝ in Set.Ioi 0,
        Real.exp ((-(Real.log (p : ℝ) + Real.log (2 : ℝ) / 2)) * t)) =
          -1 / (-(Real.log (p : ℝ) + Real.log (2 : ℝ) / 2)) := by
        simpa using h
      _ = 1 / (Real.log (p : ℝ) + Real.log (2 : ℝ) / 2) := by
        field_simp [hden_pos.ne']
  calc
    (∑ q ∈ Finset.range N,
      if (2 : ℝ) ≤ (q : ℝ) then mangoldt_tail_term p q else 0) =
        ∫ t : ℝ in Set.Ioi 0, F t := hsum_integral
    _ ≤ ∫ t : ℝ in Set.Ioi 0,
          Real.exp (-((Real.log (p : ℝ) + Real.log (2 : ℝ) / 2) * t)) := hintegral_le
    _ = 1 / (Real.log (p : ℝ) + Real.log (2 : ℝ) / 2) := hG_integral

lemma mangoldt_tail_sharp_prime_slack :
    ∀ p : ℕ, p ∈ prime_layer ->
      Real.log (p : ℝ) * mangoldt_tail_sum p 2 ≤
        (Real.log (p : ℝ) / Real.log 2) /
          (Real.log (p : ℝ) / Real.log 2 + (1 / 2 : ℝ)) := by
  intro p hp
  have hp_prime : Nat.Prime p := by
    simpa [prime_layer] using hp
  have hp_two : 2 ≤ p := hp_prime.two_le
  have hlogp_pos : 0 < Real.log (p : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hp_two)
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hden_pos : 0 < Real.log (p : ℝ) + Real.log (2 : ℝ) / 2 := by positivity
  have hnonneg : ∀ q : ℕ, 0 ≤
      (if (2 : ℝ) ≤ (q : ℝ) then mangoldt_tail_term p q else 0) := by
    intro q
    split_ifs
    · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
    · norm_num
  have hbound : ∀ N : ℕ,
      (∑ q ∈ Finset.range N,
        if (2 : ℝ) ≤ (q : ℝ) then mangoldt_tail_term p q else 0) ≤
        1 / (Real.log (p : ℝ) + Real.log (2 : ℝ) / 2) := by
    intro N
    exact mangoldt_tail_prime_range_slack_local p N hp_two
  have hsumm : Summable (fun q : ℕ =>
      if (2 : ℝ) ≤ (q : ℝ) then mangoldt_tail_term p q else 0) :=
    summable_of_sum_range_le hnonneg hbound
  have htail : mangoldt_tail_sum p 2 ≤
      1 / (Real.log (p : ℝ) + Real.log (2 : ℝ) / 2) := by
    simpa [mangoldt_tail_sum] using hsumm.tsum_le_of_sum_range_le hbound
  calc
    Real.log (p : ℝ) * mangoldt_tail_sum p 2 ≤
        Real.log (p : ℝ) *
          (1 / (Real.log (p : ℝ) + Real.log (2 : ℝ) / 2)) := by
      exact mul_le_mul_of_nonneg_left htail hlogp_pos.le
    _ = (Real.log (p : ℝ) / Real.log 2) /
          (Real.log (p : ℝ) / Real.log 2 + (1 / 2 : ℝ)) := by
      field_simp [hlog2_pos.ne', hden_pos.ne']

lemma modified_prime_power_redirected_bound :
    ∀ p : ℕ, p ∈ prime_layer ->
      modified_prime_power_redirected_sum p ≤
          1 - (Real.log (p : ℝ) / Real.log 2) /
            (Real.log (p : ℝ) / Real.log 2 + (1 / 2 : ℝ)) ∧
      ∀ s : Finset ℕ,
        modified_prime_power_redirected_finite p s ≤
          1 - (Real.log (p : ℝ) / Real.log 2) /
            (Real.log (p : ℝ) / Real.log 2 + (1 / 2 : ℝ)) := by
  intro p hp
  have hpprime : Nat.Prime p := by simpa [prime_layer] using hp
  let x : ℝ := Real.log (p : ℝ) / Real.log 2
  let a : ℝ := 1 / (2 * (p : ℝ))
  have hp_two_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpprime.two_le
  have hp_pos_real : 0 < (p : ℝ) := by exact_mod_cast hpprime.pos
  have hpoint : ∀ k : ℕ,
      (if 2 ≤ k then 1 / (((k : ℝ) ^ 2) * ((p : ℝ) ^ (k - 1))) else 0) ≤
        if 2 ≤ k then a / 2 / (2 : ℝ) ^ (k - 2) else 0 := by
    intro k
    by_cases hk : 2 ≤ k
    · rw [if_pos hk, if_pos hk]
      have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hk_sq : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      have hpow_le : (2 : ℝ) ^ (k - 2) ≤ (p : ℝ) ^ (k - 2) := by
        exact pow_le_pow_left₀ (by norm_num) hp_two_real (k - 2)
      have hppow : (p : ℝ) * (2 : ℝ) ^ (k - 2) ≤ (p : ℝ) ^ (k - 1) := by
        calc
          (p : ℝ) * (2 : ℝ) ^ (k - 2) ≤ (p : ℝ) * (p : ℝ) ^ (k - 2) := by
            exact mul_le_mul_of_nonneg_left hpow_le hp_pos_real.le
          _ = (p : ℝ) ^ (k - 1) := by
            have hkpred : k - 1 = (k - 2) + 1 := by omega
            rw [hkpred, pow_succ]
            ring
      have hden0 : (4 : ℝ) * ((p : ℝ) * (2 : ℝ) ^ (k - 2)) ≤
          ((k : ℝ) ^ 2) * ((p : ℝ) ^ (k - 1)) := by
        exact mul_le_mul hk_sq hppow
          (mul_nonneg hp_pos_real.le (pow_nonneg (by norm_num) _))
          (sq_nonneg (k : ℝ))
      have hden_le : ((4 : ℝ) * (p : ℝ)) * (2 : ℝ) ^ (k - 2) ≤
          ((k : ℝ) ^ 2) * ((p : ℝ) ^ (k - 1)) := by
        nlinarith [hden0]
      calc
        1 / (((k : ℝ) ^ 2) * ((p : ℝ) ^ (k - 1))) ≤
            1 / (((4 : ℝ) * (p : ℝ)) * (2 : ℝ) ^ (k - 2)) :=
          one_div_le_one_div_of_le (by positivity) hden_le
        _ = a / 2 / (2 : ℝ) ^ (k - 2) := by
          dsimp [a]
          ring_nf
    · rw [if_neg hk, if_neg hk]
  have hsumm : Summable (fun n : ℕ => a / 2 / (2 : ℝ) ^ n) :=
    summable_geometric_two' a
  have htsum : (∑' n : ℕ, a / 2 / (2 : ℝ) ^ n) = a :=
    tsum_geometric_two' a
  have hfinite_binary : ∀ s : Finset ℕ, modified_prime_power_redirected_finite p s ≤ a := by
    intro s
    have himage :
        (∑ j ∈ (s.filter (fun k => 2 ≤ k)).image (fun k => k - 2),
          a / 2 / (2 : ℝ) ^ j) =
            ∑ k ∈ s.filter (fun k => 2 ≤ k), a / 2 / (2 : ℝ) ^ (k - 2) := by
      rw [Finset.sum_image]
      intro x hx y hy hxy
      simp at hx hy
      change x - 2 = y - 2 at hxy
      omega
    calc
      modified_prime_power_redirected_finite p s =
          ∑ k ∈ s, if 2 ≤ k then
            1 / (((k : ℝ) ^ 2) * ((p : ℝ) ^ (k - 1))) else 0 := by
        rfl
      _ ≤ ∑ k ∈ s, if 2 ≤ k then a / 2 / (2 : ℝ) ^ (k - 2) else 0 := by
        apply Finset.sum_le_sum
        intro k _
        exact hpoint k
      _ = ∑ k ∈ s.filter (fun k => 2 ≤ k), a / 2 / (2 : ℝ) ^ (k - 2) := by
        rw [← Finset.sum_filter]
      _ = ∑ j ∈ (s.filter (fun k => 2 ≤ k)).image (fun k => k - 2),
            a / 2 / (2 : ℝ) ^ j := himage.symm
      _ ≤ ∑' j : ℕ, a / 2 / (2 : ℝ) ^ j := by
        exact hsumm.sum_le_tsum _ (fun _ _ => by dsimp [a]; positivity)
      _ = a := htsum
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hx_nonneg : 0 ≤ x := by
    dsimp [x]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpprime.one_le)) hlog2_pos.le
  have hpred_lt : p - 1 < 2 ^ (p - 1) := Nat.lt_two_pow_self
  have hpow_nat : p ≤ 2 ^ (p - 1) := by
    have hp_pos_nat : 0 < p := hpprime.pos
    omega
  have hpow_real : (p : ℝ) ≤ (2 : ℝ) ^ (p - 1) := by exact_mod_cast hpow_nat
  have hlog_le_pow : Real.log (p : ℝ) ≤ Real.log ((2 : ℝ) ^ (p - 1)) :=
    Real.log_le_log hp_pos_real hpow_real
  have hlog_le : Real.log (p : ℝ) ≤ ((p - 1 : ℕ) : ℝ) * Real.log 2 := by
    simpa [Real.log_pow] using hlog_le_pow
  have hx_le_pred : x ≤ ((p - 1 : ℕ) : ℝ) := by
    dsimp [x]
    rw [div_le_iff₀ hlog2_pos]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hlog_le
  have hpred_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    norm_num [Nat.cast_sub (by exact hpprime.one_le : 1 ≤ p)]
  have hden_pos : 0 < x + 1 / 2 := by nlinarith
  have hden_le_p : x + 1 / 2 ≤ (p : ℝ) := by
    have hx_le_pminus : x ≤ (p : ℝ) - 1 := by simpa [hpred_cast] using hx_le_pred
    nlinarith
  have ha_le_slack : a ≤ 1 - x / (x + 1 / 2) := by
    have hrecip : 1 / (p : ℝ) ≤ 1 / (x + 1 / 2) :=
      one_div_le_one_div_of_le hden_pos hden_le_p
    calc
      a = (1 / 2 : ℝ) * (1 / (p : ℝ)) := by
        dsimp [a]
        ring
      _ ≤ (1 / 2 : ℝ) * (1 / (x + 1 / 2)) := by
        exact mul_le_mul_of_nonneg_left hrecip (by norm_num)
      _ = 1 - x / (x + 1 / 2) := by
        field_simp [hden_pos.ne']
        ring
  have hslack_nonneg : 0 ≤ 1 - x / (x + 1 / 2) := by
    exact (show 0 ≤ a by dsimp [a]; positivity).trans ha_le_slack
  have hfinite_slack : ∀ s : Finset ℕ,
      modified_prime_power_redirected_finite p s ≤ 1 - x / (x + 1 / 2) := by
    intro s
    exact (hfinite_binary s).trans ha_le_slack
  constructor
  · rw [modified_prime_power_redirected_sum]
    apply tsum_le_of_sum_le'
    · change 0 ≤ 1 - x / (x + 1 / 2)
      exact hslack_nonneg
    · intro s
      change (∑ k ∈ s, if 2 ≤ k then
          1 / (((k : ℝ) ^ 2) * ((p : ℝ) ^ (k - 1))) else 0) ≤ 1 - x / (x + 1 / 2)
      simpa [modified_prime_power_redirected_finite] using (hfinite_slack s)
  · intro s
    change modified_prime_power_redirected_finite p s ≤ 1 - x / (x + 1 / 2)
    exact hfinite_slack s

lemma modified_prime_power_incoming_bound :
    ∀ p : ℕ, p ∈ prime_layer ->
      Real.log (p : ℝ) * mangoldt_tail_sum p 2 +
          modified_prime_power_redirected_sum p ≤ 1 ∧
      ∀ s t : Finset ℕ,
        Real.log (p : ℝ) *
            (∑ q ∈ s, if (2 : ℝ) ≤ (q : ℝ) then mangoldt_tail_term p q else 0) +
          modified_prime_power_redirected_finite p t ≤ 1 := by
  intro p hp
  have hp_prime : Nat.Prime p := by
    simpa [prime_layer] using hp
  have hp_two : 2 ≤ p := hp_prime.two_le
  have hp_one : 1 ≤ p := by
    exact le_trans (by norm_num : (1 : ℕ) ≤ 2) hp_two
  have hlogp_pos : 0 < Real.log (p : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hp_two)
  have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) := le_of_lt hlogp_pos
  have htail := mangoldt_tail_sharp_prime_slack p hp
  rcases modified_prime_power_redirected_bound p hp with
    ⟨hredirected, hredirected_finite⟩
  constructor
  · linarith
  · intro s t
    have hfinite_tail :
        (∑ q ∈ s, if (2 : ℝ) ≤ (q : ℝ) then mangoldt_tail_term p q else 0) ≤
          mangoldt_tail_sum p 2 := by
      exact mangoldt_tail_finite_sum_le p hp_one 2 (by norm_num) s
    have hfinite_tail_scaled :
        Real.log (p : ℝ) *
            (∑ q ∈ s, if (2 : ℝ) ≤ (q : ℝ) then mangoldt_tail_term p q else 0) ≤
          Real.log (p : ℝ) * mangoldt_tail_sum p 2 := by
      exact mul_le_mul_of_nonneg_left hfinite_tail hlogp_nonneg
    have hredirected_t := hredirected_finite t
    linarith

lemma eps_modified_chain_prime_power_incoming_reindex (P : ℕ → ℕ → ℝ) :
    (∀ n q : ℕ, 2 ≤ n -> n ∉ prime_layer ->
      (∀ r k : ℕ, r ∈ prime_layer -> 2 ≤ k -> n ≠ r ^ k) ->
      1 < q -> q ∣ n ->
        P n (n / q) = ArithmeticFunction.vonMangoldt q / Real.log (n : ℝ)) ->
    (∀ r k : ℕ, r ∈ prime_layer -> 2 ≤ k ->
      P (r ^ k) r =
        ArithmeticFunction.vonMangoldt (r ^ (k - 1)) /
          Real.log ((r ^ k : ℕ) : ℝ) + 1 / (k : ℝ)) ->
    (∀ r k m : ℕ, r ∈ prime_layer -> 2 ≤ k -> P (r ^ k) m ≠ 0 ->
      m = r ∨ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k - 2 ∧ m = r ^ (k - j)) ->
    ∀ p : ℕ, p ∈ prime_layer ->
      (∑' q : ℕ, if 1 < q then erdos_weight (p * q) * P (p * q) p else 0) ≤
          erdos_weight p *
            (Real.log (p : ℝ) * mangoldt_tail_sum p 2 +
              modified_prime_power_redirected_sum p) ∧
        ∀ s : Finset ℕ,
          ∃ t : Finset ℕ,
            (∑ q ∈ s,
              if 1 < q then erdos_weight (p * q) * P (p * q) p else 0) ≤
                erdos_weight p *
                  (Real.log (p : ℝ) *
                      (∑ q ∈ s,
                        if (2 : ℝ) ≤ (q : ℝ) then mangoldt_tail_term p q else 0) +
                    modified_prime_power_redirected_finite p t) := by
  intro hordinary hbase hsupport p hp
  classical
  have hfinite : ∀ s : Finset ℕ,
      ∃ t : Finset ℕ,
        (∑ q ∈ s,
          if 1 < q then erdos_weight (p * q) * P (p * q) p else 0) ≤
            erdos_weight p *
              (Real.log (p : ℝ) *
                  (∑ q ∈ s,
                    if (2 : ℝ) ≤ (q : ℝ) then mangoldt_tail_term p q else 0) +
                modified_prime_power_redirected_finite p t) := by
    intro s
    let t : Finset ℕ := Finset.range ((∑ q ∈ s, q) + 1)
    refine ⟨t, ?_⟩
    have hp_prime : Nat.Prime p := by
      simpa [prime_layer] using hp
    have hp_two : 2 ≤ p := hp_prime.two_le
    have hp_one : 1 ≤ p := by omega
    have hlogp_pos : 0 < Real.log (p : ℝ) := by
      apply Real.log_pos
      exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hp_two)
    have hweight_nonneg : 0 ≤ erdos_weight p := by
      rw [erdos_weight]
      positivity
    have hp_real_ne : (p : ℝ) ≠ 0 := by positivity
    have hweight_mul : (p : ℝ) * Real.log (p : ℝ) * erdos_weight p = 1 := by
      rw [erdos_weight]
      field_simp [hlogp_pos.ne', hp_real_ne]
    let ordinaryTerm : ℕ → ℝ := fun q =>
      if (2 : ℝ) ≤ (q : ℝ) then mangoldt_tail_term p q else 0
    let redirectedTerm : ℕ → ℝ := fun q =>
      ∑ k ∈ t,
        if q = p ^ (k - 1) ∧ 2 ≤ k then
          1 / (((k : ℝ) ^ 2) * ((p : ℝ) ^ (k - 1)))
        else 0
    have hpoint : ∀ q ∈ s,
        (if 1 < q then erdos_weight (p * q) * P (p * q) p else 0) ≤
          erdos_weight p * (Real.log (p : ℝ) * ordinaryTerm q + redirectedTerm q) := by
      intro q hqmem
      have hordinary_nonneg : 0 ≤ ordinaryTerm q := by
        dsimp [ordinaryTerm]
        split_ifs
        · rw [mangoldt_tail_term]
          exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
        · norm_num
      have hredirected_nonneg : 0 ≤ redirectedTerm q := by
        dsimp [redirectedTerm]
        apply Finset.sum_nonneg
        intro k hk
        split_ifs
        · positivity
        · norm_num
      by_cases hqone : 1 < q
      · rw [if_pos hqone]
        by_cases hqpow : ∃ k : ℕ, 2 ≤ k ∧ q = p ^ (k - 1)
        · rcases hqpow with ⟨k, hk, hqpow⟩
          have hk_le_q : k ≤ q := by
            have htwo_pow_le : 2 ^ (k - 1) ≤ p ^ (k - 1) := by
              exact Nat.pow_le_pow_left hp_two (k - 1)
            have hkpred_lt : k - 1 < 2 ^ (k - 1) := Nat.lt_two_pow_self
            have hkpred_lt_q : k - 1 < q := by
              exact lt_of_lt_of_le hkpred_lt (by simpa [hqpow] using htwo_pow_le)
            omega
          have hq_le_sum : q ≤ ∑ x ∈ s, x := by
            exact Finset.single_le_sum (fun x _ => Nat.zero_le x) hqmem
          have hk_mem_t : k ∈ t := by
            dsimp [t]
            simp [le_trans hk_le_q hq_le_sum]
          have hredirected_ge :
              1 / (((k : ℝ) ^ 2) * ((p : ℝ) ^ (k - 1))) ≤ redirectedTerm q := by
            dsimp [redirectedTerm]
            have hnonneg : ∀ k' ∈ t,
                0 ≤ if q = p ^ (k' - 1) ∧ 2 ≤ k' then
                  1 / (((k' : ℝ) ^ 2) * ((p : ℝ) ^ (k' - 1)))
                else 0 := by
              intro k' hk'
              split_ifs
              · positivity
              · norm_num
            have hsingle := Finset.single_le_sum hnonneg hk_mem_t
            simpa [hqpow, hk] using hsingle
          have hterm_eq :
              erdos_weight (p * q) * P (p * q) p =
                erdos_weight p *
                  (Real.log (p : ℝ) * ordinaryTerm q +
                    1 / (((k : ℝ) ^ 2) * ((p : ℝ) ^ (k - 1)))) := by
            have hq_two : 2 ≤ q := by omega
            have hq_two_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_two
            have hk_succ : k = (k - 1) + 1 := by omega
            have hstate : p * q = p ^ k := by
              have hpow : p ^ k = p ^ (k - 1) * p := by
                have hidx : k - 1 + 1 - 1 = k - 1 := by omega
                rw [hk_succ, pow_succ, hidx]
              calc
                p * q = p * p ^ (k - 1) := by rw [hqpow]
                _ = p ^ (k - 1) * p := by rw [mul_comm]
                _ = p ^ k := hpow.symm
            have hPp :
                P (p * q) p =
                  ArithmeticFunction.vonMangoldt q /
                      Real.log ((p * q : ℕ) : ℝ) + 1 / (k : ℝ) := by
              rw [hstate, hqpow]
              exact hbase p k hp hk
            have hlog_pq :
                Real.log ((p * q : ℕ) : ℝ) = (k : ℝ) * Real.log (p : ℝ) := by
              rw [hstate, Nat.cast_pow]
              exact Real.log_pow (p : ℝ) k
            rw [hPp]
            dsimp [ordinaryTerm]
            rw [if_pos hq_two_real]
            rw [erdos_weight, mangoldt_tail_term, hlog_pq, hqpow]
            have hp_real_ne : (p : ℝ) ≠ 0 := by positivity
            have hk_real_ne : (k : ℝ) ≠ 0 := by positivity
            rw [Nat.cast_mul, Nat.cast_pow]
            field_simp [erdos_weight, hlogp_pos.ne', hp_real_ne, hk_real_ne]
            exact hweight_mul.symm
          calc
            erdos_weight (p * q) * P (p * q) p =
                erdos_weight p *
                  (Real.log (p : ℝ) * ordinaryTerm q +
                    1 / (((k : ℝ) ^ 2) * ((p : ℝ) ^ (k - 1)))) := hterm_eq
            _ ≤ erdos_weight p * (Real.log (p : ℝ) * ordinaryTerm q + redirectedTerm q) := by
              apply mul_le_mul_of_nonneg_left
              · nlinarith [hredirected_ge]
              · exact hweight_nonneg
        · have hterm_eq :
              erdos_weight (p * q) * P (p * q) p =
                erdos_weight p * (Real.log (p : ℝ) * ordinaryTerm q) := by
            have hq_two : 2 ≤ q := by omega
            have hq_two_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_two
            have hpq_two : 2 ≤ p * q := Nat.mul_le_mul hp_one hq_two
            have hpq_not_prime : p * q ∉ prime_layer := by
              intro hpq
              exact Nat.not_prime_mul hp_prime.ne_one (ne_of_gt hqone)
                (by simpa [prime_layer] using hpq)
            have hpq_not_pow :
                ∀ r k : ℕ, r ∈ prime_layer -> 2 ≤ k -> p * q ≠ r ^ k := by
              intro r k hr hk hEq
              have hr_prime : Nat.Prime r := by simpa [prime_layer] using hr
              have hp_dvd : p ∣ r ^ k := by
                rw [← hEq]
                exact dvd_mul_right p q
              have hpr : p = r := Nat.prime_eq_prime_of_dvd_pow hp_prime hr_prime hp_dvd
              subst r
              have hk_succ : k = (k - 1) + 1 := by omega
              have hpow_eq : p ^ k = p * p ^ (k - 1) := by
                have hpow : p ^ k = p ^ (k - 1) * p := by
                  have hidx : k - 1 + 1 - 1 = k - 1 := by omega
                  rw [hk_succ, pow_succ, hidx]
                rw [hpow, mul_comm]
              have hq_eq : q = p ^ (k - 1) := by
                have hmul : p * q = p * p ^ (k - 1) := by
                  simpa [hpow_eq] using hEq
                exact Nat.mul_left_cancel hp_prime.pos hmul
              exact hqpow ⟨k, hk, hq_eq⟩
            have hq_dvd : q ∣ p * q := by
              exact ⟨p, by rw [mul_comm]⟩
            have hdiv_eq : (p * q) / q = p := by
              rw [mul_comm]
              exact Nat.mul_div_right p (by omega)
            have hP := hordinary (p * q) q hpq_two hpq_not_prime hpq_not_pow hqone hq_dvd
            have hPp :
                P (p * q) p =
                  ArithmeticFunction.vonMangoldt q / Real.log ((p * q : ℕ) : ℝ) := by
              simpa [hdiv_eq] using hP
            rw [hPp]
            dsimp [ordinaryTerm]
            rw [if_pos hq_two_real]
            rw [erdos_weight, mangoldt_tail_term]
            have hp_real_ne : (p : ℝ) ≠ 0 := by positivity
            have hlogpq_ne : Real.log ((p * q : ℕ) : ℝ) ≠ 0 := by
              have hlogpq_pos : 0 < Real.log ((p * q : ℕ) : ℝ) := by
                apply Real.log_pos
                have hpq_gt_one : 1 < p * q := lt_of_lt_of_le Nat.one_lt_two hpq_two
                exact_mod_cast hpq_gt_one
              exact hlogpq_pos.ne'
            rw [Nat.cast_mul]
            field_simp [erdos_weight, hlogp_pos.ne', hp_real_ne, hlogpq_ne]
            calc
              ArithmeticFunction.vonMangoldt q / Real.log ((p : ℝ) * (q : ℝ)) ^ 2 =
                  (ArithmeticFunction.vonMangoldt q / Real.log ((p : ℝ) * (q : ℝ)) ^ 2) *
                    ((p : ℝ) * Real.log (p : ℝ) * erdos_weight p) := by
                rw [hweight_mul]
                ring
              _ = (p : ℝ) * ArithmeticFunction.vonMangoldt q * erdos_weight p *
                    Real.log (p : ℝ) / Real.log ((p : ℝ) * (q : ℝ)) ^ 2 := by
                ring
          calc
            erdos_weight (p * q) * P (p * q) p =
                erdos_weight p * (Real.log (p : ℝ) * ordinaryTerm q) := hterm_eq
            _ ≤ erdos_weight p * (Real.log (p : ℝ) * ordinaryTerm q + redirectedTerm q) := by
              exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hredirected_nonneg)
                hweight_nonneg
      · rw [if_neg hqone]
        exact mul_nonneg hweight_nonneg
          (add_nonneg (mul_nonneg hlogp_pos.le hordinary_nonneg) hredirected_nonneg)
    have hredirected_sum :
        (∑ q ∈ s, redirectedTerm q) ≤ modified_prime_power_redirected_finite p t := by
      dsimp [redirectedTerm, modified_prime_power_redirected_finite]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro k hk
      by_cases hk2 : 2 ≤ k
      · have hterm_nonneg :
            0 ≤ 1 / (((k : ℝ) ^ 2) * ((p : ℝ) ^ (k - 1))) := by
          positivity
        calc
          (∑ q ∈ s,
            if q = p ^ (k - 1) ∧ 2 ≤ k then
              1 / (((k : ℝ) ^ 2) * ((p : ℝ) ^ (k - 1)))
            else 0) =
              ∑ q ∈ s,
                if q = p ^ (k - 1) then
                  1 / (((k : ℝ) ^ 2) * ((p : ℝ) ^ (k - 1)))
                else 0 := by
            apply Finset.sum_congr rfl
            intro q hq
            simp [hk2]
          _ ≤ 1 / (((k : ℝ) ^ 2) * ((p : ℝ) ^ (k - 1))) := by
            by_cases hmem : p ^ (k - 1) ∈ s
            · simp [Finset.sum_ite_eq', hmem]
            · simpa [Finset.sum_ite_eq', hmem] using hterm_nonneg
          _ = (if 2 ≤ k then
              1 / (((k : ℝ) ^ 2) * ((p : ℝ) ^ (k - 1))) else 0) := by
            simp [hk2]
      · simp [hk2]
    calc
      (∑ q ∈ s,
        if 1 < q then erdos_weight (p * q) * P (p * q) p else 0) ≤
          ∑ q ∈ s,
            erdos_weight p * (Real.log (p : ℝ) * ordinaryTerm q + redirectedTerm q) := by
        exact Finset.sum_le_sum hpoint
      _ = erdos_weight p *
          (Real.log (p : ℝ) *
              (∑ q ∈ s,
                if (2 : ℝ) ≤ (q : ℝ) then mangoldt_tail_term p q else 0) +
            ∑ q ∈ s, redirectedTerm q) := by
        dsimp [ordinaryTerm]
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ erdos_weight p *
          (Real.log (p : ℝ) *
              (∑ q ∈ s,
                if (2 : ℝ) ≤ (q : ℝ) then mangoldt_tail_term p q else 0) +
            modified_prime_power_redirected_finite p t) := by
        apply mul_le_mul_of_nonneg_left
        · nlinarith [hredirected_sum]
        · exact hweight_nonneg
  constructor
  · have hp_prime : Nat.Prime p := by
      simpa [prime_layer] using hp
    have hp_two : 2 ≤ p := hp_prime.two_le
    have hp_one : 1 ≤ p := by omega
    have hlogp_pos : 0 < Real.log (p : ℝ) := by
      apply Real.log_pos
      exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hp_two)
    have hweight_nonneg : 0 ≤ erdos_weight p := by
      rw [erdos_weight]
      positivity
    have htail_nonneg : 0 ≤ mangoldt_tail_sum p 2 := by
      rw [mangoldt_tail_sum]
      apply tsum_nonneg
      intro q
      split_ifs
      · rw [mangoldt_tail_term]
        exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
      · norm_num
    have hredirected_nonneg : 0 ≤ modified_prime_power_redirected_sum p := by
      rw [modified_prime_power_redirected_sum]
      apply tsum_nonneg
      intro k
      split_ifs
      · positivity
      · norm_num
    have hredirected_finite_le_sum : ∀ t : Finset ℕ,
        modified_prime_power_redirected_finite p t ≤ modified_prime_power_redirected_sum p := by
      intro t
      let red : ℕ → ℝ := fun k =>
        if 2 ≤ k then 1 / (((k : ℝ) ^ 2) * ((p : ℝ) ^ (k - 1))) else 0
      have hred_nonneg : ∀ k : ℕ, 0 ≤ red k := by
        intro k
        dsimp [red]
        split_ifs
        · positivity
        · norm_num
      rcases modified_prime_power_redirected_bound p hp with ⟨_, hfinite_bound⟩
      let slack : ℝ :=
        1 - (Real.log (p : ℝ) / Real.log 2) /
          (Real.log (p : ℝ) / Real.log 2 + (1 / 2 : ℝ))
      have hbound : ∀ N : ℕ, (∑ k ∈ Finset.range N, red k) ≤ slack := by
        intro N
        dsimp [red, slack]
        simpa [modified_prime_power_redirected_finite] using
          hfinite_bound (Finset.range N)
      have hsumm : Summable red := summable_of_sum_range_le hred_nonneg hbound
      simpa [red, modified_prime_power_redirected_finite, modified_prime_power_redirected_sum]
        using hsumm.sum_le_tsum t (fun k _ => hred_nonneg k)
    apply tsum_le_of_sum_le'
    · exact mul_nonneg hweight_nonneg
        (add_nonneg (mul_nonneg hlogp_pos.le htail_nonneg) hredirected_nonneg)
    · intro s
      rcases hfinite s with ⟨t, hst⟩
      have htail_le :
          (∑ q ∈ s, if (2 : ℝ) ≤ (q : ℝ) then mangoldt_tail_term p q else 0) ≤
            mangoldt_tail_sum p 2 := by
        exact mangoldt_tail_finite_sum_le p hp_one 2 (by norm_num) s
      have hinside_le :
          Real.log (p : ℝ) *
                (∑ q ∈ s, if (2 : ℝ) ≤ (q : ℝ) then mangoldt_tail_term p q else 0) +
              modified_prime_power_redirected_finite p t ≤
            Real.log (p : ℝ) * mangoldt_tail_sum p 2 +
              modified_prime_power_redirected_sum p := by
        exact add_le_add (mul_le_mul_of_nonneg_left htail_le hlogp_pos.le)
          (hredirected_finite_le_sum t)
      calc
        (∑ q ∈ s,
          if 1 < q then erdos_weight (p * q) * P (p * q) p else 0) ≤
            erdos_weight p *
              (Real.log (p : ℝ) *
                  (∑ q ∈ s,
                    if (2 : ℝ) ≤ (q : ℝ) then mangoldt_tail_term p q else 0) +
                modified_prime_power_redirected_finite p t) := hst
        _ ≤ erdos_weight p *
            (Real.log (p : ℝ) * mangoldt_tail_sum p 2 +
              modified_prime_power_redirected_sum p) := by
          exact mul_le_mul_of_nonneg_left hinside_le hweight_nonneg
  · exact hfinite

structure eps_modified_chain_kernel_subinvariant (P : ℕ → ℕ → ℝ) : Prop where
  nonneg : ∀ n m : ℕ, 0 ≤ P n m
  row : ∀ n : ℕ, 1 ≤ n -> (∑' m : ℕ, P n m) = 1
  one_one : P 1 1 = 1
  one_zero : ∀ m : ℕ, m ≠ 1 -> P 1 m = 0
  prime_absorb : ∀ p : ℕ, p ∈ prime_layer -> P p p = 1
  prime_zero : ∀ p m : ℕ, p ∈ prime_layer -> m ≠ p -> P p m = 0
  support : ∀ n m : ℕ, 2 ≤ n -> P n m ≠ 0 ->
    m ∣ n ∧ ((m = n ∧ n ∈ prime_layer) ∨ m < n)
  ordinary_rule : ∀ n q : ℕ, 2 ≤ n -> n ∉ prime_layer ->
    (∀ p k : ℕ, p ∈ prime_layer -> 2 ≤ k -> n ≠ p ^ k) ->
    1 < q -> q ∣ n ->
      P n (n / q) = ArithmeticFunction.vonMangoldt q / Real.log (n : ℝ)
  prime_power_redirect : ∀ p k : ℕ, p ∈ prime_layer -> 2 ≤ k ->
    P (p ^ k) p =
      ArithmeticFunction.vonMangoldt (p ^ (k - 1)) /
        Real.log ((p ^ k : ℕ) : ℝ) + 1 / (k : ℝ)
  prime_power_rule : ∀ p k j : ℕ, p ∈ prime_layer -> 2 ≤ k -> 1 ≤ j -> j ≤ k - 2 ->
    P (p ^ k) (p ^ (k - j)) =
      ArithmeticFunction.vonMangoldt (p ^ j) / Real.log ((p ^ k : ℕ) : ℝ)
  prime_power_support : ∀ p k m : ℕ, p ∈ prime_layer -> 2 ≤ k -> P (p ^ k) m ≠ 0 ->
    m = p ∨ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k - 2 ∧ m = p ^ (k - j)
  subinvariant : ∀ m : ℕ, 2 ≤ m ->
    (∑' q : ℕ, if 1 < q then erdos_weight (m * q) * P (m * q) m else 0) ≤
      erdos_weight m
  finite_subinvariant : ∀ m : ℕ, 2 ≤ m -> ∀ s : Finset ℕ,
    (∑ q ∈ s, if 1 < q then erdos_weight (m * q) * P (m * q) m else 0) ≤
      erdos_weight m

lemma eps_modified_chain_subinvariant :
    ∃ P : ℕ → ℕ → ℝ, eps_modified_chain_kernel_subinvariant P := by
  classical
  let ppBase : (n : ℕ) → IsPrimePow n → ℕ := fun n hn =>
    Classical.choose ((isPrimePow_nat_iff n).mp hn)
  let ppExp : (n : ℕ) → (hn : IsPrimePow n) → ℕ := fun n hn =>
    Classical.choose (Classical.choose_spec ((isPrimePow_nat_iff n).mp hn))
  have pp_spec : ∀ n (hn : IsPrimePow n),
      Nat.Prime (ppBase n hn) ∧ 0 < ppExp n hn ∧
        (ppBase n hn) ^ (ppExp n hn) = n := by
    intro n hn
    dsimp [ppBase, ppExp]
    exact Classical.choose_spec (Classical.choose_spec ((isPrimePow_nat_iff n).mp hn))
  let P : ℕ → ℕ → ℝ := fun n m =>
    if n = 1 then
      if m = 1 then 1 else 0
    else if n ∈ prime_layer then
      if m = n then 1 else 0
    else if hnpp : IsPrimePow n then
      let p := ppBase n hnpp
      let k := ppExp n hnpp
      if m = p then
        ArithmeticFunction.vonMangoldt (p ^ (k - 1)) / Real.log (n : ℝ) + 1 / (k : ℝ)
      else if hm : ∃ j : ℕ, 1 ≤ j ∧ j ≤ k - 2 ∧ m = p ^ (k - j) then
        ArithmeticFunction.vonMangoldt (p ^ (Classical.choose hm)) / Real.log (n : ℝ)
      else 0
    else if m ∣ n ∧ m < n then
      ArithmeticFunction.vonMangoldt (n / m) / Real.log (n : ℝ)
    else 0
  have pp_unique : ∀ {n p k : ℕ} (hnpp : IsPrimePow n),
      Nat.Prime p -> 0 < k -> p ^ k = n ->
        ppBase n hnpp = p ∧ ppExp n hnpp = k := by
    intro n p k hnpp hp hk hpow
    have hspec := pp_spec n hnpp
    have hEq : ppBase n hnpp ^ ppExp n hnpp = p ^ k := by
      calc
        ppBase n hnpp ^ ppExp n hnpp = n := hspec.2.2
        _ = p ^ k := hpow.symm
    have hpowSucc :
        ppBase n hnpp ^ ((ppExp n hnpp - 1) + 1) =
          p ^ ((k - 1) + 1) := by
      have hExp : ppExp n hnpp = (ppExp n hnpp - 1) + 1 := by omega
      have hK : k = (k - 1) + 1 := by omega
      simpa [← hExp, ← hK] using hEq
    have huniq := Nat.Prime.pow_inj hspec.1 hp hpowSucc
    exact ⟨huniq.1, by omega⟩
  have prime_power_ne_one : ∀ {p k : ℕ}, p ∈ prime_layer -> 1 ≤ k -> p ^ k ≠ 1 := by
    intro p k hp hk
    have hp_prime : Nat.Prime p := by
      simpa [prime_layer] using hp
    exact ne_of_gt (Nat.one_lt_pow (by omega) hp_prime.one_lt)
  have prime_power_not_prime : ∀ {p k : ℕ}, p ∈ prime_layer -> 2 ≤ k -> p ^ k ∉ prime_layer := by
    intro p k hp hk hprime_layer
    have hp_prime : Nat.Prime p := by
      simpa [prime_layer] using hp
    have htail_ne_one : p ^ (k - 1) ≠ 1 := by
      exact ne_of_gt (Nat.one_lt_pow (by omega) hp_prime.one_lt)
    have hpow_mul : p ^ k = p * p ^ (k - 1) := by
      have hk_succ : k = (k - 1) + 1 := by omega
      have hidx : k - 1 + 1 - 1 = k - 1 := by omega
      rw [hk_succ, pow_succ, hidx, mul_comm]
    have hprime_nat : Nat.Prime (p ^ k) := by
      simpa [prime_layer] using hprime_layer
    rw [hpow_mul] at hprime_nat
    exact (Nat.not_prime_mul hp_prime.ne_one htail_ne_one) hprime_nat
  have pp_exp_two_of_not_prime : ∀ {n : ℕ} (hnpp : IsPrimePow n),
      n ∉ prime_layer -> 2 ≤ ppExp n hnpp := by
    intro n hnpp hnprime
    have hspec := pp_spec n hnpp
    by_contra hknot
    have hk_one : ppExp n hnpp = 1 := by omega
    have hn_prime_nat : Nat.Prime n := by
      rw [← hspec.2.2, hk_one, pow_one]
      exact hspec.1
    exact hnprime (by simpa [prime_layer] using hn_prime_nat)
  have hordinaryP : ∀ n q : ℕ, 2 ≤ n -> n ∉ prime_layer ->
      (∀ p k : ℕ, p ∈ prime_layer -> 2 ≤ k -> n ≠ p ^ k) ->
      1 < q -> q ∣ n ->
        P n (n / q) = ArithmeticFunction.vonMangoldt q / Real.log (n : ℝ) := by
    intro n q hn hnprime hnotpp hq hqdiv
    have hn_ne_one : n ≠ 1 := by omega
    have hnpp_false : ¬ IsPrimePow n := by
      intro hnpp
      rcases (isPrimePow_nat_iff n).mp hnpp with ⟨p, k, hp, hkpos, hpow⟩
      by_cases hk_one : k = 1
      · have hn_prime_nat : Nat.Prime n := by
          rw [← hpow, hk_one, pow_one]
          exact hp
        exact hnprime (by simpa [prime_layer] using hn_prime_nat)
      · have hk_two : 2 ≤ k := by omega
        exact hnotpp p k (by simpa [prime_layer] using hp) hk_two (by rw [← hpow])
    have hdiv : n / q ∣ n ∧ n / q < n := by
      constructor
      · exact Nat.div_dvd_of_dvd hqdiv
      · have hqpos : 0 < q := by omega
        rw [Nat.div_lt_iff_lt_mul hqpos]
        have hnpos : 0 < n := by omega
        simpa using Nat.mul_lt_mul_of_pos_left hq hnpos
    have hq_eq : n / (n / q) = q := by
      exact Nat.div_div_self hqdiv (by omega)
    simp [P, hn_ne_one, hnprime, hnpp_false, hdiv, hq_eq]
  have hbaseP : ∀ p k : ℕ, p ∈ prime_layer -> 2 ≤ k ->
      P (p ^ k) p =
        ArithmeticFunction.vonMangoldt (p ^ (k - 1)) /
          Real.log ((p ^ k : ℕ) : ℝ) + 1 / (k : ℝ) := by
    intro p k hp hk
    have hp_prime : Nat.Prime p := by
      simpa [prime_layer] using hp
    have hnot_prime : p ^ k ∉ prime_layer := prime_power_not_prime hp hk
    have hnpp : IsPrimePow (p ^ k) := by
      rw [isPrimePow_nat_iff]
      exact ⟨p, k, hp_prime, by omega, rfl⟩
    have huniq := pp_unique hnpp hp_prime (by omega) rfl
    have hk_ne_zero : k ≠ 0 := by omega
    simp [P, hp_prime.ne_one, hk_ne_zero, hnot_prime, hnpp, huniq.1, huniq.2]
  have hstepP : ∀ p k j : ℕ, p ∈ prime_layer -> 2 ≤ k -> 1 ≤ j -> j ≤ k - 2 ->
      P (p ^ k) (p ^ (k - j)) =
        ArithmeticFunction.vonMangoldt (p ^ j) / Real.log ((p ^ k : ℕ) : ℝ) := by
    intro p k j hp hk hj hjle
    have hp_prime : Nat.Prime p := by
      simpa [prime_layer] using hp
    have hnot_prime : p ^ k ∉ prime_layer := prime_power_not_prime hp hk
    have hnpp : IsPrimePow (p ^ k) := by
      rw [isPrimePow_nat_iff]
      exact ⟨p, k, hp_prime, by omega, rfl⟩
    have huniq := pp_unique hnpp hp_prime (by omega) rfl
    have hk_ne_zero : k ≠ 0 := by omega
    have hnot_base : p ^ (k - j) ≠ p := by
      intro hpow
      have hexp : k - j = 1 := by
        exact Nat.pow_right_injective hp_prime.two_le (by simpa [pow_one] using hpow)
      omega
    let hstep : ∃ j' : ℕ, 1 ≤ j' ∧ j' ≤ k - 2 ∧ p ^ (k - j) = p ^ (k - j') :=
      ⟨j, hj, hjle, rfl⟩
    have hchoose_eq : Classical.choose hstep = j := by
      have hspec := Classical.choose_spec hstep
      have hexp : k - j = k - Classical.choose hstep := by
        exact Nat.pow_right_injective hp_prime.two_le hspec.2.2
      omega
    simp [P, hp_prime.ne_one, hk_ne_zero, hnot_prime, hnpp, huniq.1, huniq.2,
      hnot_base, hstep, hchoose_eq]
  have hsupportPrimePowerP : ∀ p k m : ℕ, p ∈ prime_layer -> 2 ≤ k -> P (p ^ k) m ≠ 0 ->
      m = p ∨ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k - 2 ∧ m = p ^ (k - j) := by
    intro p k m hp hk hP
    have hp_prime : Nat.Prime p := by
      simpa [prime_layer] using hp
    have hnot_prime : p ^ k ∉ prime_layer := prime_power_not_prime hp hk
    have hnpp : IsPrimePow (p ^ k) := by
      rw [isPrimePow_nat_iff]
      exact ⟨p, k, hp_prime, by omega, rfl⟩
    have huniq := pp_unique hnpp hp_prime (by omega) rfl
    have hk_ne_zero : k ≠ 0 := by omega
    by_cases hm_base : m = p
    · exact Or.inl hm_base
    · by_cases hmstep : ∃ j : ℕ, 1 ≤ j ∧ j ≤ k - 2 ∧ m = p ^ (k - j)
      · exact Or.inr hmstep
      · exfalso
        have hzero : P (p ^ k) m = 0 := by
          simp [P, hp_prime.ne_one, hk_ne_zero, hnot_prime, hnpp, huniq.1, huniq.2,
            hm_base, hmstep]
        exact hP hzero
  have hcompositeTransition : ∀ m q : ℕ, 2 ≤ m -> m ∉ prime_layer -> 1 < q ->
      P (m * q) m = ArithmeticFunction.vonMangoldt q / Real.log ((m * q : ℕ) : ℝ) := by
    intro m q hm hmprime hq
    have hm_ne_one : m ≠ 1 := by omega
    have hq_ne_one : q ≠ 1 := by omega
    have hmq_two : 2 ≤ m * q := by
      exact Nat.mul_le_mul hm (by omega : 1 ≤ q)
    have hmq_not_prime : m * q ∉ prime_layer := by
      intro hprime_layer
      have hprime_nat : Nat.Prime (m * q) := by
        simpa [prime_layer] using hprime_layer
      exact (Nat.not_prime_mul hm_ne_one hq_ne_one) hprime_nat
    by_cases hmqpp : IsPrimePow (m * q)
    · rcases (isPrimePow_nat_iff (m * q)).mp hmqpp with ⟨p, k, hp, hkpos, hpk⟩
      have hp_layer : p ∈ prime_layer := by
        simpa [prime_layer] using hp
      have hmpp : IsPrimePow m := by
        exact IsPrimePow.dvd hmqpp (dvd_mul_right m q) hm_ne_one
      rcases (isPrimePow_nat_iff m).mp hmpp with ⟨r, a, hr, hapos, hra⟩
      have hr_dvd_pk : r ∣ p ^ k := by
        rw [hpk]
        have hr_dvd_m : r ∣ m := by
          rw [← hra]
          simpa [pow_one] using Nat.pow_dvd_pow r (by omega : 1 ≤ a)
        exact dvd_mul_of_dvd_left hr_dvd_m q
      have hr_eq_hp : r = p := Nat.prime_eq_prime_of_dvd_pow hr hp hr_dvd_pk
      subst r
      have ha_two : 2 ≤ a := by
        by_contra ha_not
        have ha_one : a = 1 := by omega
        have hm_prime_nat : Nat.Prime m := by
          rw [← hra, ha_one, pow_one]
          exact hp
        exact hmprime (by simpa [prime_layer] using hm_prime_nat)
      have hpa_dvd_pk : p ^ a ∣ p ^ k := by
        rw [hpk, hra]
        exact dvd_mul_right m q
      have ha_le_k : a ≤ k := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpa_dvd_pk
      have hq_eq : q = p ^ (k - a) := by
        have hpow_split : p ^ k = p ^ a * p ^ (k - a) := by
          rw [← pow_add]
          congr 1
          omega
        have hmul : p ^ a * q = p ^ a * p ^ (k - a) := by
          calc
            p ^ a * q = m * q := by rw [hra]
            _ = p ^ k := hpk.symm
            _ = p ^ a * p ^ (k - a) := hpow_split
        exact Nat.mul_left_cancel (Nat.pow_pos (a := p) (n := a) hp.pos) hmul
      have hj : 1 ≤ k - a := by
        by_contra hj_not
        have hka_zero : k - a = 0 := by omega
        have hq_one : q = 1 := by
          rw [hq_eq, hka_zero, pow_zero]
        exact hq_ne_one hq_one
      have hjle : k - a ≤ k - 2 := by omega
      have hk_two : 2 ≤ k := by omega
      have hm_eq : m = p ^ (k - (k - a)) := by
        rw [← hra]
        congr 1
        omega
      have hstep := hstepP p k (k - a) hp_layer hk_two hj hjle
      simpa [hpk, hra, hq_eq, hm_eq] using hstep
    · have hnotpp_clause : ∀ p k : ℕ, p ∈ prime_layer -> 2 ≤ k -> m * q ≠ p ^ k := by
        intro p k hp hk hEq
        apply hmqpp
        rw [isPrimePow_nat_iff]
        exact ⟨p, k, by simpa [prime_layer] using hp, by omega, hEq.symm⟩
      have hq_dvd : q ∣ m * q := by
        exact ⟨m, by rw [mul_comm]⟩
      have hdiv_eq : (m * q) / q = m := by
        rw [mul_comm]
        exact Nat.mul_div_right m (by omega)
      simpa [hdiv_eq] using hordinaryP (m * q) q hmq_two hmq_not_prime hnotpp_clause hq hq_dvd
  have hsubinvFinite : ∀ m : ℕ, 2 ≤ m -> ∀ s : Finset ℕ,
      (∑ q ∈ s, if 1 < q then erdos_weight (m * q) * P (m * q) m else 0) ≤
        erdos_weight m := by
    intro m hm s
    have hm_one : 1 ≤ m := by omega
    have hlogm_pos : 0 < Real.log (m : ℝ) := by
      apply Real.log_pos
      exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hm)
    have hweight_nonneg : 0 ≤ erdos_weight m := by
      rw [erdos_weight]
      positivity
    by_cases hmprime : m ∈ prime_layer
    · rcases (eps_modified_chain_prime_power_incoming_reindex P hordinaryP hbaseP
        hsupportPrimePowerP m hmprime).2 s with ⟨t, hst⟩
      have hbound := (modified_prime_power_incoming_bound m hmprime).2 s t
      calc
        (∑ q ∈ s, if 1 < q then erdos_weight (m * q) * P (m * q) m else 0) ≤
            erdos_weight m *
              (Real.log (m : ℝ) *
                  (∑ q ∈ s, if (2 : ℝ) ≤ (q : ℝ) then mangoldt_tail_term m q else 0) +
                modified_prime_power_redirected_finite m t) := hst
        _ ≤ erdos_weight m * 1 := by
          exact mul_le_mul_of_nonneg_left hbound hweight_nonneg
        _ = erdos_weight m := by ring
    · let T : ℕ → ℝ := fun q =>
        if (2 : ℝ) ≤ (q : ℝ) then mangoldt_tail_term m q else 0
      have hpoint : ∀ q ∈ s,
          (if 1 < q then erdos_weight (m * q) * P (m * q) m else 0) =
            erdos_weight m * (Real.log (m : ℝ) * T q) := by
        intro q hqmem
        by_cases hq : 1 < q
        · have hq_two : 2 ≤ q := by omega
          have hq_two_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_two
          have hmq_two : 2 ≤ m * q := Nat.mul_le_mul hm (by omega : 1 ≤ q)
          have hlogmq_pos : 0 < Real.log ((m * q : ℕ) : ℝ) := by
            apply Real.log_pos
            have hmq_gt_one : 1 < m * q := lt_of_lt_of_le Nat.one_lt_two hmq_two
            exact_mod_cast hmq_gt_one
          have hm_real_ne : (m : ℝ) ≠ 0 := by positivity
          have hq_real_ne : (q : ℝ) ≠ 0 := by positivity
          rw [if_pos hq]
          dsimp [T]
          rw [if_pos hq_two_real, hcompositeTransition m q hm hmprime hq]
          rw [erdos_weight, mangoldt_tail_term, Nat.cast_mul]
          field_simp [hm_real_ne, hq_real_ne, hlogm_pos.ne', hlogmq_pos.ne']
          have hmul : (m : ℝ) * erdos_weight m * Real.log (m : ℝ) = 1 := by
            rw [erdos_weight]
            field_simp [hm_real_ne, hlogm_pos.ne']
          calc
            ArithmeticFunction.vonMangoldt q / Real.log ((m : ℝ) * (q : ℝ)) ^ 2 =
                ArithmeticFunction.vonMangoldt q / Real.log ((m : ℝ) * (q : ℝ)) ^ 2 * 1 := by ring
            _ = ArithmeticFunction.vonMangoldt q / Real.log ((m : ℝ) * (q : ℝ)) ^ 2 *
                ((m : ℝ) * erdos_weight m * Real.log (m : ℝ)) := by rw [hmul]
            _ = (m : ℝ) * ArithmeticFunction.vonMangoldt q * erdos_weight m *
                Real.log (m : ℝ) / Real.log ((m : ℝ) * (q : ℝ)) ^ 2 := by ring
        · have hq_lt_two : q < 2 := by omega
          have hq_not_two : ¬2 ≤ q := by omega
          have hq_not_two_real : ¬(2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_not_two
          have hT_zero : T q = 0 := by
            dsimp [T]
            simp [hq_not_two_real]
          simp [hq, hT_zero]
      calc
        (∑ q ∈ s, if 1 < q then erdos_weight (m * q) * P (m * q) m else 0) =
            ∑ q ∈ s, erdos_weight m * (Real.log (m : ℝ) * T q) := by
          apply Finset.sum_congr rfl
          intro q hqmem
          exact hpoint q hqmem
        _ = erdos_weight m * (Real.log (m : ℝ) * ∑ q ∈ s, T q) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ erdos_weight m * 1 := by
          have htail_le : (∑ q ∈ s, T q) ≤ mangoldt_tail_sum m 2 := by
            dsimp [T]
            exact mangoldt_tail_finite_sum_le m hm_one 2 (by norm_num) s
          have hinside_le : Real.log (m : ℝ) * (∑ q ∈ s, T q) ≤ 1 := by
            exact (mul_le_mul_of_nonneg_left htail_le hlogm_pos.le).trans
              (mangoldt_subinvariant_bound m hm)
          exact mul_le_mul_of_nonneg_left hinside_le hweight_nonneg
        _ = erdos_weight m := by ring
  have hsubinvInfinite : ∀ m : ℕ, 2 ≤ m ->
      (∑' q : ℕ, if 1 < q then erdos_weight (m * q) * P (m * q) m else 0) ≤
        erdos_weight m := by
    intro m hm
    apply tsum_le_of_sum_le'
    · rw [erdos_weight]
      positivity
    · intro s
      exact hsubinvFinite m hm s
  refine ⟨P, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n m
    dsimp [P]
    split_ifs with hn_one hm_one hn_prime hm_self hnpp hm_base hm_step hm_div
    · positivity
    · positivity
    · positivity
    · positivity
    · have hspec := pp_spec n hnpp
      have hlog_pos : 0 < Real.log (n : ℝ) := by
        apply Real.log_pos
        have hn_gt_one : 1 < n := by
          rw [← hspec.2.2]
          exact Nat.one_lt_pow (ne_of_gt hspec.2.1) hspec.1.one_lt
        exact_mod_cast hn_gt_one
      exact add_nonneg
        (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog_pos.le)
        (by positivity)
    · have hspec := pp_spec n hnpp
      have hlog_pos : 0 < Real.log (n : ℝ) := by
        apply Real.log_pos
        have hn_gt_one : 1 < n := by
          rw [← hspec.2.2]
          exact Nat.one_lt_pow (ne_of_gt hspec.2.1) hspec.1.one_lt
        exact_mod_cast hn_gt_one
      exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog_pos.le
    · positivity
    · have hn_gt_one : 1 < n := by omega
      have hlog_pos : 0 < Real.log (n : ℝ) := by
        apply Real.log_pos
        exact_mod_cast hn_gt_one
      exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog_pos.le
    · positivity
  · intro n hnpos
    by_cases hn_one : n = 1
    · subst n
      calc
        (∑' m : ℕ, P 1 m) = ∑ m ∈ ({1} : Finset ℕ), P 1 m := by
          refine tsum_eq_sum (s := ({1} : Finset ℕ)) ?_
          intro m hm
          have hm_ne : m ≠ 1 := by simpa using hm
          simp [P, hm_ne]
        _ = 1 := by simp [P]
    · by_cases hn_prime : n ∈ prime_layer
      · calc
          (∑' m : ℕ, P n m) = ∑ m ∈ ({n} : Finset ℕ), P n m := by
            refine tsum_eq_sum (s := ({n} : Finset ℕ)) ?_
            intro m hm
            have hm_ne : m ≠ n := by simpa using hm
            simp [P, hn_one, hn_prime, hm_ne]
          _ = 1 := by simp [P, hn_one, hn_prime]
      · by_cases hnpp : IsPrimePow n
        · let p := ppBase n hnpp
          let k := ppExp n hnpp
          have hspec := pp_spec n hnpp
          have hp : Nat.Prime p := by
            dsimp [p]
            exact hspec.1
          have hk_two : 2 ≤ k := by
            dsimp [k]
            exact pp_exp_two_of_not_prime hnpp hn_prime
          have hk_ne_zero : k ≠ 0 := by omega
          have hn_eq : n = p ^ k := by
            dsimp [p, k]
            exact hspec.2.2.symm
          have hlogp_pos : 0 < Real.log (p : ℝ) := by
            apply Real.log_pos
            exact_mod_cast hp.one_lt
          have hlogn : Real.log (n : ℝ) = (k : ℝ) * Real.log (p : ℝ) := by
            rw [hn_eq, Nat.cast_pow]
            exact Real.log_pow (p : ℝ) k
          let S : Finset ℕ := ({p} : Finset ℕ) ∪
            (Finset.Icc 1 (k - 2)).image (fun j : ℕ => p ^ (k - j))
          have htsum : (∑' m : ℕ, P n m) = ∑ m ∈ S, P n m := by
            refine tsum_eq_sum (s := S) ?_
            intro m hmS
            have hm_ne_p : m ≠ p := by
              intro hm
              apply hmS
              dsimp [S]
              simp [hm]
            have hm_step_false : ¬∃ j : ℕ, 1 ≤ j ∧ j ≤ k - 2 ∧ m = p ^ (k - j) := by
              intro hmstep
              rcases hmstep with ⟨j, hj, hjle, hm_eq⟩
              apply hmS
              dsimp [S]
              exact Finset.mem_insert.mpr
                (Or.inr (Finset.mem_image.mpr
                  ⟨j, Finset.mem_Icc.mpr ⟨hj, hjle⟩, hm_eq.symm⟩))
            simp [P, p, k, hn_one, hn_prime, hnpp, hm_ne_p, hm_step_false]
          have hdisj : Disjoint ({p} : Finset ℕ)
              ((Finset.Icc 1 (k - 2)).image (fun j : ℕ => p ^ (k - j))) := by
            rw [Finset.disjoint_left]
            intro x hx hpows
            simp only [Finset.mem_singleton] at hx
            subst x
            rcases Finset.mem_image.mp hpows with ⟨j, hjmem, hjpow⟩
            have hj := (Finset.mem_Icc.mp hjmem).1
            have hjle := (Finset.mem_Icc.mp hjmem).2
            have hexp : k - j = 1 := by
              exact Nat.pow_right_injective hp.two_le (by simpa [pow_one] using hjpow)
            omega
          have hinj : ∀ a ∈ Finset.Icc 1 (k - 2), ∀ b ∈ Finset.Icc 1 (k - 2),
              p ^ (k - a) = p ^ (k - b) -> a = b := by
            intro a ha b hb hab
            have ha_bounds := Finset.mem_Icc.mp ha
            have hb_bounds := Finset.mem_Icc.mp hb
            have ha_le : a ≤ k := by omega
            have hb_le : b ≤ k := by omega
            have hexp : k - a = k - b := Nat.pow_right_injective hp.two_le hab
            omega
          have hbase_value : P n p =
              ArithmeticFunction.vonMangoldt (p ^ (k - 1)) / Real.log (n : ℝ) + 1 / (k : ℝ) := by
            simp [P, p, k, hn_one, hn_prime, hnpp]
          have hstep_value : ∀ j ∈ Finset.Icc 1 (k - 2),
              P n (p ^ (k - j)) =
                ArithmeticFunction.vonMangoldt (p ^ j) / Real.log (n : ℝ) := by
            intro j hjmem
            have hj : 1 ≤ j := (Finset.mem_Icc.mp hjmem).1
            have hjle : j ≤ k - 2 := (Finset.mem_Icc.mp hjmem).2
            have hnot_base : p ^ (k - j) ≠ p := by
              intro hpow
              have hexp : k - j = 1 := by
                exact Nat.pow_right_injective hp.two_le (by simpa [pow_one] using hpow)
              omega
            let hstep : ∃ j' : ℕ, 1 ≤ j' ∧ j' ≤ k - 2 ∧ p ^ (k - j) = p ^ (k - j') :=
              ⟨j, hj, hjle, rfl⟩
            have hchoose_eq : Classical.choose hstep = j := by
              have hspec_step := Classical.choose_spec hstep
              have hexp : k - j = k - Classical.choose hstep := by
                exact Nat.pow_right_injective hp.two_le hspec_step.2.2
              omega
            simp [P, p, k, hn_one, hn_prime, hnpp, hnot_base, hstep, hchoose_eq]
          have hsum_steps :
              (∑ j ∈ Finset.Icc 1 (k - 2),
                ArithmeticFunction.vonMangoldt (p ^ j) / Real.log (n : ℝ)) =
                ((k - 2 : ℕ) : ℝ) * (Real.log (p : ℝ) / Real.log (n : ℝ)) := by
            calc
              (∑ j ∈ Finset.Icc 1 (k - 2),
                ArithmeticFunction.vonMangoldt (p ^ j) / Real.log (n : ℝ)) =
                  ∑ j ∈ Finset.Icc 1 (k - 2),
                    Real.log (p : ℝ) / Real.log (n : ℝ) := by
                    apply Finset.sum_congr rfl
                    intro j hjmem
                    have hj_ne : j ≠ 0 := by
                      have hj : 1 ≤ j := (Finset.mem_Icc.mp hjmem).1
                      omega
                    rw [ArithmeticFunction.vonMangoldt_apply_pow hj_ne,
                      ArithmeticFunction.vonMangoldt_apply_prime hp]
              _ = ((Finset.Icc 1 (k - 2)).card : ℝ) *
                    (Real.log (p : ℝ) / Real.log (n : ℝ)) := by
                    simp
              _ = ((k - 2 : ℕ) : ℝ) *
                    (Real.log (p : ℝ) / Real.log (n : ℝ)) := by
                    congr 1
                    simp
          have hbase_von : ArithmeticFunction.vonMangoldt (p ^ (k - 1)) = Real.log (p : ℝ) := by
            have hkpred_ne : k - 1 ≠ 0 := by omega
            rw [ArithmeticFunction.vonMangoldt_apply_pow hkpred_ne,
              ArithmeticFunction.vonMangoldt_apply_prime hp]
          rw [htsum]
          calc
            (∑ m ∈ S, P n m) =
                P n p + ∑ m ∈ (Finset.Icc 1 (k - 2)).image (fun j : ℕ => p ^ (k - j)), P n m := by
              dsimp [S]
              have hp_not_mem : p ∉ (Finset.Icc 1 (k - 2)).image (fun j : ℕ => p ^ (k - j)) := by
                intro hpows
                exact (Finset.disjoint_left.mp hdisj) (by simp) hpows
              rw [Finset.sum_insert hp_not_mem]
            _ = P n p + ∑ j ∈ Finset.Icc 1 (k - 2), P n (p ^ (k - j)) := by
              rw [Finset.sum_image]
              intro a ha b hb hab
              exact hinj a (by simpa using ha) b (by simpa using hb) hab
            _ = (ArithmeticFunction.vonMangoldt (p ^ (k - 1)) / Real.log (n : ℝ) + 1 / (k : ℝ)) +
                ∑ j ∈ Finset.Icc 1 (k - 2),
                  ArithmeticFunction.vonMangoldt (p ^ j) / Real.log (n : ℝ) := by
              rw [hbase_value]
              congr 1
              apply Finset.sum_congr rfl
              intro j hj
              exact hstep_value j hj
            _ = (Real.log (p : ℝ) / Real.log (n : ℝ) + 1 / (k : ℝ)) +
                ((k - 2 : ℕ) : ℝ) * (Real.log (p : ℝ) / Real.log (n : ℝ)) := by
              rw [hbase_von, hsum_steps]
            _ = 1 := by
              rw [hlogn]
              have hk_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
                norm_num [Nat.cast_sub hk_two]
              rw [hk_cast]
              field_simp [hlogp_pos.ne', hk_ne_zero]
              ring
        · have hn_ne_zero : n ≠ 0 := by omega
          have hlog_pos : 0 < Real.log (n : ℝ) := by
            apply Real.log_pos
            have hn_gt_one : 1 < n := by omega
            exact_mod_cast hn_gt_one
          have hdiv_compl :
              (∑ m ∈ n.divisors, ArithmeticFunction.vonMangoldt (n / m)) =
                ∑ q ∈ n.divisors, ArithmeticFunction.vonMangoldt q := by
            refine Finset.sum_bij' (fun m _ => n / m) (fun q _ => n / q) ?_ ?_ ?_ ?_ ?_
            · intro m hm
              have hmdvd : m ∣ n := (Nat.mem_divisors.mp hm).1
              exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hmdvd, hn_ne_zero⟩
            · intro q hq
              have hqdvd : q ∣ n := (Nat.mem_divisors.mp hq).1
              exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hqdvd, hn_ne_zero⟩
            · intro m hm
              have hmdvd : m ∣ n := (Nat.mem_divisors.mp hm).1
              exact Nat.div_div_self hmdvd hn_ne_zero
            · intro q hq
              have hqdvd : q ∣ n := (Nat.mem_divisors.mp hq).1
              exact Nat.div_div_self hqdvd hn_ne_zero
            · intro m hm
              rfl
          calc
            (∑' m : ℕ, P n m) = ∑ m ∈ n.divisors, P n m := by
              refine tsum_eq_sum (s := n.divisors) ?_
              intro m hm
              have hmcond_false : ¬(m ∣ n ∧ m < n) := by
                intro hcond
                exact hm (Nat.mem_divisors.mpr ⟨hcond.1, hn_ne_zero⟩)
              simp [P, hn_one, hn_prime, hnpp, hmcond_false]
            _ = ∑ m ∈ n.divisors,
                ArithmeticFunction.vonMangoldt (n / m) / Real.log (n : ℝ) := by
              apply Finset.sum_congr rfl
              intro m hm
              have hmdvd : m ∣ n := (Nat.mem_divisors.mp hm).1
              have hm_le : m ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn_ne_zero) hmdvd
              by_cases hlt : m < n
              · have hmcond : m ∣ n ∧ m < n := ⟨hmdvd, hlt⟩
                simp [P, hn_one, hn_prime, hnpp, hmcond]
              · have hm_eq : m = n := by omega
                subst m
                have hmcond_false : ¬(n ∣ n ∧ n < n) := by omega
                simp [P, hn_one, hn_prime, hnpp, Nat.div_self (Nat.pos_of_ne_zero hn_ne_zero)]
            _ = (1 / Real.log (n : ℝ)) *
                (∑ m ∈ n.divisors, ArithmeticFunction.vonMangoldt (n / m)) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro m hm
              ring
            _ = (1 / Real.log (n : ℝ)) * Real.log (n : ℝ) := by
              rw [hdiv_compl, von_mangoldt_divisor_sum]
            _ = 1 := by
              field_simp [hlog_pos.ne']
  · simp [P]
  · intro m hm
    simp [P, hm]
  · intro p hp
    have hp_prime : Nat.Prime p := by
      simpa [prime_layer] using hp
    simp [P, hp, hp_prime.ne_one]
  · intro p m hp hm
    have hp_prime : Nat.Prime p := by
      simpa [prime_layer] using hp
    simp [P, hp, hp_prime.ne_one, hm]
  · intro n m hn hPne
    dsimp [P] at hPne
    split_ifs at hPne with hn_one hm_one hn_prime hm_self hnpp hm_base hmstep hmdiv
    · omega
    · exact (hPne rfl).elim
    · subst m
      exact ⟨dvd_rfl, Or.inl ⟨rfl, hn_prime⟩⟩
    · exact (hPne rfl).elim
    · have hspec := pp_spec n hnpp
      have hk_two : 2 ≤ ppExp n hnpp := pp_exp_two_of_not_prime hnpp hn_prime
      have hdiv : ppBase n hnpp ∣ n := by
        have hdiv_pow : ppBase n hnpp ∣ ppBase n hnpp ^ ppExp n hnpp := by
          simpa [pow_one] using Nat.pow_dvd_pow (ppBase n hnpp) (by omega : 1 ≤ ppExp n hnpp)
        simpa [hspec.2.2] using hdiv_pow
      have hlt : ppBase n hnpp < n := by
        have hlt_pow : ppBase n hnpp < ppBase n hnpp ^ ppExp n hnpp := by
          simpa [pow_one] using Nat.pow_lt_pow_right hspec.1.one_lt (by omega : 1 < ppExp n hnpp)
        simpa [hspec.2.2] using hlt_pow
      rw [hm_base]
      exact ⟨hdiv, Or.inr hlt⟩
    · have hspec := pp_spec n hnpp
      rcases hmstep with ⟨j, hj, hjle, hm_eq⟩
      have hdiv : m ∣ n := by
        have hdiv_pow : ppBase n hnpp ^ (ppExp n hnpp - j) ∣
            ppBase n hnpp ^ ppExp n hnpp := by
          exact Nat.pow_dvd_pow (ppBase n hnpp) (by omega : ppExp n hnpp - j ≤ ppExp n hnpp)
        simpa [hm_eq, hspec.2.2] using hdiv_pow
      have hlt : m < n := by
        have hlt_pow : ppBase n hnpp ^ (ppExp n hnpp - j) <
            ppBase n hnpp ^ ppExp n hnpp := by
          exact Nat.pow_lt_pow_right hspec.1.one_lt (by omega : ppExp n hnpp - j < ppExp n hnpp)
        simpa [hm_eq, hspec.2.2] using hlt_pow
      exact ⟨hdiv, Or.inr hlt⟩
    · exact (hPne rfl).elim
    · exact ⟨hmdiv.1, Or.inr hmdiv.2⟩
    · exact (hPne rfl).elim
  · intro n q hn hnprime hnotpp hq hqdiv
    have hn_ne_one : n ≠ 1 := by omega
    have hnpp_false : ¬ IsPrimePow n := by
      intro hnpp
      rcases (isPrimePow_nat_iff n).mp hnpp with ⟨p, k, hp, hkpos, hpow⟩
      by_cases hk_one : k = 1
      · have hn_prime_nat : Nat.Prime n := by
          rw [← hpow, hk_one, pow_one]
          exact hp
        exact hnprime (by simpa [prime_layer] using hn_prime_nat)
      · have hk_two : 2 ≤ k := by omega
        exact hnotpp p k (by simpa [prime_layer] using hp) hk_two (by rw [← hpow])
    have hdiv : n / q ∣ n ∧ n / q < n := by
      constructor
      · exact Nat.div_dvd_of_dvd hqdiv
      · have hqpos : 0 < q := by omega
        rw [Nat.div_lt_iff_lt_mul hqpos]
        have hnpos : 0 < n := by omega
        simpa using Nat.mul_lt_mul_of_pos_left hq hnpos
    have hq_eq : n / (n / q) = q := by
      exact Nat.div_div_self hqdiv (by omega)
    simp [P, hn_ne_one, hnprime, hnpp_false, hdiv, hq_eq]
  · intro p k hp hk
    have hp_prime : Nat.Prime p := by
      simpa [prime_layer] using hp
    have hne_one : p ^ k ≠ 1 := prime_power_ne_one hp (by omega)
    have hnot_prime : p ^ k ∉ prime_layer := prime_power_not_prime hp hk
    have hnpp : IsPrimePow (p ^ k) := by
      rw [isPrimePow_nat_iff]
      exact ⟨p, k, hp_prime, by omega, rfl⟩
    have huniq := pp_unique hnpp hp_prime (by omega) rfl
    have hk_ne_zero : k ≠ 0 := by omega
    simp [P, hp_prime.ne_one, hk_ne_zero, hnot_prime, hnpp, huniq.1, huniq.2]
  · intro p k j hp hk hj hjle
    have hp_prime : Nat.Prime p := by
      simpa [prime_layer] using hp
    have hnot_prime : p ^ k ∉ prime_layer := prime_power_not_prime hp hk
    have hnpp : IsPrimePow (p ^ k) := by
      rw [isPrimePow_nat_iff]
      exact ⟨p, k, hp_prime, by omega, rfl⟩
    have huniq := pp_unique hnpp hp_prime (by omega) rfl
    have hk_ne_zero : k ≠ 0 := by omega
    have hnot_base : p ^ (k - j) ≠ p := by
      intro hpow
      have hexp : k - j = 1 := by
        exact Nat.pow_right_injective hp_prime.two_le (by simpa [pow_one] using hpow)
      omega
    let hstep : ∃ j' : ℕ, 1 ≤ j' ∧ j' ≤ k - 2 ∧ p ^ (k - j) = p ^ (k - j') :=
      ⟨j, hj, hjle, rfl⟩
    have hchoose_eq : Classical.choose hstep = j := by
      have hspec := Classical.choose_spec hstep
      have hexp : k - j = k - Classical.choose hstep := by
        exact Nat.pow_right_injective hp_prime.two_le hspec.2.2
      omega
    simp [P, hp_prime.ne_one, hk_ne_zero, hnot_prime, hnpp, huniq.1, huniq.2,
      hnot_base, hstep, hchoose_eq]
  · intro p k m hp hk hP
    have hp_prime : Nat.Prime p := by
      simpa [prime_layer] using hp
    have hnot_prime : p ^ k ∉ prime_layer := prime_power_not_prime hp hk
    have hnpp : IsPrimePow (p ^ k) := by
      rw [isPrimePow_nat_iff]
      exact ⟨p, k, hp_prime, by omega, rfl⟩
    have huniq := pp_unique hnpp hp_prime (by omega) rfl
    have hk_ne_zero : k ≠ 0 := by omega
    by_cases hm_base : m = p
    · exact Or.inl hm_base
    · by_cases hmstep : ∃ j : ℕ, 1 ≤ j ∧ j ≤ k - 2 ∧ m = p ^ (k - j)
      · exact Or.inr hmstep
      · exfalso
        have hzero : P (p ^ k) m = 0 := by
          simp [P, hp_prime.ne_one, hk_ne_zero, hnot_prime, hnpp, huniq.1, huniq.2,
            hm_base, hmstep]
        exact hP hzero
  · exact hsubinvInfinite
  · exact hsubinvFinite

structure eps_adjoint_kernel_package (P : ℕ → ℕ → ℝ)
    (U : Option ℕ → Option ℕ → ℝ) : Prop where
  nonneg : ∀ a b : Option ℕ, 0 ≤ U a b
  row_tsum : ∀ n : ℕ, 2 ≤ n ->
    (∑' m : ℕ, if 2 ≤ m then U (some n) (some m) else 0) +
        U (some n) none = 1
  finite_row : ∀ n : ℕ, 2 ≤ n -> ∀ s : Finset ℕ,
    (∑ m ∈ s, if 2 ≤ m then U (some n) (some m) else 0) ≤ 1
  none_none : U (none : Option ℕ) (none : Option ℕ) = 1
  none_some : ∀ m : ℕ, U (none : Option ℕ) (some m) = 0
  diag_zero : ∀ n : ℕ, 2 ≤ n -> U (some n) (some n) = 0
  adjoint_formula : ∀ n m : ℕ, 2 ≤ n -> 2 ≤ m -> m ≠ n ->
    U (some n) (some m) = erdos_weight m / erdos_weight n * P m n
  support : ∀ n m : ℕ, U (some n) (some m) ≠ 0 ->
    2 ≤ n ∧ 2 ≤ m ∧ ∃ q : ℕ, 1 < q ∧ m = n * q
  slack : ∀ n : ℕ, 2 ≤ n ->
    U (some n) none =
      1 - (∑' m : ℕ,
        if 2 ≤ m ∧ m ≠ n then erdos_weight m / erdos_weight n * P m n else 0)

structure eps_adjoint_hitting_mass_facts (U : Option ℕ → Option ℕ → ℝ)
    (h : ℕ → ℝ) : Prop where
  nonneg : ∀ n : ℕ, 0 ≤ h n
  recurrence : ∀ n : ℕ, 2 ≤ n ->
    h n =
      prime_layer.indicator erdos_weight n +
        (∑' q : ℕ,
          if 1 < q ∧ q ∣ n ∧ 2 ≤ n / q then
            h (n / q) * U (some (n / q)) (some n)
          else 0)
  equals_erdos : ∀ n : ℕ, h n = erdos_weight n
  prime_summable : Summable (fun n : ℕ => prime_layer.indicator h n)

abbrev eps_adjoint_primitive_chain_antichain_facts (h : ℕ → ℝ) : Prop :=
  ∀ A : Set ℕ, primitive_set A ->
    (∀ s : Finset ℕ,
      (∑ n ∈ s, A.indicator h n) ≤
        ∑' n : ℕ, prime_layer.indicator h n) ∧
    Summable (fun n : ℕ => A.indicator h n) ∧
      (∑' n : ℕ, A.indicator h n) ≤
        ∑' n : ℕ, prime_layer.indicator h n

lemma eps_adjoint_kernel_package_from_subinvariant {P : ℕ → ℕ → ℝ} :
    eps_modified_chain_kernel_subinvariant P ->
      ∃ U : Option ℕ → Option ℕ → ℝ, eps_adjoint_kernel_package P U := by
  classical
  intro hP
  let U : Option ℕ → Option ℕ → ℝ := fun a b =>
    match a, b with
    | none, none => 1
    | none, some _ => 0
    | some n, none =>
        if 2 ≤ n then
          1 - (∑' m : ℕ,
            if 2 ≤ m ∧ m ≠ n then erdos_weight m / erdos_weight n * P m n else 0)
        else 0
    | some n, some m =>
        if 2 ≤ n ∧ 2 ≤ m ∧ m ≠ n then
          erdos_weight m / erdos_weight n * P m n
        else 0
  refine ⟨U, ?_⟩
  rcases hP with
    ⟨hP_nonneg, hP_row, hP_one, hP_one_zero, hP_prime_absorb,
      hP_prime_zero, hP_support, hP_rule, hP_pp_redirect,
      hP_pp_rule, hP_pp_support, hP_subinf, hP_subfin⟩
  have hweight_pos : ∀ n : ℕ, 2 ≤ n -> 0 < erdos_weight n := by
    intro n hn
    rw [erdos_weight]
    apply div_pos zero_lt_one
    apply mul_pos
    · exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hn)
    · apply Real.log_pos
      exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  have hweight_nonneg : ∀ n : ℕ, 2 ≤ n -> 0 ≤ erdos_weight n := by
    intro n hn
    exact (hweight_pos n hn).le
  have hrow_term_nonneg : ∀ n m : ℕ, 2 ≤ n ->
      0 ≤ (if 2 ≤ m ∧ m ≠ n then erdos_weight m / erdos_weight n * P m n else 0) := by
    intro n m hn
    by_cases hm : 2 ≤ m ∧ m ≠ n
    · rw [if_pos hm]
      exact mul_nonneg (div_nonneg (hweight_nonneg m hm.1) (hweight_nonneg n hn))
        (hP_nonneg m n)
    · rw [if_neg hm]
  have hrow_finite_bound : ∀ n : ℕ, 2 ≤ n -> ∀ s : Finset ℕ,
      (∑ m ∈ s,
        if 2 ≤ m ∧ m ≠ n then erdos_weight m / erdos_weight n * P m n else 0) ≤ 1 := by
    intro n hn s
    let r : Finset ℕ := s.filter (fun m => 2 ≤ m ∧ m ≠ n ∧ P m n ≠ 0)
    have hmul_div : ∀ m ∈ r, m = n * (m / n) ∧ 1 < m / n := by
      intro m hm
      have hm' : 2 ≤ m ∧ m ≠ n ∧ P m n ≠ 0 := by
        have hm'' : m ∈ s ∧ (2 ≤ m ∧ m ≠ n ∧ P m n ≠ 0) := by
          simpa [r] using hm
        exact hm''.2
      have hsupp := hP_support m n hm'.1 hm'.2.2
      have hlt : n < m := by
        rcases hsupp.2 with hdiag | hlt
        · exact False.elim (hm'.2.1 hdiag.1.symm)
        · exact hlt
      have hmul : m = n * (m / n) := (Nat.mul_div_cancel' hsupp.1).symm
      have hqpos : 0 < m / n := by
        by_contra hqnot
        have hqzero : m / n = 0 := Nat.eq_zero_of_not_pos hqnot
        rw [hmul, hqzero, Nat.mul_zero] at hlt
        omega
      have hqne : m / n ≠ 1 := by
        intro hqone
        rw [hmul, hqone, Nat.mul_one] at hm'
        exact hm'.2.1 rfl
      have hqgt : 1 < m / n := by omega
      exact ⟨hmul, hqgt⟩
    have hsum_restrict :
        (∑ m ∈ s,
          if 2 ≤ m ∧ m ≠ n then erdos_weight m / erdos_weight n * P m n else 0) =
            ∑ m ∈ r, erdos_weight m / erdos_weight n * P m n := by
      dsimp [r]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m hm
      by_cases hmcond : 2 ≤ m ∧ m ≠ n
      · by_cases hpmn : P m n = 0
        · rw [if_pos hmcond, hpmn, mul_zero]
          simp
        · rw [if_pos hmcond]
          have hpred : 2 ≤ m ∧ m ≠ n ∧ P m n ≠ 0 := ⟨hmcond.1, hmcond.2, hpmn⟩
          rw [if_pos hpred]
      · rw [if_neg hmcond]
        have hpred : ¬(2 ≤ m ∧ m ≠ n ∧ P m n ≠ 0) := by
          intro h
          exact hmcond ⟨h.1, h.2.1⟩
        rw [if_neg hpred]
    have hsum_image_raw :
        (∑ q ∈ r.image (fun m => m / n),
          if 1 < q then erdos_weight (n * q) / erdos_weight n * P (n * q) n else 0) =
            ∑ m ∈ r,
              if 1 < m / n then
                erdos_weight (n * (m / n)) / erdos_weight n * P (n * (m / n)) n
              else 0 := by
      rw [Finset.sum_image]
      intro a ha b hb hab
      have ha_eq := (hmul_div a ha).1
      have hb_eq := (hmul_div b hb).1
      change a / n = b / n at hab
      rw [ha_eq, hb_eq, hab]
    have hsum_image_congr :
        (∑ m ∈ r,
          if 1 < m / n then
            erdos_weight (n * (m / n)) / erdos_weight n * P (n * (m / n)) n
          else 0) =
            ∑ m ∈ r, erdos_weight m / erdos_weight n * P m n := by
      apply Finset.sum_congr rfl
      intro m hm
      have hmd := hmul_div m hm
      rw [if_pos hmd.2, ← hmd.1]
    have hsum_image :
        (∑ m ∈ r, erdos_weight m / erdos_weight n * P m n) =
          ∑ q ∈ r.image (fun m => m / n),
            if 1 < q then erdos_weight (n * q) / erdos_weight n * P (n * q) n else 0 := by
      exact (hsum_image_raw.trans hsum_image_congr).symm
    have hscale_eq :
        (∑ q ∈ r.image (fun m => m / n),
          if 1 < q then erdos_weight (n * q) / erdos_weight n * P (n * q) n else 0) =
            (1 / erdos_weight n) *
              ∑ q ∈ r.image (fun m => m / n),
                if 1 < q then erdos_weight (n * q) * P (n * q) n else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      by_cases hqone : 1 < q
      · rw [if_pos hqone, if_pos hqone]
        ring
      · rw [if_neg hqone, if_neg hqone]
        ring
    have hscaled_le :
        (1 / erdos_weight n) *
          (∑ q ∈ r.image (fun m => m / n),
            if 1 < q then erdos_weight (n * q) * P (n * q) n else 0) ≤ 1 := by
      have hsub := hP_subfin n hn (r.image (fun m => m / n))
      have hmul := mul_le_mul_of_nonneg_left hsub
        (div_nonneg zero_le_one (hweight_nonneg n hn))
      calc
        (1 / erdos_weight n) *
            (∑ q ∈ r.image (fun m => m / n),
              if 1 < q then erdos_weight (n * q) * P (n * q) n else 0) ≤
            (1 / erdos_weight n) * erdos_weight n := hmul
        _ = 1 := by
            field_simp [(hweight_pos n hn).ne']
    calc
      (∑ m ∈ s,
        if 2 ≤ m ∧ m ≠ n then erdos_weight m / erdos_weight n * P m n else 0) =
          ∑ m ∈ r, erdos_weight m / erdos_weight n * P m n := hsum_restrict
      _ = ∑ q ∈ r.image (fun m => m / n),
            if 1 < q then erdos_weight (n * q) / erdos_weight n * P (n * q) n else 0 := hsum_image
      _ = (1 / erdos_weight n) *
            ∑ q ∈ r.image (fun m => m / n),
              if 1 < q then erdos_weight (n * q) * P (n * q) n else 0 := hscale_eq
      _ ≤ 1 := hscaled_le
  have hrow_tsum_bound : ∀ n : ℕ, 2 ≤ n ->
      (∑' m : ℕ,
        if 2 ≤ m ∧ m ≠ n then erdos_weight m / erdos_weight n * P m n else 0) ≤ 1 := by
    intro n hn
    apply tsum_le_of_sum_le'
    · norm_num
    · intro s
      exact hrow_finite_bound n hn s
  have hrow_tsum_eq : ∀ n : ℕ, 2 ≤ n ->
      (∑' m : ℕ, if 2 ≤ m then U (some n) (some m) else 0) =
        ∑' m : ℕ,
          if 2 ≤ m ∧ m ≠ n then erdos_weight m / erdos_weight n * P m n else 0 := by
    intro n hn
    apply tsum_congr
    intro m
    by_cases hm : 2 ≤ m
    · by_cases hmn : m ≠ n
      · simp [U, hn, hm, hmn]
      · simp [U, hn, hm, hmn]
    · have hnot : ¬(2 ≤ m ∧ m ≠ n) := by
        intro h
        exact hm h.1
      simp [U, hm]
  have hrow_finset_eq : ∀ n : ℕ, 2 ≤ n -> ∀ s : Finset ℕ,
      (∑ m ∈ s, if 2 ≤ m then U (some n) (some m) else 0) =
        ∑ m ∈ s,
          if 2 ≤ m ∧ m ≠ n then erdos_weight m / erdos_weight n * P m n else 0 := by
    intro n hn s
    apply Finset.sum_congr rfl
    intro m hm_mem
    by_cases hm : 2 ≤ m
    · by_cases hmn : m ≠ n
      · simp [U, hn, hm, hmn]
      · simp [U, hn, hm, hmn]
    · have hnot : ¬(2 ≤ m ∧ m ≠ n) := by
        intro h
        exact hm h.1
      simp [U, hm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    cases a with
    | none =>
      cases b <;> simp [U]
    | some n =>
      cases b with
      | none =>
        by_cases hn : 2 ≤ n
        · simp [U, hn, sub_nonneg.mpr (hrow_tsum_bound n hn)]
        · simp [U, hn]
      | some m =>
        by_cases hcond : 2 ≤ n ∧ 2 ≤ m ∧ m ≠ n
        · dsimp [U]
          rw [if_pos hcond]
          exact mul_nonneg
            (div_nonneg (hweight_nonneg m hcond.2.1) (hweight_nonneg n hcond.1))
            (hP_nonneg m n)
        · dsimp [U]
          rw [if_neg hcond]
  · intro n hn
    rw [hrow_tsum_eq n hn]
    simp [U, hn]
  · intro n hn s
    rw [hrow_finset_eq n hn s]
    exact hrow_finite_bound n hn s
  · simp [U]
  · intro m
    simp [U]
  · intro n hn
    simp [U, hn]
  · intro n m hn hm hne
    simp [U, hn, hm, hne]
  · intro n m hne
    by_cases hcond : 2 ≤ n ∧ 2 ≤ m ∧ m ≠ n
    · have hpmn : P m n ≠ 0 := by
        intro hp
        apply hne
        simp [U, hcond, hp]
      have hsupp := hP_support m n hcond.2.1 hpmn
      have hlt : n < m := by
        rcases hsupp.2 with hdiag | hlt
        · exact False.elim (hcond.2.2 hdiag.1.symm)
        · exact hlt
      rcases hsupp.1 with ⟨q, hqeq⟩
      have hqgt : 1 < q := by
        have hqpos : 0 < q := by
          by_contra hqnot
          have hqzero : q = 0 := Nat.eq_zero_of_not_pos hqnot
          rw [hqzero, Nat.mul_zero] at hqeq
          omega
        have hqne : q ≠ 1 := by
          intro hqone
          rw [hqone, Nat.mul_one] at hqeq
          omega
        omega
      exact ⟨hcond.1, hcond.2.1, ⟨q, hqgt, hqeq⟩⟩
    · exfalso
      apply hne
      simp [U, hcond]
  · intro n hn
    simp [U, hn]

lemma eps_adjoint_hitting_mass_facts_from_adjoint_kernel {P : ℕ → ℕ → ℝ}
    {U : Option ℕ → Option ℕ → ℝ} :
    eps_modified_chain_kernel_subinvariant P -> eps_adjoint_kernel_package P U ->
      eps_adjoint_hitting_mass_facts U erdos_weight := by
  classical
  intro hP hU
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    rw [erdos_weight]
    positivity
  · intro n hn
    rcases hP with
      ⟨hP_nonneg, hP_row, hP_one_one, hP_one_zero, hP_prime_one, hP_prime_zero,
        hP_support, hP_ordinary, hP_prime_power_base, hP_prime_power_step,
        hP_prime_power_support, hP_subinv, hP_subinv_finite⟩
    rcases hU with
      ⟨hU_nonneg, hU_row, hU_finite_row, hU_none_none, hU_none_some,
        hU_diag_zero, hU_formula, hU_support, hU_slack⟩
    by_cases hnprime : n ∈ prime_layer
    · have hnprime_nat : Nat.Prime n := by
        simpa [prime_layer] using hnprime
      have hsum_zero :
          (∑' (q : ℕ),
            if 1 < q ∧ q ∣ n ∧ 2 ≤ n / q then
              erdos_weight (n / q) * U (some (n / q)) (some n)
            else 0) = 0 := by
        have hfun_zero :
            (fun q : ℕ =>
              if 1 < q ∧ q ∣ n ∧ 2 ≤ n / q then
                erdos_weight (n / q) * U (some (n / q)) (some n)
              else 0) = fun _ : ℕ => 0 := by
          funext q
          by_cases hq : 1 < q ∧ q ∣ n ∧ 2 ≤ n / q
          · have hq_ne_one : q ≠ 1 := by omega
            have hn_eq_q : n = q := (Nat.Prime.dvd_iff_eq hnprime_nat hq_ne_one).mp hq.2.1
            have hquot : n / q = 1 := by
              rw [← hn_eq_q]
              exact Nat.div_self hnprime_nat.pos
            omega
          · simp [hq]
        rw [hfun_zero]
        simp
      simp [Set.indicator_of_mem hnprime, hsum_zero]
    · have hn_pos : 0 < n := by omega
      have hn_ne_zero : n ≠ 0 := by omega
      have hP_n_one : P n 1 = 0 := by
        by_contra hP_n_one_ne
        by_cases hnpp : IsPrimePow n
        · rcases (isPrimePow_nat_iff n).mp hnpp with ⟨p, k, hp, hkpos, hpk⟩
          have hp_layer : p ∈ prime_layer := by
            simpa [prime_layer] using hp
          have hk_two : 2 ≤ k := by
            by_contra hk_not_two
            have hk_one : k = 1 := by omega
            subst k
            rw [pow_one] at hpk
            have hn_prime_nat : Nat.Prime n := hpk ▸ hp
            exact hnprime (by simpa [prime_layer] using hn_prime_nat)
          have hsupport_one :
              1 = p ∨ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k - 2 ∧ 1 = p ^ (k - j) := by
            exact hP_prime_power_support p k 1 hp_layer hk_two (by simpa [hpk] using hP_n_one_ne)
          rcases hsupport_one with h_eq_p | ⟨j, hj_one, hj_le, h_eq_pow⟩
          · exact hp.ne_one h_eq_p.symm
          · have hexp_ne_zero : k - j ≠ 0 := by omega
            have hpow_gt : 1 < p ^ (k - j) := Nat.one_lt_pow hexp_ne_zero hp.one_lt
            exact (ne_of_gt hpow_gt) h_eq_pow.symm
        · have hn_not_prime_power_clause :
              ∀ p k : ℕ, p ∈ prime_layer -> 2 ≤ k -> n ≠ p ^ k := by
            intro p k hp hk hnk
            apply hnpp
            rw [isPrimePow_nat_iff]
            exact ⟨p, k, by simpa [prime_layer] using hp, by omega, hnk.symm⟩
          have hordinary := hP_ordinary n n hn hnprime hn_not_prime_power_clause (by omega) dvd_rfl
          have hLambda_zero : ArithmeticFunction.vonMangoldt n = 0 :=
            (ArithmeticFunction.vonMangoldt_eq_zero_iff).mpr hnpp
          have hP_n_one_zero : P n 1 = 0 := by
            simpa [Nat.div_self hn_pos, hLambda_zero] using hordinary
          exact hP_n_one_ne hP_n_one_zero
      have hP_n_self : P n n = 0 := by
        by_contra hP_n_self_ne
        have hsupport_self := hP_support n n hn hP_n_self_ne
        rcases hsupport_self.2 with hprime_case | hlt
        · exact hnprime hprime_case.2
        · exact (Nat.lt_irrefl n) hlt
      let G : ℕ → ℝ := fun m => if 2 ≤ m ∧ m ≠ n then P n m else 0
      have hG_eq_P : G = fun m : ℕ => P n m := by
        funext m
        dsimp [G]
        by_cases hm : 2 ≤ m ∧ m ≠ n
        · simp [hm]
        · have hP_zero : P n m = 0 := by
            by_cases hm_one : m = 1
            · subst m
              exact hP_n_one
            · by_cases hm_self : m = n
              · subst m
                exact hP_n_self
              · have hm_not_two : ¬2 ≤ m := by
                  intro hm_two
                  exact hm ⟨hm_two, hm_self⟩
                have hm_zero : m = 0 := by omega
                subst m
                by_contra hP_n_zero_ne
                have hsupport_zero := hP_support n 0 hn hP_n_zero_ne
                rcases hsupport_zero.1 with ⟨c, hc⟩
                omega
          simp [hm, hP_zero]
      have hG_tsum : (∑' m : ℕ, G m) = 1 := by
        rw [hG_eq_P]
        exact hP_row n (by omega)
      have hP_qsum :
          (∑' (q : ℕ), if 1 < q ∧ q ∣ n ∧ 2 ≤ n / q then P n (n / q) else 0) = 1 := by
        have hq_fin :
            (∑' (q : ℕ), if 1 < q ∧ q ∣ n ∧ 2 ≤ n / q then P n (n / q) else 0) =
              ∑ q ∈ n.divisors, if 1 < q ∧ q ∣ n ∧ 2 ≤ n / q then P n (n / q) else 0 := by
          refine tsum_eq_sum (L := SummationFilter.unconditional ℕ) (s := n.divisors)
            (f := fun q : ℕ => if 1 < q ∧ q ∣ n ∧ 2 ≤ n / q then P n (n / q) else 0) ?_
          intro q hq_not_mem
          have hq_not_dvd : ¬q ∣ n := by
            intro hq_dvd
            exact hq_not_mem (Nat.mem_divisors.mpr ⟨hq_dvd, hn_ne_zero⟩)
          simp [hq_not_dvd]
        have hG_fin :
            (∑' m : ℕ, G m) = ∑ m ∈ n.divisors, G m := by
          refine tsum_eq_sum (L := SummationFilter.unconditional ℕ) (s := n.divisors) (f := G) ?_
          intro m hm_not_mem
          dsimp [G]
          by_cases hm : 2 ≤ m ∧ m ≠ n
          · by_cases hP_nm : P n m = 0
            · simp [hm, hP_nm]
            · have hsupport_m := hP_support n m hn hP_nm
              exact False.elim (hm_not_mem (Nat.mem_divisors.mpr ⟨hsupport_m.1, hn_ne_zero⟩))
          · simp [hm]
        have hfin_reindex :
            (∑ q ∈ n.divisors, if 1 < q ∧ q ∣ n ∧ 2 ≤ n / q then P n (n / q) else 0) =
              ∑ m ∈ n.divisors, G m := by
          calc
            (∑ q ∈ n.divisors, if 1 < q ∧ q ∣ n ∧ 2 ≤ n / q then P n (n / q) else 0)
                = ∑ q ∈ n.divisors, G (n / q) := by
                  refine Finset.sum_congr rfl ?_
                  intro q hq_mem
                  have hq_dvd : q ∣ n := (Nat.mem_divisors.mp hq_mem).1
                  have hq_pos : 0 < q := Nat.pos_of_dvd_of_pos hq_dvd hn_pos
                  by_cases hq_one : q = 1
                  · subst q
                    simp [G]
                  · have hq_gt_one : 1 < q := by omega
                    have hquot_ne : n / q ≠ n := by
                      have hquot_lt : n / q < n := Nat.div_lt_self hn_pos hq_gt_one
                      omega
                    simp [G, hq_gt_one, hq_dvd, hquot_ne]
            _ = ∑ m ∈ n.divisors, G m := Nat.sum_div_divisors n G
        rw [hq_fin, hfin_reindex]
        rw [← hG_fin]
        exact hG_tsum
      have hweighted_sum :
          (∑' (q : ℕ),
            if 1 < q ∧ q ∣ n ∧ 2 ≤ n / q then
              erdos_weight (n / q) * U (some (n / q)) (some n)
            else 0) = erdos_weight n := by
        have hterm_eq : ∀ q : ℕ,
            (if 1 < q ∧ q ∣ n ∧ 2 ≤ n / q then
              erdos_weight (n / q) * U (some (n / q)) (some n)
            else 0) =
              erdos_weight n *
                (if 1 < q ∧ q ∣ n ∧ 2 ≤ n / q then P n (n / q) else 0) := by
          intro q
          by_cases hq : 1 < q ∧ q ∣ n ∧ 2 ≤ n / q
          · have hquot_ne_n : n ≠ n / q := by
              have hquot_lt : n / q < n := Nat.div_lt_self hn_pos hq.1
              omega
            have hweight_quot_ne : erdos_weight (n / q) ≠ 0 := by
              have hquot_pos : 0 < ((n / q : ℕ) : ℝ) := by
                exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hq.2.2)
              have hlog_pos : 0 < Real.log ((n / q : ℕ) : ℝ) := by
                apply Real.log_pos
                exact_mod_cast (Nat.lt_of_lt_of_le Nat.one_lt_two hq.2.2)
              rw [erdos_weight]
              exact ne_of_gt (one_div_pos.mpr (mul_pos hquot_pos hlog_pos))
            rw [if_pos hq, if_pos hq]
            rw [hU_formula (n / q) n hq.2.2 hn hquot_ne_n]
            field_simp [hweight_quot_ne]
          · simp [hq]
        calc
          (∑' (q : ℕ),
            if 1 < q ∧ q ∣ n ∧ 2 ≤ n / q then
              erdos_weight (n / q) * U (some (n / q)) (some n)
            else 0)
              = ∑' q : ℕ,
                  erdos_weight n *
                    (if 1 < q ∧ q ∣ n ∧ 2 ≤ n / q then P n (n / q) else 0) := by
                exact tsum_congr hterm_eq
          _ = erdos_weight n *
                (∑' q : ℕ, if 1 < q ∧ q ∣ n ∧ 2 ≤ n / q then P n (n / q) else 0) := by
                rw [tsum_mul_left]
          _ = erdos_weight n := by
                rw [hP_qsum, mul_one]
      simp [Set.indicator_of_notMem hnprime, hweighted_sum]
  · intro n
    rfl
  · rcases erdos_sarkozy_szemeredi_1196 with ⟨C, hC⟩
    have hprim : primitive_set prime_layer := by
      rw [primitive_set]
      intro a ha b hb hne hdiv
      have hpa : Nat.Prime a := by
        simpa [prime_layer] using ha
      have hpb : Nat.Prime b := by
        simpa [prime_layer] using hb
      have hb_eq_a : b = a := (Nat.Prime.dvd_iff_eq hpb hpa.ne_one).mp hdiv
      exact hne hb_eq_a.symm
    have hsupp : supported_above prime_layer 2 := by
      intro n hn
      have hnprime : Nat.Prime n := by
        simpa [prime_layer] using hn
      exact_mod_cast hnprime.two_le
    exact (hC.bound 2 (by norm_num) prime_layer hprim hsupp).1

lemma eps_adjoint_pathwise_primitive_chain_antichain_bound {P : ℕ → ℕ → ℝ}
    {U : Option ℕ → Option ℕ → ℝ} {h : ℕ → ℝ} :
    eps_adjoint_kernel_package P U -> eps_adjoint_hitting_mass_facts U h ->
      eps_adjoint_primitive_chain_antichain_facts h := by
  classical
  intro hU hh
  have hfinite : ∀ A : Set ℕ, primitive_set A -> ∀ s : Finset ℕ,
      (∑ n ∈ s, A.indicator h n) ≤
        ∑' n : ℕ, prime_layer.indicator h n := by
    intro A hA s
    rcases hU with
      ⟨hU_nonneg, hU_row_tsum, hU_row_fin, hU_none_none, hU_none_some,
        hU_diag, hU_adjoint, hU_support, hU_slack⟩
    rcases hh with ⟨hh_nonneg, hh_rec, hh_eq, hh_prime_summ⟩
    let T : Finset ℕ := s.filter (fun n => n ∈ A ∧ 2 ≤ n)
    let D : Finset ℕ := T.biUnion (fun a => a.divisors.filter (fun d => 2 ≤ d))
    let N : Finset ℕ := D.filter (fun n => n ∉ T)
    have hD_two : ∀ n : ℕ, n ∈ D -> 2 ≤ n := by
      intro n hn
      dsimp [D] at hn
      rcases Finset.mem_biUnion.mp hn with ⟨a, haT, hn⟩
      exact (Finset.mem_filter.mp hn).2
    have hT_subset_D : T ⊆ D := by
      intro n hnT
      have hnT' : n ∈ s ∧ n ∈ A ∧ 2 ≤ n := by
        simpa [T] using hnT
      dsimp [D]
      refine Finset.mem_biUnion.mpr ⟨n, hnT, ?_⟩
      have hn_ne : n ≠ 0 := by omega
      simp [hnT'.2.2, hn_ne]
    have hD_dvd_active : ∀ n : ℕ, n ∈ D -> ∃ a : ℕ, a ∈ T ∧ n ∣ a := by
      intro n hn
      dsimp [D] at hn
      rcases Finset.mem_biUnion.mp hn with ⟨a, haT, hn⟩
      have hn' := Finset.mem_filter.mp hn
      exact ⟨a, haT, (Nat.mem_divisors.mp hn'.1).1⟩
    have hD_pred : ∀ {n p : ℕ}, n ∈ D -> p ∣ n -> 2 ≤ p -> p ∈ D := by
      intro n p hnD hpn hp2
      rcases hD_dvd_active n hnD with ⟨a, haT, hna⟩
      have hpa : p ∣ a := dvd_trans hpn hna
      have haT' : a ∈ s ∧ a ∈ A ∧ 2 ≤ a := by
        simpa [T] using haT
      dsimp [D]
      refine Finset.mem_biUnion.mpr ⟨a, haT, ?_⟩
      have ha_ne : a ≠ 0 := by omega
      simp [hp2, Nat.mem_divisors.mpr ⟨hpa, ha_ne⟩]
    have hsmall : ∀ n : ℕ, ¬ 2 ≤ n -> h n = 0 := by
      intro n hn
      have hcases : n = 0 ∨ n = 1 := by omega
      rcases hcases with rfl | rfl
      · rw [hh_eq 0, erdos_weight]
        norm_num
      · rw [hh_eq 1, erdos_weight]
        norm_num
    have hleft_eq : (∑ n ∈ s, A.indicator h n) = ∑ n ∈ T, h n := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n hn
      by_cases hnA : n ∈ A
      · by_cases hn2 : 2 ≤ n
        · simp [hnA, hn2]
        · simp [hnA, hn2, hsmall n hn2]
      · simp [hnA]
    have hsum_D_split : (∑ n ∈ D, h n) = (∑ n ∈ T, h n) + ∑ n ∈ N, h n := by
      have hfilter_T : D.filter (fun n => n ∈ T) = T := by
        ext n
        by_cases hnT : n ∈ T
        · simp [hnT, hT_subset_D hnT]
        · simp [hnT]
      have hpartition := Finset.sum_filter_add_sum_filter_not
        (s := D) (p := fun n => n ∈ T) (f := fun n => h n)
      rw [hfilter_T] at hpartition
      simpa [N, add_comm] using hpartition.symm
    have hincoming_le_N : ∀ n : ℕ, n ∈ D ->
        (∑' q : ℕ,
          if 1 < q ∧ q ∣ n ∧ 2 ≤ n / q then
            h (n / q) * U (some (n / q)) (some n)
          else 0) ≤ ∑ p ∈ N, h p * U (some p) (some n) := by
      intro n hnD
      let f : ℕ → ℝ := fun q =>
        if 1 < q ∧ q ∣ n ∧ 2 ≤ n / q then
          h (n / q) * U (some (n / q)) (some n)
        else 0
      let Q : Finset ℕ := n.divisors.filter (fun q => 1 < q ∧ q ∣ n ∧ 2 ≤ n / q)
      have hn_ne : n ≠ 0 := by
        have hn2 := hD_two n hnD
        omega
      have htsum_eq : (∑' q : ℕ, f q) = ∑ q ∈ n.divisors, f q := by
        exact tsum_eq_sum (s := n.divisors) (fun q hq => by
          dsimp [f]
          by_cases hcond : 1 < q ∧ q ∣ n ∧ 2 ≤ n / q
          · exfalso
            exact hq (Nat.mem_divisors.mpr ⟨hcond.2.1, hn_ne⟩)
          · simp [hcond])
      have hsum_filter : (∑ q ∈ n.divisors, f q) =
          ∑ q ∈ Q, h (n / q) * U (some (n / q)) (some n) := by
        dsimp [Q, f]
        exact (Finset.sum_filter (s := n.divisors)
          (p := fun q => 1 < q ∧ q ∣ n ∧ 2 ≤ n / q)
          (f := fun q => h (n / q) * U (some (n / q)) (some n))).symm
      have hinj : ∀ q ∈ Q, ∀ r ∈ Q, n / q = n / r -> q = r := by
        intro q hq r hr hqr
        have hq' : 1 < q ∧ q ∣ n ∧ 2 ≤ n / q := (Finset.mem_filter.mp hq).2
        have hr' : 1 < r ∧ r ∣ n ∧ 2 ≤ n / r := (Finset.mem_filter.mp hr).2
        have hqmul : n / q * q = n := Nat.div_mul_cancel hq'.2.1
        have hrmul : n / r * r = n := Nat.div_mul_cancel hr'.2.1
        have hqpos : 0 < n / q := by omega
        apply Nat.mul_left_cancel hqpos
        calc
          n / q * q = n := hqmul
          _ = n / r * r := hrmul.symm
          _ = n / q * r := by rw [hqr]
      have hsum_image : (∑ q ∈ Q, h (n / q) * U (some (n / q)) (some n)) =
          ∑ p ∈ Q.image (fun q => n / q), h p * U (some p) (some n) := by
        symm
        rw [Finset.sum_image]
        intro q hq r hr hqr
        exact hinj q hq r hr hqr
      have himage_subset : Q.image (fun q => n / q) ⊆ N := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨q, hqQ, rfl⟩
        have hq' : 1 < q ∧ q ∣ n ∧ 2 ≤ n / q := (Finset.mem_filter.mp hqQ).2
        have hpred_dvd : n / q ∣ n := ⟨q, (Nat.div_mul_cancel hq'.2.1).symm⟩
        have hpredD : n / q ∈ D := hD_pred hnD hpred_dvd hq'.2.2
        have hpred_not_T : n / q ∉ T := by
          intro hpT
          rcases hD_dvd_active n hnD with ⟨a, haT, hna⟩
          have hpT' : n / q ∈ s ∧ n / q ∈ A ∧ 2 ≤ n / q := by
            simpa [T] using hpT
          have haT' : a ∈ s ∧ a ∈ A ∧ 2 ≤ a := by
            simpa [T] using haT
          have hp_dvd_a : n / q ∣ a := dvd_trans hpred_dvd hna
          have hpa_eq : n / q = a := hA.eq hpT'.2.1 haT'.2.1 hp_dvd_a
          subst a
          have hn_le_pred : n ≤ n / q := Nat.le_of_dvd (by omega) hna
          have hpred_lt_n : n / q < n := by
            have hqmul : n / q * q = n := Nat.div_mul_cancel hq'.2.1
            calc
              n / q < n / q * q :=
                (Nat.lt_mul_iff_one_lt_right (a := n / q) (b := q) (by omega)).mpr hq'.1
              _ = n := hqmul
          omega
        simp [N, hpredD, hpred_not_T]
      calc
        (∑' q : ℕ,
          if 1 < q ∧ q ∣ n ∧ 2 ≤ n / q then
            h (n / q) * U (some (n / q)) (some n)
          else 0) = ∑' q : ℕ, f q := rfl
        _ = ∑ q ∈ Q, h (n / q) * U (some (n / q)) (some n) := by
          rw [htsum_eq, hsum_filter]
        _ = ∑ p ∈ Q.image (fun q => n / q), h p * U (some p) (some n) := hsum_image
        _ ≤ ∑ p ∈ N, h p * U (some p) (some n) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact himage_subset
          · intro p hpN hpnot
            exact mul_nonneg (hh_nonneg p) (hU_nonneg (some p) (some n))
    have hbalance : (∑ n ∈ D, h n) ≤
        (∑ n ∈ D, prime_layer.indicator h n) +
          ∑ p ∈ N, ∑ n ∈ D, h p * U (some p) (some n) := by
      calc
        (∑ n ∈ D, h n) =
            ∑ n ∈ D,
              (prime_layer.indicator h n +
                ∑' q : ℕ,
                  if 1 < q ∧ q ∣ n ∧ 2 ≤ n / q then
                    h (n / q) * U (some (n / q)) (some n)
                  else 0) := by
              apply Finset.sum_congr rfl
              intro n hnD
              calc
                h n = prime_layer.indicator erdos_weight n +
                    ∑' q : ℕ,
                      if 1 < q ∧ q ∣ n ∧ 2 ≤ n / q then
                        h (n / q) * U (some (n / q)) (some n)
                      else 0 := hh_rec n (hD_two n hnD)
                _ = prime_layer.indicator h n +
                    ∑' q : ℕ,
                      if 1 < q ∧ q ∣ n ∧ 2 ≤ n / q then
                        h (n / q) * U (some (n / q)) (some n)
                      else 0 := by
                      congr 1
                      by_cases hnprime : n ∈ prime_layer
                      · simp [Set.indicator_of_mem hnprime, hh_eq n]
                      · simp [Set.indicator_of_notMem hnprime]
        _ ≤ ∑ n ∈ D,
              (prime_layer.indicator h n +
                ∑ p ∈ N, h p * U (some p) (some n)) := by
              apply Finset.sum_le_sum
              intro n hnD
              exact add_le_add le_rfl (hincoming_le_N n hnD)
        _ = (∑ n ∈ D, prime_layer.indicator h n) +
              ∑ p ∈ N, ∑ n ∈ D, h p * U (some p) (some n) := by
              rw [Finset.sum_add_distrib]
              congr 1
              rw [Finset.sum_comm]
    have hout_le : (∑ p ∈ N, ∑ n ∈ D, h p * U (some p) (some n)) ≤
        ∑ p ∈ N, h p := by
      apply Finset.sum_le_sum
      intro p hpN
      have hpD : p ∈ D := (Finset.mem_filter.mp hpN).1
      have hp2 : 2 ≤ p := hD_two p hpD
      have hrow : (∑ n ∈ D, U (some p) (some n)) ≤ 1 := by
        have hrow' := hU_row_fin p hp2 D
        convert hrow' using 1
        apply Finset.sum_congr rfl
        intro n hnD
        simp [hD_two n hnD]
      calc
        (∑ n ∈ D, h p * U (some p) (some n)) =
            h p * ∑ n ∈ D, U (some p) (some n) := by
              rw [Finset.mul_sum]
        _ ≤ h p * 1 := mul_le_mul_of_nonneg_left hrow (hh_nonneg p)
        _ = h p := by ring
    have hinit_le : (∑ n ∈ D, prime_layer.indicator h n) ≤
        ∑' n : ℕ, prime_layer.indicator h n := by
      exact hh_prime_summ.sum_le_tsum D (fun n hn => by
        by_cases hnprime : n ∈ prime_layer
        · rw [Set.indicator_of_mem hnprime]
          exact hh_nonneg n
        · rw [Set.indicator_of_notMem hnprime])
    have hactive_le_init : (∑ n ∈ T, h n) ≤
        ∑ n ∈ D, prime_layer.indicator h n := by
      have hsplit := hsum_D_split
      have hb := hbalance
      have ho := hout_le
      linarith
    rw [hleft_eq]
    exact le_trans hactive_le_init hinit_le
  intro A hA
  have hnonneg : ∀ n : ℕ, 0 ≤ A.indicator h n := by
    intro n
    by_cases hn : n ∈ A
    · rw [Set.indicator_of_mem hn]
      exact hh.nonneg n
    · rw [Set.indicator_of_notMem hn]
  have hsumm : Summable (fun n : ℕ => A.indicator h n) :=
    summable_of_sum_range_le hnonneg (fun N => hfinite A hA (Finset.range N))
  exact ⟨hfinite A hA, hsumm, hsumm.tsum_le_of_sum_range_le
    (fun N => hfinite A hA (Finset.range N))⟩

lemma eps_adjoint_hitting_mass_package_from_subinvariant :
    (∃ P : ℕ → ℕ → ℝ, eps_modified_chain_kernel_subinvariant P) ->
      ∃ P : ℕ → ℕ → ℝ,
        ∃ U : Option ℕ → Option ℕ → ℝ,
          ∃ h : ℕ → ℝ,
            eps_modified_chain_kernel_subinvariant P ∧
              eps_adjoint_kernel_package P U ∧
                eps_adjoint_hitting_mass_facts U h ∧
                  eps_adjoint_primitive_chain_antichain_facts h := by
  rintro ⟨P, hP⟩
  rcases eps_adjoint_kernel_package_from_subinvariant hP with ⟨U, hU⟩
  have hh : eps_adjoint_hitting_mass_facts U erdos_weight :=
    eps_adjoint_hitting_mass_facts_from_adjoint_kernel hP hU
  have hprim : eps_adjoint_primitive_chain_antichain_facts erdos_weight :=
    eps_adjoint_pathwise_primitive_chain_antichain_bound hU hh
  exact ⟨P, U, erdos_weight, hP, hU, hh, hprim⟩

lemma eps_modified_chain_hitting_mass_identity :
    (∃ P : ℕ → ℕ → ℝ, eps_modified_chain_kernel_subinvariant P) ->
      Summable (fun n : ℕ => prime_layer.indicator erdos_weight n) ∧
        ∀ A : Set ℕ, primitive_set A ->
          Summable (fun n : ℕ => A.indicator erdos_weight n) ∧
            erdos_sum A ≤ erdos_sum prime_layer := by
  intro hsub
  rcases eps_adjoint_hitting_mass_package_from_subinvariant hsub with
    ⟨_, _, h, _, _, hh, hprim⟩
  rcases hh with ⟨_, _, h_eq, hprime⟩
  constructor
  · simpa [Set.indicator, h_eq] using hprime
  · intro A hA
    rcases hprim A hA with ⟨_, hAsumm, hAle⟩
    constructor
    · simpa [Set.indicator, h_eq] using hAsumm
    · simpa [erdos_sum, Set.indicator, h_eq] using hAle

lemma eps_chain_antichain_bound :
    Summable (fun n : ℕ => prime_layer.indicator erdos_weight n) ∧
      ∀ A : Set ℕ, primitive_set A ->
        Summable (fun n : ℕ => A.indicator erdos_weight n) ∧
          erdos_sum A ≤ erdos_sum prime_layer :=
  eps_modified_chain_hitting_mass_identity eps_modified_chain_subinvariant

theorem erdos_primitive_set_conjecture_164 :
    Summable (fun n : ℕ => prime_layer.indicator erdos_weight n) ∧
      ∀ A : Set ℕ, primitive_set A ->
        Summable (fun n : ℕ => A.indicator erdos_weight n) ∧
          erdos_sum A ≤ erdos_sum prime_layer :=
  eps_chain_antichain_bound

def real_initial_segment (x : ℝ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ x}

noncomputable def erdos_sum_up_to (A : Set ℕ) (x : ℝ) : ℝ :=
  erdos_sum (A ∩ real_initial_segment x)

noncomputable def upper_doubly_log_density (A : Set ℕ) : ℝ :=
  Filter.limsup
    (fun x : ℝ => erdos_sum_up_to A x / Real.log (Real.log x))
    Filter.atTop

noncomputable def mangoldt_weight (n : ℕ) : ℝ :=
  if n = 1 then 1 else
    ∫ s : ℝ in Set.Ioi (1 : ℝ),
      Real.log (n : ℝ) /
        (((riemannZeta (s : ℂ)).re) * Real.rpow (n : ℝ) s)

noncomputable def mangoldt_weight_sum_up_to (A : Set ℕ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, (A ∩ real_initial_segment x).indicator mangoldt_weight n

abbrev strictly_increasing_divisibility_chain (n : ℕ → ℕ) : Prop :=
  StrictMono n ∧ ∀ i : ℕ, n i ∣ n (i + 1)

abbrev chain_in_set (n : ℕ → ℕ) (A : Set ℕ) : Prop :=
  ∀ i : ℕ, n i ∈ A

noncomputable def chain_count_up_to (n : ℕ → ℕ) (x : ℝ) : ℕ :=
  Set.ncard {i : ℕ | (n i : ℝ) ≤ x}

noncomputable def upper_chain_density (n : ℕ → ℕ) : ENNReal :=
  Filter.limsup
    (fun x : ℝ => ENNReal.ofReal
      ((chain_count_up_to n x : ℝ) / Real.log (Real.log x)))
    Filter.atTop

abbrev upper_chain_density_at_least (n : ℕ → ℕ) (Delta : ℝ) : Prop :=
  ENNReal.ofReal Delta ≤ upper_chain_density n

noncomputable def chain_hits_count_up_to (n : ℕ → ℕ) (A : Set ℕ) (x : ℝ) : ℕ :=
  Set.ncard {i : ℕ | n i ∈ A ∧ (n i : ℝ) ≤ x}

noncomputable def upper_chain_hit_density (n : ℕ → ℕ) (A : Set ℕ) : ENNReal :=
  Filter.limsup
    (fun x : ℝ => ENNReal.ofReal
      ((chain_hits_count_up_to n A x : ℝ) / Real.log (Real.log x)))
    Filter.atTop

abbrev chain_hits_density_at_least (n : ℕ → ℕ) (A : Set ℕ) (Delta : ℝ) : Prop :=
  ENNReal.ofReal Delta ≤ upper_chain_hit_density n A

lemma log_square_tail_summable :
    Summable (fun n : ℕ =>
      if 2 ≤ n then 1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2) else 0) := by
  refine
    (summable_condensed_iff_of_eventually_nonneg
      (f := fun n : ℕ =>
        if 2 ≤ n then 1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2) else 0) ?_ ?_).mp ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    simp only [hn, if_true, Pi.zero_apply, one_div, mul_inv_rev]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hn)
    have hn_one : (1 : ℝ) < (n : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hn)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_one
    have hden_pos : 0 < (n : ℝ) * Real.log (n : ℝ) ^ 2 :=
      mul_pos hn_pos (pow_pos hlog_pos 2)
    simpa [one_div, mul_comm, mul_left_comm, mul_assoc] using
      le_of_lt (one_div_pos.mpr hden_pos)
  · filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    have hk_succ : 2 ≤ k + 1 := le_trans hk (Nat.le_succ k)
    simp only [hk, hk_succ, if_true, Nat.cast_add, Nat.cast_one, one_div, mul_inv_rev,
      ge_iff_le]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hk)
    have hk_one : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hk)
    have hk_le_succ : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    have hlog_nonneg : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (le_of_lt hk_one)
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk_one
    have hlog_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log hk_pos hk_le_succ
    have hlog_sq_le : Real.log (k : ℝ) ^ 2 ≤ Real.log ((k + 1 : ℕ) : ℝ) ^ 2 := by
      nlinarith [mul_self_le_mul_self hlog_nonneg hlog_le]
    have hden_le :
        (k : ℝ) * Real.log (k : ℝ) ^ 2 ≤
          ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) ^ 2 := by
      exact mul_le_mul hk_le_succ hlog_sq_le (sq_nonneg _) (by exact_mod_cast Nat.zero_le (k + 1))
    have hden_pos : 0 < (k : ℝ) * Real.log (k : ℝ) ^ 2 :=
      mul_pos hk_pos (pow_pos hlog_pos 2)
    simpa [one_div, mul_comm, mul_left_comm, mul_assoc] using
      one_div_le_one_div_of_le hden_pos hden_le
  · refine
      ((Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 2)).mul_left
        (1 / (Real.log 2) ^ 2)).congr_atTop ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_ne : k ≠ 0 := Nat.ne_of_gt (Nat.succ_le_iff.mp hk)
    have hpow_ge : 2 ≤ 2 ^ k := by
      exact Nat.succ_le_of_lt (Nat.one_lt_two_pow hk_ne)
    simp [hpow_ge, Nat.cast_pow, Real.log_pow, one_div, mul_comm, mul_left_comm, mul_pow]

lemma reciprocal_zeta_second_order_bound :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
      ∀ u : ℝ, 0 < u -> u ≤ δ ->
        |1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re) - u| ≤ C * u ^ 2 := by
  have hshift :
      Filter.Tendsto (fun u : ℝ => 1 + u) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhdsWithin (1 : ℝ) (Set.Ioi 1)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : ContinuousAt (fun u : ℝ => 1 + u) 0 :=
        continuousAt_const.add continuousAt_id
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      rw [Set.mem_Ioi] at hu ⊢
      linarith
  have h0 :
      Filter.Tendsto
        (fun u : ℝ =>
          (((fun s : ℝ => riemannZeta (s : ℂ) - 1 / ((s : ℂ) - 1)) (1 + u))).re)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds Real.eulerMascheroniConstant) := by
    exact (Complex.continuous_re.tendsto (Real.eulerMascheroniConstant : ℂ)).comp
      (ZetaAsymptotics.tendsto_riemannZeta_sub_one_div_nhds_right.comp hshift)
  have hzeta :
      Filter.Tendsto (fun u : ℝ => (riemannZeta ((1 + u : ℝ) : ℂ)).re - u⁻¹)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds Real.eulerMascheroniConstant) := by
    refine Filter.Tendsto.congr' ?_ h0
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [Set.mem_Ioi] at hu
    simp [sub_eq_add_neg]
  let B : ℝ := |Real.eulerMascheroniConstant| + 1
  have hBpos : 0 < B := by
    dsimp [B]
    linarith [abs_nonneg Real.eulerMascheroniConstant]
  have hB_event :
      ∀ᶠ u in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ‖(riemannZeta ((1 + u : ℝ) : ℂ)).re - u⁻¹‖ ≤ B := by
    have hlt :
        ∀ᶠ u in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          ‖(riemannZeta ((1 + u : ℝ) : ℂ)).re - u⁻¹‖ < B := by
      dsimp [B]
      simpa [Real.norm_eq_abs] using
        (hzeta.norm.eventually_lt_const (by
          rw [Real.norm_eq_abs]
          linarith [abs_nonneg Real.eulerMascheroniConstant]))
    exact hlt.mono (fun u hu => le_of_lt hu)
  have hB_nhds := eventually_nhdsWithin_iff.mp hB_event
  rcases Metric.eventually_nhds_iff.mp hB_nhds with ⟨ε, hεpos, hε⟩
  refine ⟨min (ε / 2) (1 / (2 * B)), 2 * B, ?_, ?_, ?_⟩
  · exact lt_min (by linarith) (one_div_pos.mpr (mul_pos (by norm_num) hBpos))
  · positivity
  · intro u hu hule
    let z : ℝ := (riemannZeta ((1 + u : ℝ) : ℂ)).re
    have hzpos : 0 < z := by
      dsimp [z]
      exact riemannZeta_re_pos_of_one_lt (by linarith)
    have hdist : dist u (0 : ℝ) < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu]
      have hle_eps : u ≤ ε / 2 := le_trans hule (min_le_left _ _)
      linarith
    have hb_norm : ‖z - u⁻¹‖ ≤ B := by
      dsimp [z]
      exact hε hdist (by simpa [Set.mem_Ioi] using hu)
    have hb_abs : |z - u⁻¹| ≤ B := by
      simpa [Real.norm_eq_abs] using hb_norm
    have hb_abs' : |u⁻¹ - z| ≤ B := by
      simpa [abs_sub_comm] using hb_abs
    have hsmall : B * u ≤ 1 / 2 := by
      have huleB : u ≤ 1 / (2 * B) := le_trans hule (min_le_right _ _)
      have hmul := mul_le_mul_of_nonneg_left huleB (le_of_lt hBpos)
      have hcalc : B * (1 / (2 * B)) = 1 / 2 := by
        field_simp [hBpos.ne']
      nlinarith
    have hB_le_inv : B ≤ 1 / (2 * u) := by
      rw [le_div_iff₀ (mul_pos (by norm_num) hu)]
      nlinarith [hsmall]
    have hlower1 : u⁻¹ - B ≤ z := by
      have hneg : u⁻¹ - z ≤ |z - u⁻¹| := by
        simpa [abs_sub_comm] using neg_le_abs (z - u⁻¹)
      linarith [hneg, hb_abs]
    have hhalf_le : 1 / (2 * u) ≤ u⁻¹ - B := by
      have hsplit : u⁻¹ - 1 / (2 * u) = 1 / (2 * u) := by
        field_simp [hu.ne']
        ring
      linarith
    have hz_ge : 1 / (2 * u) ≤ z := le_trans hhalf_le hlower1
    have hzinv_le : 1 / z ≤ 2 * u := by
      have hhalf_pos : 0 < 1 / (2 * u) := one_div_pos.mpr (mul_pos (by norm_num) hu)
      simpa [one_div, inv_inv] using one_div_le_one_div_of_le hhalf_pos hz_ge
    have herr_eq : 1 / z - u = (u * (u⁻¹ - z)) / z := by
      field_simp [hu.ne', hzpos.ne']
    calc
      |1 / z - u| = |(u * (u⁻¹ - z)) / z| := by rw [herr_eq]
      _ = u * |u⁻¹ - z| / z := by
        rw [abs_div, abs_mul, abs_of_pos hu, abs_of_pos hzpos]
      _ ≤ u * B / z := by gcongr
      _ = (u * B) * (1 / z) := by ring
      _ ≤ (u * B) * (2 * u) := by gcongr
      _ = 2 * B * u ^ 2 := by ring

lemma mangoldt_weight_integral_change_of_variables_ioi_translate_one (F : ℝ → ℝ) :
    (∫ s : ℝ in Set.Ioi (1 : ℝ), F s) =
      ∫ u : ℝ in Set.Ioi (0 : ℝ), F (u + 1) := by
  rw [← MeasureTheory.integral_indicator
    (measurableSet_Ioi : MeasurableSet (Set.Ioi (1 : ℝ)))]
  rw [← MeasureTheory.integral_add_right_eq_self
    (f := (Set.Ioi (1 : ℝ)).indicator F) (g := (1 : ℝ))]
  rw [← MeasureTheory.integral_indicator
    (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with u
  by_cases hu : 0 < u
  · have hmem1 : u + 1 ∈ Set.Ioi (1 : ℝ) := by
      simpa [Set.mem_Ioi] using add_lt_add_right hu (1 : ℝ)
    have hmem0 : u ∈ Set.Ioi (0 : ℝ) := by
      simpa [Set.mem_Ioi] using hu
    simp [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem0]
  · have hnot1 : u + 1 ∉ Set.Ioi (1 : ℝ) := by
      simp [Set.mem_Ioi] at hu ⊢
      linarith
    have hnot0 : u ∉ Set.Ioi (0 : ℝ) := by
      simpa [Set.mem_Ioi] using hu
    simp [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot0]

lemma mangoldt_weight_integral_change_of_variables_erdos_laplace
    (n : ℕ) (hn : 2 ≤ n) :
    erdos_weight n =
      (1 / (n : ℝ)) *
        (∫ u : ℝ in Set.Ioi (0 : ℝ),
          Real.log (n : ℝ) * Real.rpow (n : ℝ) (-u) * u) := by
  have hn_pos_nat : 0 < n := lt_of_lt_of_le (by norm_num : 0 < 2) hn
  have hn_pos : 0 < (n : ℝ) := by
    exact_mod_cast hn_pos_nat
  have hlog_pos : 0 < Real.log (n : ℝ) := by
    exact Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)
  have hkernel :
      (∫ u : ℝ in Set.Ioi (0 : ℝ),
          Real.log (n : ℝ) * Real.rpow (n : ℝ) (-u) * u) =
        1 / Real.log (n : ℝ) := by
    have hfun :
        (fun u : ℝ => Real.log (n : ℝ) * Real.rpow (n : ℝ) (-u) * u) =
          fun u : ℝ => Real.log (n : ℝ) *
            (u * Real.exp (-(Real.log (n : ℝ) * u))) := by
      funext u
      change Real.log (n : ℝ) * ((n : ℝ) ^ (-u)) * u =
        Real.log (n : ℝ) * (u * Real.exp (-(Real.log (n : ℝ) * u)))
      rw [Real.rpow_def_of_pos hn_pos]
      ring_nf
    calc
      (∫ u : ℝ in Set.Ioi (0 : ℝ),
          Real.log (n : ℝ) * Real.rpow (n : ℝ) (-u) * u)
          = ∫ u : ℝ in Set.Ioi (0 : ℝ),
              Real.log (n : ℝ) * (u * Real.exp (-(Real.log (n : ℝ) * u))) := by
              rw [hfun]
      _ = Real.log (n : ℝ) *
            (∫ u : ℝ in Set.Ioi (0 : ℝ),
              u * Real.exp (-(Real.log (n : ℝ) * u))) := by
              rw [MeasureTheory.integral_const_mul]
      _ = Real.log (n : ℝ) * (1 / Real.log (n : ℝ) ^ 2) := by
              rw [log_square_integral_kernel_local (Real.log (n : ℝ)) hlog_pos]
      _ = 1 / Real.log (n : ℝ) := by
              field_simp [hlog_pos.ne']
  rw [erdos_weight, hkernel]
  field_simp [hlog_pos.ne', hn_pos.ne']

lemma mangoldt_weight_integral_change_of_variables_mangoldt_laplace
    (n : ℕ) (hn : 2 ≤ n) :
    mangoldt_weight n =
      (1 / (n : ℝ)) *
        (∫ u : ℝ in Set.Ioi (0 : ℝ),
          Real.log (n : ℝ) * Real.rpow (n : ℝ) (-u) *
            (1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re))) := by
  have hn_ne_one : n ≠ 1 := by omega
  have hn_pos_nat : 0 < n := lt_of_lt_of_le (by norm_num : 0 < 2) hn
  have hn_pos : 0 < (n : ℝ) := by
    exact_mod_cast hn_pos_nat
  rw [mangoldt_weight, if_neg hn_ne_one]
  rw [mangoldt_weight_integral_change_of_variables_ioi_translate_one]
  rw [← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [MeasureTheory.ae_restrict_mem
    (μ := MeasureTheory.volume) (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))] with u hu
  have hu_pos : 0 < u := by
    simpa [Set.mem_Ioi] using hu
  have hz_pos : 0 < (riemannZeta ((u + 1 : ℝ) : ℂ)).re := by
    exact riemannZeta_re_pos_of_one_lt (by linarith : 1 < u + 1)
  have hz_pos' : 0 < (riemannZeta ((1 + u : ℝ) : ℂ)).re := by
    exact riemannZeta_re_pos_of_one_lt (by linarith : 1 < 1 + u)
  have hrpow_pos : 0 < Real.rpow (n : ℝ) u := Real.rpow_pos_of_pos hn_pos u
  have hrpow_add_pos : 0 < Real.rpow (n : ℝ) (u + 1) :=
    Real.rpow_pos_of_pos hn_pos (u + 1)
  rw [show (↑(u + 1 : ℝ) : ℂ) = ((1 + u : ℝ) : ℂ) by norm_num [add_comm]]
  change Real.log (n : ℝ) /
      ((riemannZeta ((1 + u : ℝ) : ℂ)).re * ((n : ℝ) ^ (u + 1))) =
    1 / (n : ℝ) *
      (Real.log (n : ℝ) * ((n : ℝ) ^ (-u)) *
        (1 / (riemannZeta ((1 + u : ℝ) : ℂ)).re))
  rw [Real.rpow_add hn_pos u 1, Real.rpow_one]
  rw [Real.rpow_neg hn_pos.le u]
  field_simp [hz_pos'.ne', hn_pos.ne', hrpow_pos.ne']

lemma mangoldt_weight_integral_change_of_variables_one_le_zeta_re
    {x : ℝ} (hx : 1 < x) :
    1 ≤ (riemannZeta (x : ℂ)).re := by
  let f : ℕ → ℝ := fun n => (1 / (((n + 1 : ℕ) : ℂ) ^ (x : ℂ))).re
  have hxC : 1 < ((x : ℂ).re) := by
    simpa using hx
  have hfC : Summable (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℂ) ^ (x : ℂ))) := by
    simpa using
      (summable_nat_add_iff (f := fun n : ℕ => 1 / ((n : ℂ) ^ (x : ℂ))) 1).2
        (Complex.summable_one_div_nat_cpow.mpr hxC)
  have hf : Summable f := by
    simpa [f] using Complex.reCLM.summable hfC
  have hf_nonneg : ∀ n : ℕ, 0 ≤ f n := by
    intro n
    have hterm : f n = 1 / (((n + 1 : ℕ) : ℝ) ^ x) := by
      have hbase_nonneg : 0 ≤ ((n + 1 : ℕ) : ℝ) := by positivity
      calc
        f n = (1 / (((((n + 1 : ℕ) : ℝ) : ℂ) ^ (x : ℂ)))).re := by
          simp [f]
        _ = (1 / ((((n + 1 : ℕ) : ℝ) ^ x : ℝ) : ℂ)).re := by
          rw [← Complex.ofReal_cpow hbase_nonneg x]
        _ = 1 / (((n + 1 : ℕ) : ℝ) ^ x) := by
          simp
    rw [hterm]
    positivity
  have hle_tsum : f 0 ≤ ∑' n : ℕ, f n := by
    have htail_nonneg : 0 ≤ ∑' n : ℕ, f (n + 1) := by
      exact tsum_nonneg fun n => hf_nonneg (n + 1)
    have hsum_split : (∑' n : ℕ, f n) = f 0 + ∑' n : ℕ, f (n + 1) := by
      exact hf.tsum_eq_zero_add
    rw [hsum_split]
    exact le_add_of_nonneg_right htail_nonneg
  have hf_zero : f 0 = 1 := by
    simp [f]
  have hzeta : (riemannZeta (x : ℂ)).re = ∑' n : ℕ, f n := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (s := (x : ℂ)) hxC]
    simpa [f, Nat.cast_add, Nat.cast_one] using Complex.re_tsum hfC
  linarith

lemma mangoldt_weight_integral_change_of_variables_erdos_kernel_integrable
    (n : ℕ) (hn : 2 ≤ n) :
    MeasureTheory.IntegrableOn
      (fun u : ℝ => Real.log (n : ℝ) * Real.rpow (n : ℝ) (-u) * u)
      (Set.Ioi 0) := by
  have hn_pos_nat : 0 < n := lt_of_lt_of_le (by norm_num : 0 < 2) hn
  have hn_pos : 0 < (n : ℝ) := by
    exact_mod_cast hn_pos_nat
  have hlog_pos : 0 < Real.log (n : ℝ) := by
    exact Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)
  have hfun :
      (fun u : ℝ => Real.log (n : ℝ) * Real.rpow (n : ℝ) (-u) * u) =
        fun u : ℝ => Real.log (n : ℝ) *
          (u * Real.exp (-(Real.log (n : ℝ) * u))) := by
    funext u
    change Real.log (n : ℝ) * ((n : ℝ) ^ (-u)) * u =
      Real.log (n : ℝ) * (u * Real.exp (-(Real.log (n : ℝ) * u)))
    rw [Real.rpow_def_of_pos hn_pos]
    ring_nf
  rw [hfun]
  exact (log_square_integral_kernel_integrable_local
    (Real.log (n : ℝ)) hlog_pos).const_mul (Real.log (n : ℝ))

lemma mangoldt_weight_integral_change_of_variables_zeta_kernel_integrable
    (n : ℕ) (hn : 2 ≤ n) :
    MeasureTheory.IntegrableOn
      (fun u : ℝ => Real.log (n : ℝ) * Real.rpow (n : ℝ) (-u) *
        (1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re)))
      (Set.Ioi 0) := by
  have hn_pos_nat : 0 < n := lt_of_lt_of_le (by norm_num : 0 < 2) hn
  have hn_pos : 0 < (n : ℝ) := by
    exact_mod_cast hn_pos_nat
  have hlog_pos : 0 < Real.log (n : ℝ) := by
    exact Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)
  have hbase_int : MeasureTheory.IntegrableOn
      (fun u : ℝ => Real.log (n : ℝ) * Real.rpow (n : ℝ) (-u))
      (Set.Ioi 0) := by
    have hexp : MeasureTheory.IntegrableOn
        (fun u : ℝ => Real.exp ((-Real.log (n : ℝ)) * u))
        (Set.Ioi 0) := by
      exact integrableOn_exp_mul_Ioi (by linarith : -Real.log (n : ℝ) < 0) 0
    have hfun :
        (fun u : ℝ => Real.log (n : ℝ) * Real.rpow (n : ℝ) (-u)) =
          fun u : ℝ => Real.log (n : ℝ) *
            Real.exp ((-Real.log (n : ℝ)) * u) := by
      funext u
      change Real.log (n : ℝ) * ((n : ℝ) ^ (-u)) =
        Real.log (n : ℝ) * Real.exp ((-Real.log (n : ℝ)) * u)
      rw [Real.rpow_def_of_pos hn_pos]
      ring_nf
    rw [hfun]
    exact hexp.const_mul (Real.log (n : ℝ))
  refine MeasureTheory.Integrable.mono' hbase_int ?_ ?_
  · have hfun_meas :
        (fun u : ℝ => Real.log (n : ℝ) * Real.rpow (n : ℝ) (-u) *
          (1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re))) =
          fun u : ℝ => Real.log (n : ℝ) *
            Real.exp ((-Real.log (n : ℝ)) * u) *
            (1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re)) := by
      funext u
      change Real.log (n : ℝ) * ((n : ℝ) ^ (-u)) *
          (1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re)) =
        Real.log (n : ℝ) * Real.exp ((-Real.log (n : ℝ)) * u) *
          (1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re))
      rw [Real.rpow_def_of_pos hn_pos]
      ring_nf
    rw [hfun_meas]
    have hzeta_cont : ContinuousOn
        (fun u : ℝ => riemannZeta ((1 + u : ℝ) : ℂ)) (Set.Ioi (0 : ℝ)) := by
      intro u hu
      have hu_pos : 0 < u := by
        simpa [Set.mem_Ioi] using hu
      have hne : ((1 + u : ℝ) : ℂ) ≠ 1 := by
        norm_num [Complex.ext_iff]
        linarith
      have hzeta_ofReal_cont : ContinuousAt
          (fun y : ℝ => riemannZeta (y : ℂ)) (1 + u) := by
        simpa [Function.comp_def] using
          (differentiableAt_riemannZeta hne).continuousAt.comp
            Complex.continuous_ofReal.continuousAt
      have hlin : ContinuousAt (fun u : ℝ => 1 + u) u := by
        fun_prop
      simpa [Function.comp_def] using
        (hzeta_ofReal_cont.comp hlin).continuousWithinAt
    have hden_cont : ContinuousOn
        (fun u : ℝ => (riemannZeta ((1 + u : ℝ) : ℂ)).re) (Set.Ioi (0 : ℝ)) := by
      simpa [Function.comp_def] using Complex.continuous_re.comp_continuousOn hzeta_cont
    have hrec_cont : ContinuousOn
        (fun u : ℝ => 1 / (riemannZeta ((1 + u : ℝ) : ℂ)).re) (Set.Ioi (0 : ℝ)) := by
      exact continuousOn_const.div₀ hden_cont (fun u hu => by
        exact (riemannZeta_re_pos_of_one_lt (by
          have hu_pos : 0 < u := by simpa [Set.mem_Ioi] using hu
          linarith : 1 < 1 + u)).ne')
    have hnum_cont : ContinuousOn
        (fun u : ℝ => Real.log (n : ℝ) * Real.exp ((-Real.log (n : ℝ)) * u))
        (Set.Ioi (0 : ℝ)) := by
      fun_prop
    exact (hnum_cont.mul hrec_cont).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [MeasureTheory.ae_restrict_mem
      (μ := MeasureTheory.volume) (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))] with u hu
    have hu_pos : 0 < u := by
      simpa [Set.mem_Ioi] using hu
    have hz_pos : 0 < (riemannZeta ((1 + u : ℝ) : ℂ)).re := by
      exact riemannZeta_re_pos_of_one_lt (by linarith : 1 < 1 + u)
    have hz_one_le : 1 ≤ (riemannZeta ((1 + u : ℝ) : ℂ)).re :=
      mangoldt_weight_integral_change_of_variables_one_le_zeta_re
        (by linarith : 1 < 1 + u)
    have hrec_nonneg : 0 ≤ 1 / (riemannZeta ((1 + u : ℝ) : ℂ)).re := by
      exact one_div_nonneg.mpr hz_pos.le
    have hrec_le_one : 1 / (riemannZeta ((1 + u : ℝ) : ℂ)).re ≤ 1 := by
      exact (div_le_one₀ hz_pos).2 hz_one_le
    have hrpow_nonneg : 0 ≤ Real.rpow (n : ℝ) (-u) :=
      Real.rpow_nonneg hn_pos.le (-u)
    have hbase_nonneg : 0 ≤ Real.log (n : ℝ) * Real.rpow (n : ℝ) (-u) :=
      mul_nonneg hlog_pos.le hrpow_nonneg
    have hprod_nonneg :
        0 ≤ Real.log (n : ℝ) * Real.rpow (n : ℝ) (-u) *
          (1 / (riemannZeta ((1 + u : ℝ) : ℂ)).re) :=
      mul_nonneg hbase_nonneg hrec_nonneg
    rw [Real.norm_of_nonneg hprod_nonneg]
    exact mul_le_of_le_one_right hbase_nonneg hrec_le_one

lemma mangoldt_weight_integral_change_of_variables :
    ∀ n : ℕ, 2 ≤ n ->
      mangoldt_weight n - erdos_weight n =
        (1 / (n : ℝ)) *
          (∫ u : ℝ in Set.Ioi 0,
            Real.log (n : ℝ) * Real.rpow (n : ℝ) (-u) *
              (1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re) - u)) := by
  intro n hn
  let f : ℝ → ℝ := fun u => Real.log (n : ℝ) * Real.rpow (n : ℝ) (-u) *
    (1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re))
  let g : ℝ → ℝ := fun u => Real.log (n : ℝ) * Real.rpow (n : ℝ) (-u) * u
  have hz_int : MeasureTheory.IntegrableOn f (Set.Ioi 0) := by
    simpa [f] using mangoldt_weight_integral_change_of_variables_zeta_kernel_integrable n hn
  have he_int : MeasureTheory.IntegrableOn g (Set.Ioi 0) := by
    simpa [g] using mangoldt_weight_integral_change_of_variables_erdos_kernel_integrable n hn
  have hsub := MeasureTheory.integral_sub
    (μ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) hz_int he_int
  rw [mangoldt_weight_integral_change_of_variables_mangoldt_laplace n hn,
    mangoldt_weight_integral_change_of_variables_erdos_laplace n hn]
  change (1 / (n : ℝ)) * (∫ u : ℝ in Set.Ioi 0, f u) -
      (1 / (n : ℝ)) * (∫ u : ℝ in Set.Ioi 0, g u) =
    (1 / (n : ℝ)) *
      (∫ u : ℝ in Set.Ioi 0,
        Real.log (n : ℝ) * Real.rpow (n : ℝ) (-u) *
          (1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re) - u))
  calc
    (1 / (n : ℝ)) * (∫ u : ℝ in Set.Ioi 0, f u) -
        (1 / (n : ℝ)) * (∫ u : ℝ in Set.Ioi 0, g u)
        = (1 / (n : ℝ)) *
          ((∫ u : ℝ in Set.Ioi 0, f u) - (∫ u : ℝ in Set.Ioi 0, g u)) := by
          ring
    _ = (1 / (n : ℝ)) *
          (∫ u : ℝ in Set.Ioi 0, f u - g u) := by
          rw [← hsub]
    _ = (1 / (n : ℝ)) *
          (∫ u : ℝ in Set.Ioi 0,
            Real.log (n : ℝ) * Real.rpow (n : ℝ) (-u) *
              (1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re) - u)) := by
          congr 1
          apply MeasureTheory.integral_congr_ae
          filter_upwards with u
          dsimp [f, g]
          ring

lemma mangoldt_weight_laplace_error_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n ->
      |(1 / (n : ℝ)) *
        (∫ u : ℝ in Set.Ioi 0,
          Real.log (n : ℝ) * Real.rpow (n : ℝ) (-u) *
            (1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re) - u))| ≤
        C * (1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2)) := by
  rcases reciprocal_zeta_second_order_bound with ⟨δ, C₀, hδ_pos, hC₀_nonneg, hlocal⟩
  let K : ℝ := max C₀ (δ⁻¹ ^ 2 + δ⁻¹)
  have hK_nonneg : 0 ≤ K := le_trans hC₀_nonneg (le_max_left _ _)
  have hglobal : ∀ u : ℝ, 0 < u ->
      |1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re) - u| ≤ K * u ^ 2 := by
    intro u hu_pos
    by_cases hu_le_delta : u ≤ δ
    · exact le_trans (hlocal u hu_pos hu_le_delta) (by gcongr; exact le_max_left _ _)
    · have hdelta_lt_u : δ < u := lt_of_not_ge hu_le_delta
      have hdelta_le_u : δ ≤ u := le_of_lt hdelta_lt_u
      have hz_pos : 0 < (riemannZeta ((1 + u : ℝ) : ℂ)).re := by
        exact riemannZeta_re_pos_of_one_lt (by linarith : 1 < 1 + u)
      have hz_one_le : 1 ≤ (riemannZeta ((1 + u : ℝ) : ℂ)).re :=
        mangoldt_weight_integral_change_of_variables_one_le_zeta_re
          (by linarith : 1 < 1 + u)
      have hrec_nonneg : 0 ≤ 1 / (riemannZeta ((1 + u : ℝ) : ℂ)).re := by
        exact one_div_nonneg.mpr hz_pos.le
      have hrec_le_one : 1 / (riemannZeta ((1 + u : ℝ) : ℂ)).re ≤ 1 := by
        exact (div_le_one₀ hz_pos).2 hz_one_le
      have herr_linear : |1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re) - u| ≤ 1 + u := by
        calc
          |1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re) - u| ≤
              |1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re)| + |u| := by
              simpa [sub_eq_add_neg, abs_neg] using
                abs_add_le (1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re)) (-u)
          _ = 1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re) + u := by
              rw [abs_of_nonneg hrec_nonneg, abs_of_pos hu_pos]
          _ ≤ 1 + u := by linarith
      have hinv_mul : 1 ≤ δ⁻¹ * u := by
        have hmul := mul_le_mul_of_nonneg_left hdelta_le_u (le_of_lt (inv_pos.mpr hδ_pos))
        rwa [inv_mul_cancel₀ hδ_pos.ne'] at hmul
      have h_one_quad : 1 ≤ δ⁻¹ ^ 2 * u ^ 2 := by
        nlinarith [sq_nonneg (δ⁻¹ * u), hinv_mul]
      have h_u_quad : u ≤ δ⁻¹ * u ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right hinv_mul hu_pos.le
        nlinarith
      have htail_quad : 1 + u ≤ (δ⁻¹ ^ 2 + δ⁻¹) * u ^ 2 := by
        nlinarith
      exact le_trans herr_linear (le_trans htail_quad (by gcongr; exact le_max_right _ _))
  refine ⟨2 * K, by nlinarith [hK_nonneg], ?_⟩
  intro n hn
  have hn_pos_nat : 0 < n := lt_of_lt_of_le (by norm_num : 0 < 2) hn
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hlog_pos : 0 < Real.log (n : ℝ) := by
    exact Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)
  let L : ℝ := Real.log (n : ℝ)
  have hL_pos : 0 < L := by simpa [L] using hlog_pos
  have hquad_base_int : MeasureTheory.IntegrableOn
      (fun u : ℝ => u ^ 2 * Real.exp (-(L * u))) (Set.Ioi 0) := by
    have hhalf_ne : L / 2 ≠ 0 := by positivity
    have hrate_pos : -L + L / 2 < 0 := by linarith
    have hrate_neg : -L - L / 2 < 0 := by linarith
    have hint_pos : MeasureTheory.Integrable
        (fun u : ℝ => Real.exp ((-L + L / 2) * u))
        (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
      integrableOn_exp_mul_Ioi hrate_pos 0
    have hint_neg : MeasureTheory.Integrable
        (fun u : ℝ => Real.exp ((-L - L / 2) * u))
        (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
      integrableOn_exp_mul_Ioi hrate_neg 0
    have h := ProbabilityTheory.integrable_pow_mul_exp_of_integrable_exp_mul
      (μ := MeasureTheory.volume.restrict (Set.Ioi 0))
      (X := fun u : ℝ => u) (v := -L) (t := L / 2)
      hhalf_ne hint_pos hint_neg 2
    change MeasureTheory.Integrable
      (fun u : ℝ => u ^ 2 * Real.exp (-(L * u)))
      (MeasureTheory.volume.restrict (Set.Ioi 0))
    convert h using 1
    ext u
    rw [show -(L * u) = -L * u by ring]
  have hquad_int : MeasureTheory.Integrable
      (fun u : ℝ => L * Real.rpow (n : ℝ) (-u) * (K * u ^ 2))
      (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
    have hscaled := hquad_base_int.const_mul (K * L)
    convert hscaled using 1
    ext u
    change L * ((n : ℝ) ^ (-u)) * (K * u ^ 2) = K * L * (u ^ 2 * Real.exp (-(L * u)))
    rw [Real.rpow_def_of_pos hn_pos]
    simp [L, mul_comm, mul_left_comm, mul_assoc]
  have hquad_base_eval :
      (∫ u : ℝ in Set.Ioi 0, u ^ 2 * Real.exp (-(L * u))) = 2 / L ^ 3 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
      (a := (3 : ℝ)) (r := L) (by norm_num) hL_pos
    calc
      (∫ u : ℝ in Set.Ioi 0, u ^ 2 * Real.exp (-(L * u))) =
          ∫ u : ℝ in Set.Ioi 0, u ^ ((3 : ℝ) - 1) * Real.exp (-(L * u)) := by
            apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
            intro u hu
            have hu_nonneg : 0 ≤ u := le_of_lt (by simpa [Set.mem_Ioi] using hu)
            norm_num [Real.rpow_natCast, hu_nonneg]
      _ = (1 / L) ^ (3 : ℝ) * Real.Gamma 3 := h
      _ = 2 / L ^ 3 := by
            norm_num [Real.Gamma_ofNat_eq_factorial]
            field_simp [hL_pos.ne']
  have hquad_eval :
      (∫ u : ℝ in Set.Ioi 0, L * Real.rpow (n : ℝ) (-u) * (K * u ^ 2)) =
        K * (2 / L ^ 2) := by
    have hfun : (fun u : ℝ => L * Real.rpow (n : ℝ) (-u) * (K * u ^ 2)) =
        fun u : ℝ => (K * L) * (u ^ 2 * Real.exp (-(L * u))) := by
      funext u
      change L * ((n : ℝ) ^ (-u)) * (K * u ^ 2) = K * L * (u ^ 2 * Real.exp (-(L * u)))
      rw [Real.rpow_def_of_pos hn_pos]
      simp [L, mul_comm, mul_left_comm, mul_assoc]
    calc
      (∫ u : ℝ in Set.Ioi 0, L * Real.rpow (n : ℝ) (-u) * (K * u ^ 2)) =
          ∫ u : ℝ in Set.Ioi 0, (K * L) * (u ^ 2 * Real.exp (-(L * u))) := by
            rw [hfun]
      _ = (K * L) * (∫ u : ℝ in Set.Ioi 0, u ^ 2 * Real.exp (-(L * u))) := by
            rw [MeasureTheory.integral_const_mul]
      _ = (K * L) * (2 / L ^ 3) := by rw [hquad_base_eval]
      _ = K * (2 / L ^ 2) := by
            field_simp [hL_pos.ne']
  have hintegral_bound :
      |∫ u : ℝ in Set.Ioi 0,
        L * Real.rpow (n : ℝ) (-u) *
          (1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re) - u)| ≤ K * (2 / L ^ 2) := by
    have hnorm := MeasureTheory.norm_integral_le_of_norm_le
      (μ := MeasureTheory.volume.restrict (Set.Ioi 0))
      (f := fun u : ℝ => L * Real.rpow (n : ℝ) (-u) *
        (1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re) - u))
      (g := fun u : ℝ => L * Real.rpow (n : ℝ) (-u) * (K * u ^ 2))
      hquad_int ?_
    · change ‖∫ u : ℝ in Set.Ioi 0,
        L * Real.rpow (n : ℝ) (-u) *
          (1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re) - u)‖ ≤
          (∫ u : ℝ in Set.Ioi 0, L * Real.rpow (n : ℝ) (-u) * (K * u ^ 2)) at hnorm
      rw [hquad_eval] at hnorm
      simpa [Real.norm_eq_abs] using hnorm
    · filter_upwards [MeasureTheory.ae_restrict_mem
        (μ := MeasureTheory.volume) (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))] with u hu
      have hu_pos : 0 < u := by simpa [Set.mem_Ioi] using hu
      have hrpow_nonneg : 0 ≤ Real.rpow (n : ℝ) (-u) := Real.rpow_nonneg hn_pos.le (-u)
      have hbase_nonneg : 0 ≤ L * Real.rpow (n : ℝ) (-u) := mul_nonneg hL_pos.le hrpow_nonneg
      have herr := hglobal u hu_pos
      calc
        ‖L * Real.rpow (n : ℝ) (-u) *
            (1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re) - u)‖ =
            |L * Real.rpow (n : ℝ) (-u) *
              (1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re) - u)| := by
              rw [Real.norm_eq_abs]
        _ = L * Real.rpow (n : ℝ) (-u) *
              |1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re) - u| := by
              rw [abs_mul, abs_of_nonneg hbase_nonneg]
        _ ≤ L * Real.rpow (n : ℝ) (-u) * (K * u ^ 2) := by
              exact mul_le_mul_of_nonneg_left herr hbase_nonneg
  have hscale_nonneg : 0 ≤ 1 / (n : ℝ) := by positivity
  calc
    |(1 / (n : ℝ)) *
        (∫ u : ℝ in Set.Ioi 0,
          Real.log (n : ℝ) * Real.rpow (n : ℝ) (-u) *
            (1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re) - u))| =
        (1 / (n : ℝ)) *
          |∫ u : ℝ in Set.Ioi 0,
            L * Real.rpow (n : ℝ) (-u) *
              (1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re) - u)| := by
          rw [abs_mul, abs_of_nonneg hscale_nonneg]
    _ ≤ (1 / (n : ℝ)) * (K * (2 / L ^ 2)) := by
          exact mul_le_mul_of_nonneg_left hintegral_bound hscale_nonneg
    _ = (2 * K) * (1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2)) := by
          field_simp [hn_pos.ne', hL_pos.ne']
          simp [L]

lemma mangoldt_weight_erdos_pointwise_error_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n ->
      |mangoldt_weight n - erdos_weight n| ≤
        C * (1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2)) := by
  rcases mangoldt_weight_laplace_error_bound with ⟨C, hC_nonneg, hC_bound⟩
  refine ⟨C, hC_nonneg, ?_⟩
  intro n hn
  rw [mangoldt_weight_integral_change_of_variables n hn]
  exact hC_bound n hn

lemma mangoldt_weight_erdos_summable_error :
    Summable (fun n : ℕ => |mangoldt_weight n - erdos_weight n|) := by
  rcases mangoldt_weight_erdos_pointwise_error_bound with ⟨C, hC_nonneg, hC_bound⟩
  have hmajorant : Summable (fun n : ℕ =>
      C * (if 2 ≤ n then 1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2) else 0)) := by
    exact log_square_tail_summable.mul_left C
  refine Summable.of_norm_bounded_eventually_nat hmajorant ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  simpa [hn, Real.norm_eq_abs] using hC_bound n hn

lemma summable_error_limsup_transfer_vanishing_perturbation {f g : ℝ → ℝ}
    (hfg : Filter.Tendsto (fun x : ℝ => |f x - g x|) Filter.atTop (nhds (0 : ℝ))) :
    Filter.limsup f Filter.atTop = Filter.limsup g Filter.atTop := by
  have hbounded_left {p q : ℝ → ℝ}
      (hpq : Filter.Tendsto (fun x : ℝ => |p x - q x|) Filter.atTop (nhds (0 : ℝ)))
      (hq : Filter.atTop.IsBoundedUnder (fun a b : ℝ => a ≤ b) q) :
      Filter.atTop.IsBoundedUnder (fun a b : ℝ => a ≤ b) p := by
    have hpq_one : ∀ᶠ x in Filter.atTop, |p x - q x| < (1 : ℝ) := by
      exact hpq.eventually (eventually_lt_nhds zero_lt_one)
    obtain ⟨B, hB⟩ := hq.eventually_le
    refine Filter.isBoundedUnder_of_eventually_le (f := Filter.atTop) (u := p) (a := B + 1) ?_
    filter_upwards [hB, hpq_one] with x hqx hx
    have hpx : p x - q x < 1 := (abs_lt.mp hx).2
    linarith
  have hcobounded_left {p q : ℝ → ℝ}
      (hpq : Filter.Tendsto (fun x : ℝ => |p x - q x|) Filter.atTop (nhds (0 : ℝ)))
      (hq : Filter.atTop.IsCoboundedUnder (fun a b : ℝ => a ≤ b) q) :
      Filter.atTop.IsCoboundedUnder (fun a b : ℝ => a ≤ b) p := by
    have hpq_one : ∀ᶠ x in Filter.atTop, |p x - q x| < (1 : ℝ) := by
      exact hpq.eventually (eventually_lt_nhds zero_lt_one)
    obtain ⟨B, hB⟩ := hq.frequently_ge
    refine Filter.IsCoboundedUnder.of_frequently_ge (f := Filter.atTop) (u := p) (a := B - 1) ?_
    refine (hB.and_eventually hpq_one).mono ?_
    intro x hx
    rcases hx with ⟨hqx, hxabs⟩
    have hpx : -(1 : ℝ) < p x - q x := (abs_lt.mp hxabs).1
    linarith
  have hle_of {p q : ℝ → ℝ}
      (hpq : Filter.Tendsto (fun x : ℝ => |p x - q x|) Filter.atTop (nhds (0 : ℝ)))
      (hpb : Filter.atTop.IsBoundedUnder (fun a b : ℝ => a ≤ b) p)
      (hpc : Filter.atTop.IsCoboundedUnder (fun a b : ℝ => a ≤ b) p)
      (hqb : Filter.atTop.IsBoundedUnder (fun a b : ℝ => a ≤ b) q) :
      Filter.limsup p Filter.atTop ≤ Filter.limsup q Filter.atTop := by
    rw [Filter.limsup_le_iff' hpc hpb]
    intro y hy
    obtain ⟨z, hzq, hzy⟩ := exists_between hy
    have hε : 0 < y - z := sub_pos.mpr hzy
    have hpq_eps : ∀ᶠ x in Filter.atTop, |p x - q x| < y - z := by
      exact hpq.eventually (eventually_lt_nhds hε)
    have hqz : ∀ᶠ x in Filter.atTop, q x < z := by
      exact Filter.eventually_lt_of_limsup_lt hzq hqb
    filter_upwards [hpq_eps, hqz] with x hx hqx
    have hpq_lt : p x - q x < y - z := (abs_lt.mp hx).2
    linarith
  by_cases hfb : Filter.atTop.IsBoundedUnder (fun a b : ℝ => a ≤ b) f
  · by_cases hfc : Filter.atTop.IsCoboundedUnder (fun a b : ℝ => a ≤ b) f
    · have hgf : Filter.Tendsto (fun x : ℝ => |g x - f x|) Filter.atTop (nhds (0 : ℝ)) := by
        simpa [abs_sub_comm] using hfg
      have hgb : Filter.atTop.IsBoundedUnder (fun a b : ℝ => a ≤ b) g :=
        hbounded_left (p := g) (q := f) hgf hfb
      have hgc : Filter.atTop.IsCoboundedUnder (fun a b : ℝ => a ≤ b) g :=
        hcobounded_left (p := g) (q := f) hgf hfc
      exact le_antisymm (hle_of (p := f) (q := g) hfg hfb hfc hgb)
        (hle_of (p := g) (q := f) hgf hgb hgc hfb)
    · have hgnotc : ¬ Filter.atTop.IsCoboundedUnder (fun a b : ℝ => a ≤ b) g := by
        intro hgc
        exact hfc (hcobounded_left (p := f) (q := g) hfg hgc)
      rw [Real.limsup_of_not_isCoboundedUnder hfc, Real.limsup_of_not_isCoboundedUnder hgnotc]
  · have hgnotb : ¬ Filter.atTop.IsBoundedUnder (fun a b : ℝ => a ≤ b) g := by
      intro hgb
      exact hfb (hbounded_left (p := f) (q := g) hfg hgb)
    rw [Real.limsup_of_not_isBoundedUnder hfb, Real.limsup_of_not_isBoundedUnder hgnotb]

lemma summable_error_limsup_transfer_truncated_error_bound {w v : ℕ → ℝ}
    (h : Summable (fun n : ℕ => |w n - v n|)) (A : Set ℕ) (x : ℝ) :
    |(∑' n : ℕ, (A ∩ real_initial_segment x).indicator w n) -
      (∑' n : ℕ, (A ∩ real_initial_segment x).indicator v n)| ≤
      ∑' n : ℕ, |w n - v n| := by
  let S : Set ℕ := A ∩ real_initial_segment x
  change |(∑' n : ℕ, S.indicator w n) - (∑' n : ℕ, S.indicator v n)| ≤
    ∑' n : ℕ, |w n - v n|
  have hfin : S.Finite := by
    exact (((Set.finite_le_nat ⌊x⌋₊).subset (by
      intro n hn
      exact Nat.le_floor hn.2)).inter_of_right A)
  have hsumm (F : ℕ → ℝ) : Summable (fun n : ℕ => S.indicator F n) :=
    summable_of_ne_finset_zero (s := hfin.toFinset) (by
      intro n hn
      exact Set.indicator_of_notMem (fun hmem => hn (hfin.mem_toFinset.mpr hmem)) F)
  have hdiff : (∑' n : ℕ, S.indicator w n) - (∑' n : ℕ, S.indicator v n) =
      ∑' n : ℕ, S.indicator (fun n => w n - v n) n := by
    rw [← (hsumm w).tsum_sub (hsumm v)]
    congr 1
    ext n
    by_cases hn : n ∈ S <;> simp [hn]
  have hnorm_summ : Summable (fun n : ℕ => ‖S.indicator (fun n => w n - v n) n‖) :=
    summable_of_ne_finset_zero (s := hfin.toFinset) (by
      intro n hn
      have hnot : n ∉ S := fun hmem => hn (hfin.mem_toFinset.mpr hmem)
      simp [Set.indicator_of_notMem hnot])
  have hnorm_eq : (∑' n : ℕ, ‖S.indicator (fun n => w n - v n) n‖) =
      ∑' n : ℕ, S.indicator (fun n => |w n - v n|) n := by
    apply tsum_congr
    intro n
    by_cases hn : n ∈ S <;> simp [hn, Real.norm_eq_abs]
  have hind_le : (∑' n : ℕ, S.indicator (fun n => |w n - v n|) n) ≤
      ∑' n : ℕ, |w n - v n| := by
    exact Summable.tsum_le_tsum
      (by
        intro n
        by_cases hn : n ∈ S <;> simp [hn, abs_nonneg])
      (hsumm (fun n => |w n - v n|)) h
  rw [hdiff]
  calc
    |∑' n : ℕ, S.indicator (fun n => w n - v n) n| ≤
        ∑' n : ℕ, ‖S.indicator (fun n => w n - v n) n‖ := by
      simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_summ
    _ = ∑' n : ℕ, S.indicator (fun n => |w n - v n|) n := hnorm_eq
    _ ≤ ∑' n : ℕ, |w n - v n| := hind_le

lemma summable_error_limsup_transfer {w v : ℕ → ℝ}
    (h : Summable (fun n : ℕ => |w n - v n|)) :
    ∀ A : Set ℕ,
      Filter.limsup
        (fun x : ℝ =>
          (∑' n : ℕ, (A ∩ real_initial_segment x).indicator w n) /
            Real.log (Real.log x))
        Filter.atTop =
      Filter.limsup
        (fun x : ℝ =>
          (∑' n : ℕ, (A ∩ real_initial_segment x).indicator v n) /
            Real.log (Real.log x))
        Filter.atTop := by
  intro A
  let F : ℝ → ℝ := fun x : ℝ =>
    (∑' n : ℕ, (A ∩ real_initial_segment x).indicator w n) / Real.log (Real.log x)
  let G : ℝ → ℝ := fun x : ℝ =>
    (∑' n : ℕ, (A ∩ real_initial_segment x).indicator v n) / Real.log (Real.log x)
  let C : ℝ := ∑' n : ℕ, |w n - v n|
  change Filter.limsup F Filter.atTop = Filter.limsup G Filter.atTop
  apply summable_error_limsup_transfer_vanishing_perturbation
  have hloglog : Filter.Tendsto (fun x : ℝ => Real.log (Real.log x)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hCdiv :
      Filter.Tendsto (fun x : ℝ => C / Real.log (Real.log x)) Filter.atTop
        (nhds (0 : ℝ)) :=
    hloglog.const_div_atTop C
  have hden_pos : ∀ᶠ x in Filter.atTop, 0 < Real.log (Real.log x) :=
    hloglog.eventually_gt_atTop (0 : ℝ)
  have hscaled_bound : ∀ᶠ x in Filter.atTop, |F x - G x| ≤ C / Real.log (Real.log x) := by
    filter_upwards [hden_pos] with x hx
    have hden_nonneg : 0 ≤ Real.log (Real.log x) := le_of_lt hx
    have htrunc := summable_error_limsup_transfer_truncated_error_bound h A x
    dsimp [F, G, C]
    calc
      |(∑' n : ℕ, (A ∩ real_initial_segment x).indicator w n) / Real.log (Real.log x) -
          (∑' n : ℕ, (A ∩ real_initial_segment x).indicator v n) / Real.log (Real.log x)| =
          |(∑' n : ℕ, (A ∩ real_initial_segment x).indicator w n) -
            (∑' n : ℕ, (A ∩ real_initial_segment x).indicator v n)| / Real.log (Real.log x) := by
        rw [show (∑' n : ℕ, (A ∩ real_initial_segment x).indicator w n) / Real.log (Real.log x) -
            (∑' n : ℕ, (A ∩ real_initial_segment x).indicator v n) / Real.log (Real.log x) =
            ((∑' n : ℕ, (A ∩ real_initial_segment x).indicator w n) -
              (∑' n : ℕ, (A ∩ real_initial_segment x).indicator v n)) /
              Real.log (Real.log x) by ring]
        rw [abs_div, abs_of_pos hx]
      _ ≤ (∑' n : ℕ, |w n - v n|) / Real.log (Real.log x) :=
        div_le_div_of_nonneg_right htrunc hden_nonneg
  have hnonneg : ∀ᶠ x in Filter.atTop, 0 ≤ |F x - G x| := by
    filter_upwards with x
    exact abs_nonneg (F x - G x)
  exact squeeze_zero' hnonneg hscaled_bound hCdiv

lemma mangoldt_weight_aggregate_comparison :
    ∀ A : Set ℕ,
      Filter.limsup
        (fun x : ℝ => mangoldt_weight_sum_up_to A x / Real.log (Real.log x))
        Filter.atTop = upper_doubly_log_density A := by
  intro A
  simpa [mangoldt_weight_sum_up_to, upper_doubly_log_density, erdos_sum_up_to, erdos_sum]
    using (summable_error_limsup_transfer (w := mangoldt_weight) (v := erdos_weight)
      mangoldt_weight_erdos_summable_error A)

noncomputable def mangoldt_weight_upper_density (A : Set ℕ) : ℝ :=
  Filter.limsup
    (fun x : ℝ => mangoldt_weight_sum_up_to A x / Real.log (Real.log x))
    Filter.atTop

abbrev mangoldt_adjoint_visit_identity {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (path : Ω → ℕ → ℕ) : Prop :=
  ∀ n : ℕ, (∑' k : ℕ, μ {ω : Ω | path ω k = n}) = ENNReal.ofReal (mangoldt_weight n)

noncomputable def mangoldt_adjoint_hit_second_moment {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (path : Ω → ℕ → ℕ) (A : Set ℕ) (x : ℝ) : ENNReal :=
  ∑' i : ℕ, ∑' j : ℕ,
    μ {ω : Ω |
      path ω i ∈ A ∧ (path ω i : ℝ) ≤ x ∧
        path ω j ∈ A ∧ (path ω j : ℝ) ≤ x}

abbrev mangoldt_adjoint_second_moment_bound {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (path : Ω → ℕ → ℕ) : Prop :=
  ∀ A : Set ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in Filter.atTop,
    0 < Real.log (Real.log x) ∧
      mangoldt_adjoint_hit_second_moment μ path A x ≤
        ENNReal.ofReal (C * (Real.log (Real.log x)) ^ 2)

abbrev mangoldt_adjoint_reverse_fatou_extraction_principle {Ω : Type}
    [MeasurableSpace Ω] (_μ : MeasureTheory.Measure Ω) (path : Ω → ℕ → ℕ) : Prop :=
  ∀ A : Set ℕ, 0 < mangoldt_weight_upper_density A ->
    ∃ ω : Ω, chain_hits_density_at_least (path ω) A (mangoldt_weight_upper_density A)

structure mangoldt_von_mangoldt_downward_kernel_invariant
    (P : ℕ → ℕ → ℝ) : Prop where
  nonneg : ∀ n m : ℕ, 0 ≤ P n m
  row : ∀ n : ℕ, 1 ≤ n -> (∑' m : ℕ, P n m) = 1
  one_one : P 1 1 = 1
  one_zero : ∀ m : ℕ, m ≠ 1 -> P 1 m = 0
  support : ∀ n m : ℕ, 2 ≤ n -> P n m ≠ 0 -> m ∣ n ∧ m < n
  rule : ∀ n q : ℕ, 2 ≤ n -> 1 < q -> q ∣ n ->
    P n (n / q) = ArithmeticFunction.vonMangoldt q / Real.log (n : ℝ)
  incoming : ∀ n : ℕ, 1 ≤ n ->
    (∑' q : ℕ, if 1 < q then mangoldt_weight (n * q) * P (n * q) n else 0) =
      mangoldt_weight n

lemma mangoldt_weight_incoming_integral_bridge_deriv_identity
    (s : ℝ) (hs : 1 < s) :
    deriv (fun t : ℝ => 1 / ((riemannZeta (t : ℂ)).re)) s =
      (1 / ((riemannZeta (s : ℂ)).re)) * mangoldt_dirichlet_series (s - 1) := by
  have hu : 0 < s - 1 := by linarith
  have hz_pos : 0 < (riemannZeta (s : ℂ)).re := riemannZeta_re_pos_of_one_lt hs
  have hz_diff : DifferentiableAt ℂ riemannZeta (s : ℂ) :=
    differentiableAt_riemannZeta (by
      norm_num [Complex.ext_iff]
      linarith)
  have hbase_has : HasDerivAt
      (fun t : ℝ => (riemannZeta (t : ℂ)).re)
      (deriv riemannZeta (s : ℂ)).re s := by
    exact hz_diff.hasDerivAt.real_of_complex
  have hrecip_deriv :
      deriv (fun t : ℝ => 1 / ((riemannZeta (t : ℂ)).re)) s =
        - (deriv riemannZeta (s : ℂ)).re / ((riemannZeta (s : ℂ)).re) ^ 2 := by
    have hfun :
        (fun t : ℝ => 1 / ((riemannZeta (t : ℂ)).re)) =
          fun t : ℝ => ((riemannZeta (t : ℂ)).re)⁻¹ := by
      funext t
      rw [one_div]
    rw [hfun]
    exact (hbase_has.inv hz_pos.ne').deriv
  have hdir_real :
      mangoldt_dirichlet_series (s - 1) =
        (- deriv riemannZeta (s : ℂ) / riemannZeta (s : ℂ)).re := by
    have h := congrArg Complex.re
      (mangoldt_dirichlet_series_eq_zeta_log_derivative (s - 1) hu)
    simpa using h
  have hz_im : (riemannZeta (s : ℂ)).im = 0 :=
    riemannZeta_im_eq_zero_of_one_lt hs
  have hdiv_re :
      (- deriv riemannZeta (s : ℂ) / riemannZeta (s : ℂ)).re =
        - (deriv riemannZeta (s : ℂ)).re / (riemannZeta (s : ℂ)).re := by
    rw [Complex.div_re]
    simp [hz_im]
    field_simp [Complex.normSq, hz_im, hz_pos.ne']
    rw [Complex.normSq_apply, hz_im]
    ring
  rw [hrecip_deriv, hdir_real, hdiv_re]
  field_simp [hz_pos.ne']

lemma mangoldt_weight_incoming_integral_bridge_rhs_laplace
    (n : ℕ) (hn : 1 ≤ n) :
    (∫ s : ℝ in Set.Ioi (1 : ℝ),
        deriv (fun t : ℝ => 1 / ((riemannZeta (t : ℂ)).re)) s /
          Real.rpow (n : ℝ) s) =
      (1 / (n : ℝ)) *
        (∫ u : ℝ in Set.Ioi (0 : ℝ),
          Real.rpow (n : ℝ) (-u) *
            (1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re)) *
            mangoldt_dirichlet_series u) := by
  have hn_pos_nat : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn_pos_nat
  rw [mangoldt_weight_integral_change_of_variables_ioi_translate_one]
  rw [← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [MeasureTheory.ae_restrict_mem
    (μ := MeasureTheory.volume) (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))] with u hu
  have hu_pos : 0 < u := by simpa [Set.mem_Ioi] using hu
  have hs : 1 < u + 1 := by linarith
  have hpow_pos : 0 < Real.rpow (n : ℝ) u := Real.rpow_pos_of_pos hn_pos u
  rw [mangoldt_weight_incoming_integral_bridge_deriv_identity (u + 1) hs]
  rw [show ((u + 1 : ℝ) : ℂ) = ((1 + u : ℝ) : ℂ) by norm_num [add_comm]]
  simp [show u + 1 - 1 = u by ring, Real.rpow_add hn_pos u 1, Real.rpow_one,
    Real.rpow_neg hn_pos.le u]
  field_simp [hn_pos.ne', hpow_pos.ne']

lemma mangoldt_weight_incoming_integral_bridge_term_laplace
    (n q : ℕ) (hn : 1 ≤ n) (hq : 1 < q) :
    mangoldt_weight (n * q) *
        (ArithmeticFunction.vonMangoldt q / Real.log ((n * q : ℕ) : ℝ)) =
      ∫ u : ℝ in Set.Ioi (0 : ℝ),
        (1 / (n : ℝ)) *
          (Real.rpow (n : ℝ) (-u) *
            (1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re)) *
            (ArithmeticFunction.vonMangoldt q /
              Real.rpow (q : ℝ) (1 + u))) := by
  have hq_two : 2 ≤ q := by omega
  have hnq_two : 2 ≤ n * q := by
    exact Nat.mul_le_mul hn hq_two
  have hn_pos : 0 < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hq_pos : 0 < (q : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hq_two)
  have hnq_pos : 0 < (((n * q : ℕ) : ℝ)) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hnq_two)
  have hlog_pos : 0 < Real.log (((n * q : ℕ) : ℝ)) := by
    apply Real.log_pos
    exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hnq_two)
  have hlog_mul_ne : Real.log ((n : ℝ) * (q : ℝ)) ≠ 0 := by
    simpa [Nat.cast_mul] using hlog_pos.ne'
  have hweight := mangoldt_weight_integral_change_of_variables_mangoldt_laplace
    (n * q) hnq_two
  calc
    mangoldt_weight (n * q) *
        (ArithmeticFunction.vonMangoldt q / Real.log ((n * q : ℕ) : ℝ)) =
        ((ArithmeticFunction.vonMangoldt q / Real.log ((n * q : ℕ) : ℝ)) *
          (1 / ((n * q : ℕ) : ℝ))) *
          (∫ u : ℝ in Set.Ioi (0 : ℝ),
            Real.log (((n * q : ℕ) : ℝ)) *
              Real.rpow ((n * q : ℕ) : ℝ) (-u) *
              (1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re))) := by
      rw [hweight]
      ring
    _ = ∫ u : ℝ in Set.Ioi (0 : ℝ),
        ((ArithmeticFunction.vonMangoldt q / Real.log ((n * q : ℕ) : ℝ)) *
          (1 / ((n * q : ℕ) : ℝ))) *
          (Real.log (((n * q : ℕ) : ℝ)) *
            Real.rpow ((n * q : ℕ) : ℝ) (-u) *
            (1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re))) := by
      rw [← MeasureTheory.integral_const_mul]
    _ = ∫ u : ℝ in Set.Ioi (0 : ℝ),
        (1 / (n : ℝ)) *
          (Real.rpow (n : ℝ) (-u) *
            (1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re)) *
            (ArithmeticFunction.vonMangoldt q /
              Real.rpow (q : ℝ) (1 + u))) := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [MeasureTheory.ae_restrict_mem
        (μ := MeasureTheory.volume) (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))] with u hu
      have hn_rpow_pos : 0 < Real.rpow (n : ℝ) u := Real.rpow_pos_of_pos hn_pos u
      have hq_rpow_pos : 0 < Real.rpow (q : ℝ) u := Real.rpow_pos_of_pos hq_pos u
      rw [Nat.cast_mul]
      simp [Real.mul_rpow hn_pos.le hq_pos.le, Real.rpow_neg hn_pos.le u,
        Real.rpow_neg hq_pos.le u]
      field_simp [hn_pos.ne', hq_pos.ne', hn_rpow_pos.ne', hq_rpow_pos.ne', hlog_mul_ne]
      rw [Real.rpow_add hq_pos 1 u, Real.rpow_one]
      field_simp [hlog_mul_ne]

lemma mangoldt_weight_incoming_integral_bridge_weighted_summable
    (n : ℕ) (hn : 1 ≤ n) :
    Summable (fun q : ℕ =>
      ‖if 1 < q then
        mangoldt_weight (n * q) *
          (ArithmeticFunction.vonMangoldt q / Real.log ((n * q : ℕ) : ℝ))
      else 0‖) := by
  have hn_pos_nat : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn_pos_nat
  obtain ⟨_, _, htail_bound⟩ := mangoldt_tail_upper_bound
  have htail_summ : Summable (fun q : ℕ =>
      if (2 : ℝ) ≤ (q : ℝ) then mangoldt_tail_term n q else 0) :=
    (htail_bound n hn 2 (by norm_num)).1
  have herdos_summ : Summable (fun q : ℕ =>
      if 1 < q then
        erdos_weight (n * q) *
          (ArithmeticFunction.vonMangoldt q / Real.log ((n * q : ℕ) : ℝ))
      else 0) := by
    have hscaled := htail_summ.mul_left (1 / (n : ℝ))
    refine hscaled.congr ?_
    intro q
    by_cases hq : 1 < q
    · have hq_two : 2 ≤ q := by omega
      have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_two
      have hnq_two : 2 ≤ n * q := Nat.mul_le_mul hn hq_two
      have hq_pos : 0 < (q : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hq_two)
      have hnq_pos : 0 < (((n * q : ℕ) : ℝ)) := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hnq_two)
      have hlog_pos : 0 < Real.log (((n * q : ℕ) : ℝ)) := by
        apply Real.log_pos
        exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hnq_two)
      simp [hq, hq_real, erdos_weight, mangoldt_tail_term, Nat.cast_mul]
      field_simp [hn_pos.ne', hq_pos.ne', hlog_pos.ne']
    · have hq_not_two : ¬ 2 ≤ q := by omega
      have hq_not_real : ¬ (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_not_two
      simp [hq, hq_not_real]
  have hinj : Function.Injective (fun q : ℕ => n * q) := by
    intro a b h
    exact Nat.mul_left_cancel hn_pos_nat h
  have herror_subseq : Summable (fun q : ℕ =>
      |mangoldt_weight (n * q) - erdos_weight (n * q)|) := by
    simpa [Function.comp_def] using
      (mangoldt_weight_erdos_summable_error.comp_injective hinj)
  have herror_if_summ : Summable (fun q : ℕ =>
      if 1 < q then |mangoldt_weight (n * q) - erdos_weight (n * q)| else 0) := by
    refine Summable.of_norm_bounded herror_subseq ?_
    intro q
    by_cases hq : 1 < q <;> simp [hq, abs_nonneg]
  refine Summable.of_norm_bounded (herdos_summ.add herror_if_summ) ?_
  intro q
  by_cases hq : 1 < q
  · have hq_two : 2 ≤ q := by omega
    have hnq_two : 2 ≤ n * q := Nat.mul_le_mul hn hq_two
    have hq_pos : 0 < (q : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hq_two)
    have hnq_pos : 0 < (((n * q : ℕ) : ℝ)) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hnq_two)
    have hlog_pos : 0 < Real.log (((n * q : ℕ) : ℝ)) := by
      apply Real.log_pos
      exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hnq_two)
    have hq_le_nq_nat : q ≤ n * q := by
      simpa using (Nat.mul_le_mul_right q hn)
    have hq_le_nq : (q : ℝ) ≤ ((n * q : ℕ) : ℝ) := by exact_mod_cast hq_le_nq_nat
    have hLambda_le_logq : ArithmeticFunction.vonMangoldt q ≤ Real.log (q : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log
    have hlogq_le_lognq : Real.log (q : ℝ) ≤ Real.log (((n * q : ℕ) : ℝ)) :=
      Real.log_le_log hq_pos hq_le_nq
    have hlog_mul_pos : 0 < Real.log ((n : ℝ) * (q : ℝ)) := by
      simpa [Nat.cast_mul] using hlog_pos
    have hfactor_nonneg :
        0 ≤ ArithmeticFunction.vonMangoldt q / Real.log (((n * q : ℕ) : ℝ)) :=
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog_pos.le
    have hfactor_nonneg_mul :
        0 ≤ ArithmeticFunction.vonMangoldt q / Real.log ((n : ℝ) * (q : ℝ)) := by
      simpa [Nat.cast_mul] using hfactor_nonneg
    have hfactor_le_one :
        ArithmeticFunction.vonMangoldt q / Real.log (((n * q : ℕ) : ℝ)) ≤ 1 := by
      exact (div_le_one₀ hlog_pos).2 (le_trans hLambda_le_logq hlogq_le_lognq)
    have hfactor_le_one_mul :
        ArithmeticFunction.vonMangoldt q / Real.log ((n : ℝ) * (q : ℝ)) ≤ 1 := by
      simpa [Nat.cast_mul] using hfactor_le_one
    have herd_nonneg : 0 ≤ erdos_weight (n * q) := by
      rw [erdos_weight]
      positivity
    have hfactor_abs :
        |ArithmeticFunction.vonMangoldt q| / |Real.log ((n : ℝ) * (q : ℝ))| =
          ArithmeticFunction.vonMangoldt q / Real.log ((n : ℝ) * (q : ℝ)) := by
      rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, abs_of_pos hlog_mul_pos]
    have hweight_abs :
        |mangoldt_weight (n * q)| ≤
          erdos_weight (n * q) + |mangoldt_weight (n * q) - erdos_weight (n * q)| := by
      have hsplit : mangoldt_weight (n * q) =
          erdos_weight (n * q) + (mangoldt_weight (n * q) - erdos_weight (n * q)) := by
        ring
      have hcalc := abs_add_le (erdos_weight (n * q))
        (mangoldt_weight (n * q) - erdos_weight (n * q))
      rw [← hsplit] at hcalc
      simpa [abs_of_nonneg herd_nonneg] using hcalc
    simp only [hq, if_true, Nat.cast_mul, Real.norm_eq_abs, abs_mul, abs_div, abs_abs,
      ge_iff_le]
    rw [hfactor_abs]
    calc
      |mangoldt_weight (n * q)| *
          (ArithmeticFunction.vonMangoldt q / Real.log ((n : ℝ) * (q : ℝ))) ≤
          (erdos_weight (n * q) + |mangoldt_weight (n * q) - erdos_weight (n * q)|) *
            (ArithmeticFunction.vonMangoldt q / Real.log ((n : ℝ) * (q : ℝ))) := by
        exact mul_le_mul_of_nonneg_right hweight_abs hfactor_nonneg_mul
      _ = erdos_weight (n * q) *
            (ArithmeticFunction.vonMangoldt q / Real.log ((n : ℝ) * (q : ℝ))) +
            |mangoldt_weight (n * q) - erdos_weight (n * q)| *
              (ArithmeticFunction.vonMangoldt q / Real.log ((n : ℝ) * (q : ℝ))) := by
        ring
      _ ≤ erdos_weight (n * q) *
            (ArithmeticFunction.vonMangoldt q / Real.log ((n : ℝ) * (q : ℝ))) +
            |mangoldt_weight (n * q) - erdos_weight (n * q)| := by
        have hmul := mul_le_of_le_one_right
          (abs_nonneg (mangoldt_weight (n * q) - erdos_weight (n * q))) hfactor_le_one_mul
        linarith
  · simp [hq]

lemma mangoldt_weight_incoming_integral_bridge_inner_tsum
    (n : ℕ) (_hn : 1 ≤ n) (u : ℝ) (_hu : 0 < u) :
    (∑' q : ℕ,
      if 1 < q then
        (1 / (n : ℝ)) *
          (Real.rpow (n : ℝ) (-u) *
            (1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re)) *
            (ArithmeticFunction.vonMangoldt q /
              Real.rpow (q : ℝ) (1 + u)))
      else 0) =
      (1 / (n : ℝ)) *
        (Real.rpow (n : ℝ) (-u) *
          (1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re)) *
          mangoldt_dirichlet_series u) := by
  let c : ℝ := (1 / (n : ℝ)) *
    (Real.rpow (n : ℝ) (-u) *
      (1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re)))
  calc
    (∑' q : ℕ,
      if 1 < q then
        (1 / (n : ℝ)) *
          (Real.rpow (n : ℝ) (-u) *
            (1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re)) *
            (ArithmeticFunction.vonMangoldt q /
              Real.rpow (q : ℝ) (1 + u)))
      else 0) =
        ∑' q : ℕ,
          if 1 < q then
            c * (ArithmeticFunction.vonMangoldt q / Real.rpow (q : ℝ) (1 + u))
          else 0 := by
      apply tsum_congr
      intro q
      by_cases hq : 1 < q <;> simp [hq, c, mul_assoc]
    _ = c * mangoldt_dirichlet_series u := by
      rw [mangoldt_dirichlet_series]
      rw [← tsum_mul_left]
      apply tsum_congr
      intro q
      by_cases hq : 1 < q
      · simp [hq, c, mul_assoc]
      · have hq_cases : q = 0 ∨ q = 1 := by omega
        rcases hq_cases with rfl | rfl <;> simp [hq, c]
    _ = (1 / (n : ℝ)) *
        (Real.rpow (n : ℝ) (-u) *
          (1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re)) *
          mangoldt_dirichlet_series u) := by
      simp [c, mul_assoc]

lemma mangoldt_weight_incoming_integral_bridge_lhs_laplace
    (n : ℕ) (hn : 1 ≤ n) :
    (∑' q : ℕ,
      if 1 < q then
        mangoldt_weight (n * q) *
          (ArithmeticFunction.vonMangoldt q / Real.log ((n * q : ℕ) : ℝ))
      else 0) =
      (1 / (n : ℝ)) *
        (∫ u : ℝ in Set.Ioi (0 : ℝ),
          Real.rpow (n : ℝ) (-u) *
            (1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re)) *
            mangoldt_dirichlet_series u) := by
  let F : ℕ → ℝ → ℝ := fun q u =>
    if 1 < q then
      (1 / (n : ℝ)) *
        (Real.rpow (n : ℝ) (-u) *
          (1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re)) *
          (ArithmeticFunction.vonMangoldt q / Real.rpow (q : ℝ) (1 + u)))
    else 0
  have hterm : ∀ q : ℕ,
      (if 1 < q then
        mangoldt_weight (n * q) *
          (ArithmeticFunction.vonMangoldt q / Real.log ((n * q : ℕ) : ℝ))
      else 0) = ∫ u : ℝ in Set.Ioi (0 : ℝ), F q u := by
    intro q
    by_cases hq : 1 < q
    · simpa [F, hq, Nat.cast_mul] using
        mangoldt_weight_incoming_integral_bridge_term_laplace n q hn hq
    · simp [F, hq]
  have hF_int : ∀ q : ℕ, MeasureTheory.Integrable (F q)
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro q
    by_cases hq : 1 < q
    · have hq_two : 2 ≤ q := by omega
      have hnq_two : 2 ≤ n * q := Nat.mul_le_mul hn hq_two
      have hn_pos : 0 < (n : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
      have hq_pos : 0 < (q : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hq_two)
      have hnq_pos : 0 < (((n * q : ℕ) : ℝ)) := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hnq_two)
      have hlog_pos : 0 < Real.log (((n * q : ℕ) : ℝ)) := by
        apply Real.log_pos
        exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hnq_two)
      have hlog_mul_ne : Real.log ((n : ℝ) * (q : ℝ)) ≠ 0 := by
        simpa [Nat.cast_mul] using hlog_pos.ne'
      have hbase := mangoldt_weight_integral_change_of_variables_zeta_kernel_integrable
        (n * q) hnq_two
      have hscaled := hbase.const_mul
        ((ArithmeticFunction.vonMangoldt q / Real.log ((n * q : ℕ) : ℝ)) *
          (1 / ((n * q : ℕ) : ℝ)))
      convert hscaled using 1
      ext u
      have hn_rpow_pos : 0 < Real.rpow (n : ℝ) u := Real.rpow_pos_of_pos hn_pos u
      have hq_rpow_pos : 0 < Real.rpow (q : ℝ) u := Real.rpow_pos_of_pos hq_pos u
      simp [F, hq, Nat.cast_mul]
      simp [Real.mul_rpow hn_pos.le hq_pos.le, Real.rpow_neg hn_pos.le u,
        Real.rpow_neg hq_pos.le u]
      field_simp [hn_pos.ne', hq_pos.ne', hn_rpow_pos.ne', hq_rpow_pos.ne', hlog_mul_ne]
      rw [Real.rpow_add hq_pos 1 u, Real.rpow_one]
      field_simp [hlog_mul_ne]
    · simp [F, hq]
  have hF_sum : Summable (fun q : ℕ =>
      ∫ u : ℝ in Set.Ioi (0 : ℝ), ‖F q u‖) := by
    have hweighted := mangoldt_weight_incoming_integral_bridge_weighted_summable n hn
    refine hweighted.congr ?_
    intro q
    have hF_nonneg : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))] fun u : ℝ => F q u := by
      by_cases hq : 1 < q
      · have hq_two : 2 ≤ q := by omega
        have hn_pos : 0 < (n : ℝ) := by
          exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
        have hq_pos : 0 < (q : ℝ) := by
          exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hq_two)
        filter_upwards
          [MeasureTheory.ae_restrict_mem
            (μ := MeasureTheory.volume)
            (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))] with u hu
        have hu_pos : 0 < u := by simpa [Set.mem_Ioi] using hu
        have hz_pos : 0 < (riemannZeta ((1 + u : ℝ) : ℂ)).re :=
          riemannZeta_re_pos_of_one_lt (by linarith : 1 < 1 + u)
        have hn_rpow_nonneg : 0 ≤ Real.rpow (n : ℝ) (-u) :=
          Real.rpow_nonneg hn_pos.le (-u)
        have hq_rpow_pos : 0 < Real.rpow (q : ℝ) (1 + u) :=
          Real.rpow_pos_of_pos hq_pos (1 + u)
        simp only [F, hq, if_true, Pi.zero_apply, ge_iff_le]
        have hinv_n_nonneg : 0 ≤ 1 / (n : ℝ) := div_nonneg zero_le_one hn_pos.le
        have hrec_nonneg :
            0 ≤ 1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re) :=
          div_nonneg zero_le_one hz_pos.le
        have hLambda_div_nonneg :
            0 ≤ ArithmeticFunction.vonMangoldt q / Real.rpow (q : ℝ) (1 + u) :=
          div_nonneg ArithmeticFunction.vonMangoldt_nonneg hq_rpow_pos.le
        exact mul_nonneg hinv_n_nonneg
          (mul_nonneg (mul_nonneg hn_rpow_nonneg hrec_nonneg) hLambda_div_nonneg)
      · filter_upwards with u
        simp [F, hq]
    have hnorm_integral :
        (∫ u : ℝ in Set.Ioi (0 : ℝ), ‖F q u‖) =
          ∫ u : ℝ in Set.Ioi (0 : ℝ), F q u := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [hF_nonneg] with u hu
      rw [Real.norm_of_nonneg hu]
    have hterm_nonneg : 0 ≤
        (if 1 < q then
          mangoldt_weight (n * q) *
            (ArithmeticFunction.vonMangoldt q / Real.log ((n * q : ℕ) : ℝ))
        else 0) := by
      rw [hterm q]
      exact MeasureTheory.integral_nonneg_of_ae hF_nonneg
    calc
      ‖if 1 < q then
          mangoldt_weight (n * q) *
            (ArithmeticFunction.vonMangoldt q / Real.log ((n * q : ℕ) : ℝ))
        else 0‖ =
          (if 1 < q then
            mangoldt_weight (n * q) *
              (ArithmeticFunction.vonMangoldt q / Real.log ((n * q : ℕ) : ℝ))
          else 0) := by
        rw [Real.norm_of_nonneg hterm_nonneg]
      _ = ∫ u : ℝ in Set.Ioi (0 : ℝ), F q u := hterm q
      _ = ∫ u : ℝ in Set.Ioi (0 : ℝ), ‖F q u‖ := hnorm_integral.symm
  calc
    (∑' q : ℕ,
      if 1 < q then
        mangoldt_weight (n * q) *
          (ArithmeticFunction.vonMangoldt q / Real.log ((n * q : ℕ) : ℝ))
      else 0) = ∑' q : ℕ, ∫ u : ℝ in Set.Ioi (0 : ℝ), F q u := by
      apply tsum_congr
      intro q
      exact hterm q
    _ = ∫ u : ℝ in Set.Ioi (0 : ℝ), ∑' q : ℕ, F q u := by
      exact MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
    _ = ∫ u : ℝ in Set.Ioi (0 : ℝ),
        (1 / (n : ℝ)) *
          (Real.rpow (n : ℝ) (-u) *
            (1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re)) *
            mangoldt_dirichlet_series u) := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [MeasureTheory.ae_restrict_mem
        (μ := MeasureTheory.volume) (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))] with u hu
      have hu_pos : 0 < u := by simpa [Set.mem_Ioi] using hu
      simpa [F] using mangoldt_weight_incoming_integral_bridge_inner_tsum n hn u hu_pos
    _ = (1 / (n : ℝ)) *
        (∫ u : ℝ in Set.Ioi (0 : ℝ),
          Real.rpow (n : ℝ) (-u) *
            (1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re)) *
            mangoldt_dirichlet_series u) := by
      rw [MeasureTheory.integral_const_mul]

lemma mangoldt_weight_incoming_integral_bridge :
    ∀ n : ℕ, 1 ≤ n ->
      (∑' q : ℕ,
        if 1 < q then
          mangoldt_weight (n * q) *
            (ArithmeticFunction.vonMangoldt q / Real.log ((n * q : ℕ) : ℝ))
        else 0) =
        ∫ s : ℝ in Set.Ioi (1 : ℝ),
          deriv (fun t : ℝ => 1 / ((riemannZeta (t : ℂ)).re)) s /
            Real.rpow (n : ℝ) s := by
  intro n hn
  rw [mangoldt_weight_incoming_integral_bridge_lhs_laplace n hn,
    ← mangoldt_weight_incoming_integral_bridge_rhs_laplace n hn]

lemma reciprocal_zeta_tendsto_one_right :
    Filter.Tendsto
      (fun s : ℝ => 1 / ((riemannZeta (s : ℂ)).re))
      (nhdsWithin (1 : ℝ) (Set.Ioi (1 : ℝ))) (nhds (0 : ℝ)) := by
  rcases reciprocal_zeta_second_order_bound with ⟨δ, C, hδ_pos, hC_nonneg, hbound⟩
  have hδ_event :
      ∀ᶠ u in nhdsWithin (0 : ℝ) (Set.Ioi 0), u ≤ δ := by
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with u hu _
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
    exact le_of_lt (lt_of_le_of_lt (le_abs_self u) hu)
  have hshifted :
      Filter.Tendsto
        (fun u : ℝ => 1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0 : ℝ)) := by
    have hupper :
        ∀ᶠ u in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          |1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re)| ≤ u + C * u ^ 2 := by
      filter_upwards [self_mem_nhdsWithin, hδ_event] with u hu hule
      rw [Set.mem_Ioi] at hu
      have hlocal := hbound u hu hule
      calc
        |1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re)|
            = |(1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re) - u) + u| := by
              ring_nf
        _ ≤ |1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re) - u| + |u| :=
              abs_add_le _ _
        _ ≤ C * u ^ 2 + u := by
              exact add_le_add hlocal (le_of_eq (abs_of_pos hu))
        _ = u + C * u ^ 2 := by ring
    have hnonneg :
        ∀ᶠ u in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          0 ≤ |1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re)| := by
      filter_upwards with u
      exact abs_nonneg _
    have hu_tend :
        Filter.Tendsto (fun u : ℝ => u) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
          (nhds (0 : ℝ)) := by
      exact continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
    have hquad_tend :
        Filter.Tendsto (fun u : ℝ => C * u ^ 2)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0 : ℝ)) := by
      simpa using (hu_tend.pow 2).const_mul C
    have hrhs_tend :
        Filter.Tendsto (fun u : ℝ => u + C * u ^ 2)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0 : ℝ)) := by
      simpa using hu_tend.add hquad_tend
    have habs_tend :
        Filter.Tendsto
          (fun u : ℝ => |1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re)|)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0 : ℝ)) :=
      squeeze_zero' hnonneg hupper hrhs_tend
    exact (tendsto_zero_iff_abs_tendsto_zero
      (fun u : ℝ => 1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re))).mpr habs_tend
  have hsub :
      Filter.Tendsto (fun s : ℝ => s - 1)
        (nhdsWithin (1 : ℝ) (Set.Ioi (1 : ℝ)))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : ContinuousAt (fun s : ℝ => s - 1) 1 :=
        continuousAt_id.sub continuousAt_const
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rw [Set.mem_Ioi] at hs ⊢
      linarith
  have hcomp := hshifted.comp hsub
  refine Filter.Tendsto.congr' ?_ hcomp
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp

lemma reciprocal_zeta_tendsto_at_top :
    Filter.Tendsto
      (fun s : ℝ => 1 / ((riemannZeta (s : ℂ)).re))
      Filter.atTop (nhds (1 : ℝ)) := by
  have hsum : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹) ^ (2 : ℝ)) := by
    simpa [one_div, Nat.cast_add, Nat.cast_one] using
      (Real.summable_one_div_nat_add_rpow 1 2).2 (by norm_num : (1 : ℝ) < 2)
  have hterm : ∀ n : ℕ,
      Filter.Tendsto (fun s : ℝ => (((n + 1 : ℕ) : ℝ)⁻¹) ^ s)
        Filter.atTop (nhds (if n = 0 then (1 : ℝ) else 0)) := by
    intro n
    by_cases hn : n = 0
    · subst n
      simp
    · have hbase_pos : 0 < (((n + 1 : ℕ) : ℝ)⁻¹) := by
        positivity
      have hbase_gt : -1 < (((n + 1 : ℕ) : ℝ)⁻¹) := by
        linarith
      have hbase_lt : (((n + 1 : ℕ) : ℝ)⁻¹) < 1 := by
        have hn1 : (1 : ℕ) < n + 1 := Nat.succ_lt_succ (Nat.pos_of_ne_zero hn)
        have hnreal : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by
          exact_mod_cast hn1
        exact inv_lt_one_of_one_lt₀ hnreal
      simpa [hn] using
        tendsto_rpow_atTop_of_base_lt_one (((n + 1 : ℕ) : ℝ)⁻¹) hbase_gt hbase_lt
  have hbound :
      ∀ᶠ s : ℝ in Filter.atTop,
        ∀ n : ℕ, ‖(((n + 1 : ℕ) : ℝ)⁻¹) ^ s‖ ≤
          (((n + 1 : ℕ) : ℝ)⁻¹) ^ (2 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with s hs n
    have hbase_pos : 0 < (((n + 1 : ℕ) : ℝ)⁻¹) := by
      positivity
    have hbase_le : (((n + 1 : ℕ) : ℝ)⁻¹) ≤ 1 := by
      have hn_ge : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      exact inv_le_one_of_one_le₀ hn_ge
    have hpow : (((n + 1 : ℕ) : ℝ)⁻¹) ^ s ≤
        (((n + 1 : ℕ) : ℝ)⁻¹) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le hs
    have hnonneg : 0 ≤ (((n + 1 : ℕ) : ℝ)⁻¹) ^ s := by
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact hpow
  have htsum :
      Filter.Tendsto
        (fun s : ℝ => ∑' n : ℕ, (((n + 1 : ℕ) : ℝ)⁻¹) ^ s)
        Filter.atTop (nhds (∑' n : ℕ, if n = 0 then (1 : ℝ) else 0)) :=
    tendsto_tsum_of_dominated_convergence hsum hterm hbound
  have htsum_one :
      Filter.Tendsto
        (fun s : ℝ => ∑' n : ℕ, (((n + 1 : ℕ) : ℝ)⁻¹) ^ s)
        Filter.atTop (nhds (1 : ℝ)) := by
    simpa using htsum
  have hzeta_eventually :
      (fun s : ℝ => ∑' n : ℕ, (((n + 1 : ℕ) : ℝ)⁻¹) ^ s)
        =ᶠ[Filter.atTop] fun s : ℝ => (riemannZeta (s : ℂ)).re := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with s hs
    have hsC : 1 < ((s : ℂ).re) := by
      simpa using hs
    have hfC : Summable (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℂ) ^ (s : ℂ))) := by
      simpa using
        (summable_nat_add_iff (f := fun n : ℕ => 1 / ((n : ℂ) ^ (s : ℂ))) 1).2
          (Complex.summable_one_div_nat_cpow.mpr hsC)
    have hterm_eq :
        (fun n : ℕ => (1 / (((n + 1 : ℕ) : ℂ) ^ (s : ℂ))).re) =
          fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹) ^ s := by
      funext n
      have hbase_nonneg : 0 ≤ ((n + 1 : ℕ) : ℝ) := by
        positivity
      calc
        (1 / (((n + 1 : ℕ) : ℂ) ^ (s : ℂ))).re =
            (1 / (((((n + 1 : ℕ) : ℝ) : ℂ) ^ (s : ℂ)))).re := by
          simp
        _ = (1 / ((((n + 1 : ℕ) : ℝ) ^ s : ℝ) : ℂ)).re := by
          rw [← Complex.ofReal_cpow hbase_nonneg s]
        _ = 1 / (((n + 1 : ℕ) : ℝ) ^ s) := by
          simp
        _ = (1 / ((n + 1 : ℕ) : ℝ)) ^ s := by
          rw [Real.div_rpow zero_le_one hbase_nonneg s]
          simp
        _ = (((n + 1 : ℕ) : ℝ)⁻¹) ^ s := by
          simp [one_div]
    have hzeta_real :
        (riemannZeta (s : ℂ)).re =
          ∑' n : ℕ, (1 / (((n + 1 : ℕ) : ℂ) ^ (s : ℂ))).re := by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow (s := (s : ℂ)) hsC]
      simpa using Complex.re_tsum hfC
    rw [hzeta_real, hterm_eq]
  have hzeta_re :
      Filter.Tendsto (fun s : ℝ => (riemannZeta (s : ℂ)).re)
        Filter.atTop (nhds (1 : ℝ)) :=
    Filter.Tendsto.congr' hzeta_eventually htsum_one
  simpa [one_div] using hzeta_re.inv₀ (by norm_num : (1 : ℝ) ≠ 0)

lemma reciprocal_zeta_ibp_regularity :
    (∀ s : ℝ, s ∈ Set.Ioi (1 : ℝ) ->
      HasDerivAt
        (fun t : ℝ => 1 / ((riemannZeta (t : ℂ)).re))
        (deriv (fun t : ℝ => 1 / ((riemannZeta (t : ℂ)).re)) s) s) ∧
    MeasureTheory.IntegrableOn
      (fun s : ℝ => deriv (fun t : ℝ => 1 / ((riemannZeta (t : ℂ)).re)) s)
      (Set.Ioi (1 : ℝ)) ∧
    (∀ n : ℕ, 2 ≤ n ->
      (∀ s : ℝ, s ∈ Set.Ioi (1 : ℝ) ->
        HasDerivAt
          (fun t : ℝ => 1 / Real.rpow (n : ℝ) t)
          (-(Real.log (n : ℝ) / Real.rpow (n : ℝ) s)) s) ∧
      MeasureTheory.IntegrableOn
        (fun s : ℝ =>
          (1 / ((riemannZeta (s : ℂ)).re)) *
            (-(Real.log (n : ℝ) / Real.rpow (n : ℝ) s)))
        (Set.Ioi (1 : ℝ)) ∧
      MeasureTheory.IntegrableOn
        (fun s : ℝ =>
          deriv (fun t : ℝ => 1 / ((riemannZeta (t : ℂ)).re)) s *
            (1 / Real.rpow (n : ℝ) s))
        (Set.Ioi (1 : ℝ)) ∧
      Filter.Tendsto
        (fun s : ℝ =>
          (1 / ((riemannZeta (s : ℂ)).re)) * (1 / Real.rpow (n : ℝ) s))
        (nhdsWithin (1 : ℝ) (Set.Ioi (1 : ℝ))) (nhds (0 : ℝ)) ∧
      Filter.Tendsto
        (fun s : ℝ =>
          (1 / ((riemannZeta (s : ℂ)).re)) * (1 / Real.rpow (n : ℝ) s))
        Filter.atTop (nhds (0 : ℝ))) := by
  have hrec_int : MeasureTheory.IntegrableOn
      (fun s : ℝ => deriv (fun t : ℝ => 1 / ((riemannZeta (t : ℂ)).re)) s)
      (Set.Ioi (1 : ℝ)) := by
    rcases reciprocal_zeta_second_order_bound with ⟨δ, C₀, hδ_pos, hC₀_nonneg, hlocal⟩
    let K : ℝ := max C₀ (δ⁻¹ ^ 2 + δ⁻¹)
    have hK_nonneg : 0 ≤ K := le_trans hC₀_nonneg (le_max_left _ _)
    have hglobal : ∀ u : ℝ, 0 < u ->
        |1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re) - u| ≤ K * u ^ 2 := by
      intro u hu_pos
      by_cases hu_le_delta : u ≤ δ
      · exact le_trans (hlocal u hu_pos hu_le_delta) (by gcongr; exact le_max_left _ _)
      · have hdelta_lt_u : δ < u := lt_of_not_ge hu_le_delta
        have hdelta_le_u : δ ≤ u := le_of_lt hdelta_lt_u
        have hz_pos : 0 < (riemannZeta ((1 + u : ℝ) : ℂ)).re := by
          exact riemannZeta_re_pos_of_one_lt (by linarith : 1 < 1 + u)
        have hz_one_le : 1 ≤ (riemannZeta ((1 + u : ℝ) : ℂ)).re :=
          mangoldt_weight_integral_change_of_variables_one_le_zeta_re
            (by linarith : 1 < 1 + u)
        have hrec_nonneg : 0 ≤ 1 / (riemannZeta ((1 + u : ℝ) : ℂ)).re := by
          exact one_div_nonneg.mpr hz_pos.le
        have hrec_le_one : 1 / (riemannZeta ((1 + u : ℝ) : ℂ)).re ≤ 1 := by
          exact (div_le_one₀ hz_pos).2 hz_one_le
        have herr_linear : |1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re) - u| ≤ 1 + u := by
          calc
            |1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re) - u| ≤
                |1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re)| + |u| := by
                simpa [sub_eq_add_neg, abs_neg] using
                  abs_add_le (1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re)) (-u)
            _ = 1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re) + u := by
                rw [abs_of_nonneg hrec_nonneg, abs_of_pos hu_pos]
            _ ≤ 1 + u := by linarith
        have hinv_mul : 1 ≤ δ⁻¹ * u := by
          have hmul := mul_le_mul_of_nonneg_left hdelta_le_u (le_of_lt (inv_pos.mpr hδ_pos))
          rwa [inv_mul_cancel₀ hδ_pos.ne'] at hmul
        have h_one_quad : 1 ≤ δ⁻¹ ^ 2 * u ^ 2 := by
          nlinarith [sq_nonneg (δ⁻¹ * u), hinv_mul]
        have h_u_quad : u ≤ δ⁻¹ * u ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_right hinv_mul hu_pos.le
          nlinarith
        have htail_quad : 1 + u ≤ (δ⁻¹ ^ 2 + δ⁻¹) * u ^ 2 := by
          nlinarith
        exact le_trans herr_linear (le_trans htail_quad (by gcongr; exact le_max_right _ _))
    have hmds_nonneg : ∀ u : ℝ, 0 < u -> 0 ≤ mangoldt_dirichlet_series u := by
      intro u hu
      exact tsum_nonneg fun q =>
        div_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (Real.rpow_nonneg (Nat.cast_nonneg q) (1 + u))
    have hnear : MeasureTheory.IntegrableOn
        (fun s : ℝ => deriv (fun t : ℝ => 1 / ((riemannZeta (t : ℂ)).re)) s)
        (Set.Ioc (1 : ℝ) 2) := by
      refine MeasureTheory.IntegrableOn.of_bound (by simp)
        (aestronglyMeasurable_deriv
          (fun t : ℝ => 1 / ((riemannZeta (t : ℂ)).re))
          (MeasureTheory.volume.restrict (Set.Ioc (1 : ℝ) 2))) (1 + K) ?_
      filter_upwards
        [MeasureTheory.ae_restrict_mem
          (μ := MeasureTheory.volume)
          (measurableSet_Ioc : MeasurableSet (Set.Ioc (1 : ℝ) 2))] with s hs
      have hs1 : 1 < s := hs.1
      have hs2 : s ≤ 2 := hs.2
      let u : ℝ := s - 1
      have hu_pos : 0 < u := by dsimp [u]; linarith
      have hu_le_one : u ≤ 1 := by dsimp [u]; linarith
      have hone : (1 + u : ℝ) = s := by dsimp [u]; ring
      have hderiv_eq := mangoldt_weight_incoming_integral_bridge_deriv_identity s hs1
      have hmds_ge : 0 ≤ mangoldt_dirichlet_series (s - 1) :=
        hmds_nonneg (s - 1) (by linarith)
      have hmds_le : mangoldt_dirichlet_series (s - 1) ≤ 1 / (s - 1) :=
        von_mangoldt_dirichlet_series_upper_bound (s - 1) (by linarith)
      have hz_pos : 0 < (riemannZeta (s : ℂ)).re := riemannZeta_re_pos_of_one_lt hs1
      have hrec_nonneg : 0 ≤ 1 / (riemannZeta (s : ℂ)).re := one_div_nonneg.mpr hz_pos.le
      have hrec_le : 1 / (riemannZeta (s : ℂ)).re ≤ u + K * u ^ 2 := by
        have hloc := hglobal u hu_pos
        have hle :
            1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re) - u ≤ K * u ^ 2 :=
          le_trans (le_abs_self _) hloc
        rw [hone] at hle
        linarith
      have hrhs_nonneg : 0 ≤ u + K * u ^ 2 := by positivity
      have hprod_nonneg : 0 ≤
          (1 / (riemannZeta (s : ℂ)).re) * mangoldt_dirichlet_series (s - 1) :=
        mul_nonneg hrec_nonneg hmds_ge
      rw [hderiv_eq, Real.norm_eq_abs, abs_of_nonneg hprod_nonneg]
      calc
        (1 / (riemannZeta (s : ℂ)).re) * mangoldt_dirichlet_series (s - 1) ≤
            (u + K * u ^ 2) * (1 / u) := by
          simpa [u] using mul_le_mul hrec_le hmds_le hmds_ge hrhs_nonneg
        _ = 1 + K * u := by
          field_simp [hu_pos.ne']
        _ ≤ 1 + K := by
          nlinarith [mul_le_mul_of_nonneg_left hu_le_one hK_nonneg]
    have htail : MeasureTheory.IntegrableOn
        (fun s : ℝ => deriv (fun t : ℝ => 1 / ((riemannZeta (t : ℂ)).re)) s)
        (Set.Ioi (2 : ℝ)) := by
      have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
      have hrate : -(Real.log (2 : ℝ) / 2) < 0 := by linarith
      have hexp : MeasureTheory.IntegrableOn
          (fun s : ℝ => Real.exp ((-(Real.log (2 : ℝ) / 2)) * s))
          (Set.Ioi (2 : ℝ)) := integrableOn_exp_mul_Ioi hrate 2
      have hbound_int : MeasureTheory.IntegrableOn
          (fun s : ℝ => Real.exp (Real.log (2 : ℝ) / 2) *
            Real.exp ((-(Real.log (2 : ℝ) / 2)) * s))
          (Set.Ioi (2 : ℝ)) := hexp.const_mul (Real.exp (Real.log (2 : ℝ) / 2))
      refine hbound_int.mono'
        (aestronglyMeasurable_deriv
          (fun t : ℝ => 1 / ((riemannZeta (t : ℂ)).re))
          (MeasureTheory.volume.restrict (Set.Ioi (2 : ℝ)))) ?_
      filter_upwards [MeasureTheory.ae_restrict_mem
        (μ := MeasureTheory.volume) (measurableSet_Ioi : MeasurableSet (Set.Ioi (2 : ℝ)))] with s hs
      have hs2 : 2 < s := by simpa [Set.mem_Ioi] using hs
      have hs1 : 1 < s := by linarith
      let u : ℝ := s - 1
      have hu_pos : 0 < u := by dsimp [u]; linarith
      have hu_ge_one : 1 ≤ u := by dsimp [u]; linarith
      have hderiv_eq := mangoldt_weight_incoming_integral_bridge_deriv_identity s hs1
      have hz_pos : 0 < (riemannZeta (s : ℂ)).re := riemannZeta_re_pos_of_one_lt hs1
      have hz_one_le : 1 ≤ (riemannZeta (s : ℂ)).re :=
        mangoldt_weight_integral_change_of_variables_one_le_zeta_re hs1
      have hrec_nonneg : 0 ≤ 1 / (riemannZeta (s : ℂ)).re := one_div_nonneg.mpr hz_pos.le
      have hrec_le_one : 1 / (riemannZeta (s : ℂ)).re ≤ 1 :=
        (div_le_one₀ hz_pos).2 hz_one_le
      have hmds_ge : 0 ≤ mangoldt_dirichlet_series (s - 1) :=
        hmds_nonneg (s - 1) (by linarith)
      have hmds_le_geom : mangoldt_dirichlet_series u ≤
          Real.log (2 : ℝ) / (Real.rpow (2 : ℝ) u - 1) := by
        have hseries :
            mangoldt_dirichlet_series u =
              ((- deriv riemannZeta ((1 + u : ℝ) : ℂ) /
                riemannZeta ((1 + u : ℝ) : ℂ)).re) := by
          simpa using congrArg Complex.re
            (mangoldt_dirichlet_series_eq_zeta_log_derivative u hu_pos)
        calc
          mangoldt_dirichlet_series u =
              ((- deriv riemannZeta ((1 + u : ℝ) : ℂ) /
                riemannZeta ((1 + u : ℝ) : ℂ)).re) := hseries
          _ ≤ Real.log (2 : ℝ) / (Real.rpow (2 : ℝ) u - 1) :=
              zeta_log_derivative_geometric_bound u hu_pos
      have hpow_gt_one : 1 < Real.rpow (2 : ℝ) u := by
        exact (Real.one_lt_rpow_iff (by norm_num : 0 ≤ (2 : ℝ))).2
          (Or.inl ⟨by norm_num, hu_pos⟩)
      have hden_pos : 0 < Real.rpow (2 : ℝ) u - 1 := by linarith
      have hgeom_nonneg : 0 ≤ Real.log (2 : ℝ) / (Real.rpow (2 : ℝ) u - 1) :=
        div_nonneg hlog2_pos.le hden_pos.le
      have hgeom_le_mul :
          Real.log (2 : ℝ) / (Real.rpow (2 : ℝ) u - 1) ≤
            u * (Real.log (2 : ℝ) / (Real.rpow (2 : ℝ) u - 1)) := by
        nlinarith [mul_le_mul_of_nonneg_right hu_ge_one hgeom_nonneg]
      have hgeom_le_exp :
          Real.log (2 : ℝ) / (Real.rpow (2 : ℝ) u - 1) ≤
            Real.exp (Real.log (2 : ℝ) / 2) *
              Real.exp ((-(Real.log (2 : ℝ) / 2)) * s) := by
        calc
          Real.log (2 : ℝ) / (Real.rpow (2 : ℝ) u - 1) ≤
              u * (Real.log (2 : ℝ) / (Real.rpow (2 : ℝ) u - 1)) := hgeom_le_mul
          _ ≤ Real.rpow (2 : ℝ) (-(u / 2)) := by
            simpa [mul_div_assoc] using two_power_kernel_midpoint_bound_local u hu_pos
          _ = Real.exp (Real.log (2 : ℝ) / 2) *
              Real.exp ((-(Real.log (2 : ℝ) / 2)) * s) := by
            dsimp [u]
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
            rw [← Real.exp_add]
            congr 1
            ring
      have hprod_nonneg : 0 ≤
          (1 / (riemannZeta (s : ℂ)).re) * mangoldt_dirichlet_series (s - 1) :=
        mul_nonneg hrec_nonneg hmds_ge
      rw [hderiv_eq, Real.norm_eq_abs, abs_of_nonneg hprod_nonneg]
      calc
        (1 / (riemannZeta (s : ℂ)).re) * mangoldt_dirichlet_series (s - 1) ≤
            Real.log (2 : ℝ) / (Real.rpow (2 : ℝ) u - 1) := by
          calc
            (1 / (riemannZeta (s : ℂ)).re) * mangoldt_dirichlet_series (s - 1) ≤
                1 * (Real.log (2 : ℝ) / (Real.rpow (2 : ℝ) u - 1)) := by
              exact mul_le_mul hrec_le_one (by simpa [u] using hmds_le_geom) hmds_ge zero_le_one
            _ = Real.log (2 : ℝ) / (Real.rpow (2 : ℝ) u - 1) := by ring
        _ ≤ Real.exp (Real.log (2 : ℝ) / 2) *
            Real.exp ((-(Real.log (2 : ℝ) / 2)) * s) := hgeom_le_exp
    have hcover : Set.Ioi (1 : ℝ) = Set.Ioc (1 : ℝ) 2 ∪ Set.Ioi (2 : ℝ) := by
      ext s
      constructor
      · intro hs
        by_cases hs2 : s ≤ 2
        · exact Or.inl ⟨hs, hs2⟩
        · exact Or.inr (lt_of_not_ge hs2)
      · rintro (⟨hs, _⟩ | hs)
        · exact hs
        · have hs' : 2 < s := by simpa [Set.mem_Ioi] using hs
          exact (by simpa [Set.mem_Ioi] using (by linarith : (1 : ℝ) < s))
    rw [hcover]
    exact hnear.union htail
  refine ⟨?hrec_deriv, hrec_int, ?hkernels⟩
  · intro s hs
    have hs' : 1 < s := by simpa [Set.mem_Ioi] using hs
    have hz_pos : 0 < (riemannZeta (s : ℂ)).re := riemannZeta_re_pos_of_one_lt hs'
    have hz_diff : DifferentiableAt ℂ riemannZeta (s : ℂ) :=
      differentiableAt_riemannZeta (by
        norm_num [Complex.ext_iff]
        linarith)
    have hbase_has : HasDerivAt
        (fun t : ℝ => (riemannZeta (t : ℂ)).re)
        (deriv riemannZeta (s : ℂ)).re s := by
      exact hz_diff.hasDerivAt.real_of_complex
    have hhas : HasDerivAt
        (fun t : ℝ => 1 / ((riemannZeta (t : ℂ)).re))
        (-(deriv riemannZeta (s : ℂ)).re / ((riemannZeta (s : ℂ)).re) ^ 2) s := by
      have hfun :
          (fun t : ℝ => 1 / ((riemannZeta (t : ℂ)).re)) =
            fun t : ℝ => ((riemannZeta (t : ℂ)).re)⁻¹ := by
        funext t
        rw [one_div]
      rw [hfun]
      exact hbase_has.inv hz_pos.ne'
    exact hhas.differentiableAt.hasDerivAt
  · intro n hn
    have hn_pos_nat : 0 < n := lt_of_lt_of_le (by norm_num : 0 < 2) hn
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn_pos_nat
    have hlog_pos : 0 < Real.log (n : ℝ) := by
      exact Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)
    refine ⟨?hker_deriv, ?huv_int, ?hduv_int, ?hlim_one, ?hlim_top⟩
    · intro s hs
      have hbase_pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
      have hder : HasDerivAt
          (fun t : ℝ => ((n : ℝ)⁻¹) ^ t)
          (Real.log ((n : ℝ)⁻¹) * 1 * ((n : ℝ)⁻¹) ^ s) s := by
        simpa using (hasDerivAt_id s).const_rpow hbase_pos
      have hfun : (fun t : ℝ => 1 / Real.rpow (n : ℝ) t) =
          (fun t : ℝ => ((n : ℝ)⁻¹) ^ t) := by
        funext t
        simpa [one_div] using (Real.inv_rpow hn_pos.le t).symm
      rw [hfun]
      convert hder using 1
      rw [Real.log_inv]
      rw [Real.inv_rpow hn_pos.le]
      simp [div_eq_mul_inv]
    · have hbase_int : MeasureTheory.IntegrableOn
          (fun s : ℝ => Real.log (n : ℝ) / Real.rpow (n : ℝ) s)
          (Set.Ioi (1 : ℝ)) := by
        have hrate : -Real.log (n : ℝ) < 0 := by linarith
        have hexp : MeasureTheory.IntegrableOn
            (fun s : ℝ => Real.exp ((-Real.log (n : ℝ)) * s))
            (Set.Ioi (1 : ℝ)) := integrableOn_exp_mul_Ioi hrate 1
        have hscaled := hexp.const_mul (Real.log (n : ℝ))
        have hfun : (fun s : ℝ => Real.log (n : ℝ) / Real.rpow (n : ℝ) s) =
            fun s : ℝ => Real.log (n : ℝ) * Real.exp ((-Real.log (n : ℝ)) * s) := by
          funext s
          change Real.log (n : ℝ) / ((n : ℝ) ^ s) =
            Real.log (n : ℝ) * Real.exp ((-Real.log (n : ℝ)) * s)
          rw [Real.rpow_def_of_pos hn_pos]
          field_simp [(Real.exp_pos (Real.log (n : ℝ) * s)).ne']
          rw [← Real.exp_add]
          ring_nf
          simp
        rw [hfun]
        exact hscaled
      have hz_cont : ContinuousOn
          (fun s : ℝ => (riemannZeta (s : ℂ)).re) (Set.Ioi (1 : ℝ)) := by
        intro s hs
        have hs' : 1 < s := by simpa [Set.mem_Ioi] using hs
        have hz_diff : DifferentiableAt ℂ riemannZeta (s : ℂ) :=
          differentiableAt_riemannZeta (by
            norm_num [Complex.ext_iff]
            linarith)
        exact (Complex.continuous_re.continuousAt.comp
          (hz_diff.continuousAt.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
      have hrec_cont : ContinuousOn
          (fun s : ℝ => 1 / ((riemannZeta (s : ℂ)).re)) (Set.Ioi (1 : ℝ)) := by
        exact continuousOn_const.div₀ hz_cont (by
          intro s hs
          exact (riemannZeta_re_pos_of_one_lt (by simpa [Set.mem_Ioi] using hs)).ne')
      have hpow_cont : Continuous (fun s : ℝ => Real.rpow (n : ℝ) s) :=
        Real.continuous_const_rpow hn_pos.ne'
      have hfactor_cont : Continuous (fun s : ℝ => -(Real.log (n : ℝ) / Real.rpow (n : ℝ) s)) := by
        exact (continuous_const.div hpow_cont (fun s => (Real.rpow_pos_of_pos hn_pos s).ne')).neg
      have htarget_meas : MeasureTheory.AEStronglyMeasurable
          (fun s : ℝ =>
            (1 / ((riemannZeta (s : ℂ)).re)) *
              (-(Real.log (n : ℝ) / Real.rpow (n : ℝ) s)))
          (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
        exact (hrec_cont.mul hfactor_cont.continuousOn).aestronglyMeasurable measurableSet_Ioi
      refine hbase_int.mono' htarget_meas ?_
      filter_upwards [MeasureTheory.ae_restrict_mem
        (μ := MeasureTheory.volume) (measurableSet_Ioi : MeasurableSet (Set.Ioi (1 : ℝ)))] with s hs
      have hs' : 1 < s := by simpa [Set.mem_Ioi] using hs
      have hz_pos : 0 < (riemannZeta (s : ℂ)).re := riemannZeta_re_pos_of_one_lt hs'
      have hz_one_le : 1 ≤ (riemannZeta (s : ℂ)).re :=
        mangoldt_weight_integral_change_of_variables_one_le_zeta_re hs'
      have hrec_nonneg : 0 ≤ 1 / (riemannZeta (s : ℂ)).re := one_div_nonneg.mpr hz_pos.le
      have hrec_le_one : 1 / (riemannZeta (s : ℂ)).re ≤ 1 :=
        (div_le_one₀ hz_pos).2 hz_one_le
      have hpow_pos : 0 < Real.rpow (n : ℝ) s := Real.rpow_pos_of_pos hn_pos s
      have hbase_nonneg : 0 ≤ Real.log (n : ℝ) / Real.rpow (n : ℝ) s :=
        div_nonneg hlog_pos.le hpow_pos.le
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hrec_nonneg,
        abs_of_nonneg hbase_nonneg]
      exact mul_le_of_le_one_left hbase_nonneg hrec_le_one
    · have hderiv_int : MeasureTheory.Integrable
          (fun s : ℝ => deriv (fun t : ℝ => 1 / ((riemannZeta (t : ℂ)).re)) s)
          (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := hrec_int
      have hkernel_meas : MeasureTheory.AEStronglyMeasurable
          (fun s : ℝ => 1 / Real.rpow (n : ℝ) s)
          (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
        have hcont_pow : Continuous (fun s : ℝ => Real.rpow (n : ℝ) s) :=
          Real.continuous_const_rpow hn_pos.ne'
        have hcont : Continuous (fun s : ℝ => 1 / Real.rpow (n : ℝ) s) := by
          exact continuous_const.div hcont_pow (fun s => (Real.rpow_pos_of_pos hn_pos s).ne')
        exact hcont.aestronglyMeasurable
      have hkernel_bound : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ)),
          ‖1 / Real.rpow (n : ℝ) s‖ ≤ (1 : ℝ) := by
        filter_upwards
          [MeasureTheory.ae_restrict_mem
            (μ := MeasureTheory.volume)
            (measurableSet_Ioi : MeasurableSet (Set.Ioi (1 : ℝ)))] with s hs
        have hs' : 1 < s := by simpa [Set.mem_Ioi] using hs
        have hpow_ge_one : 1 ≤ Real.rpow (n : ℝ) s := by
          have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          have hn_gt_one : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
          exact ((Real.one_lt_rpow_iff hn_pos.le).2 (Or.inl ⟨hn_gt_one, by linarith⟩)).le
        have hpow_pos : 0 < Real.rpow (n : ℝ) s := Real.rpow_pos_of_pos hn_pos s
        rw [Real.norm_eq_abs, abs_of_nonneg (one_div_nonneg.mpr hpow_pos.le)]
        exact (div_le_one₀ hpow_pos).2 hpow_ge_one
      exact hderiv_int.mul_bdd hkernel_meas hkernel_bound
    · have hf := reciprocal_zeta_tendsto_one_right
      have hkernel : Filter.Tendsto
          (fun s : ℝ => 1 / Real.rpow (n : ℝ) s)
          (nhdsWithin (1 : ℝ) (Set.Ioi (1 : ℝ)))
          (nhds (1 / Real.rpow (n : ℝ) (1 : ℝ))) := by
        have hcont : ContinuousAt (fun s : ℝ => 1 / Real.rpow (n : ℝ) s) 1 := by
          have hcont_pow : ContinuousAt (fun s : ℝ => Real.rpow (n : ℝ) s) 1 :=
            Real.continuousAt_const_rpow hn_pos.ne'
          exact continuousAt_const.div hcont_pow (Real.rpow_pos_of_pos hn_pos (1 : ℝ)).ne'
        exact hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hmul := hf.mul hkernel
      have hzero : (0 : ℝ) * (1 / Real.rpow (n : ℝ) (1 : ℝ)) = 0 := by ring
      simpa [hzero] using hmul
    · have hf := reciprocal_zeta_tendsto_at_top
      have hbase_pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
      have hbase_gt : -1 < (n : ℝ)⁻¹ := by linarith [hbase_pos]
      have hbase_lt : (n : ℝ)⁻¹ < 1 := by
        have hn_gt_one : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
        exact inv_lt_one_of_one_lt₀ hn_gt_one
      have hkernel' : Filter.Tendsto (fun s : ℝ => ((n : ℝ)⁻¹) ^ s)
          Filter.atTop (nhds (0 : ℝ)) :=
        tendsto_rpow_atTop_of_base_lt_one ((n : ℝ)⁻¹) hbase_gt hbase_lt
      have hkernel : Filter.Tendsto
          (fun s : ℝ => 1 / Real.rpow (n : ℝ) s)
          Filter.atTop (nhds (0 : ℝ)) := by
        simpa [one_div, Real.inv_rpow hn_pos.le] using hkernel'
      have hmul := hf.mul hkernel
      simpa using hmul

lemma reciprocal_zeta_derivative_integral_one :
    (∫ s : ℝ in Set.Ioi (1 : ℝ),
      deriv (fun t : ℝ => 1 / ((riemannZeta (t : ℂ)).re)) s) = 1 := by
  let f : ℝ → ℝ := fun s : ℝ => 1 / ((riemannZeta (s : ℂ)).re)
  let f' : ℝ → ℝ := fun s : ℝ => deriv f s
  rcases reciprocal_zeta_ibp_regularity with ⟨hderiv, hint, _⟩
  have hf_deriv : ∀ s : ℝ, s ∈ Set.Ioi (1 : ℝ) -> HasDerivAt f (f' s) s := by
    intro s hs
    simpa [f, f'] using hderiv s hs
  have hconst_deriv : ∀ s : ℝ, s ∈ Set.Ioi (1 : ℝ) ->
      HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 s := by
    intro s _
    exact hasDerivAt_const s (1 : ℝ)
  have hint_prod : MeasureTheory.IntegrableOn
      (f' * (fun _ : ℝ => (1 : ℝ)) + f * (fun _ : ℝ => (0 : ℝ)))
      (Set.Ioi (1 : ℝ)) := by
    refine hint.congr_fun ?_ measurableSet_Ioi
    intro s hs
    simp [Pi.mul_apply, Pi.add_apply, f, f']
  have hzero_f : Filter.Tendsto f
      (nhdsWithin (1 : ℝ) (Set.Ioi (1 : ℝ))) (nhds (0 : ℝ)) := by
    simpa [f] using reciprocal_zeta_tendsto_one_right
  have hzero : Filter.Tendsto (f * (fun _ : ℝ => (1 : ℝ)))
      (nhdsWithin (1 : ℝ) (Set.Ioi (1 : ℝ))) (nhds (0 : ℝ)) := by
    have hzero_lam : Filter.Tendsto (fun s : ℝ => f s * (1 : ℝ))
        (nhdsWithin (1 : ℝ) (Set.Ioi (1 : ℝ))) (nhds (0 : ℝ)) := by
      simpa using
        hzero_f.mul
          (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => (1 : ℝ))
            (nhdsWithin (1 : ℝ) (Set.Ioi (1 : ℝ))) (nhds (1 : ℝ)))
    exact Filter.Tendsto.congr' (by filter_upwards with s; simp [Pi.mul_apply]) hzero_lam
  have hinfty_f : Filter.Tendsto f Filter.atTop (nhds (1 : ℝ)) := by
    simpa [f] using reciprocal_zeta_tendsto_at_top
  have hinfty : Filter.Tendsto (f * (fun _ : ℝ => (1 : ℝ)))
      Filter.atTop (nhds (1 : ℝ)) := by
    have hinfty_lam : Filter.Tendsto (fun s : ℝ => f s * (1 : ℝ))
        Filter.atTop (nhds (1 : ℝ)) := by
      simpa using
        hinfty_f.mul
          (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => (1 : ℝ))
            Filter.atTop (nhds (1 : ℝ)))
    exact Filter.Tendsto.congr' (by filter_upwards with s; simp [Pi.mul_apply]) hinfty_lam
  have hftc := MeasureTheory.integral_Ioi_deriv_mul_eq_sub
    (a := (1 : ℝ)) (u := f) (u' := f') (v := fun _ : ℝ => (1 : ℝ))
    (v' := fun _ : ℝ => (0 : ℝ)) (a' := (0 : ℝ)) (b' := (1 : ℝ))
    hf_deriv hconst_deriv hint_prod hzero hinfty
  simpa [f, f'] using hftc

lemma mangoldt_weight_reciprocal_zeta_integration_by_parts
    (n : ℕ) (hn : 2 ≤ n) :
    (∫ s : ℝ in Set.Ioi (1 : ℝ),
        deriv (fun t : ℝ => 1 / ((riemannZeta (t : ℂ)).re)) s /
          Real.rpow (n : ℝ) s) =
      ∫ s : ℝ in Set.Ioi (1 : ℝ),
        Real.log (n : ℝ) /
          (((riemannZeta (s : ℂ)).re) * Real.rpow (n : ℝ) s) := by
  rcases reciprocal_zeta_ibp_regularity with ⟨hu_deriv, _, hreg⟩
  rcases hreg n hn with ⟨hv_deriv, huvDeriv_int, huDerivv_int, hzero_one, hzero_top⟩
  let u : ℝ → ℝ := fun s => 1 / ((riemannZeta (s : ℂ)).re)
  let v : ℝ → ℝ := fun s => 1 / Real.rpow (n : ℝ) s
  let uDeriv : ℝ → ℝ := fun s => deriv (fun t : ℝ => 1 / ((riemannZeta (t : ℂ)).re)) s
  let vDeriv : ℝ → ℝ := fun s => -(Real.log (n : ℝ) / Real.rpow (n : ℝ) s)
  have huDerivv_int' : MeasureTheory.IntegrableOn (fun s : ℝ => uDeriv s * v s)
      (Set.Ioi (1 : ℝ)) := by
    simpa [uDeriv, v] using huDerivv_int
  have huvDeriv_int' : MeasureTheory.IntegrableOn (fun s : ℝ => u s * vDeriv s)
      (Set.Ioi (1 : ℝ)) := by
    simpa [u, vDeriv] using huvDeriv_int
  have hsum_int : MeasureTheory.IntegrableOn (uDeriv * v + u * vDeriv)
      (Set.Ioi (1 : ℝ)) := by
    change MeasureTheory.IntegrableOn
      ((fun s : ℝ => uDeriv s * v s) + fun s : ℝ => u s * vDeriv s)
      (Set.Ioi (1 : ℝ))
    exact huDerivv_int'.add huvDeriv_int'
  have hibp :
      (∫ s : ℝ in Set.Ioi (1 : ℝ), uDeriv s * v s + u s * vDeriv s) = 0 := by
    have h := MeasureTheory.integral_Ioi_deriv_mul_eq_sub
      (a := (1 : ℝ)) (u := u) (u' := uDeriv) (v := v) (v' := vDeriv)
      (a' := (0 : ℝ)) (b' := (0 : ℝ))
      (hu := by
        intro s hs
        simpa [u, uDeriv] using hu_deriv s hs)
      (hv := by
        intro s hs
        simpa [v, vDeriv] using hv_deriv s hs)
      hsum_int
      (by
        change Filter.Tendsto (fun s : ℝ =>
          (1 / ((riemannZeta (s : ℂ)).re)) * (1 / Real.rpow (n : ℝ) s))
          (nhdsWithin (1 : ℝ) (Set.Ioi (1 : ℝ))) (nhds 0)
        simpa using hzero_one)
      (by
        change Filter.Tendsto (fun s : ℝ =>
          (1 / ((riemannZeta (s : ℂ)).re)) * (1 / Real.rpow (n : ℝ) s))
          Filter.atTop (nhds 0)
        simpa using hzero_top)
    simpa using h
  have hsum :
      (∫ s : ℝ in Set.Ioi (1 : ℝ), uDeriv s * v s) +
        (∫ s : ℝ in Set.Ioi (1 : ℝ), u s * vDeriv s) = 0 := by
    have hadd := MeasureTheory.integral_add
      (μ := MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ)))
      huDerivv_int' huvDeriv_int'
    rw [← hadd]
    exact hibp
  have hright :
      (∫ s : ℝ in Set.Ioi (1 : ℝ),
        Real.log (n : ℝ) /
          (((riemannZeta (s : ℂ)).re) * Real.rpow (n : ℝ) s)) =
        - (∫ s : ℝ in Set.Ioi (1 : ℝ), u s * vDeriv s) := by
    rw [← MeasureTheory.integral_neg]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro s _hs
    dsimp [u, vDeriv]
    ring_nf
  have hmain :
      (∫ s : ℝ in Set.Ioi (1 : ℝ), uDeriv s * v s) =
        ∫ s : ℝ in Set.Ioi (1 : ℝ),
          Real.log (n : ℝ) /
            (((riemannZeta (s : ℂ)).re) * Real.rpow (n : ℝ) s) := by
    linarith
  calc
    (∫ s : ℝ in Set.Ioi (1 : ℝ),
        deriv (fun t : ℝ => 1 / ((riemannZeta (t : ℂ)).re)) s /
          Real.rpow (n : ℝ) s)
        = ∫ s : ℝ in Set.Ioi (1 : ℝ), uDeriv s * v s := by
          apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
          intro s _hs
          simp [uDeriv, v, div_eq_mul_inv]
    _ = ∫ s : ℝ in Set.Ioi (1 : ℝ),
          Real.log (n : ℝ) /
            (((riemannZeta (s : ℂ)).re) * Real.rpow (n : ℝ) s) := hmain

lemma mangoldt_weight_reciprocal_zeta_endpoint_evaluation :
    ∀ n : ℕ, 1 ≤ n ->
      (∫ s : ℝ in Set.Ioi (1 : ℝ),
        deriv (fun t : ℝ => 1 / ((riemannZeta (t : ℂ)).re)) s /
          Real.rpow (n : ℝ) s) = mangoldt_weight n := by
  intro n hn
  by_cases h1 : n = 1
  · subst n
    simpa [mangoldt_weight] using reciprocal_zeta_derivative_integral_one
  · have hn2 : 2 ≤ n := by omega
    simpa [mangoldt_weight, h1] using
      mangoldt_weight_reciprocal_zeta_integration_by_parts n hn2

lemma mangoldt_weight_von_mangoldt_invariant_recurrence :
    ∀ n : ℕ, 1 ≤ n ->
      (∑' q : ℕ,
        if 1 < q then
          mangoldt_weight (n * q) *
            (ArithmeticFunction.vonMangoldt q / Real.log ((n * q : ℕ) : ℝ))
        else 0) = mangoldt_weight n := by
  intro n hn
  rw [mangoldt_weight_incoming_integral_bridge n hn,
    mangoldt_weight_reciprocal_zeta_endpoint_evaluation n hn]

structure mangoldt_adjoint_kernel_package (P U : ℕ → ℕ → ℝ) : Prop where
  invariant : mangoldt_von_mangoldt_downward_kernel_invariant P
  nonneg : ∀ n m : ℕ, 0 ≤ U n m
  row : ∀ n : ℕ, 1 ≤ n -> (∑' m : ℕ, U n m) = 1
  diag_zero : ∀ n : ℕ, U n n = 0
  formula : ∀ n m : ℕ, 1 ≤ n -> 1 ≤ m -> m ≠ n ->
    U n m = mangoldt_weight m / mangoldt_weight n * P m n
  support : ∀ n m : ℕ, U n m ≠ 0 -> n < m ∧ n ∣ m

lemma mangoldt_weight_positive :
    ∀ n : ℕ, 1 ≤ n -> 0 < mangoldt_weight n := by
  intro n hn
  by_cases h1 : n = 1
  · subst n
    norm_num [mangoldt_weight]
  · have hn2 : 2 ≤ n := by omega
    let f : ℝ → ℝ := fun u => Real.log (n : ℝ) * Real.rpow (n : ℝ) (-u) *
      (1 / ((riemannZeta ((1 + u : ℝ) : ℂ)).re))
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hn2)
    have hlog_pos : 0 < Real.log (n : ℝ) := by
      exact Real.log_pos (by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn2) : (1 : ℝ) < n)
    have hf_int : MeasureTheory.IntegrableOn f (Set.Ioi (0 : ℝ)) := by
      simpa [f] using mangoldt_weight_integral_change_of_variables_zeta_kernel_integrable n hn2
    have hf_pos : ∀ u : ℝ, 0 < u -> 0 < f u := by
      intro u hu
      have hz_pos : 0 < (riemannZeta ((1 + u : ℝ) : ℂ)).re := by
        exact riemannZeta_re_pos_of_one_lt (by linarith : 1 < 1 + u)
      exact mul_pos (mul_pos hlog_pos (Real.rpow_pos_of_pos hn_pos (-u)))
        (one_div_pos.mpr hz_pos)
    have hf_nonneg_ae : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))] f := by
      filter_upwards [MeasureTheory.ae_restrict_mem
        (μ := MeasureTheory.volume) (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))] with u hu
      exact (hf_pos u (by simpa [Set.mem_Ioi] using hu)).le
    have hmeasure : 0 < MeasureTheory.volume (Function.support f ∩ Set.Ioi (0 : ℝ)) := by
      have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Function.support f ∩ Set.Ioi (0 : ℝ) := by
        intro u hu
        constructor
        · exact (hf_pos u hu.1).ne'
        · exact hu.1
      exact lt_of_lt_of_le
        ((MeasureTheory.Measure.measure_Ioo_pos (μ := MeasureTheory.volume)).2
          (by norm_num : (0 : ℝ) < 1))
        (MeasureTheory.measure_mono hsub)
    have hint_pos : 0 < ∫ u : ℝ in Set.Ioi (0 : ℝ), f u := by
      exact (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hf_nonneg_ae hf_int).2 hmeasure
    rw [mangoldt_weight_integral_change_of_variables_mangoldt_laplace n hn2]
    exact mul_pos (one_div_pos.mpr hn_pos) hint_pos

lemma mangoldt_von_mangoldt_downward_kernel_invariant_exists :
    ∃ P : ℕ → ℕ → ℝ, mangoldt_von_mangoldt_downward_kernel_invariant P := by
  classical
  let P : ℕ → ℕ → ℝ := fun n m =>
    if n = 1 then
      if m = 1 then 1 else 0
    else if m ∣ n ∧ m < n then
      ArithmeticFunction.vonMangoldt (n / m) / Real.log (n : ℝ)
    else 0
  have htransition : ∀ n q : ℕ, 2 ≤ n -> 1 < q -> q ∣ n ->
      P n (n / q) = ArithmeticFunction.vonMangoldt q / Real.log (n : ℝ) := by
    intro n q hn hq hqdiv
    have hn_ne_one : n ≠ 1 := by omega
    have hdiv : n / q ∣ n ∧ n / q < n := by
      constructor
      · exact Nat.div_dvd_of_dvd hqdiv
      · have hqpos : 0 < q := by omega
        rw [Nat.div_lt_iff_lt_mul hqpos]
        have hnpos : 0 < n := by omega
        simpa using Nat.mul_lt_mul_of_pos_left hq hnpos
    have hq_eq : n / (n / q) = q := by
      exact Nat.div_div_self hqdiv (by omega)
    simp [P, hn_ne_one, hdiv, hq_eq]
  have hincoming : ∀ n : ℕ, 1 ≤ n ->
      (∑' q : ℕ, if 1 < q then mangoldt_weight (n * q) * P (n * q) n else 0) =
        mangoldt_weight n := by
    intro n hn
    trans (∑' q : ℕ,
      if 1 < q then
        mangoldt_weight (n * q) *
          (ArithmeticFunction.vonMangoldt q / Real.log ((n * q : ℕ) : ℝ))
      else 0)
    · apply tsum_congr
      intro q
      by_cases hq : 1 < q
      · rw [if_pos hq, if_pos hq]
        have hnq_two : 2 ≤ n * q := by
          have hq_two : 2 ≤ q := by omega
          simpa using Nat.mul_le_mul hn hq_two
        have hq_dvd : q ∣ n * q := ⟨n, by rw [mul_comm]⟩
        have hdiv_eq : (n * q) / q = n := by
          rw [mul_comm]
          exact Nat.mul_div_right n (by omega : 0 < q)
        have hp : P (n * q) n =
            ArithmeticFunction.vonMangoldt q / Real.log ((n * q : ℕ) : ℝ) := by
          simpa [hdiv_eq] using htransition (n * q) q hnq_two hq hq_dvd
        rw [hp]
      · rw [if_neg hq, if_neg hq]
    · exact mangoldt_weight_von_mangoldt_invariant_recurrence n hn
  refine ⟨P, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, htransition, hincoming⟩
  · intro n m
    dsimp [P]
    split_ifs with hn hm hmdiv
    · positivity
    · positivity
    · have hn_gt_one : 1 < n := by omega
      have hlog_pos : 0 < Real.log (n : ℝ) := by
        exact Real.log_pos (by exact_mod_cast hn_gt_one : (1 : ℝ) < n)
      exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog_pos.le
    · positivity
  · intro n hnpos
    by_cases hn_one : n = 1
    · subst n
      calc
        (∑' m : ℕ, P 1 m) = ∑ m ∈ ({1} : Finset ℕ), P 1 m := by
          refine tsum_eq_sum (s := ({1} : Finset ℕ)) ?_
          intro m hm
          have hm_ne : m ≠ 1 := by simpa using hm
          simp [P, hm_ne]
        _ = 1 := by simp [P]
    · have hn_ne_zero : n ≠ 0 := by omega
      have hlog_pos : 0 < Real.log (n : ℝ) := by
        have hn_gt_one : 1 < n := by omega
        exact Real.log_pos (by exact_mod_cast hn_gt_one : (1 : ℝ) < n)
      have hdiv_compl :
          (∑ m ∈ n.divisors, ArithmeticFunction.vonMangoldt (n / m)) =
            ∑ q ∈ n.divisors, ArithmeticFunction.vonMangoldt q := by
        refine Finset.sum_bij' (fun m _ => n / m) (fun q _ => n / q) ?_ ?_ ?_ ?_ ?_
        · intro m hm
          have hmdvd : m ∣ n := (Nat.mem_divisors.mp hm).1
          exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hmdvd, hn_ne_zero⟩
        · intro q hq
          have hqdvd : q ∣ n := (Nat.mem_divisors.mp hq).1
          exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hqdvd, hn_ne_zero⟩
        · intro m hm
          have hmdvd : m ∣ n := (Nat.mem_divisors.mp hm).1
          exact Nat.div_div_self hmdvd hn_ne_zero
        · intro q hq
          have hqdvd : q ∣ n := (Nat.mem_divisors.mp hq).1
          exact Nat.div_div_self hqdvd hn_ne_zero
        · intro m hm
          rfl
      calc
        (∑' m : ℕ, P n m) = ∑ m ∈ n.divisors, P n m := by
          refine tsum_eq_sum (s := n.divisors) ?_
          intro m hm
          have hmcond_false : ¬(m ∣ n ∧ m < n) := by
            intro hcond
            exact hm (Nat.mem_divisors.mpr ⟨hcond.1, hn_ne_zero⟩)
          simp [P, hn_one, hmcond_false]
        _ = ∑ m ∈ n.divisors,
            ArithmeticFunction.vonMangoldt (n / m) / Real.log (n : ℝ) := by
          apply Finset.sum_congr rfl
          intro m hm
          have hmdvd : m ∣ n := (Nat.mem_divisors.mp hm).1
          have hm_le : m ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn_ne_zero) hmdvd
          by_cases hlt : m < n
          · have hmcond : m ∣ n ∧ m < n := ⟨hmdvd, hlt⟩
            simp [P, hn_one, hmcond]
          · have hm_eq : m = n := by omega
            subst m
            have hmcond_false : ¬(n ∣ n ∧ n < n) := by omega
            simp [P, hn_one, Nat.div_self (Nat.pos_of_ne_zero hn_ne_zero)]
        _ = (1 / Real.log (n : ℝ)) *
            (∑ m ∈ n.divisors, ArithmeticFunction.vonMangoldt (n / m)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro m hm
          ring
        _ = (1 / Real.log (n : ℝ)) * Real.log (n : ℝ) := by
          rw [hdiv_compl, von_mangoldt_divisor_sum n]
        _ = 1 := by
          field_simp [hlog_pos.ne']
  · simp [P]
  · intro m hm
    simp [P, hm]
  · intro n m hn hP
    have hn_ne_one : n ≠ 1 := by omega
    by_cases hmcond : m ∣ n ∧ m < n
    · exact hmcond
    · exfalso
      have hzero : P n m = 0 := by simp [P, hn_ne_one, hmcond]
      exact hP hzero

lemma mangoldt_adjoint_kernel_package_exists :
    ∃ (P : ℕ → ℕ → ℝ) (U : ℕ → ℕ → ℝ),
      mangoldt_adjoint_kernel_package P U := by
  classical
  rcases mangoldt_von_mangoldt_downward_kernel_invariant_exists with ⟨P, hPpkg⟩
  let U : ℕ → ℕ → ℝ := fun n m =>
    if 1 ≤ n ∧ 1 ≤ m ∧ m ≠ n then
      mangoldt_weight m / mangoldt_weight n * P m n
    else 0
  refine ⟨P, U, ?_⟩
  rcases hPpkg with
    ⟨hP_nonneg, hP_row, hP_one, hP_one_zero, hP_support, hP_rule, hP_incoming⟩
  have hPpkg' : mangoldt_von_mangoldt_downward_kernel_invariant P := by
    exact ⟨hP_nonneg, hP_row, hP_one, hP_one_zero, hP_support, hP_rule, hP_incoming⟩
  have hrow : ∀ n : ℕ, 1 ≤ n -> (∑' m : ℕ, U n m) = 1 := by
    intro n hn
    let F : ℕ → ℝ := fun m =>
      if 1 ≤ m ∧ m ≠ n then mangoldt_weight m / mangoldt_weight n * P m n else 0
    have hUF : ∀ m : ℕ, U n m = F m := by
      intro m
      by_cases hm : 1 ≤ m ∧ m ≠ n
      · have hcond : 1 ≤ n ∧ 1 ≤ m ∧ m ≠ n := ⟨hn, hm.1, hm.2⟩
        simp [U, F, hcond]
      · have hcond : ¬(1 ≤ n ∧ 1 ≤ m ∧ m ≠ n) := by
          intro h
          exact hm ⟨h.2.1, h.2.2⟩
        simp [U, F, hm]
    have hsupport : Function.support F ⊆ Set.range (fun q : ℕ => n * q) := by
      intro m hmF
      by_cases hmcond : 1 ≤ m ∧ m ≠ n
      · have hPmn : P m n ≠ 0 := by
          intro hp
          apply hmF
          simp [F, hmcond, hp]
        have hm_two : 2 ≤ m := by
          by_cases hm1 : m = 1
          · subst m
            have hpzero : P 1 n = 0 := hP_one_zero n (by
              intro hn1
              exact hmcond.2 hn1.symm)
            exact False.elim (hPmn hpzero)
          · omega
        have hsupp := hP_support m n hm_two hPmn
        exact ⟨m / n, Nat.mul_div_cancel' hsupp.1⟩
      · exfalso
        apply hmF
        simp [F, hmcond]
    have hinj : Function.Injective (fun q : ℕ => n * q) := by
      intro a b hab
      exact Nat.mul_left_cancel (by omega : 0 < n) hab
    have hreindex : (∑' q : ℕ, F (n * q)) = ∑' m : ℕ, F m := by
      exact Function.Injective.tsum_eq hinj hsupport
    calc
      (∑' m : ℕ, U n m) = ∑' m : ℕ, F m := by
        apply tsum_congr
        intro m
        exact hUF m
      _ = ∑' q : ℕ, F (n * q) := hreindex.symm
      _ = ∑' q : ℕ, (1 / mangoldt_weight n) *
          (if 1 < q then mangoldt_weight (n * q) * P (n * q) n else 0) := by
        apply tsum_congr
        intro q
        by_cases hq : 1 < q
        · rw [if_pos hq]
          have hnq_pos : 1 ≤ n * q := by
            have hn_pos : 0 < n := by omega
            have hq_pos : 0 < q := by omega
            exact Nat.succ_le_iff.mpr (Nat.mul_pos hn_pos hq_pos)
          have hnq_ne : n * q ≠ n := by
            intro hmul
            have hq_one : q = 1 := by
              exact Nat.mul_left_cancel (by omega : 0 < n) (by simpa using hmul)
            omega
          have hcond : 1 ≤ n * q ∧ n * q ≠ n := ⟨hnq_pos, hnq_ne⟩
          simp [F, hcond]
          ring
        · rw [if_neg hq]
          have hq_cases : q = 0 ∨ q = 1 := by omega
          rcases hq_cases with hq0 | hq1
          · subst q
            simp [F]
          · subst q
            simp [F]
      _ = (1 / mangoldt_weight n) *
          (∑' q : ℕ, if 1 < q then mangoldt_weight (n * q) * P (n * q) n else 0) := by
        rw [tsum_mul_left]
      _ = (1 / mangoldt_weight n) * mangoldt_weight n := by
        rw [hP_incoming n hn]
      _ = 1 := by
        field_simp [(mangoldt_weight_positive n hn).ne']
  refine ⟨hPpkg', ?_, hrow, ?_, ?_, ?_⟩
  · intro n m
    by_cases hcond : 1 ≤ n ∧ 1 ≤ m ∧ m ≠ n
    · dsimp [U]
      rw [if_pos hcond]
      exact mul_nonneg
        (div_nonneg (mangoldt_weight_positive m hcond.2.1).le
          (mangoldt_weight_positive n hcond.1).le)
        (hP_nonneg m n)
    · dsimp [U]
      rw [if_neg hcond]
  · intro n
    simp [U]
  · intro n m hn hm hne
    simp [U, hn, hm, hne]
  · intro n m hU
    by_cases hcond : 1 ≤ n ∧ 1 ≤ m ∧ m ≠ n
    · have hPmn : P m n ≠ 0 := by
        intro hp
        apply hU
        simp [U, hcond, hp]
      have hm_two : 2 ≤ m := by
        by_cases hm1 : m = 1
        · subst m
          have hpzero : P 1 n = 0 := hP_one_zero n (by
            intro hn1
            exact hcond.2.2 hn1.symm)
          exact False.elim (hPmn hpzero)
        · omega
      have hsupp := hP_support m n hm_two hPmn
      exact ⟨hsupp.2, hsupp.1⟩
    · exfalso
      apply hU
      simp [U, hcond]

abbrev mangoldt_adjoint_kernel_markov_law {Ω : Type} [MeasurableSpace Ω]
    (U : ℕ → ℕ → ℝ) (μ : MeasureTheory.Measure Ω) (path : Ω → ℕ → ℕ) : Prop :=
  ∀ k n m : ℕ,
    μ {ω : Ω | path ω k = n ∧ path ω (k + 1) = m} =
      ENNReal.ofReal (U n m) * μ {ω : Ω | path ω k = n}

structure mangoldt_adjoint_kernel_path_data {Ω : Type} [MeasurableSpace Ω]
    (U : ℕ → ℕ → ℝ) (μ : MeasureTheory.Measure Ω) (path : Ω → ℕ → ℕ) : Prop where
  mass : μ Set.univ = 1
  start : ∀ ω : Ω, path ω 0 = 1
  chain : ∀ ω : Ω, strictly_increasing_divisibility_chain (path ω)
  measurable : ∀ k : ℕ, Measurable fun ω : Ω => path ω k
  support : ∀ ω : Ω, ∀ k : ℕ, U (path ω k) (path ω (k + 1)) ≠ 0
  markov : mangoldt_adjoint_kernel_markov_law U μ path

lemma mangoldt_adjoint_kernel_path_data_exists :
    ∃ (P : ℕ → ℕ → ℝ) (U : ℕ → ℕ → ℝ) (Ω : Type) (mΩ : MeasurableSpace Ω)
      (μ : MeasureTheory.Measure Ω) (path : Ω → ℕ → ℕ),
        mangoldt_adjoint_kernel_package P U ∧
          @mangoldt_adjoint_kernel_path_data Ω mΩ U μ path := by
  classical
  rcases mangoldt_adjoint_kernel_package_exists with ⟨P, U, hpack⟩
  rcases hpack with ⟨hPpkg, hU_nonneg, hU_row, hU_diag, hU_formula, hU_support⟩
  let rowPMF : ℕ → PMF ℕ := fun n =>
    if hn : 1 ≤ n then
      ⟨fun m => ENNReal.ofReal (U n m), by
        have hsumm : Summable fun m : ℕ => U n m := by
          by_contra hns
          have hzero : (∑' m : ℕ, U n m) = 0 := tsum_eq_zero_of_not_summable hns
          have hone : (∑' m : ℕ, U n m) = 1 := hU_row n hn
          linarith
        have htsum : (∑' m : ℕ, ENNReal.ofReal (U n m)) = 1 := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => hU_nonneg n m) hsumm,
            hU_row n hn]
          norm_num
        exact (ENNReal.summable.hasSum_iff).2 htsum⟩
    else
      PMF.pure 1
  let K : ProbabilityTheory.Kernel ℕ ℕ :=
    ProbabilityTheory.Kernel.ofFunOfCountable fun n => (rowPMF n).toMeasure
  have hK_markov : ProbabilityTheory.IsMarkovKernel K := by
    refine ⟨?_⟩
    intro n
    change MeasureTheory.IsProbabilityMeasure ((rowPMF n).toMeasure)
    infer_instance
  have hK_singleton : ∀ n m : ℕ, 1 ≤ n -> K n ({m} : Set ℕ) = ENNReal.ofReal (U n m) := by
    intro n m hn
    change (rowPMF n).toMeasure ({m} : Set ℕ) = ENNReal.ofReal (U n m)
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    cases n with
    | zero => omega
    | succ n => rfl
  have hpack : mangoldt_adjoint_kernel_package P U :=
    ⟨hPpkg, hU_nonneg, hU_row, hU_diag, hU_formula, hU_support⟩
  haveI : ProbabilityTheory.IsMarkovKernel K := hK_markov
  let X : ℕ → Type := fun _ => ℕ
  let step : (n : ℕ) → ProbabilityTheory.Kernel ((i : Finset.Iic n) → X i) (X (n + 1)) := fun n =>
    ProbabilityTheory.Kernel.comap K (fun x => x ⟨n, by simp⟩) (by fun_prop)
  have hstep_markov : ∀ n : ℕ, ProbabilityTheory.IsMarkovKernel (step n) := by
    intro n
    dsimp [step]
    infer_instance
  haveI : ∀ n : ℕ, ProbabilityTheory.IsMarkovKernel (step n) := hstep_markov
  let μFull : MeasureTheory.Measure ((n : ℕ) → X n) :=
    ProbabilityTheory.Kernel.trajMeasure (MeasureTheory.Measure.dirac 1) step
  let pathFull : ((n : ℕ) → X n) → ℕ → ℕ := fun ω k => ω k
  have hfull_markov_pos : ∀ k n m : ℕ, 1 ≤ n ->
      μFull {ω : (n : ℕ) → X n | pathFull ω k = n ∧ pathFull ω (k + 1) = m} =
        ENNReal.ofReal (U n m) * μFull {ω : (n : ℕ) → X n | pathFull ω k = n} := by
    intro k n m hn
    let s : Set ((i : Finset.Iic k) → X i) := {x | x ⟨k, by simp⟩ = n}
    let t : Set (X (k + 1)) := {m}
    have hs : MeasurableSet s := by
      dsimp [s]
      measurability
    have ht : MeasurableSet t := by
      dsimp [t]
      measurability
    have hcomp :
        MeasureTheory.Measure.compProd (μFull.map (Preorder.frestrictLe (π := X) k)) (step k) =
          μFull.map (fun x : (n : ℕ) → X n =>
            (Preorder.frestrictLe (π := X) k x, x (k + 1))) := by
      simpa [μFull] using
        (ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
          (μ₀ := MeasureTheory.Measure.dirac 1) (κ := step) (a := k))
    have hpair := congrArg
      (fun μ : MeasureTheory.Measure (((i : Finset.Iic k) → X i) × X (k + 1)) =>
        μ (s ×ˢ t)) hcomp
    have hright :
        μFull.map (fun x : (n : ℕ) → X n =>
          (Preorder.frestrictLe (π := X) k x, x (k + 1))) (s ×ˢ t) =
          μFull {ω : (n : ℕ) → X n | pathFull ω k = n ∧ pathFull ω (k + 1) = m} := by
      rw [MeasureTheory.Measure.map_apply]
      · congr 1
      · fun_prop
      · exact hs.prod ht
    have hleft :
        MeasureTheory.Measure.compProd
          (μFull.map (Preorder.frestrictLe (π := X) k)) (step k) (s ×ˢ t) =
          ∫⁻ x in s, step k x t ∂(μFull.map (Preorder.frestrictLe (π := X) k)) := by
      rw [MeasureTheory.Measure.compProd_apply_prod hs ht]
    have hbase :
        μFull.map (Preorder.frestrictLe (π := X) k) s =
          μFull {ω : (n : ℕ) → X n | pathFull ω k = n} := by
      rw [MeasureTheory.Measure.map_apply]
      · simp [s, pathFull]
      · fun_prop
      · exact hs
    have hintegral :
        ∫⁻ x in s, step k x t ∂(μFull.map (Preorder.frestrictLe (π := X) k)) =
          ENNReal.ofReal (U n m) * μFull.map (Preorder.frestrictLe (π := X) k) s := by
      rw [MeasureTheory.setLIntegral_congr_fun hs]
      · rw [MeasureTheory.setLIntegral_const]
      · intro x hx
        have hx' : x ⟨k, by simp⟩ = n := by simpa [s] using hx
        calc
          step k x t = K (x ⟨k, by simp⟩) t := rfl
          _ = K n ({m} : Set ℕ) := by simp [t, hx']
          _ = ENNReal.ofReal (U n m) := hK_singleton n m hn
    calc
      μFull {ω : (n : ℕ) → X n | pathFull ω k = n ∧ pathFull ω (k + 1) = m}
          = μFull.map (fun x : (n : ℕ) → X n =>
              (Preorder.frestrictLe (π := X) k x, x (k + 1))) (s ×ˢ t) :=
            hright.symm
      _ = MeasureTheory.Measure.compProd
            (μFull.map (Preorder.frestrictLe (π := X) k)) (step k) (s ×ˢ t) :=
          hpair.symm
      _ = ∫⁻ x in s, step k x t ∂(μFull.map (Preorder.frestrictLe (π := X) k)) := hleft
      _ = ENNReal.ofReal (U n m) * μFull.map (Preorder.frestrictLe (π := X) k) s := hintegral
      _ = ENNReal.ofReal (U n m) * μFull {ω : (n : ℕ) → X n | pathFull ω k = n} := by rw [hbase]
  have hstart_full : μFull {ω : (n : ℕ) → X n | pathFull ω 0 = 1} = 1 := by
    dsimp [μFull, ProbabilityTheory.Kernel.trajMeasure, pathFull]
    rw [MeasureTheory.Measure.map_dirac]
    rw [MeasureTheory.Measure.dirac_bind]
    · let x0 : (i : Finset.Iic 0) → X i :=
        (MeasurableEquiv.piUnique (fun i : Finset.Iic 0 => X i)).symm 1
      change (ProbabilityTheory.Kernel.traj step 0 x0) {ω : (n : ℕ) → X n | ω 0 = 1} = 1
      have hmap := ProbabilityTheory.Kernel.traj_map_updateFinset (κ := step) (n := 0) (x := x0)
      rw [← hmap]
      rw [MeasureTheory.Measure.map_apply]
      · simp [Function.updateFinset, x0]
      · fun_prop
      · measurability
    · exact (ProbabilityTheory.Kernel.traj step 0).measurable
  let good : Set ((n : ℕ) → X n) :=
    {ω | pathFull ω 0 = 1 ∧ ∀ k : ℕ, U (pathFull ω k) (pathFull ω (k + 1)) ≠ 0}
  have hstart_ae : ∀ᵐ ω ∂μFull, pathFull ω 0 = 1 := by
    exact (MeasureTheory.ae_iff_prob_eq_one (by measurability)).2 hstart_full
  have htrans_cond_ae : ∀ k : ℕ,
      ∀ᵐ ω ∂μFull,
        1 ≤ pathFull ω k -> U (pathFull ω k) (pathFull ω (k + 1)) ≠ 0 := by
    intro k
    let pair : ((n : ℕ) → X n) → ℕ × ℕ := fun ω => (pathFull ω k, pathFull ω (k + 1))
    let bad : Set (ℕ × ℕ) := {p | 1 ≤ p.1 ∧ U p.1 p.2 = 0}
    have hbad_count : bad.Countable := by
      exact bad.to_countable
    have hbad_zero : μFull (pair ⁻¹' bad) = 0 := by
      rw [MeasureTheory.measure_preimage_eq_zero_iff_of_countable hbad_count]
      intro p hp
      rcases p with ⟨n, m⟩
      have hn : 1 ≤ n := hp.1
      have hzero : U n m = 0 := hp.2
      have h := hfull_markov_pos k n m hn
      change μFull {ω : (i : ℕ) → X i | (pathFull ω k, pathFull ω (k + 1)) = (n, m)} = 0
      simpa [Prod.ext_iff, hzero] using h
    rw [MeasureTheory.ae_iff]
    change μFull {ω : (n : ℕ) → X n |
      ¬(1 ≤ pathFull ω k -> U (pathFull ω k) (pathFull ω (k + 1)) ≠ 0)} = 0
    simpa [pair, bad, Classical.not_imp, not_not, and_comm] using hbad_zero
  have hpos_ae : ∀ k : ℕ, ∀ᵐ ω ∂μFull, 1 ≤ pathFull ω k := by
    intro k
    induction k with
    | zero =>
        filter_upwards [hstart_ae] with ω hω
        simp [pathFull, hω]
    | succ k ih =>
        filter_upwards [ih, htrans_cond_ae k] with ω hpos htrans
        have hne : U (pathFull ω k) (pathFull ω (k + 1)) ≠ 0 := htrans hpos
        exact le_trans hpos (le_of_lt (hU_support (pathFull ω k) (pathFull ω (k + 1)) hne).1)
  have hsupport_ae : ∀ᵐ ω ∂μFull,
      ∀ k : ℕ, U (pathFull ω k) (pathFull ω (k + 1)) ≠ 0 := by
    rw [MeasureTheory.ae_all_iff]
    intro k
    filter_upwards [hpos_ae k, htrans_cond_ae k] with ω hpos htrans
    exact htrans hpos
  have hgood_ae : ∀ᵐ ω ∂μFull, ω ∈ good := by
    filter_upwards [hstart_ae, hsupport_ae] with ω hstart hsupp
    exact ⟨hstart, hsupp⟩
  have hgood_meas : MeasurableSet good := by
    have hcoord : ∀ k : ℕ, Measurable fun ω : (n : ℕ) → X n => pathFull ω k := by
      intro k
      simpa [pathFull] using (measurable_pi_apply k : Measurable fun ω : (n : ℕ) → X n => ω k)
    have hUfun : Measurable fun p : ℕ × ℕ => U p.1 p.2 := measurable_of_countable _
    have htrans_meas : ∀ k : ℕ,
        MeasurableSet {ω : (n : ℕ) → X n | U (pathFull ω k) (pathFull ω (k + 1)) ≠ 0} := by
      intro k
      have hp : Measurable fun ω : (n : ℕ) → X n => (pathFull ω k, pathFull ω (k + 1)) :=
        (hcoord k).prodMk (hcoord (k + 1))
      exact (measurableSet_singleton (0 : ℝ)).compl.preimage (hUfun.comp hp)
    have hstart_meas : MeasurableSet {ω : (n : ℕ) → X n | pathFull ω 0 = 1} :=
      (measurableSet_singleton (1 : ℕ)).preimage (hcoord 0)
    rw [show good = ({ω : (n : ℕ) → X n | pathFull ω 0 = 1} ∩
      ⋂ k : ℕ, {ω : (n : ℕ) → X n | U (pathFull ω k) (pathFull ω (k + 1)) ≠ 0}) by
      ext ω
      simp [good]]
    exact hstart_meas.inter (MeasurableSet.iInter htrans_meas)
  let Ω : Type := good
  let μ : MeasureTheory.Measure Ω := μFull.comap (Subtype.val : Ω -> ((n : ℕ) → X n))
  let path : Ω → ℕ → ℕ := fun ω k => pathFull ω.1 k
  have hmeasEmb : MeasurableEmbedding (Subtype.val : Ω -> ((n : ℕ) → X n)) := by
    simpa [Ω] using MeasurableEmbedding.subtype_coe hgood_meas
  have hmp : MeasureTheory.MeasurePreserving (Subtype.val : Ω -> ((n : ℕ) → X n)) μ μFull := by
    have hmp0 := MeasureTheory.measurePreserving_subtype_coe (μa := μFull) hgood_meas
    have hres : μFull.restrict good = μFull :=
      MeasureTheory.Measure.restrict_eq_self_of_ae_mem hgood_ae
    simpa [Ω, μ, hres] using hmp0
  refine ⟨P, U, Ω, inferInstance, μ, path, hpack, ?_⟩
  have hpath_pos : ∀ (ω : Ω) (k : ℕ), 1 ≤ path ω k := by
    intro ω k
    induction k with
    | zero =>
        have hstart : path ω 0 = 1 := ω.property.1
        simp [path, hstart]
    | succ k ih =>
        have hne : U (path ω k) (path ω (k + 1)) ≠ 0 := ω.property.2 k
        exact le_trans ih (le_of_lt (hU_support (path ω k) (path ω (k + 1)) hne).1)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      μ Set.univ = μFull Set.univ := by
        simpa using hmp.measure_preimage_emb hmeasEmb Set.univ
      _ = 1 := by simp
  · intro ω
    exact ω.property.1
  · intro ω
    refine ⟨?_, ?_⟩
    · apply strictMono_nat_of_lt_succ
      intro k
      exact (hU_support (path ω k) (path ω (k + 1)) (ω.property.2 k)).1
    · intro k
      exact (hU_support (path ω k) (path ω (k + 1)) (ω.property.2 k)).2
  · intro k
    change Measurable
      (((fun ω : (n : ℕ) → X n => ω k) ∘
        (Subtype.val : Ω -> ((n : ℕ) → X n))))
    exact (measurable_pi_apply k : Measurable fun ω : (n : ℕ) → X n => ω k).comp
      measurable_subtype_coe
  · intro ω k
    exact ω.property.2 k
  · intro k n m
    by_cases hn : 1 ≤ n
    · calc
        μ {ω : Ω | path ω k = n ∧ path ω (k + 1) = m}
            = μFull {ω : (i : ℕ) → X i | pathFull ω k = n ∧ pathFull ω (k + 1) = m} := by
              simpa [path, pathFull] using
                hmp.measure_preimage_emb hmeasEmb
                  {ω : (i : ℕ) → X i | pathFull ω k = n ∧ pathFull ω (k + 1) = m}
        _ = ENNReal.ofReal (U n m) * μFull {ω : (i : ℕ) → X i | pathFull ω k = n} :=
              hfull_markov_pos k n m hn
        _ = ENNReal.ofReal (U n m) * μ {ω : Ω | path ω k = n} := by
              congr 1
              simpa [path, pathFull] using
                (hmp.measure_preimage_emb hmeasEmb {ω : (i : ℕ) → X i | pathFull ω k = n}).symm
    · have hn0 : n = 0 := by omega
      have hbase_empty : {ω : Ω | path ω k = n} = ∅ := by
        ext ω
        constructor
        · intro hω
          have hpos := hpath_pos ω k
          have hzero : path ω k = 0 := by simpa [hn0] using hω
          omega
        · intro hω
          cases hω
      have hpair_empty : {ω : Ω | path ω k = n ∧ path ω (k + 1) = m} = ∅ := by
        ext ω
        constructor
        · intro hω
          have hpos := hpath_pos ω k
          have hzero : path ω k = 0 := by simpa [hn0] using hω.1
          omega
        · intro hω
          cases hω
      simp [hbase_empty, hpair_empty]

structure mangoldt_adjoint_random_model {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (path : Ω → ℕ → ℕ) : Prop where
  mass : μ Set.univ = 1
  chain : ∀ ω : Ω, strictly_increasing_divisibility_chain (path ω)
  measurable : ∀ k : ℕ, Measurable fun ω : Ω => path ω k
  visit : mangoldt_adjoint_visit_identity μ path
  second_moment : mangoldt_adjoint_second_moment_bound μ path
  reverse_fatou : mangoldt_adjoint_reverse_fatou_extraction_principle μ path

structure mangoldt_adjoint_constructed_path_data {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (path : Ω → ℕ → ℕ) : Prop where
  mass : μ Set.univ = 1
  chain : ∀ ω : Ω, strictly_increasing_divisibility_chain (path ω)
  measurable : ∀ k : ℕ, Measurable fun ω : Ω => path ω k
  visit : mangoldt_adjoint_visit_identity μ path

lemma mangoldt_adjoint_visit_identity_from_kernel_path_data {Ω : Type}
    [MeasurableSpace Ω] {P U : ℕ → ℕ → ℝ} {μ : MeasureTheory.Measure Ω}
    {path : Ω → ℕ → ℕ} :
    mangoldt_adjoint_kernel_package P U ->
      mangoldt_adjoint_kernel_path_data U μ path ->
        mangoldt_adjoint_visit_identity μ path := by
  classical
  intro hpack hdata
  rcases hpack with
    ⟨hPpkg, hU_nonneg, hU_row, hU_diag, hU_formula, hU_support⟩
  rcases hPpkg with
    ⟨hP_nonneg, hP_row, hP_one, hP_one_zero, hP_support, hP_rule, hP_incoming⟩
  rcases hdata with ⟨hμ, hstart, hchain, hmeas, hsupp_path, hmarkov⟩
  have hpath_ge : ∀ ω k, k + 1 ≤ path ω k := by
    intro ω k
    have h := StrictMono.add_le_nat (hchain ω).1 k 0
    simpa [hstart ω] using h
  unfold mangoldt_adjoint_visit_identity
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih
  have hno_zero : ∀ k : ℕ, {ω : Ω | path ω k = 0} = ∅ := by
    intro k
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have hk := hpath_ge ω k
    omega
  cases n with
  | zero =>
      simp [hno_zero, mangoldt_weight]
  | succ n =>
      cases n with
      | zero =>
          have htail_zero : ∀ k ∉ ({0} : Finset ℕ), μ {ω : Ω | path ω k = 1} = 0 := by
            intro k hk
            have hkpos : 1 ≤ k := by
              simp at hk
              omega
            have hset : {ω : Ω | path ω k = 1} = ∅ := by
              ext ω
              simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
              intro h
              have hge := hpath_ge ω k
              omega
            simp [hset]
          have hzero_event : {ω : Ω | path ω 0 = 1} = Set.univ := by
            ext ω
            simp [hstart ω]
          calc
            (∑' k : ℕ, μ {ω : Ω | path ω k = 1}) =
                ∑ k ∈ ({0} : Finset ℕ), μ {ω : Ω | path ω k = 1} := by
              exact tsum_eq_sum htail_zero
            _ = μ {ω : Ω | path ω 0 = 1} := by simp
            _ = ENNReal.ofReal (mangoldt_weight 1) := by
              simp [hzero_event, hμ, mangoldt_weight]
      | succ n =>
          have hstep_cover : ∀ k : ℕ,
              {ω : Ω | path ω (k + 1) = n + 1 + 1} =
                ⋃ p ∈ Finset.range (n + 1 + 1),
                  {ω : Ω | path ω k = p ∧ path ω (k + 1) = n + 1 + 1} := by
            intro k
            ext ω
            constructor
            · intro hω
              refine Set.mem_iUnion.mpr ⟨path ω k, ?_⟩
              refine Set.mem_iUnion.mpr ⟨?_, ?_⟩
              · simp only [Finset.mem_range, Order.lt_add_one_iff]
                have hmono : path ω k < path ω (k + 1) := by
                  simpa [Nat.succ_eq_add_one] using (hchain ω).1 (Nat.lt_succ_self k)
                have hlt : path ω k ≤ n + 1 := by
                  rw [hω] at hmono
                  omega
                exact hlt
              · exact ⟨rfl, hω⟩
            · intro hω
              rcases Set.mem_iUnion.mp hω with ⟨p, hp⟩
              rcases Set.mem_iUnion.mp hp with ⟨hp_range, hp_event⟩
              exact hp_event.2
          have hstep_measure : ∀ k : ℕ,
              μ {ω : Ω | path ω (k + 1) = n + 1 + 1} =
                ∑ p ∈ Finset.range (n + 1 + 1),
                  ENNReal.ofReal (U p (n + 1 + 1)) * μ {ω : Ω | path ω k = p} := by
            intro k
            have hdisj : Set.PairwiseDisjoint (↑(Finset.range (n + 1 + 1)))
                (fun p : ℕ => {ω : Ω | path ω k = p ∧ path ω (k + 1) = n + 1 + 1}) := by
              intro p hp q hq hpq
              change Disjoint
                {ω : Ω | path ω k = p ∧ path ω (k + 1) = n + 1 + 1}
                {ω : Ω | path ω k = q ∧ path ω (k + 1) = n + 1 + 1}
              exact Set.disjoint_left.mpr (by
                intro ω hpω hqω
                exact hpq (by rw [← hpω.1, hqω.1]))
            have hmeas_step : ∀ p ∈ Finset.range (n + 1 + 1),
                MeasurableSet {ω : Ω | path ω k = p ∧ path ω (k + 1) = n + 1 + 1} := by
              intro p hp
              exact (measurableSet_eq_fun (hmeas k) measurable_const).inter
                (measurableSet_eq_fun (hmeas (k + 1)) measurable_const)
            calc
              μ {ω : Ω | path ω (k + 1) = n + 1 + 1} =
                  μ (⋃ p ∈ Finset.range (n + 1 + 1),
                    {ω : Ω | path ω k = p ∧ path ω (k + 1) = n + 1 + 1}) := by
                rw [hstep_cover k]
              _ = ∑ p ∈ Finset.range (n + 1 + 1),
                    μ {ω : Ω | path ω k = p ∧ path ω (k + 1) = n + 1 + 1} := by
                exact MeasureTheory.measure_biUnion_finset hdisj hmeas_step
              _ = ∑ p ∈ Finset.range (n + 1 + 1),
                    ENNReal.ofReal (U p (n + 1 + 1)) * μ {ω : Ω | path ω k = p} := by
                apply Finset.sum_congr rfl
                intro p hp
                exact hmarkov k p (n + 1 + 1)
          have htail_zero : ∀ k ∉ Finset.range (n + 1 + 1),
              μ {ω : Ω | path ω k = n + 1 + 1} = 0 := by
            intro k hk
            have hkge : n + 1 + 1 ≤ k := by
              simpa using hk
            have hset : {ω : Ω | path ω k = n + 1 + 1} = ∅ := by
              ext ω
              simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
              intro hω
              have hge := hpath_ge ω k
              rw [hω] at hge
              omega
            rw [hset]
            simp
          have hzero_time : μ {ω : Ω | path ω 0 = n + 1 + 1} = 0 := by
            have hset : {ω : Ω | path ω 0 = n + 1 + 1} = ∅ := by
              ext ω
              simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
              intro hω
              have h0 := hstart ω
              omega
            rw [hset]
            simp
          have hshift :
              (∑ k ∈ Finset.range (n + 1 + 1), μ {ω : Ω | path ω k = n + 1 + 1}) =
                ∑ k ∈ Finset.range (n + 1), μ {ω : Ω | path ω (k + 1) = n + 1 + 1} := by
            calc
              (∑ k ∈ Finset.range (n + 1 + 1), μ {ω : Ω | path ω k = n + 1 + 1}) =
                  (∑ k ∈ Finset.range (n + 1), μ {ω : Ω | path ω (k + 1) = n + 1 + 1}) +
                    μ {ω : Ω | path ω 0 = n + 1 + 1} := by
                rw [Finset.sum_range_succ']
              _ = ∑ k ∈ Finset.range (n + 1), μ {ω : Ω | path ω (k + 1) = n + 1 + 1} := by
                rw [hzero_time, add_zero]
          have hprev_full : ∀ p ∈ Finset.range (n + 1 + 1),
              (∑ k ∈ Finset.range (n + 1), μ {ω : Ω | path ω k = p}) =
                ∑' k : ℕ, μ {ω : Ω | path ω k = p} := by
            intro p hp
            symm
            refine tsum_eq_sum ?_
            intro k hk
            have hkge : n + 1 ≤ k := by
              simpa using hk
            have hp_le : p ≤ n + 1 := by
              simpa using hp
            have hset : {ω : Ω | path ω k = p} = ∅ := by
              ext ω
              simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
              intro hω
              have hge := hpath_ge ω k
              rw [hω] at hge
              omega
            rw [hset]
            simp
          have hrec :
              (∑' k : ℕ, μ {ω : Ω | path ω k = n + 1 + 1}) =
                ∑ p ∈ Finset.range (n + 1 + 1),
                  ENNReal.ofReal (U p (n + 1 + 1)) * ENNReal.ofReal (mangoldt_weight p) := by
            calc
              (∑' k : ℕ, μ {ω : Ω | path ω k = n + 1 + 1}) =
                  ∑ k ∈ Finset.range (n + 1 + 1), μ {ω : Ω | path ω k = n + 1 + 1} := by
                exact tsum_eq_sum htail_zero
              _ = ∑ k ∈ Finset.range (n + 1), μ {ω : Ω | path ω (k + 1) = n + 1 + 1} := hshift
              _ = ∑ k ∈ Finset.range (n + 1),
                    ∑ p ∈ Finset.range (n + 1 + 1),
                      ENNReal.ofReal (U p (n + 1 + 1)) * μ {ω : Ω | path ω k = p} := by
                apply Finset.sum_congr rfl
                intro k hk
                exact hstep_measure k
              _ = ∑ p ∈ Finset.range (n + 1 + 1),
                    ∑ k ∈ Finset.range (n + 1),
                      ENNReal.ofReal (U p (n + 1 + 1)) * μ {ω : Ω | path ω k = p} := by
                rw [Finset.sum_comm]
              _ = ∑ p ∈ Finset.range (n + 1 + 1),
                    ENNReal.ofReal (U p (n + 1 + 1)) *
                      (∑ k ∈ Finset.range (n + 1), μ {ω : Ω | path ω k = p}) := by
                apply Finset.sum_congr rfl
                intro p hp
                rw [Finset.mul_sum]
              _ = ∑ p ∈ Finset.range (n + 1 + 1),
                    ENNReal.ofReal (U p (n + 1 + 1)) * ENNReal.ofReal (mangoldt_weight p) := by
                apply Finset.sum_congr rfl
                intro p hp
                rw [hprev_full p hp]
                exact congrArg (fun x => ENNReal.ofReal (U p (n + 1 + 1)) * x)
                  (ih p (by simpa using hp))
          have hN_pos : 1 ≤ n + 1 + 1 := by omega
          have hN_two : 2 ≤ n + 1 + 1 := by omega
          have hweightN_nonneg : 0 ≤ mangoldt_weight (n + 1 + 1) :=
            (mangoldt_weight_positive (n + 1 + 1) hN_pos).le
          have hterm_real : ∀ p ∈ Finset.range (n + 1 + 1),
              U p (n + 1 + 1) * mangoldt_weight p =
                mangoldt_weight (n + 1 + 1) * P (n + 1 + 1) p := by
            intro p hp
            by_cases hp0 : p = 0
            · subst p
              have hU0 : U 0 (n + 1 + 1) = 0 := by
                by_contra hne
                have hs := hU_support 0 (n + 1 + 1) hne
                rcases hs.2 with ⟨c, hc⟩
                omega
              have hP0 : P (n + 1 + 1) 0 = 0 := by
                by_contra hne
                have hs := hP_support (n + 1 + 1) 0 hN_two hne
                rcases hs.1 with ⟨c, hc⟩
                omega
              simp [hU0, hP0]
            · have hp_pos : 1 ≤ p := by omega
              have hp_ne : n + 1 + 1 ≠ p := by
                have hp_lt : p < n + 1 + 1 := by simpa using hp
                omega
              have hUf := hU_formula p (n + 1 + 1) hp_pos hN_pos hp_ne
              calc
                U p (n + 1 + 1) * mangoldt_weight p =
                    (mangoldt_weight (n + 1 + 1) / mangoldt_weight p * P (n + 1 + 1) p) *
                      mangoldt_weight p := by
                  rw [hUf]
                _ = mangoldt_weight (n + 1 + 1) * P (n + 1 + 1) p := by
                  field_simp [(mangoldt_weight_positive p hp_pos).ne']
          have hsum_terms :
              (∑ p ∈ Finset.range (n + 1 + 1),
                  ENNReal.ofReal (U p (n + 1 + 1)) * ENNReal.ofReal (mangoldt_weight p)) =
                ∑ p ∈ Finset.range (n + 1 + 1),
                  ENNReal.ofReal (mangoldt_weight (n + 1 + 1) * P (n + 1 + 1) p) := by
            apply Finset.sum_congr rfl
            intro p hp
            rw [← ENNReal.ofReal_mul (hU_nonneg p (n + 1 + 1)), hterm_real p hp]
          have hP_tail_zero : ∀ m ∉ Finset.range (n + 1 + 1), P (n + 1 + 1) m = 0 := by
            intro m hm
            by_contra hne
            have hmge : n + 1 + 1 ≤ m := by
              simpa using hm
            have hs := hP_support (n + 1 + 1) m hN_two hne
            omega
          have hP_sum_range : (∑ m ∈ Finset.range (n + 1 + 1), P (n + 1 + 1) m) = 1 := by
            have htsum : (∑' m : ℕ, P (n + 1 + 1) m) =
                ∑ m ∈ Finset.range (n + 1 + 1), P (n + 1 + 1) m := by
              exact tsum_eq_sum hP_tail_zero
            have hrow := hP_row (n + 1 + 1) hN_pos
            rw [htsum] at hrow
            exact hrow
          have hsum_weightP :
              (∑ p ∈ Finset.range (n + 1 + 1),
                  ENNReal.ofReal (mangoldt_weight (n + 1 + 1) * P (n + 1 + 1) p)) =
                ENNReal.ofReal (mangoldt_weight (n + 1 + 1)) := by
            calc
              (∑ p ∈ Finset.range (n + 1 + 1),
                  ENNReal.ofReal (mangoldt_weight (n + 1 + 1) * P (n + 1 + 1) p)) =
                  ENNReal.ofReal
                    (∑ p ∈ Finset.range (n + 1 + 1),
                      mangoldt_weight (n + 1 + 1) * P (n + 1 + 1) p) := by
                rw [ENNReal.ofReal_sum_of_nonneg]
                intro p hp
                exact mul_nonneg hweightN_nonneg (hP_nonneg (n + 1 + 1) p)
              _ = ENNReal.ofReal
                    (mangoldt_weight (n + 1 + 1) *
                      ∑ p ∈ Finset.range (n + 1 + 1), P (n + 1 + 1) p) := by
                rw [Finset.mul_sum]
              _ = ENNReal.ofReal (mangoldt_weight (n + 1 + 1)) := by
                rw [hP_sum_range, mul_one]
          calc
            (∑' k : ℕ, μ {ω : Ω | path ω k = n + 1 + 1}) =
                ∑ p ∈ Finset.range (n + 1 + 1),
                  ENNReal.ofReal (U p (n + 1 + 1)) * ENNReal.ofReal (mangoldt_weight p) := hrec
            _ = ∑ p ∈ Finset.range (n + 1 + 1),
                  ENNReal.ofReal (mangoldt_weight (n + 1 + 1) * P (n + 1 + 1) p) := hsum_terms
            _ = ENNReal.ofReal (mangoldt_weight (n + 1 + 1)) := hsum_weightP

abbrev mangoldt_adjoint_two_point_divisor_bound {Ω : Type}
    [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (path : Ω → ℕ → ℕ) : Prop :=
  ∀ A : Set ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in Filter.atTop,
    0 < Real.log (Real.log x) ∧
      mangoldt_adjoint_hit_second_moment μ path A x ≤
        ENNReal.ofReal
          (C * (∑' n : ℕ,
            (A ∩ real_initial_segment x).indicator
              (fun n : ℕ =>
                ((((ArithmeticFunction.cardFactors n : ℕ) + 1 : ℕ) : ℝ) *
                  max (mangoldt_weight n) 0)) n))

lemma mangoldt_adjoint_card_factors_strict_of_dvd_lt {a b : ℕ}
    (ha : a ≠ 0) (hdvd : a ∣ b) (hlt : a < b) :
    ArithmeticFunction.cardFactors a < ArithmeticFunction.cardFactors b := by
  rcases hdvd with ⟨c, rfl⟩
  have hapos : 0 < a := Nat.pos_of_ne_zero ha
  have hc_gt_one : 1 < c := by
    have hmul : a * 1 < a * c := by
      simpa [Nat.mul_one] using hlt
    exact (Nat.mul_lt_mul_left hapos).mp hmul
  have hc_ne : c ≠ 0 := Nat.ne_of_gt (lt_trans Nat.zero_lt_one hc_gt_one)
  have homega_c_pos : 0 < ArithmeticFunction.cardFactors c := by
    exact ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hc_gt_one
  rw [ArithmeticFunction.cardFactors_mul ha hc_ne]
  exact Nat.lt_add_of_pos_right homega_c_pos

lemma mangoldt_adjoint_index_le_card_factors_of_strict_chain {n : ℕ → ℕ}
    (hchain : strictly_increasing_divisibility_chain n) :
    ∀ k : ℕ, k ≤ ArithmeticFunction.cardFactors (n k) := by
  intro k
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      have hstep_lt : n k < n (k + 1) := hchain.1 (Nat.lt_succ_self k)
      have hstep_dvd : n k ∣ n (k + 1) := hchain.2 k
      have hne : n k ≠ 0 := by
        intro hzero
        have hnext_zero : n (k + 1) = 0 := by
          exact Nat.eq_zero_of_zero_dvd (by simpa [hzero] using hstep_dvd)
        omega
      have homega_lt :
          ArithmeticFunction.cardFactors (n k) <
            ArithmeticFunction.cardFactors (n (k + 1)) :=
        mangoldt_adjoint_card_factors_strict_of_dvd_lt hne hstep_dvd hstep_lt
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih homega_lt)

lemma mangoldt_adjoint_positive_of_strict_chain {n : ℕ → ℕ}
    (hchain : strictly_increasing_divisibility_chain n) :
    ∀ k : ℕ, 0 < n k := by
  intro k
  cases k with
  | zero =>
      by_contra hzero
      have hn0_zero : n 0 = 0 := by omega
      have hnext_zero : n 1 = 0 := by
        have hzero_dvd : 0 ∣ n 1 := by
          rw [← hn0_zero]
          exact hchain.2 0
        exact Nat.eq_zero_of_zero_dvd hzero_dvd
      have hlt : n 0 < n 1 := hchain.1 (Nat.zero_lt_one)
      omega
  | succ k =>
      have hlt : n 0 < n (k + 1) := hchain.1 (Nat.succ_pos k)
      omega

lemma mangoldt_adjoint_ennreal_tsum_ite_le (k : ℕ) (a : ENNReal) :
    (∑' i : ℕ, if i ≤ k then a else 0) = (k + 1 : ℕ) * a := by
  rw [tsum_eq_sum (s := Finset.range (k + 1))]
  · have hsum :
        (∑ b ∈ Finset.range (k + 1), if b ≤ k then a else 0) =
          ∑ b ∈ Finset.range (k + 1), a := by
      refine Finset.sum_congr rfl ?_
      intro b hb
      have hb_le : b ≤ k := Nat.lt_succ_iff.mp (by simpa using hb)
      simp [hb_le]
    rw [hsum]
    simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, add_mul]
  · intro i hi
    have hi_not_le : ¬ i ≤ k := by
      rw [Finset.mem_range] at hi
      omega
    simp [hi_not_le]

lemma mangoldt_adjoint_pair_measure_tsum_le_index {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (E : ℕ → Set Ω) :
    (∑' i : ℕ, ∑' j : ℕ, μ (E i ∩ E j)) ≤
      2 * (∑' k : ℕ, ((k + 1 : ℕ) : ENNReal) * μ (E k)) := by
  let lower : ℕ → ℕ → ENNReal := fun i j => if i ≤ j then μ (E j) else 0
  let upper : ℕ → ℕ → ENNReal := fun i j => if j ≤ i then μ (E i) else 0
  have hterm : ∀ i j : ℕ, μ (E i ∩ E j) ≤ lower i j + upper i j := by
    intro i j
    by_cases hij : i ≤ j
    · have hle : μ (E i ∩ E j) ≤ μ (E j) :=
        MeasureTheory.measure_mono Set.inter_subset_right
      exact hle.trans (by simp [lower, upper, hij])
    · have hji : j ≤ i := le_of_lt (Nat.lt_of_not_ge hij)
      have hle : μ (E i ∩ E j) ≤ μ (E i) :=
        MeasureTheory.measure_mono Set.inter_subset_left
      exact hle.trans (by simp [lower, upper, hij, hji])
  have hlower :
      (∑' i : ℕ, ∑' j : ℕ, lower i j) =
        ∑' k : ℕ, ((k + 1 : ℕ) : ENNReal) * μ (E k) := by
    rw [ENNReal.tsum_comm]
    apply tsum_congr
    intro j
    exact mangoldt_adjoint_ennreal_tsum_ite_le j (μ (E j))
  have hupper :
      (∑' i : ℕ, ∑' j : ℕ, upper i j) =
        ∑' k : ℕ, ((k + 1 : ℕ) : ENNReal) * μ (E k) := by
    apply tsum_congr
    intro i
    exact mangoldt_adjoint_ennreal_tsum_ite_le i (μ (E i))
  calc
    (∑' i : ℕ, ∑' j : ℕ, μ (E i ∩ E j)) ≤
        ∑' i : ℕ, ∑' j : ℕ, (lower i j + upper i j) := by
      exact ENNReal.tsum_le_tsum fun i => ENNReal.tsum_le_tsum (hterm i)
    _ = (∑' i : ℕ, ∑' j : ℕ, lower i j) +
        (∑' i : ℕ, ∑' j : ℕ, upper i j) := by
      simp_rw [ENNReal.tsum_add]
    _ = (∑' k : ℕ, ((k + 1 : ℕ) : ENNReal) * μ (E k)) +
        (∑' k : ℕ, ((k + 1 : ℕ) : ENNReal) * μ (E k)) := by
      rw [hlower, hupper]
    _ = 2 * (∑' k : ℕ, ((k + 1 : ℕ) : ENNReal) * μ (E k)) := by
      rw [two_mul]

lemma mangoldt_adjoint_weighted_hit_tsum_le_divisor_sum {Ω : Type}
    [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {path : Ω → ℕ → ℕ}
    (hchain : ∀ ω : Ω, strictly_increasing_divisibility_chain (path ω))
    (hmeas : ∀ k : ℕ, Measurable fun ω : Ω => path ω k)
    (hvisit : mangoldt_adjoint_visit_identity μ path) (A : Set ℕ) (x : ℝ) :
    (∑' k : ℕ,
        ((k + 1 : ℕ) : ENNReal) *
          μ {ω : Ω | path ω k ∈ A ∧ (path ω k : ℝ) ≤ x}) ≤
      ENNReal.ofReal
        (∑' n : ℕ,
          (A ∩ real_initial_segment x).indicator
            (fun n : ℕ =>
              ((((ArithmeticFunction.cardFactors n : ℕ) + 1 : ℕ) : ℝ) *
                max (mangoldt_weight n) 0)) n) := by
  classical
  let S : Set ℕ := A ∩ real_initial_segment x
  let rterm : ℕ → ℝ := fun n =>
    ((((ArithmeticFunction.cardFactors n : ℕ) + 1 : ℕ) : ℝ) *
      max (mangoldt_weight n) 0)
  have hSfinite : S.Finite := by
    rcases exists_nat_ge x with ⟨N, hN⟩
    refine (Set.finite_le_nat N).subset ?_
    intro n hn
    have hnle : (n : ℝ) ≤ N := by
      exact le_trans hn.2.2 hN
    exact_mod_cast hnle
  have hhit_eq : ∀ k : ℕ,
      {ω : Ω | path ω k ∈ A ∧ (path ω k : ℝ) ≤ x} =
        (fun ω : Ω => path ω k) ⁻¹' S := by
    intro k
    ext ω
    constructor
    · intro hω
      exact ⟨hω.1,
        ⟨mangoldt_adjoint_positive_of_strict_chain (hchain ω) k, hω.2⟩⟩
    · intro hω
      exact ⟨hω.1, hω.2.2⟩
  have hper : ∀ k : ℕ,
      ((k + 1 : ℕ) : ENNReal) *
          μ {ω : Ω | path ω k ∈ A ∧ (path ω k : ℝ) ≤ x} ≤
        ∑' n : S,
          (((ArithmeticFunction.cardFactors (n : ℕ) + 1 : ℕ) : ENNReal) *
            μ {ω : Ω | path ω k = (n : ℕ)}) := by
    intro k
    have hfiber_meas :
        ∀ n : ℕ, n ∈ S -> MeasurableSet ((fun ω : Ω => path ω k) ⁻¹' ({n} : Set ℕ)) := by
      intro n hn
      exact hmeas k (measurableSet_singleton n)
    have hpartition :
        (∑' n : S, μ ((fun ω : Ω => path ω k) ⁻¹' ({(n : ℕ)} : Set ℕ))) =
          μ ((fun ω : Ω => path ω k) ⁻¹' S) :=
      MeasureTheory.tsum_measure_preimage_singleton hSfinite.countable hfiber_meas
    calc
      ((k + 1 : ℕ) : ENNReal) *
          μ {ω : Ω | path ω k ∈ A ∧ (path ω k : ℝ) ≤ x} =
          ((k + 1 : ℕ) : ENNReal) *
            (∑' n : S, μ ((fun ω : Ω => path ω k) ⁻¹' ({(n : ℕ)} : Set ℕ))) := by
        rw [hpartition]
        simp [hhit_eq k]
      _ = ∑' n : S,
          ((k + 1 : ℕ) : ENNReal) *
            μ ((fun ω : Ω => path ω k) ⁻¹' ({(n : ℕ)} : Set ℕ)) := by
        rw [← ENNReal.tsum_mul_left]
      _ ≤ ∑' n : S,
          (((ArithmeticFunction.cardFactors (n : ℕ) + 1 : ℕ) : ENNReal) *
            μ ((fun ω : Ω => path ω k) ⁻¹' ({(n : ℕ)} : Set ℕ))) := by
        refine ENNReal.tsum_le_tsum ?_
        intro n
        by_cases hk : k ≤ ArithmeticFunction.cardFactors (n : ℕ)
        · have hcoeff : ((k + 1 : ℕ) : ENNReal) ≤
              ((ArithmeticFunction.cardFactors (n : ℕ) + 1 : ℕ) : ENNReal) := by
            exact_mod_cast Nat.succ_le_succ hk
          exact mul_le_mul_of_nonneg_right hcoeff zero_le
        · have hempty : ((fun ω : Ω => path ω k) ⁻¹' ({(n : ℕ)} : Set ℕ)) = ∅ := by
            ext ω
            constructor
            · intro hω
              have hidx := mangoldt_adjoint_index_le_card_factors_of_strict_chain
                (hchain ω) k
              have hpath : path ω k = (n : ℕ) := by simpa using hω
              rw [hpath] at hidx
              exact False.elim (hk hidx)
            · intro hω
              cases hω
          simp [hempty]
      _ = ∑' n : S,
          (((ArithmeticFunction.cardFactors (n : ℕ) + 1 : ℕ) : ENNReal) *
            μ {ω : Ω | path ω k = (n : ℕ)}) := by
        apply tsum_congr
        intro n
        rfl
  have hsum_le :
      (∑' k : ℕ,
          ((k + 1 : ℕ) : ENNReal) *
            μ {ω : Ω | path ω k ∈ A ∧ (path ω k : ℝ) ≤ x}) ≤
        ∑' n : S,
          (((ArithmeticFunction.cardFactors (n : ℕ) + 1 : ℕ) : ENNReal) *
            ENNReal.ofReal (mangoldt_weight (n : ℕ))) := by
    calc
      (∑' k : ℕ,
          ((k + 1 : ℕ) : ENNReal) *
            μ {ω : Ω | path ω k ∈ A ∧ (path ω k : ℝ) ≤ x}) ≤
          ∑' k : ℕ, ∑' n : S,
            (((ArithmeticFunction.cardFactors (n : ℕ) + 1 : ℕ) : ENNReal) *
              μ {ω : Ω | path ω k = (n : ℕ)}) := by
        exact ENNReal.tsum_le_tsum hper
      _ = ∑' n : S, ∑' k : ℕ,
            (((ArithmeticFunction.cardFactors (n : ℕ) + 1 : ℕ) : ENNReal) *
              μ {ω : Ω | path ω k = (n : ℕ)}) := by
        rw [ENNReal.tsum_comm]
      _ = ∑' n : S,
          (((ArithmeticFunction.cardFactors (n : ℕ) + 1 : ℕ) : ENNReal) *
            ENNReal.ofReal (mangoldt_weight (n : ℕ))) := by
        apply tsum_congr
        intro n
        rw [ENNReal.tsum_mul_left]
        exact congrArg
          (fun y => (((ArithmeticFunction.cardFactors (n : ℕ) + 1 : ℕ) : ENNReal) * y))
          (hvisit (n : ℕ))
  have hterm_eq : ∀ n : S,
      (((ArithmeticFunction.cardFactors (n : ℕ) + 1 : ℕ) : ENNReal) *
          ENNReal.ofReal (mangoldt_weight (n : ℕ))) =
        ENNReal.ofReal (rterm (n : ℕ)) := by
    intro n
    have hcoeff_nonneg :
        0 ≤ ((((ArithmeticFunction.cardFactors (n : ℕ) : ℕ) + 1 : ℕ) : ℝ)) := by
      exact_mod_cast Nat.zero_le (ArithmeticFunction.cardFactors (n : ℕ) + 1)
    have hcoeff_eq :
        (((ArithmeticFunction.cardFactors (n : ℕ) + 1 : ℕ) : ENNReal)) =
          ENNReal.ofReal ((((ArithmeticFunction.cardFactors (n : ℕ) : ℕ) + 1 : ℕ) : ℝ)) := by
      rw [ENNReal.ofReal_natCast]
    dsimp [rterm]
    rw [hcoeff_eq, ENNReal.ofReal_mul hcoeff_nonneg]
    simp
  have hreal_tsum :
      (∑' n : ℕ, S.indicator rterm n) = ∑ n ∈ hSfinite.toFinset, rterm n := by
    rw [tsum_eq_sum (s := hSfinite.toFinset)]
    · refine Finset.sum_congr rfl ?_
      intro n hn
      have hnS : n ∈ S := by
        simpa [Set.Finite.mem_toFinset] using hn
      simp [Set.indicator_of_mem hnS]
    · intro n hn
      have hnS : n ∉ S := by
        simpa [Set.Finite.mem_toFinset] using hn
      simp [Set.indicator_of_notMem hnS]
  have hsub_eq :
      (∑' n : S,
          (((ArithmeticFunction.cardFactors (n : ℕ) + 1 : ℕ) : ENNReal) *
            ENNReal.ofReal (mangoldt_weight (n : ℕ)))) =
        ENNReal.ofReal (∑' n : ℕ, S.indicator rterm n) := by
    letI : Fintype S := hSfinite.fintype
    calc
      (∑' n : S,
          (((ArithmeticFunction.cardFactors (n : ℕ) + 1 : ℕ) : ENNReal) *
            ENNReal.ofReal (mangoldt_weight (n : ℕ)))) =
          ∑' n : S, ENNReal.ofReal (rterm (n : ℕ)) := by
        exact tsum_congr hterm_eq
      _ = ∑ n : S, ENNReal.ofReal (rterm (n : ℕ)) := by
        simp
      _ = ∑ n ∈ hSfinite.toFinset, ENNReal.ofReal (rterm n) := by
        simpa using
          (Finset.sum_set_coe (s := S)
            (f := fun n : ℕ => ENNReal.ofReal (rterm n)))
      _ = ENNReal.ofReal (∑ n ∈ hSfinite.toFinset, rterm n) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro n hn
        exact mul_nonneg (by exact_mod_cast Nat.zero_le (ArithmeticFunction.cardFactors n + 1))
          (le_max_right (mangoldt_weight n) 0)
      _ = ENNReal.ofReal (∑' n : ℕ, S.indicator rterm n) := by
        rw [hreal_tsum]
  exact hsum_le.trans (le_of_eq hsub_eq)

lemma mangoldt_adjoint_two_point_divisor_bound_from_constructed_path_data
    {Ω : Type} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {path : Ω → ℕ → ℕ} :
    mangoldt_adjoint_constructed_path_data μ path ->
      mangoldt_adjoint_two_point_divisor_bound μ path := by
  intro hdata
  unfold mangoldt_adjoint_two_point_divisor_bound
  intro A
  refine ⟨2, by norm_num, ?_⟩
  filter_upwards [Filter.eventually_gt_atTop (Real.exp 1)] with x hx
  constructor
  · have hlog_gt_one : 1 < Real.log x := by
      simpa using Real.log_lt_log (Real.exp_pos 1) hx
    simpa using Real.log_pos hlog_gt_one
  · classical
    let hit : ℕ → Set Ω := fun k => {ω : Ω | path ω k ∈ A ∧ (path ω k : ℝ) ≤ x}
    have hpair_le :
        mangoldt_adjoint_hit_second_moment μ path A x ≤
          2 * (∑' k : ℕ, ((k + 1 : ℕ) : ENNReal) * μ (hit k)) := by
      simpa [mangoldt_adjoint_hit_second_moment, hit, Set.inter_def, and_assoc]
        using mangoldt_adjoint_pair_measure_tsum_le_index μ hit
    have hone_le :
        (∑' k : ℕ, ((k + 1 : ℕ) : ENNReal) * μ (hit k)) ≤
          ENNReal.ofReal
            (∑' n : ℕ,
              (A ∩ real_initial_segment x).indicator
                (fun n : ℕ =>
                  ((((ArithmeticFunction.cardFactors n : ℕ) + 1 : ℕ) : ℝ) *
                    max (mangoldt_weight n) 0)) n) := by
      simpa [hit] using
        mangoldt_adjoint_weighted_hit_tsum_le_divisor_sum hdata.chain hdata.measurable
          hdata.visit A x
    have htwo_le :
        2 * (∑' k : ℕ, ((k + 1 : ℕ) : ENNReal) * μ (hit k)) ≤
          ENNReal.ofReal
            (2 * (∑' n : ℕ,
              (A ∩ real_initial_segment x).indicator
                (fun n : ℕ =>
                  ((((ArithmeticFunction.cardFactors n : ℕ) + 1 : ℕ) : ℝ) *
                    max (mangoldt_weight n) 0)) n)) := by
      calc
        2 * (∑' k : ℕ, ((k + 1 : ℕ) : ENNReal) * μ (hit k)) ≤
            2 * ENNReal.ofReal
              (∑' n : ℕ,
                (A ∩ real_initial_segment x).indicator
                  (fun n : ℕ =>
                    ((((ArithmeticFunction.cardFactors n : ℕ) + 1 : ℕ) : ℝ) *
                      max (mangoldt_weight n) 0)) n) := by
          exact mul_le_mul_of_nonneg_left hone_le zero_le
        _ = ENNReal.ofReal
            (2 * (∑' n : ℕ,
              (A ∩ real_initial_segment x).indicator
                (fun n : ℕ =>
                  ((((ArithmeticFunction.cardFactors n : ℕ) + 1 : ℕ) : ℝ) *
                    max (mangoldt_weight n) 0)) n)) := by
          rw [ENNReal.ofReal_mul (show 0 ≤ (2 : ℝ) by norm_num)]
          norm_num
    exact hpair_le.trans htwo_le

noncomputable def mangoldt_log_reciprocal_partial_sum (t : ℝ) : ℝ :=
  ∑' q : ℕ,
    if 2 ≤ q ∧ (q : ℝ) ≤ t then
      ArithmeticFunction.vonMangoldt q / ((q : ℝ) * Real.log (q : ℝ))
    else 0

lemma mangoldt_log_reciprocal_real_log_increment_error_bound {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    0 ≤ Real.log b - Real.log a - (b - a) / b ∧
      Real.log b - Real.log a - (b - a) / b ≤ (b - a) ^ 2 / (a * b) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hratio_pos : 0 < b / a := div_pos hb ha
  have hlog_eq : Real.log b - Real.log a = Real.log (b / a) := by
    rw [Real.log_div hb.ne' ha.ne']
  have hlow := Real.one_sub_inv_le_log_of_pos hratio_pos
  have hlow' : (b - a) / b ≤ Real.log (b / a) := by
    have hleft : 1 - (b / a)⁻¹ = (b - a) / b := by
      field_simp [ha.ne', hb.ne']
    rw [← hleft]
    exact hlow
  have hupp := Real.log_le_sub_one_of_pos hratio_pos
  have hupp' : Real.log (b / a) - (b - a) / b ≤ (b - a) ^ 2 / (a * b) := by
    calc
      Real.log (b / a) - (b - a) / b ≤ b / a - 1 - (b - a) / b := by
        linarith
      _ = (b - a) ^ 2 / (a * b) := by
        field_simp [ha.ne', hb.ne']
  constructor
  · rw [hlog_eq]
    linarith
  · rw [hlog_eq]
    exact hupp'

lemma mangoldt_log_reciprocal_loglog_increment_error_bound (r : ℕ) (hr : 2 ≤ r) :
    0 ≤ Real.log (Real.log ((r + 1 : ℕ) : ℝ)) - Real.log (Real.log (r : ℝ)) -
        (Real.log ((r + 1 : ℕ) : ℝ) - Real.log (r : ℝ)) /
          Real.log ((r + 1 : ℕ) : ℝ) ∧
      Real.log (Real.log ((r + 1 : ℕ) : ℝ)) - Real.log (Real.log (r : ℝ)) -
        (Real.log ((r + 1 : ℕ) : ℝ) - Real.log (r : ℝ)) /
          Real.log ((r + 1 : ℕ) : ℝ) ≤
        1 / ((r : ℝ) * (Real.log (r : ℝ)) ^ 2) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hr)
  have hr_one : (1 : ℝ) < (r : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hr)
  have hsucc_one : (1 : ℝ) < ((r + 1 : ℕ) : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) (Nat.le_succ_of_le hr))
  have hlogr_pos : 0 < Real.log (r : ℝ) := Real.log_pos hr_one
  have hlogsucc_pos : 0 < Real.log ((r + 1 : ℕ) : ℝ) := Real.log_pos hsucc_one
  have hr_le_succ : (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_succ r
  have hlog_le : Real.log (r : ℝ) ≤ Real.log ((r + 1 : ℕ) : ℝ) :=
    Real.log_le_log hr_pos hr_le_succ
  have hmain := mangoldt_log_reciprocal_real_log_increment_error_bound hlogr_pos hlog_le
  constructor
  · exact hmain.1
  · set d : ℝ := Real.log ((r + 1 : ℕ) : ℝ) - Real.log (r : ℝ)
    have hd_nonneg : 0 ≤ d := by
      dsimp [d]
      exact sub_nonneg.mpr hlog_le
    have hd_le : d ≤ 1 / (r : ℝ) := by
      have hratio_pos : 0 < ((r + 1 : ℕ) : ℝ) / (r : ℝ) :=
        div_pos (by positivity) hr_pos
      have hlogratio := Real.log_le_sub_one_of_pos hratio_pos
      have hlogratio_eq :
          Real.log (((r + 1 : ℕ) : ℝ) / (r : ℝ)) = d := by
        rw [Real.log_div (by positivity : ((r + 1 : ℕ) : ℝ) ≠ 0) hr_pos.ne']
      have hsub_eq : ((r + 1 : ℕ) : ℝ) / (r : ℝ) - 1 = 1 / (r : ℝ) := by
        field_simp [hr_pos.ne']
        norm_num
      rw [hlogratio_eq] at hlogratio
      rw [hsub_eq] at hlogratio
      simpa [one_div] using hlogratio
    have hsq_le : d ^ 2 ≤ (1 / (r : ℝ)) ^ 2 := by
      simpa [pow_two] using mul_self_le_mul_self hd_nonneg hd_le
    have hden_pos : 0 < Real.log (r : ℝ) * Real.log ((r + 1 : ℕ) : ℝ) :=
      mul_pos hlogr_pos hlogsucc_pos
    have htarget : d ^ 2 /
        (Real.log (r : ℝ) * Real.log ((r + 1 : ℕ) : ℝ)) ≤
        1 / ((r : ℝ) * (Real.log (r : ℝ)) ^ 2) := by
      have hsq_log_le : (Real.log (r : ℝ)) ^ 2 ≤
          Real.log (r : ℝ) * Real.log ((r + 1 : ℕ) : ℝ) := by
        nlinarith
      have hmajor : d ^ 2 * (r : ℝ) ≤ 1 := by
        have hr_ge_one : (1 : ℝ) ≤ (r : ℝ) := by
          exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hr)
        calc
          d ^ 2 * (r : ℝ) ≤ (1 / (r : ℝ)) ^ 2 * (r : ℝ) := by
            exact mul_le_mul_of_nonneg_right hsq_le (le_of_lt hr_pos)
          _ = 1 / (r : ℝ) := by
            field_simp [hr_pos.ne']
          _ ≤ 1 := by
            rw [div_le_iff₀ hr_pos]
            nlinarith
      field_simp [hr_pos.ne', hlogr_pos.ne', hlogsucc_pos.ne']
      nlinarith [hmajor, hsq_log_le, hlogr_pos]
    exact hmain.2.trans (by simpa [d, mul_comm, mul_left_comm, mul_assoc] using htarget)

lemma mangoldt_log_reciprocal_main_term_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 2 ≤ n ->
      |(∑ q ∈ Finset.Ico 2 (n + 1),
          (Real.log (q : ℝ) - Real.log ((q - 1 : ℕ) : ℝ)) /
            Real.log (q : ℝ)) - Real.log (Real.log (n : ℝ))| ≤ K := by
  let majorant : ℕ → ℝ := fun r =>
    if 2 ≤ r then 1 / ((r : ℝ) * (Real.log (r : ℝ)) ^ 2) else 0
  have hmajorant_summ : Summable majorant := by
    simpa [majorant] using log_square_tail_summable
  have hmajorant_nonneg : ∀ r : ℕ, 0 ≤ majorant r := by
    intro r
    dsimp [majorant]
    split_ifs with hr
    · positivity
    · norm_num
  refine ⟨|1 - Real.log (Real.log (2 : ℝ))| + ∑' r : ℕ, majorant r, ?_, ?_⟩
  · exact add_nonneg (abs_nonneg _) (tsum_nonneg hmajorant_nonneg)
  intro n hn
  let term : ℕ → ℝ := fun q =>
    (Real.log (q : ℝ) - Real.log ((q - 1 : ℕ) : ℝ)) / Real.log (q : ℝ)
  let ll : ℕ → ℝ := fun r => Real.log (Real.log (r : ℝ))
  let err : ℕ → ℝ := fun r => ll (r + 1) - ll r - term (r + 1)
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hterm_two : term 2 = 1 := by
    dsimp [term]
    norm_num [Real.log_one]
  have hsum_reindex :
      (∑ q ∈ Finset.Ico 2 (n + 1), term q) =
        term 2 + ∑ r ∈ Finset.Ico 2 n, term (r + 1) := by
    rw [show (2 : ℕ) = 1 + 1 by rfl]
    rw [← Finset.sum_Ico_add (f := term) (a := 1) (b := n) (c := 1)]
    have h1n : 1 < n := by omega
    rw [← Finset.add_sum_Ioo_eq_sum_Ico (f := fun r : ℕ => term (1 + r)) h1n]
    have hIoo : Finset.Ioo 1 n = Finset.Ico 2 n := by
      ext r
      simp [Finset.mem_Ioo, Finset.mem_Ico]
      omega
    simp [hIoo, Nat.add_comm]
  have hll_telescope :
      (∑ r ∈ Finset.Ico 2 n, (ll (r + 1) - ll r)) = ll n - ll 2 := by
    simpa [ll] using Finset.sum_Ico_sub (m := 2) (n := n) (f := ll) hn
  have herr_sum :
      (∑ r ∈ Finset.Ico 2 n, err r) =
        (ll n - ll 2) - ∑ r ∈ Finset.Ico 2 n, term (r + 1) := by
    dsimp [err]
    rw [Finset.sum_sub_distrib, hll_telescope]
  have hdecomp :
      (∑ q ∈ Finset.Ico 2 (n + 1), term q) - ll n =
        (1 - ll 2) - ∑ r ∈ Finset.Ico 2 n, err r := by
    rw [hsum_reindex, hterm_two, herr_sum]
    ring
  have herr_nonneg : 0 ≤ ∑ r ∈ Finset.Ico 2 n, err r := by
    refine Finset.sum_nonneg ?_
    intro r hr
    exact (mangoldt_log_reciprocal_loglog_increment_error_bound r (Finset.mem_Ico.mp hr).1).1
  have herr_le_majorant :
      (∑ r ∈ Finset.Ico 2 n, err r) ≤ ∑' r : ℕ, majorant r := by
    calc
      (∑ r ∈ Finset.Ico 2 n, err r) ≤ ∑ r ∈ Finset.Ico 2 n, majorant r := by
        refine Finset.sum_le_sum ?_
        intro r hr
        have hr2 : 2 ≤ r := (Finset.mem_Ico.mp hr).1
        have h := (mangoldt_log_reciprocal_loglog_increment_error_bound r hr2).2
        dsimp [err, ll, term, majorant]
        simp [hr2] at h ⊢
        linarith
      _ ≤ ∑' r : ℕ, majorant r :=
        hmajorant_summ.sum_le_tsum (Finset.Ico 2 n) (fun r _ => hmajorant_nonneg r)
  rw [show Real.log (Real.log (n : ℝ)) = ll n by rfl, hdecomp]
  calc
    |(1 - ll 2) - ∑ r ∈ Finset.Ico 2 n, err r| ≤
        |1 - ll 2| + |∑ r ∈ Finset.Ico 2 n, err r| := by
      simpa [sub_eq_add_neg] using abs_add_le (1 - ll 2) (-(∑ r ∈ Finset.Ico 2 n, err r))
    _ = |1 - ll 2| + ∑ r ∈ Finset.Ico 2 n, err r := by
      rw [abs_of_nonneg herr_nonneg]
    _ ≤ |1 - Real.log (Real.log (2 : ℝ))| + ∑' r : ℕ, majorant r := by
      simpa [ll, add_comm, add_left_comm, add_assoc] using
        add_le_add_right herr_le_majorant |1 - Real.log (Real.log (2 : ℝ))|

lemma mangoldt_log_reciprocal_mertens_error_bound (D : ℝ) (hD_nonneg : 0 ≤ D)
    (hD : ∀ t : ℝ, 1 ≤ t ->
      |mangoldt_reciprocal_partial_sum t - Real.log t| ≤ D) :
    ∀ n : ℕ, 2 ≤ n ->
      |∑ q ∈ Finset.Ico 2 (n + 1),
        (ArithmeticFunction.vonMangoldt q / (q : ℝ) -
          (Real.log (q : ℝ) - Real.log ((q - 1 : ℕ) : ℝ))) /
            Real.log (q : ℝ)| ≤ 4 * D / Real.log (2 : ℝ) := by
  intro n hn
  let e : ℕ → ℝ := fun q =>
    ArithmeticFunction.vonMangoldt q / (q : ℝ) -
      (Real.log (q : ℝ) - Real.log ((q - 1 : ℕ) : ℝ))
  let g : ℕ → ℝ := fun q => if 2 ≤ q then e q else 0
  let w : ℕ → ℝ := fun q => if q < 2 then 1 / Real.log (2 : ℝ) else 1 / Real.log (q : ℝ)
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have htwoD_nonneg : 0 ≤ 2 * D := by positivity
  have hfourD_nonneg : 0 ≤ 4 * D := by positivity
  have hw0 : w 0 = 1 / Real.log (2 : ℝ) := by simp [w]
  have hw_nonneg : ∀ q : ℕ, 0 ≤ w q := by
    intro q
    dsimp [w]
    by_cases hq : q < 2
    · simp [hq, le_of_lt hlog2_pos]
    · have hq2 : 2 ≤ q := not_lt.mp hq
      have hq_one : (1 : ℝ) < (q : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hq2)
      have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq_one
      simp [hq, hlogq_pos.le]
  have hw_le_w0 : ∀ q : ℕ, w q ≤ 1 / Real.log (2 : ℝ) := by
    intro q
    dsimp [w]
    by_cases hq : q < 2
    · simp [hq]
    · have hq2 : 2 ≤ q := not_lt.mp hq
      have hq_pos : (0 : ℝ) < (q : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hq2)
      have hq_one : (1 : ℝ) < (q : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hq2)
      have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq_one
      have hlog2_le : Real.log (2 : ℝ) ≤ Real.log (q : ℝ) := by
        exact Real.log_le_log (by norm_num) (by exact_mod_cast hq2)
      simp [hq]
      simpa [one_div] using one_div_le_one_div_of_le hlog2_pos hlog2_le
  have hw_mono : ∀ i : ℕ, w (i + 1) ≤ w i := by
    intro i
    dsimp [w]
    by_cases hi0 : i = 0
    · subst i
      simp
    · have hi_pos_nat : 1 ≤ i := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hi0)
      by_cases hi1 : i = 1
      · subst i
        simp
      · have hi2 : 2 ≤ i := by omega
        have hi2succ : 2 ≤ i + 1 := by omega
        have hi_pos : (0 : ℝ) < (i : ℝ) := by
          exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hi2)
        have hi_one : (1 : ℝ) < (i : ℝ) := by
          exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hi2)
        have hlogi_pos : 0 < Real.log (i : ℝ) := Real.log_pos hi_one
        have hi_le_succ : (i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_succ i
        have hlog_le : Real.log (i : ℝ) ≤ Real.log ((i + 1 : ℕ) : ℝ) :=
          Real.log_le_log hi_pos hi_le_succ
        simp [not_lt.mpr hi2, not_lt.mpr hi2succ]
        simpa [one_div, Nat.cast_add, Nat.cast_one] using
          one_div_le_one_div_of_le hlogi_pos hlog_le
  have hG_eq : ∀ k : ℕ, (∑ q ∈ Finset.range k, g q) = ∑ q ∈ Finset.Ico 2 k, e q := by
    intro k
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext q
      simp [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, and_comm]
    · intro q hq
      simp
  have hG_bound : ∀ k : ℕ, |∑ q ∈ Finset.range k, g q| ≤ 2 * D := by
    intro k
    rw [hG_eq k]
    exact mangoldt_mertens_error_partial_bound D hD_nonneg hD 2 k (by norm_num)
  have htarget :
      (∑ q ∈ Finset.Ico 2 (n + 1), e q / Real.log (q : ℝ)) =
        ∑ q ∈ Finset.range (n + 1), w q * g q := by
    symm
    dsimp [g]
    simp_rw [mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext q
      simp [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, and_comm]
    · intro q hq
      have hq2 : 2 ≤ q := (Finset.mem_Ico.mp hq).1
      dsimp [w]
      simp [not_lt.mpr hq2]
      ring
  rw [show (∑ q ∈ Finset.Ico 2 (n + 1),
        (ArithmeticFunction.vonMangoldt q / (q : ℝ) -
          (Real.log (q : ℝ) - Real.log ((q - 1 : ℕ) : ℝ))) /
            Real.log (q : ℝ)) =
      ∑ q ∈ Finset.Ico 2 (n + 1), e q / Real.log (q : ℝ) by rfl]
  rw [htarget]
  have hbp := Finset.sum_range_by_parts (f := w) (g := g) (n := n + 1)
  have hbp' : ∑ i ∈ Finset.range (n + 1), w i * g i =
      w n * (∑ i ∈ Finset.range (n + 1), g i) -
        ∑ i ∈ Finset.range n,
          (w (i + 1) - w i) * (∑ j ∈ Finset.range (i + 1), g j) := by
    simpa only [smul_eq_mul, Nat.add_sub_cancel] using hbp
  rw [hbp']
  have hboundary : |w n * (∑ i ∈ Finset.range (n + 1), g i)| ≤
      2 * D * (1 / Real.log (2 : ℝ)) := by
    calc
      |w n * (∑ i ∈ Finset.range (n + 1), g i)| =
          w n * |∑ i ∈ Finset.range (n + 1), g i| := by
        rw [abs_mul, abs_of_nonneg (hw_nonneg n)]
      _ ≤ w n * (2 * D) := by
        exact mul_le_mul_of_nonneg_left (hG_bound (n + 1)) (hw_nonneg n)
      _ ≤ (1 / Real.log (2 : ℝ)) * (2 * D) := by
        exact mul_le_mul_of_nonneg_right (hw_le_w0 n) htwoD_nonneg
      _ = 2 * D * (1 / Real.log (2 : ℝ)) := by ring
  have hvariation :
      |∑ i ∈ Finset.range n,
          (w (i + 1) - w i) * (∑ j ∈ Finset.range (i + 1), g j)| ≤
        2 * D * (w 0 - w n) := by
    calc
      |∑ i ∈ Finset.range n,
          (w (i + 1) - w i) * (∑ j ∈ Finset.range (i + 1), g j)| ≤
          ∑ i ∈ Finset.range n,
            |(w (i + 1) - w i) * (∑ j ∈ Finset.range (i + 1), g j)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range n,
            2 * D * (w i - w (i + 1)) := by
        refine Finset.sum_le_sum ?_
        intro i hi
        have hdiff_nonneg : 0 ≤ w i - w (i + 1) := sub_nonneg.mpr (hw_mono i)
        have hdiff_abs : |w (i + 1) - w i| = w i - w (i + 1) := by
          rw [abs_of_nonpos (sub_nonpos.mpr (hw_mono i))]
          ring
        calc
          |(w (i + 1) - w i) * (∑ j ∈ Finset.range (i + 1), g j)| =
              (w i - w (i + 1)) * |∑ j ∈ Finset.range (i + 1), g j| := by
            rw [abs_mul, hdiff_abs]
          _ ≤ (w i - w (i + 1)) * (2 * D) := by
            exact mul_le_mul_of_nonneg_left (hG_bound (i + 1)) hdiff_nonneg
          _ = 2 * D * (w i - w (i + 1)) := by ring
      _ = 2 * D * (∑ i ∈ Finset.range n, (w i - w (i + 1))) := by
        rw [Finset.mul_sum]
      _ = 2 * D * (w 0 - w n) := by
        have htel := Finset.sum_range_sub (f := w) n
        have htel' : (∑ i ∈ Finset.range n, (w i - w (i + 1))) = w 0 - w n := by
          calc
            (∑ i ∈ Finset.range n, (w i - w (i + 1))) =
                -∑ i ∈ Finset.range n, (w (i + 1) - w i) := by
              rw [← Finset.sum_neg_distrib]
              apply Finset.sum_congr rfl
              intro i hi
              ring
            _ = -(w n - w 0) := by rw [htel]
            _ = w 0 - w n := by ring
        rw [htel']
  calc
    |w n * (∑ i ∈ Finset.range (n + 1), g i) -
        ∑ i ∈ Finset.range n,
          (w (i + 1) - w i) * (∑ j ∈ Finset.range (i + 1), g j)| ≤
        |w n * (∑ i ∈ Finset.range (n + 1), g i)| +
          |∑ i ∈ Finset.range n,
            (w (i + 1) - w i) * (∑ j ∈ Finset.range (i + 1), g j)| := by
      simpa [sub_eq_add_neg] using
        abs_add_le (w n * (∑ i ∈ Finset.range (n + 1), g i))
          (-(∑ i ∈ Finset.range n,
            (w (i + 1) - w i) * (∑ j ∈ Finset.range (i + 1), g j)))
    _ ≤ 2 * D * (1 / Real.log (2 : ℝ)) + 2 * D * (w 0 - w n) := by
      exact add_le_add hboundary hvariation
    _ ≤ 4 * D / Real.log (2 : ℝ) := by
      have hwn_nonneg : 0 ≤ w n := hw_nonneg n
      rw [hw0]
      calc
        2 * D * (1 / Real.log (2 : ℝ)) +
            2 * D * (1 / Real.log (2 : ℝ) - w n) =
            4 * D / Real.log (2 : ℝ) - 2 * D * w n := by
          ring
        _ ≤ 4 * D / Real.log (2 : ℝ) := by
          nlinarith [mul_nonneg htwoD_nonneg hwn_nonneg]

lemma mangoldt_log_reciprocal_partial_sum_nat (n : ℕ) :
    mangoldt_log_reciprocal_partial_sum (n : ℝ) =
      ∑ q ∈ Finset.Ico 2 (n + 1),
        ArithmeticFunction.vonMangoldt q / ((q : ℝ) * Real.log (q : ℝ)) := by
  rw [mangoldt_log_reciprocal_partial_sum]
  calc
    (∑' q : ℕ,
        if 2 ≤ q ∧ (q : ℝ) ≤ (n : ℝ) then
          ArithmeticFunction.vonMangoldt q / ((q : ℝ) * Real.log (q : ℝ))
        else 0) =
        ∑ q ∈ Finset.Ico 2 (n + 1),
          if 2 ≤ q ∧ (q : ℝ) ≤ (n : ℝ) then
            ArithmeticFunction.vonMangoldt q / ((q : ℝ) * Real.log (q : ℝ))
          else 0 := by
      refine tsum_eq_sum (L := SummationFilter.unconditional ℕ)
        (s := Finset.Ico 2 (n + 1))
        (f := fun q : ℕ =>
          if 2 ≤ q ∧ (q : ℝ) ≤ (n : ℝ) then
            ArithmeticFunction.vonMangoldt q / ((q : ℝ) * Real.log (q : ℝ))
          else 0) ?_
      intro q hq
      by_cases hcond : 2 ≤ q ∧ (q : ℝ) ≤ (n : ℝ)
      · exfalso
        exact hq (Finset.mem_Ico.mpr ⟨hcond.1,
          Nat.lt_succ_iff.mpr (Nat.cast_le.mp hcond.2)⟩)
      · exact if_neg hcond
    _ = ∑ q ∈ Finset.Ico 2 (n + 1),
        ArithmeticFunction.vonMangoldt q / ((q : ℝ) * Real.log (q : ℝ)) := by
      refine Finset.sum_congr rfl ?_
      intro q hq
      rcases Finset.mem_Ico.mp hq with ⟨hq2, hqn⟩
      have hqr : (q : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.lt_succ_iff.mp hqn
      simp [hq2, hqr]

lemma mangoldt_log_reciprocal_partial_summation_nat :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n ->
      |mangoldt_log_reciprocal_partial_sum (n : ℝ) -
        Real.log (Real.log (n : ℝ))| ≤ C := by
  obtain ⟨D, hD_nonneg, hD⟩ := mertens_von_mangoldt_reciprocal
  obtain ⟨K, hK_nonneg, hK⟩ := mangoldt_log_reciprocal_main_term_bound
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨K + 4 * D / Real.log (2 : ℝ), by positivity, ?_⟩
  intro n hn
  let err : ℕ → ℝ := fun q =>
    (ArithmeticFunction.vonMangoldt q / (q : ℝ) -
      (Real.log (q : ℝ) - Real.log ((q - 1 : ℕ) : ℝ))) /
        Real.log (q : ℝ)
  let main : ℕ → ℝ := fun q =>
    (Real.log (q : ℝ) - Real.log ((q - 1 : ℕ) : ℝ)) / Real.log (q : ℝ)
  have hsplit :
      (∑ q ∈ Finset.Ico 2 (n + 1),
        ArithmeticFunction.vonMangoldt q / ((q : ℝ) * Real.log (q : ℝ))) =
        (∑ q ∈ Finset.Ico 2 (n + 1), err q) +
          ∑ q ∈ Finset.Ico 2 (n + 1), main q := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro q hq
    dsimp [err, main]
    ring
  have herr := mangoldt_log_reciprocal_mertens_error_bound D hD_nonneg hD n hn
  have hmain := hK n hn
  rw [mangoldt_log_reciprocal_partial_sum_nat, hsplit]
  calc
    |((∑ q ∈ Finset.Ico 2 (n + 1), err q) +
        ∑ q ∈ Finset.Ico 2 (n + 1), main q) - Real.log (Real.log (n : ℝ))| =
        |(∑ q ∈ Finset.Ico 2 (n + 1), err q) +
          ((∑ q ∈ Finset.Ico 2 (n + 1), main q) - Real.log (Real.log (n : ℝ)))| := by
      ring_nf
    _ ≤ |∑ q ∈ Finset.Ico 2 (n + 1), err q| +
        |(∑ q ∈ Finset.Ico 2 (n + 1), main q) - Real.log (Real.log (n : ℝ))| :=
      abs_add_le _ _
    _ ≤ 4 * D / Real.log (2 : ℝ) + K := by
      exact add_le_add herr hmain
    _ = K + 4 * D / Real.log (2 : ℝ) := by ring

lemma mangoldt_log_reciprocal_partial_sum_floor (t : ℝ) (ht : 0 ≤ t) :
    mangoldt_log_reciprocal_partial_sum t =
      ∑ q ∈ Finset.Ico 2 (⌊t⌋₊ + 1),
        ArithmeticFunction.vonMangoldt q / ((q : ℝ) * Real.log (q : ℝ)) := by
  rw [mangoldt_log_reciprocal_partial_sum]
  calc
    (∑' q : ℕ,
        if 2 ≤ q ∧ (q : ℝ) ≤ t then
          ArithmeticFunction.vonMangoldt q / ((q : ℝ) * Real.log (q : ℝ))
        else 0) =
        ∑ q ∈ Finset.Ico 2 (⌊t⌋₊ + 1),
          if 2 ≤ q ∧ (q : ℝ) ≤ t then
            ArithmeticFunction.vonMangoldt q / ((q : ℝ) * Real.log (q : ℝ))
          else 0 := by
      refine tsum_eq_sum (L := SummationFilter.unconditional ℕ)
        (s := Finset.Ico 2 (⌊t⌋₊ + 1))
        (f := fun q : ℕ =>
          if 2 ≤ q ∧ (q : ℝ) ≤ t then
            ArithmeticFunction.vonMangoldt q / ((q : ℝ) * Real.log (q : ℝ))
          else 0) ?_
      intro q hq
      by_cases hcond : 2 ≤ q ∧ (q : ℝ) ≤ t
      · exfalso
        exact hq (Finset.mem_Ico.mpr ⟨hcond.1,
          Nat.lt_succ_iff.mpr (Nat.le_floor hcond.2)⟩)
      · exact if_neg hcond
    _ = ∑ q ∈ Finset.Ico 2 (⌊t⌋₊ + 1),
        ArithmeticFunction.vonMangoldt q / ((q : ℝ) * Real.log (q : ℝ)) := by
      refine Finset.sum_congr rfl ?_
      intro q hq
      rcases Finset.mem_Ico.mp hq with ⟨hq2, hqfloor⟩
      have hq_le_floor : q ≤ ⌊t⌋₊ := Nat.lt_succ_iff.mp hqfloor
      have hqr : (q : ℝ) ≤ t := by
        have hq_le_floor_real : (q : ℝ) ≤ (⌊t⌋₊ : ℝ) := by
          exact_mod_cast hq_le_floor
        exact hq_le_floor_real.trans (Nat.floor_le ht)
      simp [hq2, hqr]

lemma mangoldt_log_reciprocal_floor_loglog_bound (t : ℝ) (ht : 2 ≤ t) :
    |Real.log (Real.log (⌊t⌋₊ : ℝ)) - Real.log (Real.log t)| ≤ Real.log (2 : ℝ) := by
  let n : ℕ := ⌊t⌋₊
  have ht_nonneg : 0 ≤ t := by linarith
  have hn : 2 ≤ n := by
    simpa [n] using Nat.le_floor ht
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hn)
  have hn_one : (1 : ℝ) < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hn)
  have ht_pos : 0 < t := by linarith
  have ht_one : 1 < t := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_one
  have hlogt_pos : 0 < Real.log t := Real.log_pos ht_one
  have hn_le_t : (n : ℝ) ≤ t := by
    simpa [n] using Nat.floor_le ht_nonneg
  have ht_lt_succ : t < (n : ℝ) + 1 := by
    simpa [n, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one t
  have hsucc_le_two_mul : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
    have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hn)
    linarith
  have ht_le_two_mul : t ≤ 2 * (n : ℝ) := by
    linarith
  have hlogn_le_logt : Real.log (n : ℝ) ≤ Real.log t := Real.log_le_log hn_pos hn_le_t
  have hlogt_le_twologn : Real.log t ≤ 2 * Real.log (n : ℝ) := by
    have hlogt_le : Real.log t ≤ Real.log (2 * (n : ℝ)) :=
      Real.log_le_log ht_pos ht_le_two_mul
    have hlog_mul : Real.log (2 * (n : ℝ)) = Real.log (2 : ℝ) + Real.log (n : ℝ) := by
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn_pos.ne']
    have hlog2_le : Real.log (2 : ℝ) ≤ Real.log (n : ℝ) := by
      exact Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    linarith
  have hloglog_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (Real.log t) :=
    Real.log_le_log hlogn_pos hlogn_le_logt
  have hratio_pos : 0 < Real.log t / Real.log (n : ℝ) := div_pos hlogt_pos hlogn_pos
  have hratio_le_two : Real.log t / Real.log (n : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hlogn_pos]
    exact hlogt_le_twologn
  have hdiff_eq : Real.log (Real.log t) - Real.log (Real.log (n : ℝ)) =
      Real.log (Real.log t / Real.log (n : ℝ)) := by
    rw [Real.log_div hlogt_pos.ne' hlogn_pos.ne']
  have hdiff_le : Real.log (Real.log t) - Real.log (Real.log (n : ℝ)) ≤ Real.log (2 : ℝ) := by
    rw [hdiff_eq]
    exact Real.log_le_log hratio_pos hratio_le_two
  have hnonpos : Real.log (Real.log (n : ℝ)) - Real.log (Real.log t) ≤ 0 := by
    linarith
  rw [show (⌊t⌋₊ : ℝ) = (n : ℝ) by rfl]
  rw [abs_of_nonpos hnonpos]
  linarith

lemma mangoldt_log_reciprocal_partial_summation :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 2 ≤ t ->
      |mangoldt_log_reciprocal_partial_sum t - Real.log (Real.log t)| ≤ C := by
  obtain ⟨C, hC_nonneg, hC⟩ := mangoldt_log_reciprocal_partial_summation_nat
  refine ⟨C + Real.log (2 : ℝ), by positivity, ?_⟩
  intro t ht
  let n : ℕ := ⌊t⌋₊
  have ht_nonneg : 0 ≤ t := by linarith
  have hn : 2 ≤ n := by
    simpa [n] using Nat.le_floor ht
  have hsum_eq : mangoldt_log_reciprocal_partial_sum t =
      mangoldt_log_reciprocal_partial_sum (n : ℝ) := by
    rw [mangoldt_log_reciprocal_partial_sum_floor t ht_nonneg,
      mangoldt_log_reciprocal_partial_sum_nat n]
  have hnat := hC n hn
  have hfloor := mangoldt_log_reciprocal_floor_loglog_bound t ht
  calc
    |mangoldt_log_reciprocal_partial_sum t - Real.log (Real.log t)| =
        |mangoldt_log_reciprocal_partial_sum (n : ℝ) - Real.log (Real.log t)| := by
      rw [hsum_eq]
    _ = |(mangoldt_log_reciprocal_partial_sum (n : ℝ) -
          Real.log (Real.log (n : ℝ))) +
          (Real.log (Real.log (n : ℝ)) - Real.log (Real.log t))| := by
      ring_nf
    _ ≤ |mangoldt_log_reciprocal_partial_sum (n : ℝ) -
          Real.log (Real.log (n : ℝ))| +
        |Real.log (Real.log (n : ℝ)) - Real.log (Real.log t)| :=
      abs_add_le _ _
    _ ≤ C + Real.log (2 : ℝ) :=
      add_le_add hnat (by simpa [n] using hfloor)

lemma prime_reciprocal_mangoldt_log_bridge :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 2 ≤ t ->
      |(∑' p : ℕ,
          (prime_layer ∩ real_initial_segment t).indicator
            (fun p : ℕ => (1 : ℝ) / (p : ℝ)) p) -
        mangoldt_log_reciprocal_partial_sum t| ≤ C := by
  classical
  have h := (ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div
    (a := (0 : ZMod 1)))
  have hnonprime : Summable (fun n : ℕ =>
      (if Nat.Prime n then 0 else ArithmeticFunction.vonMangoldt n) / (n : ℝ)) := by
    simpa [ArithmeticFunction.vonMangoldt.residueClass, ZMod.natCast_eq_zero_iff] using h
  have hB : Summable (fun n : ℕ =>
      if 2 ≤ n ∧ ¬ Nat.Prime n then
        ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ))
      else 0) := by
    refine Summable.of_nonneg_of_le ?_ ?_
      ((hnonprime.mul_left ((Real.log (2 : ℝ))⁻¹)))
    · intro n
      split_ifs with hn
      · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (mul_nonneg (by positivity)
            (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega) : (1 : ℝ) ≤ n)))
      · norm_num
    · intro n
      by_cases hn : 2 ≤ n ∧ ¬ Nat.Prime n
      · rw [if_pos hn, if_neg hn.2]
        have hn2 : 2 ≤ n := hn.1
        have hnp : ¬ Nat.Prime n := hn.2
        have hn_pos : 0 < (n : ℝ) := by positivity
        have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
        have hlogn_pos : 0 < Real.log (n : ℝ) := by
          exact Real.log_pos
            (by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn2) : (1 : ℝ) < n)
        have hlog2_le : Real.log (2 : ℝ) ≤ Real.log (n : ℝ) := by
          exact Real.log_le_log (by norm_num) (by exact_mod_cast hn2 : (2 : ℝ) ≤ n)
        calc
          ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ))
              = (1 / Real.log (n : ℝ)) *
                  (ArithmeticFunction.vonMangoldt n / (n : ℝ)) := by
                field_simp [hn_pos.ne', hlogn_pos.ne']
          _ ≤ (Real.log (2 : ℝ))⁻¹ *
                (ArithmeticFunction.vonMangoldt n / (n : ℝ)) := by
                have hcoef : (Real.log (n : ℝ))⁻¹ ≤ (Real.log (2 : ℝ))⁻¹ := by
                  simpa [one_div] using one_div_le_one_div_of_le hlog2_pos hlog2_le
                have hbase : 0 ≤ ArithmeticFunction.vonMangoldt n / (n : ℝ) := by
                  exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg hn_pos.le
                simpa [one_div] using mul_le_mul_of_nonneg_right hcoef hbase
      · rw [if_neg hn]
        exact mul_nonneg
          (inv_nonneg.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le)
          (by
            by_cases hp : Nat.Prime n
            · rw [if_pos hp]
              exact div_nonneg le_rfl (Nat.cast_nonneg n)
            · rw [if_neg hp]
              exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n))
  let w : ℕ → ℝ := fun n => if Nat.Prime n then (1 : ℝ) / (n : ℝ) else 0
  let v : ℕ → ℝ := fun n =>
    if 2 ≤ n then ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) else 0
  let B : ℕ → ℝ := fun n =>
    if 2 ≤ n ∧ ¬ Nat.Prime n then
      ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ))
    else 0
  have hB' : Summable B := by
    simpa [B] using hB
  have hdiff_eq_B : (fun n : ℕ => |w n - v n|) = B := by
    funext n
    by_cases hp : Nat.Prime n
    · have hn2 : 2 ≤ n := hp.two_le
      have hn_pos : 0 < (n : ℝ) := by positivity
      have hlog_pos : 0 < Real.log (n : ℝ) := by
        exact Real.log_pos (by exact_mod_cast hp.one_lt : (1 : ℝ) < n)
      have hΛ : ArithmeticFunction.vonMangoldt n = Real.log (n : ℝ) :=
        ArithmeticFunction.vonMangoldt_apply_prime hp
      have hterm : (1 : ℝ) / (n : ℝ) -
          ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) = 0 := by
        rw [hΛ]
        field_simp [hn_pos.ne', hlog_pos.ne']
        ring
      have hterm' : (n : ℝ)⁻¹ -
          ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) = 0 := by
        simpa [one_div] using hterm
      simp [w, v, B, hp, hn2, hterm']
    · by_cases hn2 : 2 ≤ n
      · have hn_pos : 0 < (n : ℝ) := by
          exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hn2)
        have hlog_pos : 0 < Real.log (n : ℝ) := by
          exact Real.log_pos (by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn2) : (1 : ℝ) < n)
        have hterm_nonneg : 0 ≤
            ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) := by
          exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
            (mul_nonneg hn_pos.le hlog_pos.le)
        simp [w, v, B, hp, hn2, abs_of_nonneg hterm_nonneg]
      · simp [w, v, B, hp, hn2]
  have hdiff_summ : Summable (fun n : ℕ => |w n - v n|) := by
    rw [hdiff_eq_B]
    exact hB'
  refine ⟨∑' n : ℕ, B n, ?_, ?_⟩
  · exact tsum_nonneg fun n => by
      by_cases hn : 2 ≤ n ∧ ¬ Nat.Prime n
      · have hn_pos : 0 < (n : ℝ) := by
          exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hn.1)
        have hlog_pos : 0 < Real.log (n : ℝ) := by
          exact Real.log_pos (by
            exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn.1) : (1 : ℝ) < n)
        simp [B, hn, div_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (mul_nonneg hn_pos.le hlog_pos.le)]
      · simp [B, hn]
  · intro t ht
    have htransfer :=
      summable_error_limsup_transfer_truncated_error_bound hdiff_summ (Set.univ : Set ℕ) t
    have hprime_eq :
        (∑' p : ℕ,
          (prime_layer ∩ real_initial_segment t).indicator
            (fun p : ℕ => (1 : ℝ) / (p : ℝ)) p) =
        ∑' n : ℕ, ((Set.univ : Set ℕ) ∩ real_initial_segment t).indicator w n := by
      apply tsum_congr
      intro n
      by_cases hseg : n ∈ real_initial_segment t
      · by_cases hp : Nat.Prime n
        · simp [prime_layer, w, hseg, hp]
        · simp [prime_layer, w, hseg, hp]
      · simp [prime_layer, w, hseg]
    have hmangoldt_eq : mangoldt_log_reciprocal_partial_sum t =
        ∑' n : ℕ, ((Set.univ : Set ℕ) ∩ real_initial_segment t).indicator v n := by
      rw [mangoldt_log_reciprocal_partial_sum]
      apply tsum_congr
      intro n
      by_cases hn2 : 2 ≤ n
      · have hn1 : 1 ≤ n := by omega
        by_cases hle : (n : ℝ) ≤ t
        · simp [v, real_initial_segment, hn2, hn1, hle]
        · simp [v, real_initial_segment, hn2, hle]
      · by_cases hseg : n ∈ real_initial_segment t
        · simp [v, hseg, hn2]
        · simp [v, hseg, hn2]
    calc
      |(∑' p : ℕ,
          (prime_layer ∩ real_initial_segment t).indicator
            (fun p : ℕ => (1 : ℝ) / (p : ℝ)) p) -
        mangoldt_log_reciprocal_partial_sum t| =
          |(∑' n : ℕ, ((Set.univ : Set ℕ) ∩ real_initial_segment t).indicator w n) -
            (∑' n : ℕ, ((Set.univ : Set ℕ) ∩ real_initial_segment t).indicator v n)| := by
            rw [hprime_eq, hmangoldt_eq]
      _ ≤ ∑' n : ℕ, |w n - v n| := htransfer
      _ = ∑' n : ℕ, B n := by rw [hdiff_eq_B]

lemma mertens_prime_reciprocal :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 2 ≤ t ->
      |(∑' p : ℕ,
          (prime_layer ∩ real_initial_segment t).indicator
            (fun p : ℕ => (1 : ℝ) / (p : ℝ)) p) -
        Real.log (Real.log t)| ≤ C := by
  obtain ⟨C₁, hC₁_nonneg, hC₁⟩ := mangoldt_log_reciprocal_partial_summation
  obtain ⟨C₂, hC₂_nonneg, hC₂⟩ := prime_reciprocal_mangoldt_log_bridge
  refine ⟨C₂ + C₁, add_nonneg hC₂_nonneg hC₁_nonneg, ?_⟩
  intro t ht
  have hbridge := hC₂ t ht
  have hmangoldt := hC₁ t ht
  calc
    |(∑' p : ℕ,
        (prime_layer ∩ real_initial_segment t).indicator
          (fun p : ℕ => (1 : ℝ) / (p : ℝ)) p) -
      Real.log (Real.log t)| =
        |((∑' p : ℕ,
            (prime_layer ∩ real_initial_segment t).indicator
              (fun p : ℕ => (1 : ℝ) / (p : ℝ)) p) -
          mangoldt_log_reciprocal_partial_sum t) +
          (mangoldt_log_reciprocal_partial_sum t - Real.log (Real.log t))| := by
          congr 1
          ring
    _ ≤ |(∑' p : ℕ,
          (prime_layer ∩ real_initial_segment t).indicator
            (fun p : ℕ => (1 : ℝ) / (p : ℝ)) p) -
        mangoldt_log_reciprocal_partial_sum t| +
        |mangoldt_log_reciprocal_partial_sum t - Real.log (Real.log t)| :=
      abs_add_le _ _
    _ ≤ C₂ + C₁ := add_le_add hbridge hmangoldt

lemma mangoldt_adjoint_erdos_weight_le_log_increment_local (n : ℕ) (hn : 2 ≤ n) :
    erdos_weight n ≤
      (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) / Real.log (n : ℝ) := by
  have hn_pos : 0 < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hn)
  have hn_one : 1 < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hn)
  have hn_sub_pos_nat : 0 < n - 1 := by omega
  have hn_sub_pos : 0 < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hn_sub_pos_nat
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_one
  have hratio_pos : 0 < (n : ℝ) / ((n - 1 : ℕ) : ℝ) := div_pos hn_pos hn_sub_pos
  have hlog_lower : 1 / (n : ℝ) ≤ Real.log ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
    have hbase := Real.one_sub_inv_le_log_of_pos hratio_pos
    have hleft : 1 - ((n : ℝ) / ((n - 1 : ℕ) : ℝ))⁻¹ = 1 / (n : ℝ) := by
      have hsub_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        norm_num [Nat.cast_sub (by omega : 1 ≤ n)]
      rw [hsub_cast]
      field_simp [hn_pos.ne', sub_ne_zero.mpr (ne_of_gt hn_one)]
      nlinarith
    rw [hleft] at hbase
    simpa [one_div] using hbase
  have hlog_div : Real.log ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) =
      Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ) := by
    rw [Real.log_div hn_pos.ne' hn_sub_pos.ne']
  rw [erdos_weight]
  calc
    1 / ((n : ℝ) * Real.log (n : ℝ)) = (1 / (n : ℝ)) / Real.log (n : ℝ) := by ring
    _ ≤ Real.log ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) / Real.log (n : ℝ) := by
      exact div_le_div_of_nonneg_right hlog_lower hlog_pos.le
    _ = (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) / Real.log (n : ℝ) := by
      rw [hlog_div]

lemma mangoldt_adjoint_erdos_weight_natural_terminal_sum_bound_local :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 2 ≤ N ->
      (∑ n ∈ Finset.Ico 2 (N + 1), erdos_weight n) ≤
        K + Real.log (Real.log (N : ℝ)) := by
  obtain ⟨K, hK_nonneg, hK⟩ := mangoldt_log_reciprocal_main_term_bound
  refine ⟨K, hK_nonneg, ?_⟩
  intro N hN
  let main : ℕ → ℝ := fun q =>
    (Real.log (q : ℝ) - Real.log ((q - 1 : ℕ) : ℝ)) / Real.log (q : ℝ)
  have hsum_le : (∑ n ∈ Finset.Ico 2 (N + 1), erdos_weight n) ≤
      ∑ q ∈ Finset.Ico 2 (N + 1), main q := by
    refine Finset.sum_le_sum ?_
    intro n hn
    exact mangoldt_adjoint_erdos_weight_le_log_increment_local n (Finset.mem_Ico.mp hn).1
  have hmain_bound := hK N hN
  have hmain_le : (∑ q ∈ Finset.Ico 2 (N + 1), main q) ≤
      K + Real.log (Real.log (N : ℝ)) := by
    have hle_abs :
        (∑ q ∈ Finset.Ico 2 (N + 1), main q) - Real.log (Real.log (N : ℝ)) ≤
          |(∑ q ∈ Finset.Ico 2 (N + 1), main q) - Real.log (Real.log (N : ℝ))| :=
      le_abs_self _
    linarith
  exact hsum_le.trans hmain_le

lemma mangoldt_adjoint_card_factors_le_prime_power_divisor_count_local
    (n N : ℕ) (hn_two : 2 ≤ n) (hnN : n ≤ N) :
    ArithmeticFunction.cardFactors n ≤
      ∑ p ∈ Finset.Ico 2 (N + 1),
        if Nat.Prime p then
          ∑ j ∈ Finset.Icc 1 N, if p ^ j ∣ n then 1 else 0
        else 0 := by
  classical
  have hn_ne : n ≠ 0 := by omega
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization]
  change n.factorization.sum (fun p k => k) ≤
      ∑ p ∈ Finset.Ico 2 (N + 1),
        if Nat.Prime p then
          ∑ j ∈ Finset.Icc 1 N, if p ^ j ∣ n then 1 else 0
        else 0
  calc
    n.factorization.sum (fun p k => k) =
        ∑ p ∈ n.factorization.support, n.factorization p := by rfl
    _ ≤ ∑ p ∈ n.factorization.support,
        (if Nat.Prime p then
          ∑ j ∈ Finset.Icc 1 N, if p ^ j ∣ n then 1 else 0
        else 0) := by
        refine Finset.sum_le_sum ?_
        intro p hp
        have hp_mem_primeFactors : p ∈ n.primeFactors := by simpa using hp
        have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp_mem_primeFactors).1
        have hp_exp_le_N : n.factorization p ≤ N := by
          exact (le_of_lt (Nat.factorization_lt p hn_ne)).trans hnN
        rw [if_pos hp_prime]
        calc
          n.factorization p = ∑ j ∈ Finset.Icc 1 (n.factorization p), 1 := by
            simp
          _ ≤ ∑ j ∈ Finset.Icc 1 N, if p ^ j ∣ n then 1 else 0 := by
            have hleft_eq : (∑ j ∈ Finset.Icc 1 (n.factorization p), 1) =
                ∑ j ∈ Finset.Icc 1 (n.factorization p), if p ^ j ∣ n then 1 else 0 := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              have hj_le : j ≤ n.factorization p := (Finset.mem_Icc.mp hj).2
              have hdvd : p ^ j ∣ n := (hp_prime.pow_dvd_iff_le_factorization hn_ne).mpr hj_le
              simp [hdvd]
            rw [hleft_eq]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
            · intro j hj
              exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
                (Finset.mem_Icc.mp hj).2.trans hp_exp_le_N⟩
            · intro j hjN hjnot
              by_cases hdvd : p ^ j ∣ n <;> simp [hdvd]
    _ ≤ ∑ p ∈ Finset.Ico 2 (N + 1),
        (if Nat.Prime p then
          ∑ j ∈ Finset.Icc 1 N, if p ^ j ∣ n then 1 else 0
        else 0) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro p hp
          have hp_mem_primeFactors : p ∈ n.primeFactors := by simpa using hp
          have hpdvd : p ∣ n := (Nat.mem_primeFactors.mp hp_mem_primeFactors).2.1
          have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp_mem_primeFactors).1
          have hp_two : 2 ≤ p := hp_prime.two_le
          have hp_le_n : p ≤ n := Nat.le_of_dvd (by omega) hpdvd
          exact Finset.mem_Ico.mpr ⟨hp_two, Nat.lt_succ_iff.mpr (hp_le_n.trans hnN)⟩
        · intro p hpI hpnot
          by_cases hp_prime : Nat.Prime p
          · simp [hp_prime]
          · simp [hp_prime]

lemma mangoldt_adjoint_erdos_weight_mul_le_local (q m : ℕ) (hq : 2 ≤ q) (hm : 1 ≤ m) :
    erdos_weight (q * m) ≤
      (1 / (q : ℝ)) * (if m = 1 then 1 / Real.log (2 : ℝ) else erdos_weight m) := by
  have hq_pos : 0 < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hq)
  have hq_one : 1 < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hq)
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hqm_pos : 0 < ((q * m : ℕ) : ℝ) := by positivity
  have hqm_one : 1 < ((q * m : ℕ) : ℝ) := by
    have hqm_two : 2 ≤ q * m := Nat.mul_le_mul hq hm
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hqm_two)
  have hlogqm_pos : 0 < Real.log ((q * m : ℕ) : ℝ) := Real.log_pos hqm_one
  by_cases hm_one : m = 1
  · subst m
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hlog2_le : Real.log (2 : ℝ) ≤ Real.log (q : ℝ) := by
      exact Real.log_le_log (by norm_num) (by exact_mod_cast hq : (2 : ℝ) ≤ q)
    rw [erdos_weight]
    simp only [mul_one, one_div, mul_inv_rev, ↓reduceIte, ge_iff_le]
    have hinv_log_le : (Real.log (q : ℝ))⁻¹ ≤ (Real.log (2 : ℝ))⁻¹ := by
      simpa [one_div] using one_div_le_one_div_of_le hlog2_pos hlog2_le
    calc
      (Real.log (q : ℝ))⁻¹ * (q : ℝ)⁻¹ ≤
          (Real.log (2 : ℝ))⁻¹ * (q : ℝ)⁻¹ := by
        exact mul_le_mul_of_nonneg_right hinv_log_le (inv_nonneg.mpr hq_pos.le)
      _ = (q : ℝ)⁻¹ * (Real.log (2 : ℝ))⁻¹ := by ring
  · have hm_two : 2 ≤ m := by omega
    have hm_one_real : 1 < (m : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hm_two)
    have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm_one_real
    have hm_le_qm_nat : m ≤ q * m := by
      simpa [one_mul] using Nat.mul_le_mul_right m (by omega : 1 ≤ q)
    have hm_le_qm : (m : ℝ) ≤ ((q * m : ℕ) : ℝ) := by exact_mod_cast hm_le_qm_nat
    have hlogm_le : Real.log (m : ℝ) ≤ Real.log ((q * m : ℕ) : ℝ) :=
      Real.log_le_log hm_pos hm_le_qm
    rw [erdos_weight]
    simp only [Nat.cast_mul, one_div, mul_inv_rev, mul_ite, ge_iff_le]
    rw [if_neg hm_one]
    rw [erdos_weight]
    simp only [one_div, mul_inv_rev]
    have hinv_log_le :
        (Real.log ((q : ℝ) * (m : ℝ)))⁻¹ ≤ (Real.log (m : ℝ))⁻¹ := by
      have hlogqm_eq :
          Real.log ((q : ℝ) * (m : ℝ)) = Real.log ((q * m : ℕ) : ℝ) := by
        norm_num
      rw [hlogqm_eq]
      simpa [one_div] using one_div_le_one_div_of_le hlogm_pos hlogm_le
    have hcoef_nonneg : 0 ≤ (m : ℝ)⁻¹ * (q : ℝ)⁻¹ := by positivity
    calc
      (Real.log ((q : ℝ) * (m : ℝ)))⁻¹ * ((m : ℝ)⁻¹ * (q : ℝ)⁻¹) ≤
          (Real.log (m : ℝ))⁻¹ * ((m : ℝ)⁻¹ * (q : ℝ)⁻¹) := by
        exact mul_le_mul_of_nonneg_right hinv_log_le hcoef_nonneg
      _ = (q : ℝ)⁻¹ * ((Real.log (m : ℝ))⁻¹ * (m : ℝ)⁻¹) := by ring

lemma mangoldt_adjoint_erdos_weight_multiples_sum_le_local (q N : ℕ) (hq : 2 ≤ q) :
    (∑ n ∈ Finset.Ico 2 (N + 1), if q ∣ n then erdos_weight n else 0) ≤
      (1 / (q : ℝ)) *
        (1 / Real.log (2 : ℝ) + ∑ m ∈ Finset.Ico 2 (N + 1), erdos_weight m) := by
  classical
  let S : Finset ℕ := (Finset.Ico 2 (N + 1)).filter (fun n => q ∣ n)
  let T : Finset ℕ := (Finset.Icc 1 N).filter (fun m => q * m ∈ Finset.Ico 2 (N + 1))
  have hleft : (∑ n ∈ Finset.Ico 2 (N + 1), if q ∣ n then erdos_weight n else 0) =
      ∑ n ∈ S, erdos_weight n := by
    dsimp [S]
    rw [← Finset.sum_filter]
  have hbij : (∑ n ∈ S, erdos_weight n) = ∑ m ∈ T, erdos_weight (q * m) := by
    refine Finset.sum_bij' (fun n _ => n / q) (fun m _ => q * m) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      dsimp [S, T] at hn ⊢
      simp only [Finset.mem_filter] at hn ⊢
      rcases hn with ⟨hnI, hdvd⟩
      rcases Finset.mem_Ico.mp hnI with ⟨hn_two, hn_lt⟩
      have hq_pos_nat : 0 < q := by omega
      have hq_le_n : q ≤ n := Nat.le_of_dvd (by omega) hdvd
      have hdiv_pos : 1 ≤ n / q := Nat.div_pos hq_le_n hq_pos_nat
      constructor
      · exact Finset.mem_Icc.mpr ⟨hdiv_pos, (Nat.div_le_self n q).trans (Nat.le_of_lt_succ hn_lt)⟩
      · have hmul : q * (n / q) = n := by
          rw [mul_comm]
          exact Nat.div_mul_cancel hdvd
        simpa [hmul] using hnI
    · intro m hm
      dsimp [S, T] at hm ⊢
      simp only [Finset.mem_filter] at hm ⊢
      exact ⟨hm.2, dvd_mul_right q m⟩
    · intro n hn
      dsimp [S] at hn
      simp only [Finset.mem_filter] at hn
      have hdvd : q ∣ n := hn.2
      simpa [mul_comm] using Nat.div_mul_cancel hdvd
    · intro m hm
      have hq_pos_nat : 0 < q := by omega
      exact Nat.mul_div_right m hq_pos_nat
    · intro n hn
      dsimp [S] at hn
      simp only [Finset.mem_filter] at hn
      have hdvd : q ∣ n := hn.2
      have hmul : q * (n / q) = n := by simpa [mul_comm] using Nat.div_mul_cancel hdvd
      simp [hmul]
  have hpoint : ∀ m ∈ T,
      erdos_weight (q * m) ≤
        (1 / (q : ℝ)) * (if m = 1 then 1 / Real.log (2 : ℝ) else erdos_weight m) := by
    intro m hm
    dsimp [T] at hm
    have hm_one : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    exact mangoldt_adjoint_erdos_weight_mul_le_local q m hq hm_one
  have hT_le : (∑ m ∈ T, erdos_weight (q * m)) ≤
      ∑ m ∈ T, (1 / (q : ℝ)) * (if m = 1 then 1 / Real.log (2 : ℝ) else erdos_weight m) := by
    exact Finset.sum_le_sum hpoint
  have hT_subset : T ⊆ Finset.Icc 1 N := by
    intro m hm
    exact (Finset.mem_filter.mp hm).1
  have hnonneg_extra : ∀ m ∈ Finset.Icc 1 N, m ∉ T ->
      0 ≤ (1 / (q : ℝ)) * (if m = 1 then 1 / Real.log (2 : ℝ) else erdos_weight m) := by
    intro m hm hmnot
    apply mul_nonneg
    · positivity
    · by_cases hm1 : m = 1
      · rw [if_pos hm1]
        exact div_nonneg zero_le_one (le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
      · have hm_two : 2 ≤ m := by
          have hm_ge_one : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          omega
        rw [if_neg hm1]
        have hm_pos : 0 < (m : ℝ) := by
          exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hm_two)
        have hlog_pos : 0 < Real.log (m : ℝ) := by
          exact Real.log_pos
            (by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hm_two) : (1 : ℝ) < m)
        rw [erdos_weight]
        exact div_nonneg zero_le_one (mul_nonneg hm_pos.le hlog_pos.le)
  have hT_enlarge : (∑ m ∈ T,
      (1 / (q : ℝ)) * (if m = 1 then 1 / Real.log (2 : ℝ) else erdos_weight m)) ≤
      ∑ m ∈ Finset.Icc 1 N,
        (1 / (q : ℝ)) * (if m = 1 then 1 / Real.log (2 : ℝ) else erdos_weight m) := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hT_subset hnonneg_extra
  have hIcc_bound : (∑ m ∈ Finset.Icc 1 N,
        (1 / (q : ℝ)) * (if m = 1 then 1 / Real.log (2 : ℝ) else erdos_weight m)) ≤
      (1 / (q : ℝ)) *
        (1 / Real.log (2 : ℝ) + ∑ m ∈ Finset.Ico 2 (N + 1), erdos_weight m) := by
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      (∑ m ∈ Finset.Icc 1 N, if m = 1 then 1 / Real.log (2 : ℝ) else erdos_weight m) ≤
          (if 1 ∈ Finset.Icc 1 N then 1 / Real.log (2 : ℝ) else 0) +
            ∑ m ∈ (Finset.Icc 1 N).erase 1, erdos_weight m := by
        by_cases hmem : 1 ∈ Finset.Icc 1 N
        · have hsum_erase :
              (∑ m ∈ (Finset.Icc 1 N).erase 1,
                if m = 1 then 1 / Real.log (2 : ℝ) else erdos_weight m) =
              ∑ m ∈ (Finset.Icc 1 N).erase 1, erdos_weight m := by
            refine Finset.sum_congr rfl ?_
            intro m hm
            have hm_ne : m ≠ 1 := Finset.ne_of_mem_erase hm
            simp [hm_ne]
          rw [← Finset.sum_erase_add _ _ hmem, hsum_erase]
          simp only [Finset.Icc_erase_left, one_div, Finset.mem_Icc, Std.le_refl,
            true_and]
          have hN : 1 ≤ N := (Finset.mem_Icc.mp hmem).2
          rw [if_pos hN]
          rw [if_true]
          rw [add_comm (∑ x ∈ Finset.Ioc 1 N, erdos_weight x) ((Real.log 2)⁻¹)]
        · have herase : (Finset.Icc 1 N).erase 1 = Finset.Icc 1 N := by
            exact Finset.erase_eq_of_notMem hmem
          have hempty : Finset.Icc 1 N = ∅ := by
            ext m
            simp [Finset.mem_Icc] at hmem ⊢
            omega
          simp [hempty]
      _ ≤ 1 / Real.log (2 : ℝ) + ∑ m ∈ Finset.Ico 2 (N + 1), erdos_weight m := by
        apply add_le_add
        · by_cases hmem : 1 ∈ Finset.Icc 1 N
          · rw [if_pos hmem]
          · rw [if_neg hmem]
            exact div_nonneg zero_le_one
              (le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
        · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro m hm
            have hmIcc := Finset.mem_of_mem_erase hm
            have hm_ne : m ≠ 1 := Finset.ne_of_mem_erase hm
            rcases Finset.mem_Icc.mp hmIcc with ⟨hm_ge_one, hm_le_N⟩
            have hm_two : 2 ≤ m := by omega
            exact Finset.mem_Ico.mpr ⟨hm_two, Nat.lt_succ_iff.mpr hm_le_N⟩
          · intro m hmIco hmnot
            rw [erdos_weight]
            positivity
  rw [hleft, hbij]
  exact (hT_le.trans hT_enlarge).trans hIcc_bound

lemma mangoldt_adjoint_prime_power_reciprocal_sum_le_prime_sum_local (N : ℕ) :
    (∑ p ∈ Finset.Ico 2 (N + 1),
        if Nat.Prime p then ∑ j ∈ Finset.Icc 1 N, ((1 : ℝ) / (p : ℝ)) ^ j else 0) ≤
      2 * (∑' p : ℕ,
        (prime_layer ∩ real_initial_segment (N : ℝ)).indicator
          (fun p : ℕ => (1 : ℝ) / (p : ℝ)) p) := by
  classical
  have hprime_finite :
      (∑' p : ℕ,
        (prime_layer ∩ real_initial_segment (N : ℝ)).indicator
          (fun p : ℕ => (1 : ℝ) / (p : ℝ)) p) =
        ∑ p ∈ Finset.Ico 2 (N + 1), if Nat.Prime p then (1 : ℝ) / (p : ℝ) else 0 := by
    rw [tsum_eq_sum (s := Finset.Ico 2 (N + 1))]
    · refine Finset.sum_congr rfl ?_
      intro p hpI
      rcases Finset.mem_Ico.mp hpI with ⟨hp_two, hp_lt⟩
      have hp_one : 1 ≤ p := by omega
      have hp_le_N : p ≤ N := Nat.lt_succ_iff.mp hp_lt
      have hp_le_N_real : (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hp_le_N
      by_cases hp_prime : Nat.Prime p
      · have hpseg : p ∈ prime_layer ∩ real_initial_segment (N : ℝ) :=
          ⟨hp_prime, hp_one, hp_le_N_real⟩
        simp [Set.indicator_of_mem hpseg, hp_prime]
      · have hpnotseg : p ∉ prime_layer ∩ real_initial_segment (N : ℝ) := by
          intro h
          exact hp_prime h.1
        simp [Set.indicator_of_notMem hpnotseg, hp_prime]
    · intro p hpnot
      by_cases hpseg : p ∈ prime_layer ∩ real_initial_segment (N : ℝ)
      · have hp_prime : Nat.Prime p := hpseg.1
        have hp_two : 2 ≤ p := hp_prime.two_le
        have hp_le_N : p ≤ N := by exact_mod_cast hpseg.2.2
        exact False.elim (hpnot (Finset.mem_Ico.mpr ⟨hp_two, Nat.lt_succ_iff.mpr hp_le_N⟩))
      · simp [Set.indicator_of_notMem hpseg]
  have hpoint : ∀ p ∈ Finset.Ico 2 (N + 1),
      (if Nat.Prime p then ∑ j ∈ Finset.Icc 1 N, ((1 : ℝ) / (p : ℝ)) ^ j else 0) ≤
        2 * (if Nat.Prime p then (1 : ℝ) / (p : ℝ) else 0) := by
    intro p hpI
    by_cases hp_prime : Nat.Prime p
    · have hp_two : 2 ≤ p := hp_prime.two_le
      have hp_pos : 0 < (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hp_two)
      have hp_ge_two : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_two
      have hbase_nonneg : 0 ≤ (1 : ℝ) / (p : ℝ) := by positivity
      have hbase_lt_one : (1 : ℝ) / (p : ℝ) < 1 := by
        rw [div_lt_one₀ hp_pos]
        exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hp_two)
      have hIcc_eq :
          (∑ j ∈ Finset.Icc 1 N, ((1 : ℝ) / (p : ℝ)) ^ j) =
            ∑ j ∈ Finset.Ico 1 (N + 1), ((1 : ℝ) / (p : ℝ)) ^ j := by
        refine Finset.sum_congr ?_ ?_
        · ext j
          simp [Finset.mem_Icc, Finset.mem_Ico]
        · intro j hj
          rfl
      have hgeom := geom_sum_Ico_le_of_lt_one (m := 1) (n := N + 1) hbase_nonneg hbase_lt_one
      have hgeom' :
          (∑ j ∈ Finset.Icc 1 N, ((1 : ℝ) / (p : ℝ)) ^ j) ≤
            ((1 : ℝ) / (p : ℝ)) / (1 - (1 : ℝ) / (p : ℝ)) := by
        rw [hIcc_eq]
        simpa [one_div, inv_pow] using hgeom
      have hmajor : ((1 : ℝ) / (p : ℝ)) / (1 - (1 : ℝ) / (p : ℝ)) ≤
          2 * ((1 : ℝ) / (p : ℝ)) := by
        have hp_minus_pos : 0 < (p : ℝ) - 1 := by linarith
        have hden_pos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by
          rw [sub_pos]
          exact hbase_lt_one
        field_simp [hp_pos.ne', hden_pos.ne', hp_minus_pos.ne']
        nlinarith
      simpa [hp_prime] using hgeom'.trans hmajor
    · simp [hp_prime]
  calc
    (∑ p ∈ Finset.Ico 2 (N + 1),
        if Nat.Prime p then ∑ j ∈ Finset.Icc 1 N, ((1 : ℝ) / (p : ℝ)) ^ j else 0) ≤
        ∑ p ∈ Finset.Ico 2 (N + 1), 2 * (if Nat.Prime p then (1 : ℝ) / (p : ℝ) else 0) := by
      exact Finset.sum_le_sum hpoint
    _ = 2 * (∑ p ∈ Finset.Ico 2 (N + 1), if Nat.Prime p then (1 : ℝ) / (p : ℝ) else 0) := by
      rw [Finset.mul_sum]
    _ = 2 * (∑' p : ℕ,
        (prime_layer ∩ real_initial_segment (N : ℝ)).indicator
          (fun p : ℕ => (1 : ℝ) / (p : ℝ)) p) := by
      rw [hprime_finite]

lemma mangoldt_adjoint_card_factors_erdos_natural_product_bound_local (N : ℕ) :
    (∑ n ∈ Finset.Ico 2 (N + 1),
        ((((ArithmeticFunction.cardFactors n : ℕ) + 1 : ℕ) : ℝ) * erdos_weight n)) ≤
      4 *
        (1 / Real.log (2 : ℝ) + ∑ m ∈ Finset.Ico 2 (N + 1), erdos_weight m) *
          (∑' p : ℕ,
            (prime_layer ∩ real_initial_segment (N : ℝ)).indicator
              (fun p : ℕ => (1 : ℝ) / (p : ℝ)) p) := by
  classical
  let I : Finset ℕ := Finset.Ico 2 (N + 1)
  let J : Finset ℕ := Finset.Icc 1 N
  let E : ℝ := 1 / Real.log (2 : ℝ) + ∑ m ∈ I, erdos_weight m
  let P : ℝ := ∑' p : ℕ,
    (prime_layer ∩ real_initial_segment (N : ℝ)).indicator
      (fun p : ℕ => (1 : ℝ) / (p : ℝ)) p
  have hE_nonneg : 0 ≤ E := by
    dsimp [E, I]
    apply add_nonneg
    · positivity
    · refine Finset.sum_nonneg ?_
      intro m hm
      rw [erdos_weight]
      positivity
  have hpoint : ∀ n ∈ I,
      ((((ArithmeticFunction.cardFactors n : ℕ) + 1 : ℕ) : ℝ) * erdos_weight n) ≤
        2 * (∑ p ∈ I,
          if Nat.Prime p then ∑ j ∈ J, if p ^ j ∣ n then erdos_weight n else 0 else 0) := by
    intro n hnI
    rcases Finset.mem_Ico.mp hnI with ⟨hn_two, hn_lt⟩
    have hn_le_N : n ≤ N := Nat.lt_succ_iff.mp hn_lt
    have homega_pos : 1 ≤ ArithmeticFunction.cardFactors n := by
      exact Nat.succ_le_of_lt (ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (by omega : 1 < n))
    have hcoeff_le_nat :
        ArithmeticFunction.cardFactors n + 1 ≤ 2 * ArithmeticFunction.cardFactors n := by
      nlinarith
    have hcount :=
      mangoldt_adjoint_card_factors_le_prime_power_divisor_count_local n N hn_two hn_le_N
    have herd_nonneg : 0 ≤ erdos_weight n := by
      rw [erdos_weight]
      positivity
    have hcoeff_le : ((((ArithmeticFunction.cardFactors n : ℕ) + 1 : ℕ) : ℝ)) ≤
        2 * (∑ p ∈ I,
          if Nat.Prime p then ∑ j ∈ J, if p ^ j ∣ n then 1 else 0 else 0 : ℕ) := by
      have hcount2 : ArithmeticFunction.cardFactors n + 1 ≤
          2 * (∑ p ∈ I,
            if Nat.Prime p then ∑ j ∈ J, if p ^ j ∣ n then 1 else 0 else 0 : ℕ) := by
        exact hcoeff_le_nat.trans (Nat.mul_le_mul_left 2 hcount)
      exact_mod_cast hcount2
    calc
      ((((ArithmeticFunction.cardFactors n : ℕ) + 1 : ℕ) : ℝ) * erdos_weight n) ≤
          (2 * (∑ p ∈ I,
            if Nat.Prime p then ∑ j ∈ J, if p ^ j ∣ n then 1 else 0 else 0 : ℕ) : ℝ) *
            erdos_weight n := by
        exact mul_le_mul_of_nonneg_right hcoeff_le herd_nonneg
      _ = 2 * (∑ p ∈ I,
          if Nat.Prime p then ∑ j ∈ J, if p ^ j ∣ n then erdos_weight n else 0 else 0) := by
        have hcast_mul :
            ((∑ p ∈ I,
              if Nat.Prime p then ∑ j ∈ J, if p ^ j ∣ n then 1 else 0 else 0 : ℕ) : ℝ) *
              erdos_weight n =
            ∑ p ∈ I,
              if Nat.Prime p then ∑ j ∈ J, if p ^ j ∣ n then erdos_weight n else 0
              else 0 := by
          rw [Nat.cast_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro p hp
          by_cases hp_prime : Nat.Prime p
          · rw [if_pos hp_prime]
            rw [if_pos hp_prime]
            conv_rhs => rw [← Finset.sum_filter]
            rw [Finset.sum_const]
            simp [nsmul_eq_mul]
          · simp [hp_prime]
        calc
          (2 * (∑ p ∈ I,
            if Nat.Prime p then ∑ j ∈ J, if p ^ j ∣ n then 1 else 0 else 0 : ℕ) : ℝ) *
              erdos_weight n =
              2 * (((∑ p ∈ I,
                if Nat.Prime p then ∑ j ∈ J, if p ^ j ∣ n then 1 else 0 else 0 : ℕ) : ℝ) *
                  erdos_weight n) := by ring
          _ = 2 * (∑ p ∈ I,
              if Nat.Prime p then ∑ j ∈ J, if p ^ j ∣ n then erdos_weight n else 0 else 0) := by
            rw [hcast_mul]
  have hsum_point :
      (∑ n ∈ I,
        ((((ArithmeticFunction.cardFactors n : ℕ) + 1 : ℕ) : ℝ) * erdos_weight n)) ≤
        ∑ n ∈ I, 2 * (∑ p ∈ I,
          if Nat.Prime p then ∑ j ∈ J, if p ^ j ∣ n then erdos_weight n else 0 else 0) := by
    exact Finset.sum_le_sum hpoint
  have hcomm :
      (∑ n ∈ I, ∑ p ∈ I,
          if Nat.Prime p then ∑ j ∈ J, if p ^ j ∣ n then erdos_weight n else 0 else 0) =
        ∑ p ∈ I, if Nat.Prime p then
          ∑ j ∈ J, ∑ n ∈ I, if p ^ j ∣ n then erdos_weight n else 0
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro p hp
    by_cases hp_prime : Nat.Prime p
    · simp only [hp_prime, if_true]
      rw [Finset.sum_comm]
    · simp only [hp_prime, if_false, Finset.sum_const_zero]
  have hinner :
      (∑ p ∈ I, if Nat.Prime p then
          ∑ j ∈ J, ∑ n ∈ I, if p ^ j ∣ n then erdos_weight n else 0
        else 0) ≤
        E * (∑ p ∈ I,
          if Nat.Prime p then ∑ j ∈ J, ((1 : ℝ) / (p : ℝ)) ^ j else 0) := by
    calc
      (∑ p ∈ I, if Nat.Prime p then
          ∑ j ∈ J, ∑ n ∈ I, if p ^ j ∣ n then erdos_weight n else 0
        else 0) ≤
          ∑ p ∈ I, if Nat.Prime p then ∑ j ∈ J, ((1 : ℝ) / (p : ℝ)) ^ j * E else 0 := by
        refine Finset.sum_le_sum ?_
        intro p hpI
        by_cases hp_prime : Nat.Prime p
        · rw [if_pos hp_prime, if_pos hp_prime]
          refine Finset.sum_le_sum ?_
          intro j hjJ
          rcases Finset.mem_Icc.mp hjJ with ⟨hj_one, hj_le_N⟩
          have hp_two : 2 ≤ p := hp_prime.two_le
          have hq_two : 2 ≤ p ^ j := by
            have hj_ne : j ≠ 0 := by omega
            have hp_pow_ge : p ≤ p ^ j := Nat.le_self_pow hj_ne p
            exact hp_two.trans hp_pow_ge
          have hmult := mangoldt_adjoint_erdos_weight_multiples_sum_le_local (p ^ j) N hq_two
          have hpow_eq : (1 / ((p ^ j : ℕ) : ℝ)) = ((1 : ℝ) / (p : ℝ)) ^ j := by
            rw [Nat.cast_pow]
            simp [one_div, inv_pow]
          dsimp [E, I] at hmult ⊢
          simpa [hpow_eq, mul_comm, mul_left_comm, mul_assoc] using hmult
        · simp [hp_prime]
      _ = E * (∑ p ∈ I,
          if Nat.Prime p then ∑ j ∈ J, ((1 : ℝ) / (p : ℝ)) ^ j else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro p hp
        by_cases hp_prime : Nat.Prime p
        · simp [hp_prime, Finset.mul_sum, mul_comm]
        · simp [hp_prime]
  have hpp := mangoldt_adjoint_prime_power_reciprocal_sum_le_prime_sum_local N
  calc
    (∑ n ∈ I,
        ((((ArithmeticFunction.cardFactors n : ℕ) + 1 : ℕ) : ℝ) * erdos_weight n)) ≤
        ∑ n ∈ I, 2 * (∑ p ∈ I,
          if Nat.Prime p then ∑ j ∈ J, if p ^ j ∣ n then erdos_weight n else 0 else 0) := hsum_point
    _ = 2 * (∑ n ∈ I, ∑ p ∈ I,
          if Nat.Prime p then ∑ j ∈ J, if p ^ j ∣ n then erdos_weight n else 0 else 0) := by
      rw [Finset.mul_sum]
    _ = 2 * (∑ p ∈ I, if Nat.Prime p then
          ∑ j ∈ J, ∑ n ∈ I, if p ^ j ∣ n then erdos_weight n else 0
        else 0) := by
      rw [hcomm]
    _ ≤ 2 * (E * (∑ p ∈ I,
          if Nat.Prime p then ∑ j ∈ J, ((1 : ℝ) / (p : ℝ)) ^ j else 0)) := by
      exact mul_le_mul_of_nonneg_left hinner (by norm_num)
    _ ≤ 2 * (E * (2 * P)) := by
      dsimp [P]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpp hE_nonneg) (by norm_num)
    _ = 4 * E * P := by ring

lemma mangoldt_adjoint_card_factors_erdos_real_terminal_sum_bound_local :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x in Filter.atTop,
      (∑' n : ℕ,
        (real_initial_segment x).indicator
          (fun n : ℕ =>
            ((((ArithmeticFunction.cardFactors n : ℕ) + 1 : ℕ) : ℝ) *
              erdos_weight n)) n) ≤
        K * (Real.log (Real.log x)) ^ 2 := by
  obtain ⟨B, hB_nonneg, hB⟩ := mangoldt_adjoint_erdos_weight_natural_terminal_sum_bound_local
  obtain ⟨C, hC_nonneg, hC⟩ := mertens_prime_reciprocal
  let A : ℝ := 1 / Real.log (2 : ℝ) + B
  let K : ℝ := 4 * (A + 1) * (C + 1)
  refine ⟨K, ?_, ?_⟩
  · dsimp [K, A]
    positivity
  have hloglog : Filter.Tendsto (fun x : ℝ => Real.log (Real.log x)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards
    [Filter.eventually_ge_atTop (3 : ℝ), hloglog.eventually_ge_atTop (1 : ℝ)] with
    x hx hll
  let N : ℕ := ⌊x⌋₊
  have hx_nonneg : 0 ≤ x := by linarith
  have hN_two : 2 ≤ N := by
    simpa [N] using Nat.le_floor (by linarith : (2 : ℝ) ≤ x)
  have hN_le_x : (N : ℝ) ≤ x := by
    simpa [N] using Nat.floor_le hx_nonneg
  have hsum_eq :
      (∑' n : ℕ,
        (real_initial_segment x).indicator
          (fun n : ℕ =>
            ((((ArithmeticFunction.cardFactors n : ℕ) + 1 : ℕ) : ℝ) *
              erdos_weight n)) n) =
        ∑ n ∈ Finset.Ico 2 (N + 1),
          ((((ArithmeticFunction.cardFactors n : ℕ) + 1 : ℕ) : ℝ) * erdos_weight n) := by
    rw [tsum_eq_sum (s := Finset.Ico 2 (N + 1))]
    · refine Finset.sum_congr rfl ?_
      intro n hn
      rcases Finset.mem_Ico.mp hn with ⟨hn_two, hn_lt⟩
      have hn_one : 1 ≤ n := by omega
      have hn_le_N : n ≤ N := Nat.lt_succ_iff.mp hn_lt
      have hn_le_x : (n : ℝ) ≤ x := by
        have hn_le_N_real : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn_le_N
        exact hn_le_N_real.trans hN_le_x
      simp [real_initial_segment, hn_one, hn_le_x]
    · intro n hn
      by_cases hseg : n ∈ real_initial_segment x
      · by_cases hn_two : 2 ≤ n
        · have hn_le_N : n ≤ N := Nat.le_floor hseg.2
          exfalso
          exact hn (Finset.mem_Ico.mpr ⟨hn_two, Nat.lt_succ_iff.mpr hn_le_N⟩)
        · have hn_cases : n = 0 ∨ n = 1 := by omega
          rcases hn_cases with rfl | rfl
          · simp [real_initial_segment] at hseg
          · simp [erdos_weight]
      · simp [Set.indicator_of_notMem hseg]
  have hloglog_mono : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log x) := by
    have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hN_two)
    have hN_one : 1 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hN_two)
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_one
    have hlog_le : Real.log (N : ℝ) ≤ Real.log x := Real.log_le_log hN_pos hN_le_x
    exact Real.log_le_log hlogN_pos hlog_le
  have hE_nat := hB N hN_two
  have hprime_abs := hC (N : ℝ) (by exact_mod_cast hN_two : (2 : ℝ) ≤ N)
  have hprime_le :
      (∑' p : ℕ,
        (prime_layer ∩ real_initial_segment (N : ℝ)).indicator
          (fun p : ℕ => (1 : ℝ) / (p : ℝ)) p) ≤ C + Real.log (Real.log (N : ℝ)) := by
    have hdiff_le :
        (∑' p : ℕ,
          (prime_layer ∩ real_initial_segment (N : ℝ)).indicator
            (fun p : ℕ => (1 : ℝ) / (p : ℝ)) p) - Real.log (Real.log (N : ℝ)) ≤ C := by
      exact (le_abs_self _).trans hprime_abs
    linarith
  have hprod := mangoldt_adjoint_card_factors_erdos_natural_product_bound_local N
  have hE_bound :
      1 / Real.log (2 : ℝ) + ∑ m ∈ Finset.Ico 2 (N + 1), erdos_weight m ≤
        A + Real.log (Real.log x) := by
    dsimp [A]
    linarith
  have hP_bound :
      (∑' p : ℕ,
        (prime_layer ∩ real_initial_segment (N : ℝ)).indicator
          (fun p : ℕ => (1 : ℝ) / (p : ℝ)) p) ≤ C + Real.log (Real.log x) := by
    linarith
  have hE_nonneg : 0 ≤ 1 / Real.log (2 : ℝ) + ∑ m ∈ Finset.Ico 2 (N + 1), erdos_weight m := by
    apply add_nonneg
    · positivity
    · refine Finset.sum_nonneg ?_
      intro m hm
      rw [erdos_weight]
      positivity
  have hP_nonneg : 0 ≤ (∑' p : ℕ,
        (prime_layer ∩ real_initial_segment (N : ℝ)).indicator
          (fun p : ℕ => (1 : ℝ) / (p : ℝ)) p) := by
    apply tsum_nonneg
    intro p
    by_cases hp : p ∈ prime_layer ∩ real_initial_segment (N : ℝ)
    · have hp_pos : 0 < (p : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hp.1.two_le)
      simp [Set.indicator_of_mem hp, le_of_lt hp_pos]
    · simp [Set.indicator_of_notMem hp]
  calc
    (∑' n : ℕ,
        (real_initial_segment x).indicator
          (fun n : ℕ =>
            ((((ArithmeticFunction.cardFactors n : ℕ) + 1 : ℕ) : ℝ) *
              erdos_weight n)) n) =
        ∑ n ∈ Finset.Ico 2 (N + 1),
          ((((ArithmeticFunction.cardFactors n : ℕ) + 1 : ℕ) : ℝ) * erdos_weight n) := hsum_eq
    _ ≤ 4 *
        (1 / Real.log (2 : ℝ) + ∑ m ∈ Finset.Ico 2 (N + 1), erdos_weight m) *
          (∑' p : ℕ,
            (prime_layer ∩ real_initial_segment (N : ℝ)).indicator
              (fun p : ℕ => (1 : ℝ) / (p : ℝ)) p) := hprod
    _ ≤ 4 * (A + Real.log (Real.log x)) * (C + Real.log (Real.log x)) := by
      nlinarith [hE_bound, hP_bound, hE_nonneg, hP_nonneg]
    _ ≤ K * (Real.log (Real.log x)) ^ 2 := by
      dsimp [K]
      have hA_nonneg : 0 ≤ A := by
        dsimp [A]
        positivity
      let L : ℝ := Real.log (Real.log x)
      have hL : 1 ≤ L := by simpa [L] using hll
      have hA_fac : A + L ≤ (A + 1) * L := by nlinarith [hA_nonneg, hL]
      have hC_fac : C + L ≤ (C + 1) * L := by nlinarith [hC_nonneg, hL]
      have hCL_nonneg : 0 ≤ C + L := by nlinarith [hC_nonneg, hL]
      calc
        4 * (A + Real.log (Real.log x)) * (C + Real.log (Real.log x)) =
            4 * (A + L) * (C + L) := by simp [L]
        _ ≤ 4 * ((A + 1) * L) * ((C + 1) * L) := by
          have hmul : (A + L) * (C + L) ≤ ((A + 1) * L) * ((C + 1) * L) := by
            exact mul_le_mul hA_fac hC_fac hCL_nonneg (by nlinarith [hA_nonneg, hL])
          nlinarith
        _ = 4 * (A + 1) * (C + 1) * L ^ 2 := by ring
        _ = 4 * (A + 1) * (C + 1) * Real.log (Real.log x) ^ 2 := by simp [L]

lemma mangoldt_adjoint_mangoldt_positive_part_le_erdos_local :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, 2 ≤ n ->
      max (mangoldt_weight n) 0 ≤ M * erdos_weight n := by
  obtain ⟨C, hC_nonneg, hC⟩ := mangoldt_weight_erdos_pointwise_error_bound
  let M : ℝ := 1 + C / Real.log (2 : ℝ)
  refine ⟨M, ?_, ?_⟩
  · dsimp [M]
    positivity
  intro n hn
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hn)
  have hn_one : 1 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hn)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_one
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_le : Real.log (2 : ℝ) ≤ Real.log (n : ℝ) := by
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hn : (2 : ℝ) ≤ n)
  have herd_nonneg : 0 ≤ erdos_weight n := by
    rw [erdos_weight]
    positivity
  have herr := hC n hn
  have herr_scaled : C * (1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2)) ≤
      (C / Real.log (2 : ℝ)) * erdos_weight n := by
    rw [erdos_weight]
    have hden_pos : 0 < (n : ℝ) * Real.log (n : ℝ) ^ 2 :=
      mul_pos hn_pos (pow_pos hlog_pos 2)
    have htarget_nonneg : 0 ≤ C / Real.log (2 : ℝ) := div_nonneg hC_nonneg hlog2_pos.le
    calc
      C * (1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2)) =
          (C / Real.log (n : ℝ)) * (1 / ((n : ℝ) * Real.log (n : ℝ))) := by
        field_simp [hn_pos.ne', hlog_pos.ne']
      _ ≤ (C / Real.log (2 : ℝ)) * (1 / ((n : ℝ) * Real.log (n : ℝ))) := by
        have hcoef : C / Real.log (n : ℝ) ≤ C / Real.log (2 : ℝ) := by
          exact div_le_div_of_nonneg_left hC_nonneg hlog2_pos hlog2_le
        exact mul_le_mul_of_nonneg_right hcoef (by positivity)
  have hmw_le : mangoldt_weight n ≤ M * erdos_weight n := by
    have hdiff_le : mangoldt_weight n - erdos_weight n ≤
        C * (1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2)) :=
      (le_abs_self _).trans herr
    dsimp [M]
    nlinarith
  have hMerdos_nonneg : 0 ≤ M * erdos_weight n := mul_nonneg (by dsimp [M]; positivity) herd_nonneg
  exact max_le hmw_le hMerdos_nonneg

lemma mangoldt_adjoint_terminal_sum_le_one_add_erdos_local (M : ℝ) (hM_nonneg : 0 ≤ M)
    (hM : ∀ n : ℕ, 2 ≤ n -> max (mangoldt_weight n) 0 ≤ M * erdos_weight n)
    (A : Set ℕ) (x : ℝ) :
    (∑' n : ℕ,
      (A ∩ real_initial_segment x).indicator
        (fun n : ℕ =>
          ((((ArithmeticFunction.cardFactors n : ℕ) + 1 : ℕ) : ℝ) *
            max (mangoldt_weight n) 0)) n) ≤
      1 + M * (∑' n : ℕ,
        (real_initial_segment x).indicator
          (fun n : ℕ =>
            ((((ArithmeticFunction.cardFactors n : ℕ) + 1 : ℕ) : ℝ) *
              erdos_weight n)) n) := by
  classical
  let S : Set ℕ := A ∩ real_initial_segment x
  let f : ℕ → ℝ := fun n => S.indicator
    (fun n : ℕ => ((((ArithmeticFunction.cardFactors n : ℕ) + 1 : ℕ) : ℝ) *
      max (mangoldt_weight n) 0)) n
  let e : ℕ → ℝ := fun n => (real_initial_segment x).indicator
    (fun n : ℕ => ((((ArithmeticFunction.cardFactors n : ℕ) + 1 : ℕ) : ℝ) * erdos_weight n)) n
  let single : ℕ → ℝ := fun n => if n = 1 then 1 else 0
  let g : ℕ → ℝ := fun n => single n + M * e n
  have hSfinite : S.Finite := by
    exact (((Set.finite_le_nat ⌊x⌋₊).subset (by
      intro n hn
      exact Nat.le_floor hn.2)).inter_of_right A)
  have hsegfinite : (real_initial_segment x).Finite := by
    exact (Set.finite_le_nat ⌊x⌋₊).subset (by
      intro n hn
      exact Nat.le_floor hn.2)
  have hf_summ : Summable f := by
    refine summable_of_ne_finset_zero (s := hSfinite.toFinset) ?_
    intro n hn
    have hnS : n ∉ S := fun hmem => hn (hSfinite.mem_toFinset.mpr hmem)
    simp [f, Set.indicator_of_notMem hnS]
  have he_summ : Summable e := by
    refine summable_of_ne_finset_zero (s := hsegfinite.toFinset) ?_
    intro n hn
    have hnseg : n ∉ real_initial_segment x := fun hmem => hn (hsegfinite.mem_toFinset.mpr hmem)
    simp [e, Set.indicator_of_notMem hnseg]
  have hsingle_summ : Summable single := by
    refine summable_of_ne_finset_zero (s := ({1} : Finset ℕ)) ?_
    intro n hn
    have hn_ne : n ≠ 1 := by
      intro h
      apply hn
      simp [h]
    simp [single, hn_ne]
  have hg_summ : Summable g := by
    exact hsingle_summ.add (he_summ.mul_left M)
  have he_nonneg_all : ∀ n : ℕ, 0 ≤ e n := by
    intro n
    by_cases hnseg : n ∈ real_initial_segment x
    · have hcoeff_nonneg : 0 ≤ ((((ArithmeticFunction.cardFactors n : ℕ) + 1 : ℕ) : ℝ)) := by
        exact_mod_cast Nat.zero_le (ArithmeticFunction.cardFactors n + 1)
      have herd_nonneg : 0 ≤ erdos_weight n := by
        rw [erdos_weight]
        positivity
      simpa [e, Set.indicator_of_mem hnseg, Nat.cast_add, Nat.cast_one] using
        mul_nonneg hcoeff_nonneg herd_nonneg
    · simp [e, Set.indicator_of_notMem hnseg]
  have hfg : ∀ n : ℕ, f n ≤ g n := by
    intro n
    by_cases hnS : n ∈ S
    · have hnseg : n ∈ real_initial_segment x := hnS.2
      by_cases hn_one : n = 1
      · subst n
        simp [f, g, single, e, S, hnS, hnseg, erdos_weight, mangoldt_weight]
      · have hn_two : 2 ≤ n := by
          have hn_ge_one : 1 ≤ n := hnseg.1
          omega
        have hcoeff_nonneg : 0 ≤ ((((ArithmeticFunction.cardFactors n : ℕ) + 1 : ℕ) : ℝ)) := by
          exact_mod_cast Nat.zero_le (ArithmeticFunction.cardFactors n + 1)
        have hdom := hM n hn_two
        have herd_nonneg : 0 ≤ erdos_weight n := by
          rw [erdos_weight]
          positivity
        have hterm :
            ((((ArithmeticFunction.cardFactors n : ℕ) + 1 : ℕ) : ℝ) * max (mangoldt_weight n) 0) ≤
              M * ((((ArithmeticFunction.cardFactors n : ℕ) + 1 : ℕ) : ℝ) * erdos_weight n) := by
          calc
            ((((ArithmeticFunction.cardFactors n : ℕ) + 1 : ℕ) : ℝ) * max (mangoldt_weight n) 0) ≤
                (((ArithmeticFunction.cardFactors n : ℕ) + 1 : ℕ) : ℝ) * (M * erdos_weight n) := by
              exact mul_le_mul_of_nonneg_left hdom hcoeff_nonneg
            _ = M *
                ((((ArithmeticFunction.cardFactors n : ℕ) + 1 : ℕ) : ℝ) *
                  erdos_weight n) := by
              ring
        simp [f, g, single, e, S, hnS, hnseg, hn_one]
        simpa [Nat.cast_add, Nat.cast_one] using hterm
    · have hf_zero : f n = 0 := by
        simp [f, Set.indicator_of_notMem hnS]
      have hg_nonneg : 0 ≤ g n := by
        by_cases hn_one : n = 1
        · have hnonneg := add_nonneg zero_le_one (mul_nonneg hM_nonneg (he_nonneg_all 1))
          simpa [g, single, hn_one] using hnonneg
        · have he_nonneg : 0 ≤ e n := by
            exact he_nonneg_all n
          simp [g, single, hn_one, mul_nonneg hM_nonneg he_nonneg]
      rw [hf_zero]
      exact hg_nonneg
  have hle := Summable.tsum_le_tsum hfg hf_summ hg_summ
  have hsingle_tsum : (∑' n : ℕ, single n) = 1 := by
    rw [tsum_eq_sum (s := ({1} : Finset ℕ))]
    · simp [single]
    · intro n hn
      have hn_ne : n ≠ 1 := by
        intro h
        apply hn
        simp [h]
      simp [single, hn_ne]
  have hg_tsum : (∑' n : ℕ, g n) = 1 + M * (∑' n : ℕ, e n) := by
    dsimp [g]
    rw [hsingle_summ.tsum_add (he_summ.mul_left M), hsingle_tsum]
    rw [tsum_mul_left]
  change (∑' n : ℕ, f n) ≤ 1 + M * (∑' n : ℕ, e n)
  rwa [hg_tsum] at hle

lemma mangoldt_adjoint_card_factors_weighted_terminal_sum_bound :
    ∀ A : Set ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x in Filter.atTop,
      (∑' n : ℕ,
        (A ∩ real_initial_segment x).indicator
          (fun n : ℕ =>
            ((((ArithmeticFunction.cardFactors n : ℕ) + 1 : ℕ) : ℝ) *
              max (mangoldt_weight n) 0)) n) ≤
        K * (Real.log (Real.log x)) ^ 2 := by
  obtain ⟨M, hM_nonneg, hM⟩ := mangoldt_adjoint_mangoldt_positive_part_le_erdos_local
  obtain ⟨K, hK_nonneg, hK⟩ :=
    mangoldt_adjoint_card_factors_erdos_real_terminal_sum_bound_local
  intro A
  refine ⟨1 + M * K, by positivity, ?_⟩
  have hloglog : Filter.Tendsto (fun x : ℝ => Real.log (Real.log x)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hK, hloglog.eventually_ge_atTop (1 : ℝ)] with x hE hll
  have hcompare := mangoldt_adjoint_terminal_sum_le_one_add_erdos_local M hM_nonneg hM A x
  let L : ℝ := Real.log (Real.log x)
  calc
    (∑' n : ℕ,
        (A ∩ real_initial_segment x).indicator
          (fun n : ℕ =>
            ((((ArithmeticFunction.cardFactors n : ℕ) + 1 : ℕ) : ℝ) *
              max (mangoldt_weight n) 0)) n) ≤
        1 + M * (∑' n : ℕ,
          (real_initial_segment x).indicator
            (fun n : ℕ =>
              ((((ArithmeticFunction.cardFactors n : ℕ) + 1 : ℕ) : ℝ) *
                erdos_weight n)) n) := hcompare
    _ ≤ 1 + M * (K * L ^ 2) := by
      dsimp [L] at hE ⊢
      nlinarith
    _ ≤ (1 + M * K) * L ^ 2 := by
      have hLsq : 1 ≤ L ^ 2 := by nlinarith
      nlinarith

lemma mangoldt_adjoint_second_moment_bound_from_two_point_divisor_bound
    {Ω : Type} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {path : Ω → ℕ → ℕ} :
    mangoldt_adjoint_two_point_divisor_bound μ path ->
      mangoldt_adjoint_second_moment_bound μ path := by
  intro htwo A
  rcases htwo A with ⟨C, hC_nonneg, hC_eventually⟩
  rcases mangoldt_adjoint_card_factors_weighted_terminal_sum_bound A with
    ⟨K, hK_nonneg, hK_eventually⟩
  refine ⟨C * K, mul_nonneg hC_nonneg hK_nonneg, ?_⟩
  filter_upwards [hC_eventually, hK_eventually] with x hx hsum
  rcases hx with ⟨hloglog_pos, hmoment⟩
  refine ⟨hloglog_pos, hmoment.trans ?_⟩
  exact ENNReal.ofReal_le_ofReal <| by
    calc
      C * (∑' n : ℕ,
          (A ∩ real_initial_segment x).indicator
            (fun n : ℕ =>
              ((((ArithmeticFunction.cardFactors n : ℕ) + 1 : ℕ) : ℝ) *
                max (mangoldt_weight n) 0)) n) ≤
          C * (K * (Real.log (Real.log x)) ^ 2) :=
            mul_le_mul_of_nonneg_left hsum hC_nonneg
      _ = (C * K) * (Real.log (Real.log x)) ^ 2 := by
            ring

abbrev mangoldt_adjoint_normalized_hit_expectation_limsup {Ω : Type}
    [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (path : Ω → ℕ → ℕ) : Prop :=
  ∀ A : Set ℕ,
    Filter.limsup
      (fun x : ℝ =>
        ENNReal.toReal
          (∑' k : ℕ,
            μ {ω : Ω | path ω k ∈ A ∧ (path ω k : ℝ) ≤ x}) /
          Real.log (Real.log x))
      Filter.atTop = mangoldt_weight_upper_density A

lemma mangoldt_adjoint_normalized_hit_expectation_limsup_from_visit_identity
    {Ω : Type} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {path : Ω → ℕ → ℕ} :
    mangoldt_adjoint_constructed_path_data μ path ->
      mangoldt_adjoint_normalized_hit_expectation_limsup μ path := by
  intro hdata
  rcases hdata with ⟨hprob, hchain, hmeas, hvisit⟩
  unfold mangoldt_adjoint_visit_identity at hvisit
  intro A
  apply congrArg (fun f : ℝ → ℝ => Filter.limsup f Filter.atTop)
  funext x
  congr 1
  let S : Set ℕ := A ∩ real_initial_segment x
  have hpath_pos : ∀ (ω : Ω) (k : ℕ), 1 ≤ path ω k := by
    intro ω k
    have hzero_pos : 0 < path ω 0 := by
      by_contra hnot
      have hzero : path ω 0 = 0 := by omega
      rcases (hchain ω).2 0 with ⟨c, hc⟩
      have hnext_zero : path ω 1 = 0 := by
        simpa [hzero] using hc
      have hlt : path ω 0 < path ω 1 := (hchain ω).1 (Nat.zero_lt_succ 0)
      omega
    have hbase : 1 ≤ path ω 0 := hzero_pos
    have hle : path ω 0 + k ≤ path ω k := by
      simpa [Nat.add_comm] using StrictMono.add_le_nat (hchain ω).1 k 0
    exact le_trans hbase (le_trans (Nat.le_add_right (path ω 0) k) hle)
  have hfin : S.Finite := by
    dsimp [S]
    exact (((Set.finite_le_nat ⌊x⌋₊).subset (by
      intro n hn
      exact Nat.le_floor hn.2)).inter_of_right A)
  have hmeasure_k : ∀ k : ℕ,
      μ {ω : Ω | path ω k ∈ A ∧ (path ω k : ℝ) ≤ x} =
        ∑ n ∈ hfin.toFinset, μ {ω : Ω | path ω k = n} := by
    intro k
    have hcover : {ω : Ω | path ω k ∈ A ∧ (path ω k : ℝ) ≤ x} =
        ⋃ n ∈ hfin.toFinset, {ω : Ω | path ω k = n} := by
      ext ω
      constructor
      · intro hω
        refine Set.mem_iUnion.mpr ⟨path ω k, ?_⟩
        refine Set.mem_iUnion.mpr ⟨?_, rfl⟩
        exact hfin.mem_toFinset.mpr ⟨hω.1, ⟨hpath_pos ω k, hω.2⟩⟩
      · intro hω
        rcases Set.mem_iUnion.mp hω with ⟨n, hn⟩
        rcases Set.mem_iUnion.mp hn with ⟨hnF, hnω⟩
        have hnS : n ∈ S := hfin.mem_toFinset.mp hnF
        have hnS' : n ∈ A ∩ real_initial_segment x := by simpa [S] using hnS
        have hpath_eq : path ω k = n := hnω
        exact ⟨by simpa [hpath_eq] using hnS'.1, by
          have hnle : (n : ℝ) ≤ x := hnS'.2.2
          simpa [hpath_eq] using hnle⟩
    have hdisj : Set.PairwiseDisjoint (↑(hfin.toFinset))
        (fun n : ℕ => {ω : Ω | path ω k = n}) := by
      intro m hm n hn hmn
      change Disjoint {ω : Ω | path ω k = m} {ω : Ω | path ω k = n}
      exact Set.disjoint_left.mpr (by
        intro ω hmω hnω
        exact hmn (by rw [← hmω, hnω]))
    have hmeas_exact : ∀ n ∈ hfin.toFinset,
        MeasurableSet {ω : Ω | path ω k = n} := by
      intro n hn
      exact measurableSet_eq_fun (hmeas k) measurable_const
    calc
      μ {ω : Ω | path ω k ∈ A ∧ (path ω k : ℝ) ≤ x} =
          μ (⋃ n ∈ hfin.toFinset, {ω : Ω | path ω k = n}) := by
        rw [hcover]
      _ = ∑ n ∈ hfin.toFinset, μ {ω : Ω | path ω k = n} := by
        exact MeasureTheory.measure_biUnion_finset hdisj hmeas_exact
  have hmeasure_k_tsum : ∀ k : ℕ,
      μ {ω : Ω | path ω k ∈ A ∧ (path ω k : ℝ) ≤ x} =
        ∑' n : ℕ, if n ∈ hfin.toFinset then μ {ω : Ω | path ω k = n} else 0 := by
    intro k
    rw [hmeasure_k k]
    symm
    calc
      (∑' n : ℕ, if n ∈ hfin.toFinset then μ {ω : Ω | path ω k = n} else 0) =
          ∑ n ∈ hfin.toFinset,
            (if n ∈ hfin.toFinset then μ {ω : Ω | path ω k = n} else 0) := by
        refine tsum_eq_sum (s := hfin.toFinset) ?_
        intro n hn
        simp [hn]
      _ = ∑ n ∈ hfin.toFinset, μ {ω : Ω | path ω k = n} := by
        apply Finset.sum_congr rfl
        intro n hn
        simp [hn]
  have hleft_enn :
      (∑' k : ℕ, μ {ω : Ω | path ω k ∈ A ∧ (path ω k : ℝ) ≤ x}) =
        ∑' n : ℕ, if n ∈ hfin.toFinset then ENNReal.ofReal (mangoldt_weight n) else 0 := by
    calc
      (∑' k : ℕ, μ {ω : Ω | path ω k ∈ A ∧ (path ω k : ℝ) ≤ x}) =
          ∑' k : ℕ, ∑' n : ℕ,
            if n ∈ hfin.toFinset then μ {ω : Ω | path ω k = n} else 0 := by
        apply tsum_congr
        intro k
        exact hmeasure_k_tsum k
      _ = ∑' n : ℕ, ∑' k : ℕ,
            if n ∈ hfin.toFinset then μ {ω : Ω | path ω k = n} else 0 := by
        rw [ENNReal.tsum_comm]
      _ = ∑' n : ℕ, if n ∈ hfin.toFinset then
            (∑' k : ℕ, μ {ω : Ω | path ω k = n}) else 0 := by
        apply tsum_congr
        intro n
        by_cases hn : n ∈ hfin.toFinset <;> simp [hn]
      _ = ∑' n : ℕ, if n ∈ hfin.toFinset then ENNReal.ofReal (mangoldt_weight n) else 0 := by
        apply tsum_congr
        intro n
        by_cases hn : n ∈ hfin.toFinset <;> simp [hn, hvisit n]
  have hright_real :
      mangoldt_weight_sum_up_to A x =
        ∑' n : ℕ, if n ∈ hfin.toFinset then mangoldt_weight n else 0 := by
    unfold mangoldt_weight_sum_up_to
    change (∑' n : ℕ, S.indicator mangoldt_weight n) =
      ∑' n : ℕ, if n ∈ hfin.toFinset then mangoldt_weight n else 0
    apply tsum_congr
    intro n
    by_cases hn : n ∈ hfin.toFinset
    · have hnS : n ∈ S := hfin.mem_toFinset.mp hn
      simp [hn, Set.indicator_of_mem hnS]
    · have hnS : n ∉ S := fun h => hn (hfin.mem_toFinset.mpr h)
      simp [hn, Set.indicator_of_notMem hnS]
  rw [hleft_enn, hright_real]
  have hleft_fin :
      (∑' n : ℕ, if n ∈ hfin.toFinset then ENNReal.ofReal (mangoldt_weight n) else 0) =
        ∑ n ∈ hfin.toFinset, ENNReal.ofReal (mangoldt_weight n) := by
    calc
      (∑' n : ℕ, if n ∈ hfin.toFinset then ENNReal.ofReal (mangoldt_weight n) else 0) =
          ∑ n ∈ hfin.toFinset,
            (if n ∈ hfin.toFinset then ENNReal.ofReal (mangoldt_weight n) else 0) := by
        refine tsum_eq_sum (s := hfin.toFinset) ?_
        intro n hn
        simp [hn]
      _ = ∑ n ∈ hfin.toFinset, ENNReal.ofReal (mangoldt_weight n) := by
        apply Finset.sum_congr rfl
        intro n hn
        simp [hn]
  have hright_fin :
      (∑' n : ℕ, if n ∈ hfin.toFinset then mangoldt_weight n else 0) =
        ∑ n ∈ hfin.toFinset, mangoldt_weight n := by
    calc
      (∑' n : ℕ, if n ∈ hfin.toFinset then mangoldt_weight n else 0) =
          ∑ n ∈ hfin.toFinset,
            (if n ∈ hfin.toFinset then mangoldt_weight n else 0) := by
        refine tsum_eq_sum (s := hfin.toFinset) ?_
        intro n hn
        simp [hn]
      _ = ∑ n ∈ hfin.toFinset, mangoldt_weight n := by
        apply Finset.sum_congr rfl
        intro n hn
        simp [hn]
  rw [hleft_fin, hright_fin]
  have hweight_nonneg : ∀ n ∈ hfin.toFinset, 0 ≤ mangoldt_weight n := by
    intro n hn
    have hnS : n ∈ S := hfin.mem_toFinset.mp hn
    have hnS' : n ∈ A ∩ real_initial_segment x := by simpa [S] using hnS
    exact (mangoldt_weight_positive n hnS'.2.1).le
  have hsum_enn :
      (∑ n ∈ hfin.toFinset, ENNReal.ofReal (mangoldt_weight n)) =
        ENNReal.ofReal (∑ n ∈ hfin.toFinset, mangoldt_weight n) := by
    rw [ENNReal.ofReal_sum_of_nonneg]
    intro n hn
    exact hweight_nonneg n hn
  rw [hsum_enn]
  exact ENNReal.toReal_ofReal (Finset.sum_nonneg hweight_nonneg)

noncomputable def mangoldt_adjoint_normalized_hit_count {Ω : Type}
    (path : Ω → ℕ → ℕ) (A : Set ℕ) (x : ℝ) (ω : Ω) : ℝ :=
  (chain_hits_count_up_to (path ω) A x : ℝ) / Real.log (Real.log x)

abbrev mangoldt_adjoint_hit_count_moment_bridge {Ω : Type}
    [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (path : Ω → ℕ → ℕ) : Prop :=
  ∀ A : Set ℕ, 0 < mangoldt_weight_upper_density A ->
    ∃ xseq : ℕ → ℝ,
      Filter.Tendsto xseq Filter.atTop Filter.atTop ∧
        (∀ j : ℕ, 2 ≤ xseq j ∧ 0 < Real.log (Real.log (xseq j))) ∧
        (∀ j : ℕ,
          ∀ᵐ ω ∂μ,
            ({i : ℕ | path ω i ∈ A ∧ (path ω i : ℝ) ≤ xseq j} : Set ℕ).Finite) ∧
        (∀ j : ℕ,
          AEMeasurable
            (fun ω : Ω =>
              ENNReal.ofReal (mangoldt_adjoint_normalized_hit_count path A (xseq j) ω))
            μ) ∧
        Filter.limsup
          (fun j : ℕ =>
            (∫⁻ ω,
              ENNReal.ofReal (mangoldt_adjoint_normalized_hit_count path A (xseq j) ω) ∂μ).toReal)
          Filter.atTop =
          mangoldt_weight_upper_density A ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ,
          ∫⁻ ω,
            ((ENNReal.ofReal
              (mangoldt_adjoint_normalized_hit_count path A (xseq j) ω)) ^ (2 : ℕ)) ∂μ ≤
            ENNReal.ofReal C

lemma mangoldt_adjoint_of_real_normalized_finset_count
    (F : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] {L : ℝ} (hL : 0 < L) :
    ENNReal.ofReal (((∑ i ∈ F, if p i then (1 : ℕ) else 0 : ℕ) : ℝ) / L) =
      ∑ i ∈ F, if p i then (ENNReal.ofReal L)⁻¹ else 0 := by
  classical
  have hbase :
      ENNReal.ofReal (((∑ i ∈ F, if p i then (1 : ℕ) else 0 : ℕ) : ℝ) / L) =
        ∑ i ∈ F, if p i then ENNReal.ofReal (1 / L) else 0 := by
    have hreal :
        ((∑ i ∈ F, if p i then (1 : ℕ) else 0 : ℕ) : ℝ) / L =
          ∑ i ∈ F, if p i then (1 / L : ℝ) else 0 := by
      simp only [Finset.sum_boole]
      change ((F.filter p).card : ℝ) / L =
        ∑ i ∈ F, if p i then (1 / L : ℝ) else 0
      calc
        ((F.filter p).card : ℝ) / L = ((F.filter p).card : ℝ) * (1 / L) := by
          ring
        _ = ∑ i ∈ F, if p i then (1 / L : ℝ) else 0 := by
          calc
            ((F.filter p).card : ℝ) * (1 / L) =
                (∑ i ∈ F, if p i then (1 : ℝ) else 0) * (1 / L) := by
              rw [Finset.sum_boole]
            _ = ∑ i ∈ F, (if p i then (1 : ℝ) else 0) * (1 / L) := by
              rw [Finset.sum_mul]
            _ = ∑ i ∈ F, if p i then (1 / L : ℝ) else 0 := by
              simp
    rw [hreal, ENNReal.ofReal_sum_of_nonneg]
    · exact Finset.sum_congr rfl (by
        intro i hi
        by_cases hpi : p i <;> simp [hpi])
    · intro i hi
      by_cases hpi : p i <;> simp [hpi, hL.le]
  simpa [one_div, ENNReal.ofReal_inv_of_pos hL] using hbase

lemma mangoldt_adjoint_finset_indicator_sum_square
    (F : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (c : ENNReal) :
    (∑ i ∈ F, if p i then c else 0) ^ (2 : ℕ) =
      ∑ i ∈ F, ∑ j ∈ F, if p i ∧ p j then c ^ (2 : ℕ) else 0 := by
  classical
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hpi : p i <;> by_cases hpj : p j <;> simp [hpi, hpj, pow_two]

lemma mangoldt_adjoint_log_normalization_second_moment_cancel
    {C L : ℝ} (hC : 0 ≤ C) (hL : 0 < L) :
    ((ENNReal.ofReal L)⁻¹) ^ (2 : ℕ) * ENNReal.ofReal (C * L ^ 2) =
      ENNReal.ofReal C := by
  let a : ENNReal := ENNReal.ofReal L
  have ha0 : a ≠ 0 := by
    simpa [a] using (ENNReal.ofReal_ne_zero_iff.mpr hL)
  have hatop : a ≠ ⊤ := by
    simp [a]
  have hcancel : a⁻¹ * a = 1 := ENNReal.inv_mul_cancel ha0 hatop
  have hL2 : ENNReal.ofReal (L ^ 2) = a ^ (2 : ℕ) := by
    simp [a, pow_two, ENNReal.ofReal_mul hL.le]
  rw [ENNReal.ofReal_mul hC, hL2]
  rw [pow_two, pow_two]
  calc
    a⁻¹ * a⁻¹ * (ENNReal.ofReal C * (a * a)) =
        ENNReal.ofReal C * ((a⁻¹ * a) * (a⁻¹ * a)) := by
      ac_rfl
    _ = ENNReal.ofReal C := by
      simp [hcancel]

lemma mangoldt_adjoint_hit_index_count_finite_sum_from_chain
    {Ω : Type} {path : Ω → ℕ → ℕ}
    (hchain : ∀ ω : Ω, strictly_increasing_divisibility_chain (path ω))
    (A : Set ℕ) (x : ℝ) (ω : Ω)
    [DecidablePred (fun i => path ω i ∈ A ∧ (path ω i : ℝ) ≤ x)] :
    ({i : ℕ | path ω i ∈ A ∧ (path ω i : ℝ) ≤ x} : Set ℕ).ncard =
      (∑ i ∈ Finset.range (⌊x⌋₊ + 1),
        if path ω i ∈ A ∧ (path ω i : ℝ) ≤ x then (1 : ℕ) else 0) := by
  classical
  let S : Set ℕ := {i : ℕ | path ω i ∈ A ∧ (path ω i : ℝ) ≤ x}
  let F : Finset ℕ := Finset.range (⌊x⌋₊ + 1)
  have hindex : ∀ i : ℕ, path ω i ∈ A -> (path ω i : ℝ) ≤ x -> i ≤ ⌊x⌋₊ := by
    intro i hiA hix
    apply Nat.le_floor
    have hi_le_path_nat : i ≤ path ω i := by
      exact Nat.le_trans (Nat.le_add_right i (path ω 0))
        (by simpa [Nat.add_comm] using StrictMono.add_le_nat (hchain ω).1 i 0)
    have hi_le_path_real : (i : ℝ) ≤ (path ω i : ℝ) := by
      exact_mod_cast hi_le_path_nat
    exact hi_le_path_real.trans hix
  have hsubset : S ⊆ (F : Set ℕ) := by
    intro i hi
    simpa [F, Finset.mem_range, Nat.lt_succ_iff] using hindex i hi.1 hi.2
  have hfin : S.Finite := F.finite_toSet.subset hsubset
  have hto : hfin.toFinset = F.filter (fun i => path ω i ∈ A ∧ (path ω i : ℝ) ≤ x) := by
    ext i
    simp only [Set.Finite.mem_toFinset, Finset.mem_filter]
    constructor
    · intro hiS
      exact ⟨hsubset hiS, hiS⟩
    · intro hi
      exact hi.2
  calc
    S.ncard = hfin.toFinset.card := Set.ncard_eq_toFinset_card S hfin
    _ = (F.filter (fun i => path ω i ∈ A ∧ (path ω i : ℝ) ≤ x)).card := by
      rw [hto]
    _ = ∑ i ∈ F, if path ω i ∈ A ∧ (path ω i : ℝ) ≤ x then (1 : ℕ) else 0 := by
      simp

lemma mangoldt_adjoint_hit_index_finite_from_chain
    {Ω : Type} {path : Ω → ℕ → ℕ}
    (hchain : ∀ ω : Ω, strictly_increasing_divisibility_chain (path ω)) :
    ∀ (A : Set ℕ) (x : ℝ) (ω : Ω),
      ({i : ℕ | path ω i ∈ A ∧ (path ω i : ℝ) ≤ x} : Set ℕ).Finite := by
  intro A x ω
  refine (Set.finite_le_nat ⌊x⌋₊).subset ?_
  intro i hi
  change i ≤ ⌊x⌋₊
  apply Nat.le_floor
  have hi_le_path_nat : i ≤ path ω i := by
    exact Nat.le_trans (Nat.le_add_right i (path ω 0))
      (by simpa [Nat.add_comm] using StrictMono.add_le_nat (hchain ω).1 i 0)
  have hi_le_path_real : (i : ℝ) ≤ (path ω i : ℝ) := by
    exact_mod_cast hi_le_path_nat
  exact hi_le_path_real.trans hi.2

lemma mangoldt_adjoint_normalized_hit_count_aemeasurable_from_coordinates
    {Ω : Type} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {path : Ω → ℕ → ℕ}
    (hchain : ∀ ω : Ω, strictly_increasing_divisibility_chain (path ω))
    (hmeas : ∀ k : ℕ, Measurable fun ω : Ω => path ω k) :
    ∀ (A : Set ℕ) (x : ℝ),
      AEMeasurable
        (fun ω : Ω => ENNReal.ofReal (mangoldt_adjoint_normalized_hit_count path A x ω)) μ := by
  classical
  intro A x
  let F : Finset ℕ := Finset.range (⌊x⌋₊ + 1)
  have hhit_meas : ∀ i : ℕ,
      MeasurableSet {ω : Ω | path ω i ∈ A ∧ (path ω i : ℝ) ≤ x} := by
    intro i
    exact MeasurableSet.preimage
      (by simp : MeasurableSet {n : ℕ | n ∈ A ∧ (n : ℝ) ≤ x}) (hmeas i)
  have hfun :
      (fun ω : Ω => ENNReal.ofReal (mangoldt_adjoint_normalized_hit_count path A x ω)) =
        fun ω : Ω =>
          ENNReal.ofReal
            ((∑ i ∈ F,
              if path ω i ∈ A ∧ (path ω i : ℝ) ≤ x then (1 : ℝ) else 0) /
                Real.log (Real.log x)) := by
    funext ω
    unfold mangoldt_adjoint_normalized_hit_count chain_hits_count_up_to
    rw [mangoldt_adjoint_hit_index_count_finite_sum_from_chain hchain A x ω]
    congr 1
    norm_cast
  rw [hfun]
  have hsum :
      AEMeasurable
        (fun ω : Ω =>
          ∑ i ∈ F, if path ω i ∈ A ∧ (path ω i : ℝ) ≤ x then (1 : ℝ) else 0) μ := by
    exact Finset.aemeasurable_fun_sum _ fun i _ =>
      (Measurable.ite (hhit_meas i) measurable_const measurable_const).aemeasurable
  exact (hsum.div_const (Real.log (Real.log x))).ennreal_ofReal

lemma mangoldt_adjoint_normalized_hit_first_integral_from_chain
    {Ω : Type} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {path : Ω → ℕ → ℕ}
    (hchain : ∀ ω : Ω, strictly_increasing_divisibility_chain (path ω))
    (hmeas : ∀ k : ℕ, Measurable fun ω : Ω => path ω k) :
    ∀ (A : Set ℕ) (x : ℝ), 0 < Real.log (Real.log x) ->
      (∫⁻ ω, ENNReal.ofReal (mangoldt_adjoint_normalized_hit_count path A x ω) ∂μ).toReal =
        ENNReal.toReal (∑' k : ℕ,
          μ {ω : Ω | path ω k ∈ A ∧ (path ω k : ℝ) ≤ x}) /
          Real.log (Real.log x) := by
  classical
  intro A x hx
  let F : Finset ℕ := Finset.range (⌊x⌋₊ + 1)
  let c : ENNReal := (ENNReal.ofReal (Real.log (Real.log x)))⁻¹
  have hhit_meas : ∀ i : ℕ,
      MeasurableSet {ω : Ω | path ω i ∈ A ∧ (path ω i : ℝ) ≤ x} := by
    intro i
    exact (MeasurableSet.preimage
      (by simp : MeasurableSet {n : ℕ | n ∈ A ∧ (n : ℝ) ≤ x}) (hmeas i))
  have hterm_integral : ∀ (i : ℕ),
      (∫⁻ ω,
        (if path ω i ∈ A ∧ (path ω i : ℝ) ≤ x then c else 0) ∂μ) =
        c * μ {ω : Ω | path ω i ∈ A ∧ (path ω i : ℝ) ≤ x} := by
    intro i
    simpa [Set.indicator] using
      MeasureTheory.lintegral_indicator_const (μ := μ) (hhit_meas i) c
  have hfun :
      (fun ω : Ω => ENNReal.ofReal (mangoldt_adjoint_normalized_hit_count path A x ω)) =
        fun ω : Ω => ∑ i ∈ F,
          if path ω i ∈ A ∧ (path ω i : ℝ) ≤ x then c else 0 := by
    funext ω
    unfold mangoldt_adjoint_normalized_hit_count chain_hits_count_up_to
    rw [mangoldt_adjoint_hit_index_count_finite_sum_from_chain hchain A x ω]
    change ENNReal.ofReal
        (((∑ i ∈ F, if path ω i ∈ A ∧ (path ω i : ℝ) ≤ x then (1 : ℕ) else 0 : ℕ) : ℝ) /
          Real.log (Real.log x)) =
      ∑ i ∈ F, if path ω i ∈ A ∧ (path ω i : ℝ) ≤ x then c else 0
    simpa [c] using mangoldt_adjoint_of_real_normalized_finset_count F
      (fun i => path ω i ∈ A ∧ (path ω i : ℝ) ≤ x) hx
  have htsum :
      (∑' k : ℕ, μ {ω : Ω | path ω k ∈ A ∧ (path ω k : ℝ) ≤ x}) =
        ∑ k ∈ F, μ {ω : Ω | path ω k ∈ A ∧ (path ω k : ℝ) ≤ x} := by
    refine tsum_eq_sum (s := F) ?_
    intro k hk
    have hempty : {ω : Ω | path ω k ∈ A ∧ (path ω k : ℝ) ≤ x} = ∅ := by
      ext ω
      constructor
      · intro hω
        have hk_le : k ≤ ⌊x⌋₊ := by
          apply Nat.le_floor
          have hk_le_path_nat : k ≤ path ω k := by
            exact Nat.le_trans (Nat.le_add_right k (path ω 0))
              (by simpa [Nat.add_comm] using StrictMono.add_le_nat (hchain ω).1 k 0)
          have hk_le_path_real : (k : ℝ) ≤ (path ω k : ℝ) := by
            exact_mod_cast hk_le_path_nat
          exact hk_le_path_real.trans hω.2
        have hkF : k ∈ F := by
          simpa [F, Finset.mem_range, Nat.lt_succ_iff] using hk_le
        exact False.elim (hk hkF)
      · intro h
        cases h
    simp [hempty]
  calc
    (∫⁻ ω, ENNReal.ofReal (mangoldt_adjoint_normalized_hit_count path A x ω) ∂μ).toReal =
        (∫⁻ ω, (∑ i ∈ F,
          if path ω i ∈ A ∧ (path ω i : ℝ) ≤ x then c else 0) ∂μ).toReal := by
      rw [hfun]
    _ = (∑ i ∈ F, c * μ {ω : Ω | path ω i ∈ A ∧ (path ω i : ℝ) ≤ x}).toReal := by
      rw [MeasureTheory.lintegral_finsetSum']
      · simp [hterm_integral, c]
      · intro i hi
        exact (Measurable.ite (hhit_meas i) measurable_const measurable_const).aemeasurable
    _ = (c * (∑ i ∈ F, μ {ω : Ω | path ω i ∈ A ∧ (path ω i : ℝ) ≤ x})).toReal := by
      rw [Finset.mul_sum]
    _ = (c * (∑' k : ℕ, μ {ω : Ω | path ω k ∈ A ∧ (path ω k : ℝ) ≤ x})).toReal := by
      rw [htsum]
    _ = ENNReal.toReal (∑' k : ℕ,
          μ {ω : Ω | path ω k ∈ A ∧ (path ω k : ℝ) ≤ x}) /
          Real.log (Real.log x) := by
      simp [c, hx.le, div_eq_mul_inv, mul_comm]

lemma mangoldt_adjoint_normalized_hit_second_integral_bound_from_chain
    {Ω : Type} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {path : Ω → ℕ → ℕ}
    (hchain : ∀ ω : Ω, strictly_increasing_divisibility_chain (path ω))
    (hmeas : ∀ k : ℕ, Measurable fun ω : Ω => path ω k) :
    ∀ (A : Set ℕ) (x C : ℝ), 0 ≤ C ->
      0 < Real.log (Real.log x) ->
        mangoldt_adjoint_hit_second_moment μ path A x ≤
          ENNReal.ofReal (C * (Real.log (Real.log x)) ^ 2) ->
          ∫⁻ ω,
            ((ENNReal.ofReal
              (mangoldt_adjoint_normalized_hit_count path A x ω)) ^ (2 : ℕ)) ∂μ ≤
            ENNReal.ofReal C := by
  classical
  intro A x C hC hx hbound
  let F : Finset ℕ := Finset.range (⌊x⌋₊ + 1)
  let c : ENNReal := (ENNReal.ofReal (Real.log (Real.log x)))⁻¹
  have hhit_meas : ∀ i : ℕ,
      MeasurableSet {ω : Ω | path ω i ∈ A ∧ (path ω i : ℝ) ≤ x} := by
    intro i
    exact (MeasurableSet.preimage
      (by simp : MeasurableSet {n : ℕ | n ∈ A ∧ (n : ℝ) ≤ x}) (hmeas i))
  have hpair_meas : ∀ (i j : ℕ),
      MeasurableSet {ω : Ω |
        path ω i ∈ A ∧ (path ω i : ℝ) ≤ x ∧
          path ω j ∈ A ∧ (path ω j : ℝ) ≤ x} := by
    intro i j
    simpa [Set.inter_def, and_assoc] using (hhit_meas i).inter (hhit_meas j)
  have hpair_integral : ∀ (i j : ℕ),
      (∫⁻ ω,
        (if path ω i ∈ A ∧ (path ω i : ℝ) ≤ x ∧
            path ω j ∈ A ∧ (path ω j : ℝ) ≤ x then c ^ (2 : ℕ) else 0) ∂μ) =
        c ^ (2 : ℕ) * μ {ω : Ω |
          path ω i ∈ A ∧ (path ω i : ℝ) ≤ x ∧
            path ω j ∈ A ∧ (path ω j : ℝ) ≤ x} := by
    intro i j
    simpa [Set.indicator] using
      MeasureTheory.lintegral_indicator_const (μ := μ) (hpair_meas i j) (c ^ (2 : ℕ))
  have hfun :
      (fun ω : Ω => ENNReal.ofReal (mangoldt_adjoint_normalized_hit_count path A x ω)) =
        fun ω : Ω => ∑ i ∈ F,
          if path ω i ∈ A ∧ (path ω i : ℝ) ≤ x then c else 0 := by
    funext ω
    unfold mangoldt_adjoint_normalized_hit_count chain_hits_count_up_to
    rw [mangoldt_adjoint_hit_index_count_finite_sum_from_chain hchain A x ω]
    change ENNReal.ofReal
        (((∑ i ∈ F, if path ω i ∈ A ∧ (path ω i : ℝ) ≤ x then (1 : ℕ) else 0 : ℕ) : ℝ) /
          Real.log (Real.log x)) =
      ∑ i ∈ F, if path ω i ∈ A ∧ (path ω i : ℝ) ≤ x then c else 0
    simpa [c] using mangoldt_adjoint_of_real_normalized_finset_count F
      (fun i => path ω i ∈ A ∧ (path ω i : ℝ) ≤ x) hx
  have hsqfun :
      (fun ω : Ω =>
        (ENNReal.ofReal (mangoldt_adjoint_normalized_hit_count path A x ω)) ^ (2 : ℕ)) =
        fun ω : Ω => ∑ i ∈ F, ∑ j ∈ F,
          if path ω i ∈ A ∧ (path ω i : ℝ) ≤ x ∧
              path ω j ∈ A ∧ (path ω j : ℝ) ≤ x then c ^ (2 : ℕ) else 0 := by
    funext ω
    rw [congrFun hfun ω]
    simpa [and_assoc] using
      mangoldt_adjoint_finset_indicator_sum_square F
        (fun i => path ω i ∈ A ∧ (path ω i : ℝ) ≤ x) c
  have hinner_tsum : ∀ i : ℕ,
      (∑' j : ℕ, μ {ω : Ω |
        path ω i ∈ A ∧ (path ω i : ℝ) ≤ x ∧
          path ω j ∈ A ∧ (path ω j : ℝ) ≤ x}) =
        ∑ j ∈ F, μ {ω : Ω |
          path ω i ∈ A ∧ (path ω i : ℝ) ≤ x ∧
            path ω j ∈ A ∧ (path ω j : ℝ) ≤ x} := by
    intro i
    refine tsum_eq_sum (s := F) ?_
    intro j hj
    have hempty : {ω : Ω |
        path ω i ∈ A ∧ (path ω i : ℝ) ≤ x ∧
          path ω j ∈ A ∧ (path ω j : ℝ) ≤ x} = ∅ := by
      ext ω
      constructor
      · intro hω
        have hj_le : j ≤ ⌊x⌋₊ := by
          apply Nat.le_floor
          have hj_le_path_nat : j ≤ path ω j := by
            exact Nat.le_trans (Nat.le_add_right j (path ω 0))
              (by simpa [Nat.add_comm] using StrictMono.add_le_nat (hchain ω).1 j 0)
          have hj_le_path_real : (j : ℝ) ≤ (path ω j : ℝ) := by
            exact_mod_cast hj_le_path_nat
          exact hj_le_path_real.trans hω.2.2.2
        have hjF : j ∈ F := by
          simpa [F, Finset.mem_range, Nat.lt_succ_iff] using hj_le
        exact False.elim (hj hjF)
      · intro h
        cases h
    simp [hempty]
  have houter_tsum :
      (∑' i : ℕ, ∑' j : ℕ, μ {ω : Ω |
        path ω i ∈ A ∧ (path ω i : ℝ) ≤ x ∧
          path ω j ∈ A ∧ (path ω j : ℝ) ≤ x}) =
        ∑ i ∈ F, ∑' j : ℕ, μ {ω : Ω |
          path ω i ∈ A ∧ (path ω i : ℝ) ≤ x ∧
            path ω j ∈ A ∧ (path ω j : ℝ) ≤ x} := by
    refine tsum_eq_sum (s := F) ?_
    intro i hi
    rw [ENNReal.tsum_eq_zero]
    intro j
    have hempty : {ω : Ω |
        path ω i ∈ A ∧ (path ω i : ℝ) ≤ x ∧
          path ω j ∈ A ∧ (path ω j : ℝ) ≤ x} = ∅ := by
      ext ω
      constructor
      · intro hω
        have hi_le : i ≤ ⌊x⌋₊ := by
          apply Nat.le_floor
          have hi_le_path_nat : i ≤ path ω i := by
            exact Nat.le_trans (Nat.le_add_right i (path ω 0))
              (by simpa [Nat.add_comm] using StrictMono.add_le_nat (hchain ω).1 i 0)
          have hi_le_path_real : (i : ℝ) ≤ (path ω i : ℝ) := by
            exact_mod_cast hi_le_path_nat
          exact hi_le_path_real.trans hω.2.1
        have hiF : i ∈ F := by
          simpa [F, Finset.mem_range, Nat.lt_succ_iff] using hi_le
        exact False.elim (hi hiF)
      · intro h
        cases h
    simp [hempty]
  have hmoment_finite :
      mangoldt_adjoint_hit_second_moment μ path A x =
        ∑ i ∈ F, ∑ j ∈ F, μ {ω : Ω |
          path ω i ∈ A ∧ (path ω i : ℝ) ≤ x ∧
            path ω j ∈ A ∧ (path ω j : ℝ) ≤ x} := by
    unfold mangoldt_adjoint_hit_second_moment
    rw [houter_tsum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hinner_tsum i]
  have hlin_eq :
      (∫⁻ ω,
        ((ENNReal.ofReal
          (mangoldt_adjoint_normalized_hit_count path A x ω)) ^ (2 : ℕ)) ∂μ) =
        c ^ (2 : ℕ) *
          (∑ i ∈ F, ∑ j ∈ F, μ {ω : Ω |
            path ω i ∈ A ∧ (path ω i : ℝ) ≤ x ∧
              path ω j ∈ A ∧ (path ω j : ℝ) ≤ x}) := by
    calc
      (∫⁻ ω,
        ((ENNReal.ofReal
          (mangoldt_adjoint_normalized_hit_count path A x ω)) ^ (2 : ℕ)) ∂μ) =
          ∫⁻ ω, (∑ i ∈ F, ∑ j ∈ F,
            if path ω i ∈ A ∧ (path ω i : ℝ) ≤ x ∧
                path ω j ∈ A ∧ (path ω j : ℝ) ≤ x then c ^ (2 : ℕ) else 0) ∂μ := by
        rw [hsqfun]
      _ = ∑ i ∈ F, ∑ j ∈ F,
            c ^ (2 : ℕ) * μ {ω : Ω |
              path ω i ∈ A ∧ (path ω i : ℝ) ≤ x ∧
                path ω j ∈ A ∧ (path ω j : ℝ) ≤ x} := by
        rw [MeasureTheory.lintegral_finsetSum']
        · apply Finset.sum_congr rfl
          intro i hi
          rw [MeasureTheory.lintegral_finsetSum']
          · simp [hpair_integral, c]
          · intro j hj
            exact (Measurable.ite (hpair_meas i j) measurable_const measurable_const).aemeasurable
        · intro i hi
          exact Finset.aemeasurable_fun_sum _ (fun j hj =>
            (Measurable.ite (hpair_meas i j) measurable_const measurable_const).aemeasurable)
      _ = c ^ (2 : ℕ) *
          (∑ i ∈ F, ∑ j ∈ F, μ {ω : Ω |
            path ω i ∈ A ∧ (path ω i : ℝ) ≤ x ∧
              path ω j ∈ A ∧ (path ω j : ℝ) ≤ x}) := by
        simp [Finset.mul_sum]
  calc
    (∫⁻ ω,
      ((ENNReal.ofReal
        (mangoldt_adjoint_normalized_hit_count path A x ω)) ^ (2 : ℕ)) ∂μ) =
        c ^ (2 : ℕ) *
          (∑ i ∈ F, ∑ j ∈ F, μ {ω : Ω |
            path ω i ∈ A ∧ (path ω i : ℝ) ≤ x ∧
              path ω j ∈ A ∧ (path ω j : ℝ) ≤ x}) := hlin_eq
    _ = c ^ (2 : ℕ) * mangoldt_adjoint_hit_second_moment μ path A x := by
      rw [hmoment_finite]
    _ ≤ c ^ (2 : ℕ) * ENNReal.ofReal (C * (Real.log (Real.log x)) ^ 2) := by
      exact mul_le_mul_of_nonneg_left hbound zero_le
    _ = ENNReal.ofReal C := by
      simpa [c] using mangoldt_adjoint_log_normalization_second_moment_cancel hC hx

lemma exists_seq_tendsto_limsup (u : ℝ → ℝ)
    (hc : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u)
    (hb : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u) :
    ∃ (v : ℕ → ℝ),
      Filter.Tendsto (u ∘ v) Filter.atTop (nhds (Filter.limsup u Filter.atTop)) ∧
      Filter.Tendsto v Filter.atTop Filter.atTop := by
  set L := Filter.limsup u Filter.atTop
  have hfreq : ∀ n : ℕ, ∃ x : ℝ, (n : ℝ) ≤ x ∧ L - 1 / ((n : ℝ) + 1) < u x ∧
      u x < L + 1 / ((n : ℝ) + 1) := by
    intro n
    have heps : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hf1 := Filter.frequently_lt_of_lt_limsup hc (show L - 1 / ((n : ℝ) + 1) < L by linarith)
    have hf2 := Filter.eventually_lt_of_limsup_lt (show L < L + 1 / ((n : ℝ) + 1) by linarith) hb
    rw [Filter.frequently_atTop] at hf1
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hf2
    obtain ⟨x, hxn, hx1⟩ := hf1 (max n N)
    exact ⟨x, le_trans (le_max_left _ _) hxn, hx1, hN x (le_trans (le_max_right _ _) hxn)⟩
  choose v hv_ge hv_lower hv_upper using hfreq
  refine ⟨v, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith [div_pos one_pos hε]
    refine ⟨N, fun n hn => ?_⟩
    simp only [Function.comp_apply, Real.dist_eq]
    have hbound : |u (v n) - L| < 1 / ((n : ℝ) + 1) := by
      rw [abs_lt]; exact ⟨by linarith [hv_lower n], by linarith [hv_upper n]⟩
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    have h2 : 1 / ((N : ℝ) + 1) < ε := by
      calc 1 / ((N : ℝ) + 1) ≤ 1 / (N : ℝ) := one_div_le_one_div_of_le hN_pos (by linarith)
        _ < ε := by rw [one_div, inv_lt_comm₀ hN_pos hε]; rwa [one_div] at hN
    linarith
  · exact Filter.tendsto_atTop_atTop.mpr (fun b => by
      obtain ⟨N, hN⟩ := exists_nat_ge b
      exact ⟨N, fun n hn => le_trans hN (le_trans (Nat.cast_le.mpr hn) (hv_ge n))⟩)

lemma chainOfRealLim {f : Filter ℕ} {u : ℕ → ENNReal} {C : NNReal}
    (hbound : ∀ᶠ n in f, u n ≤ C) :
    ENNReal.ofReal (Filter.limsup (fun n => (u n).toReal) f) = Filter.limsup u f := by
  refine le_antisymm ?_ ?_
  · by_cases hfbot : f = ⊥
    · subst f
      simp only [Filter.limsup_eq, Filter.eventually_bot, Set.setOf_true]
      have hreal_univ : ¬ BddBelow (Set.univ : Set ℝ) := by
        rintro ⟨a, ha⟩
        have := ha (show a - 1 ∈ (Set.univ : Set ℝ) from trivial)
        linarith
      rw [csInf_of_not_bddBelow hreal_univ]
      simp
    · rw [Filter.limsup_eq, Filter.limsup_eq]
      refine le_sInf ?_
      intro b hb
      by_cases hbtop : b = ⊤
      · rw [hbtop]
        exact le_top
      · rw [ENNReal.ofReal_le_iff_le_toReal hbtop]
        refine csInf_le ?_ ?_
        · refine ⟨0, ?_⟩
          intro x hx
          rcases f.eq_or_neBot with hf_eq | hne
          · exact False.elim (hfbot hf_eq)
          · haveI : Filter.NeBot f := hne
            rcases hx.exists with ⟨n, hn⟩
            exact ENNReal.toReal_nonneg.trans hn
        · filter_upwards [hb] with n hn
          exact ENNReal.toReal_mono hbtop hn
  · rw [Filter.limsup_eq, Filter.limsup_eq]
    refine le_of_forall_gt_imp_ge_of_dense fun x hx => ?_
    rcases ENNReal.lt_iff_exists_real_btwn.mp hx with ⟨y, hy⟩
    refine le_trans ?_ hy.2.2.le
    refine sInf_le ?_
    have hreal_event : ∀ᶠ n in f, (u n).toReal ≤ y := by
      have hy_pos : 0 < y := hy.1.lt_of_ne' fun h => by
        norm_num [h] at hy
      have hreal_lt :
          sInf {a : ℝ | ∀ᶠ n in f, (u n).toReal ≤ a} < y :=
        (ENNReal.ofReal_lt_ofReal_iff hy_pos).mp hy.2.1
      have hnonempty :
          {a : ℝ | ∀ᶠ n in f, (u n).toReal ≤ a}.Nonempty := by
        refine ⟨(C : ℝ), ?_⟩
        exact hbound.mono fun n hn => by
          simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hn
      rcases exists_lt_of_csInf_lt hnonempty hreal_lt with ⟨a, ha_event, hay⟩
      exact ha_event.mono fun n hn => le_trans hn hay.le
    filter_upwards [hbound, hreal_event] with n hn_bound hn_real
    exact
      (ENNReal.le_ofReal_iff_toReal_le
        (ne_top_of_le_ne_top ENNReal.coe_ne_top hn_bound) hy.1).2 hn_real

lemma chainLimCmp {α β γ : Type*} [ConditionallyCompleteLattice γ]
    {f : Filter α} {g : Filter β} {h : α → β} (ht : Filter.Tendsto h f g)
    {u : β → γ} (hf : Filter.IsCoboundedUnder (· ≤ ·) f (u ∘ h) := by isBoundedDefault)
    (hg : Filter.IsBoundedUnder (· ≤ ·) g u := by isBoundedDefault) :
    Filter.limsup (u ∘ h) f ≤ Filter.limsup u g := by
  rw [Filter.limsup_comp]
  exact Filter.limsup_le_limsup_of_le ht hf hg

lemma mangoldt_adjoint_hit_count_moment_bridge_from_first_second
    {Ω : Type} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {path : Ω → ℕ → ℕ} :
    μ Set.univ = 1 ->
      (∀ ω : Ω, strictly_increasing_divisibility_chain (path ω)) ->
        (∀ k : ℕ, Measurable fun ω : Ω => path ω k) ->
          mangoldt_adjoint_normalized_hit_expectation_limsup μ path ->
            mangoldt_adjoint_second_moment_bound μ path ->
              mangoldt_adjoint_hit_count_moment_bridge μ path := by
  classical
  intro hμ hchain hmeas hfirst hsecond
  have hfirst_integral : ∀ (A : Set ℕ) (x : ℝ), 0 < Real.log (Real.log x) ->
      (∫⁻ ω, ENNReal.ofReal (mangoldt_adjoint_normalized_hit_count path A x ω) ∂μ).toReal =
        ENNReal.toReal (∑' k : ℕ,
          μ {ω : Ω | path ω k ∈ A ∧ (path ω k : ℝ) ≤ x}) /
          Real.log (Real.log x) :=
    mangoldt_adjoint_normalized_hit_first_integral_from_chain hchain hmeas
  have hsecond_integral : ∀ (A : Set ℕ) (x C : ℝ), 0 ≤ C ->
      0 < Real.log (Real.log x) ->
        mangoldt_adjoint_hit_second_moment μ path A x ≤
          ENNReal.ofReal (C * (Real.log (Real.log x)) ^ 2) ->
          ∫⁻ ω,
            ((ENNReal.ofReal
              (mangoldt_adjoint_normalized_hit_count path A x ω)) ^ (2 : ℕ)) ∂μ ≤
            ENNReal.ofReal C :=
    mangoldt_adjoint_normalized_hit_second_integral_bound_from_chain hchain hmeas
  unfold mangoldt_adjoint_hit_count_moment_bridge
  intro A hA
  rcases hsecond A with ⟨C, hC, hCevent⟩
  let g : ℝ → ℝ := fun x =>
    (∫⁻ ω, ENNReal.ofReal (mangoldt_adjoint_normalized_hit_count path A x ω) ∂μ).toReal
  have hlimsup_g : Filter.limsup g Filter.atTop = mangoldt_weight_upper_density A := by
    rw [← hfirst A]
    apply Filter.limsup_congr
    filter_upwards [hCevent] with x hx
    exact hfirst_integral A x hx.1
  have hcobound : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop g := by
    exact Filter.isCoboundedUnder_le_of_le Filter.atTop (fun x => ENNReal.toReal_nonneg)
  have hpoint_le_square :
      ∀ y : ℝ, 0 ≤ y -> ENNReal.ofReal y ≤ (ENNReal.ofReal y) ^ (2 : ℕ) + 1 := by
    intro y hy
    have hreal : y ≤ y ^ 2 + 1 := by
      nlinarith [sq_nonneg y, sq_nonneg (y - 1)]
    simpa [pow_two, ENNReal.ofReal_mul, ENNReal.ofReal_add, hy, mul_nonneg hy hy]
      using ENNReal.ofReal_le_ofReal hreal
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop g := by
    refine ⟨C + 1, ?_⟩
    rw [Filter.eventually_map]
    filter_upwards [hCevent] with x hx
    have hsq := hsecond_integral A x C hC hx.1 hx.2
    have hlin : (∫⁻ ω, ENNReal.ofReal (mangoldt_adjoint_normalized_hit_count path A x ω) ∂μ) ≤
        ENNReal.ofReal (C + 1) := by
      calc
        (∫⁻ ω, ENNReal.ofReal (mangoldt_adjoint_normalized_hit_count path A x ω) ∂μ) ≤
            ∫⁻ ω,
              (ENNReal.ofReal (mangoldt_adjoint_normalized_hit_count path A x ω)) ^
                (2 : ℕ) + 1 ∂μ := by
          apply MeasureTheory.lintegral_mono
          intro ω
          apply hpoint_le_square
          unfold mangoldt_adjoint_normalized_hit_count chain_hits_count_up_to
          exact div_nonneg (Nat.cast_nonneg _) hx.1.le
        _ = (∫⁻ ω,
              (ENNReal.ofReal (mangoldt_adjoint_normalized_hit_count path A x ω)) ^
                (2 : ℕ) ∂μ) + μ Set.univ := by
          rw [MeasureTheory.lintegral_add_left']
          · simp
          · exact
              (mangoldt_adjoint_normalized_hit_count_aemeasurable_from_coordinates
                hchain hmeas A x).pow_const (2 : ℕ)
        _ ≤ ENNReal.ofReal C + 1 := by
          rw [hμ]
          exact add_le_add hsq le_rfl
        _ = ENNReal.ofReal (C + 1) := by
          rw [ENNReal.ofReal_add hC zero_le_one]
          norm_num
    exact ENNReal.toReal_le_of_le_ofReal (by linarith) hlin
  obtain ⟨u, hgu, hu⟩ := exists_seq_tendsto_limsup (u := g)
    (hc := hcobound) (hb := hbdd)
  have hgu_density :
      Filter.Tendsto (g ∘ u) Filter.atTop (nhds (mangoldt_weight_upper_density A)) := by
    simpa [hlimsup_g] using hgu
  have hgood_event : ∀ᶠ x in Filter.atTop,
      2 ≤ x ∧ 0 < Real.log (Real.log x) ∧
        mangoldt_adjoint_hit_second_moment μ path A x ≤
          ENNReal.ofReal (C * (Real.log (Real.log x)) ^ 2) := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ), hCevent] with x hx2 hxC
    exact ⟨hx2, hxC.1, hxC.2⟩
  have hgood_u : ∀ᶠ n in Filter.atTop,
      2 ≤ u n ∧ 0 < Real.log (Real.log (u n)) ∧
        mangoldt_adjoint_hit_second_moment μ path A (u n) ≤
          ENNReal.ofReal (C * (Real.log (Real.log (u n))) ^ 2) := hu hgood_event
  rcases (Filter.eventually_atTop.1 hgood_u) with ⟨N, hN⟩
  let xseq : ℕ → ℝ := fun j => u (j + N)
  refine ⟨xseq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hu.comp (Filter.tendsto_add_atTop_nat N)
  · intro j
    have hgood := hN (j + N) (by omega)
    exact ⟨hgood.1, hgood.2.1⟩
  · intro j
    exact Filter.Eventually.of_forall (fun ω =>
      mangoldt_adjoint_hit_index_finite_from_chain hchain A (xseq j) ω)
  · intro j
    exact mangoldt_adjoint_normalized_hit_count_aemeasurable_from_coordinates
      hchain hmeas A (xseq j)
  · have hseq_tendsto : Filter.Tendsto (fun j => g (u (j + N))) Filter.atTop
        (nhds (mangoldt_weight_upper_density A)) := by
      exact hgu_density.comp (Filter.tendsto_add_atTop_nat N)
    simpa [g, xseq] using hseq_tendsto.limsup_eq
  · refine ⟨C, hC, ?_⟩
    intro j
    have hgood := hN (j + N) (by omega)
    exact hsecond_integral A (xseq j) C hC hgood.2.1 hgood.2.2

abbrev mangoldt_adjoint_reverse_fatou_uniform_integrability_bridge
    {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (path : Ω → ℕ → ℕ) : Prop :=
  μ Set.univ = 1 ->
    (∀ k : ℕ, Measurable fun ω : Ω => path ω k) ->
      mangoldt_adjoint_hit_count_moment_bridge μ path ->
        mangoldt_adjoint_reverse_fatou_extraction_principle μ path

lemma mangoldt_adjoint_reverse_fatou_bridge_from_uniform_integrability
    {Ω : Type} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {path : Ω → ℕ → ℕ} :
    mangoldt_adjoint_reverse_fatou_uniform_integrability_bridge μ path := by
  intro hμ hmeas hbridge A hA
  classical
  haveI : MeasureTheory.IsProbabilityMeasure μ := ⟨hμ⟩
  rcases hbridge A hA with
    ⟨xseq, hxseq_tendsto, hxseq_pos, hfinite, hf_meas, hlim, C, hC_nonneg, hC⟩
  let U : ℕ → ENNReal := fun j : ℕ =>
    ∫⁻ ω,
      ENNReal.ofReal (mangoldt_adjoint_normalized_hit_count path A (xseq j) ω) ∂μ
  let F : Ω → ENNReal := fun ω : Ω =>
    Filter.limsup
      (fun j : ℕ => ENNReal.ofReal
        (mangoldt_adjoint_normalized_hit_count path A (xseq j) ω))
      Filter.atTop
  let Y : ENNReal := ∫⁻ ω, F ω ∂μ
  have hnonneg : ∀ j : ℕ, ∀ ω : Ω,
      0 ≤ mangoldt_adjoint_normalized_hit_count path A (xseq j) ω := by
    intro j ω
    rw [mangoldt_adjoint_normalized_hit_count]
    exact div_nonneg (Nat.cast_nonneg _) (le_of_lt (hxseq_pos j).2)
  have htail_real : ∀ R y : ℝ, 0 < R -> 0 ≤ y ->
      y ≤ min y R + y ^ 2 / R := by
    intro R y hR hy
    by_cases hyR : y ≤ R
    · rw [min_eq_left hyR]
      exact le_add_of_nonneg_right (div_nonneg (sq_nonneg y) (le_of_lt hR))
    · have hRy : R ≤ y := le_of_not_ge hyR
      rw [min_eq_right hRy]
      have hdiv : y ≤ y ^ 2 / R := by
        rw [le_div_iff₀ hR]
        nlinarith
      exact hdiv.trans (le_add_of_nonneg_left (le_of_lt hR))
  have htail_enn : ∀ R y : ℝ, 0 < R -> 0 ≤ y ->
      ENNReal.ofReal y ≤
        min (ENNReal.ofReal y) (ENNReal.ofReal R) +
          (ENNReal.ofReal R)⁻¹ * (ENNReal.ofReal y) ^ (2 : ℕ) := by
    intro R y hR hy
    calc
      ENNReal.ofReal y ≤ ENNReal.ofReal (min y R + y ^ 2 / R) :=
        ENNReal.ofReal_le_ofReal (htail_real R y hR hy)
      _ = min (ENNReal.ofReal y) (ENNReal.ofReal R) +
            (ENNReal.ofReal R)⁻¹ * (ENNReal.ofReal y) ^ (2 : ℕ) := by
        rw [ENNReal.ofReal_add (le_min hy (le_of_lt hR))
          (div_nonneg (sq_nonneg y) (le_of_lt hR))]
        rw [ENNReal.ofReal_min, ENNReal.ofReal_div_of_pos hR, ENNReal.ofReal_pow hy]
        rw [div_eq_mul_inv, mul_comm]
  have h_integral_tail : ∀ (N j : ℕ),
      U j ≤
        ∫⁻ (ω : Ω),
          min (ENNReal.ofReal (mangoldt_adjoint_normalized_hit_count path A (xseq j) ω))
            (ENNReal.ofReal ((N + 1 : ℕ) : ℝ)) ∂μ +
          (ENNReal.ofReal ((N + 1 : ℕ) : ℝ))⁻¹ *
            ∫⁻ (ω : Ω),
              (ENNReal.ofReal
                (mangoldt_adjoint_normalized_hit_count path A (xseq j) ω)) ^ (2 : ℕ) ∂μ := by
    intro N j
    have hRpos : 0 < ((N + 1 : ℕ) : ℝ) := by positivity
    calc
      U j =
          ∫⁻ (ω : Ω),
            ENNReal.ofReal (mangoldt_adjoint_normalized_hit_count path A (xseq j) ω) ∂μ := rfl
      _ ≤ ∫⁻ (ω : Ω),
            min (ENNReal.ofReal (mangoldt_adjoint_normalized_hit_count path A (xseq j) ω))
              (ENNReal.ofReal ((N + 1 : ℕ) : ℝ)) +
            (ENNReal.ofReal ((N + 1 : ℕ) : ℝ))⁻¹ *
              (ENNReal.ofReal (mangoldt_adjoint_normalized_hit_count path A (xseq j) ω)) ^
                (2 : ℕ) ∂μ := by
        refine MeasureTheory.lintegral_mono fun ω => ?_
        exact htail_enn _ _ hRpos (hnonneg j ω)
      _ = ∫⁻ (ω : Ω),
            min (ENNReal.ofReal (mangoldt_adjoint_normalized_hit_count path A (xseq j) ω))
              (ENNReal.ofReal ((N + 1 : ℕ) : ℝ)) ∂μ +
          ∫⁻ (ω : Ω),
            (ENNReal.ofReal ((N + 1 : ℕ) : ℝ))⁻¹ *
              (ENNReal.ofReal (mangoldt_adjoint_normalized_hit_count path A (xseq j) ω)) ^
                (2 : ℕ) ∂μ := by
        rw [MeasureTheory.lintegral_add_left']
        exact (hf_meas j).min aemeasurable_const
      _ = ∫⁻ (ω : Ω),
            min (ENNReal.ofReal (mangoldt_adjoint_normalized_hit_count path A (xseq j) ω))
              (ENNReal.ofReal ((N + 1 : ℕ) : ℝ)) ∂μ +
          (ENNReal.ofReal ((N + 1 : ℕ) : ℝ))⁻¹ *
            ∫⁻ (ω : Ω),
              (ENNReal.ofReal
                (mangoldt_adjoint_normalized_hit_count path A (xseq j) ω)) ^ (2 : ℕ) ∂μ := by
        rw [MeasureTheory.lintegral_const_mul'']
        exact (hf_meas j).pow_const (2 : ℕ)
  have htrunc_rev : ∀ N : ℕ,
      Filter.limsup
        (fun j : ℕ => ∫⁻ (ω : Ω),
          min (ENNReal.ofReal (mangoldt_adjoint_normalized_hit_count path A (xseq j) ω))
            (ENNReal.ofReal ((N + 1 : ℕ) : ℝ)) ∂μ)
        Filter.atTop ≤ Y := by
    intro N
    let R : ENNReal := ENNReal.ofReal ((N + 1 : ℕ) : ℝ)
    let fmin : ℕ → Ω → ENNReal := fun j ω =>
      min (ENNReal.ofReal (mangoldt_adjoint_normalized_hit_count path A (xseq j) ω)) R
    have hfmin : ∀ j : ℕ, AEMeasurable (fmin j) μ := by
      intro j
      exact (hf_meas j).min aemeasurable_const
    let fmk : ℕ → Ω → ENNReal := fun j => (hfmin j).mk (fmin j)
    have hfmk_meas : ∀ j : ℕ, Measurable (fmk j) := by
      intro j
      exact (hfmin j).measurable_mk
    have hbound : ∀ j : ℕ, fmk j ≤ᵐ[μ] fun _ : Ω => R := by
      intro j
      filter_upwards [(hfmin j).ae_eq_mk] with ω hω
      change (hfmin j).mk (fmin j) ω ≤ R
      rw [← hω]
      exact min_le_right _ _
    have hfin : (∫⁻ _ : Ω, R ∂μ) ≠ (⊤ : ENNReal) := by
      simp [R]
    have hrev := MeasureTheory.limsup_lintegral_le (μ := μ) (f := fmk)
      (g := fun _ : Ω => R) hfmk_meas hbound hfin
    have hleft :
        Filter.limsup (fun j : ℕ => ∫⁻ (ω : Ω), fmin j ω ∂μ) Filter.atTop =
          Filter.limsup (fun j : ℕ => ∫⁻ (ω : Ω), fmk j ω ∂μ) Filter.atTop := by
      refine Filter.limsup_congr ?_
      exact Filter.Eventually.of_forall fun j =>
        MeasureTheory.lintegral_congr_ae ((hfmin j).ae_eq_mk)
    have hlim_eq :
        (fun ω : Ω => Filter.limsup (fun j : ℕ => fmk j ω) Filter.atTop) =ᵐ[μ]
          fun ω : Ω => Filter.limsup (fun j : ℕ => fmin j ω) Filter.atTop := by
      filter_upwards [MeasureTheory.ae_all_iff.2 (fun j => (hfmin j).ae_eq_mk)] with ω hω
      exact Filter.limsup_congr (Filter.Eventually.of_forall fun j => (hω j).symm)
    calc
      Filter.limsup (fun j : ℕ => ∫⁻ (ω : Ω),
          min (ENNReal.ofReal (mangoldt_adjoint_normalized_hit_count path A (xseq j) ω))
            (ENNReal.ofReal ((N + 1 : ℕ) : ℝ)) ∂μ)
          Filter.atTop =
          Filter.limsup (fun j : ℕ => ∫⁻ (ω : Ω), fmin j ω ∂μ) Filter.atTop := rfl
      _ = Filter.limsup (fun j : ℕ => ∫⁻ (ω : Ω), fmk j ω ∂μ) Filter.atTop := hleft
      _ ≤ ∫⁻ (ω : Ω), Filter.limsup (fun j : ℕ => fmk j ω) Filter.atTop ∂μ := hrev
      _ = ∫⁻ (ω : Ω), Filter.limsup (fun j : ℕ => fmin j ω) Filter.atTop ∂μ :=
        MeasureTheory.lintegral_congr_ae hlim_eq
      _ ≤ Y := by
        refine MeasureTheory.lintegral_mono fun ω => ?_
        dsimp [Y, F, fmin]
        refine Filter.limsup_le_limsup (Filter.Eventually.of_forall ?_)
        intro j
        exact min_le_left _ _
  have hinv_cast : Filter.Tendsto
      (fun N : ℕ => (((N + 1 : ℕ) : ENNReal))⁻¹) Filter.atTop (nhds 0) := by
    exact ENNReal.tendsto_inv_nat_nhds_zero.comp (Filter.tendsto_add_atTop_nat 1)
  have hinv : Filter.Tendsto
      (fun N : ℕ => (ENNReal.ofReal (((N + 1 : ℕ) : ℝ)))⁻¹) Filter.atTop (nhds 0) := by
    convert hinv_cast with N
    rw [ENNReal.ofReal_natCast]
  have htail_left : Filter.Tendsto
      (fun N : ℕ => ENNReal.ofReal C *
        (ENNReal.ofReal (((N + 1 : ℕ) : ℝ)))⁻¹) Filter.atTop (nhds 0) := by
    simpa using ENNReal.Tendsto.const_mul hinv (a := ENNReal.ofReal C) (Or.inr (by simp))
  have htail_tendsto : Filter.Tendsto
      (fun N : ℕ => (ENNReal.ofReal (((N + 1 : ℕ) : ℝ)))⁻¹ * ENNReal.ofReal C)
      Filter.atTop (nhds 0) := by
    simpa [mul_comm] using htail_left
  have hL_le_Y : Filter.limsup U Filter.atTop ≤ Y := by
    refine ENNReal.le_of_forall_pos_le_add ?_
    intro ε hε hYfin
    let η : NNReal := ε / 2
    have hηpos : 0 < η := by
      exact half_pos hε
    have hηsum : (η : ENNReal) + (η : ENNReal) = (ε : ENNReal) := by
      rw [← ENNReal.coe_add]
      congr
      exact add_halves ε
    have hηenn : (0 : ENNReal) < (η : ENNReal) := by
      exact_mod_cast hηpos
    have htail_event := (ENNReal.tendsto_nhds_zero.mp htail_tendsto) (η : ENNReal) hηenn
    rcases Filter.Eventually.exists htail_event with ⟨N, htailN⟩
    let V : ℕ → ENNReal := fun j : ℕ =>
      ∫⁻ (ω : Ω),
        min (ENNReal.ofReal (mangoldt_adjoint_normalized_hit_count path A (xseq j) ω))
          (ENNReal.ofReal ((N + 1 : ℕ) : ℝ)) ∂μ
    have hV_bdd : Filter.IsBoundedUnder LE.le Filter.atTop V := by
      simpa [Filter.IsBoundedUnder] using
        (Filter.isBounded_le_of_top (f := Filter.map V Filter.atTop))
    have hV_limsup : Filter.limsup V Filter.atTop ≤ Y := by
      simpa [V] using htrunc_rev N
    have hY_lt_add : Y < Y + (η : ENNReal) := by
      exact ENNReal.lt_add_right (ne_of_lt hYfin) (ne_of_gt hηenn)
    have hV_event_lt : ∀ᶠ j : ℕ in Filter.atTop, V j < Y + (η : ENNReal) :=
      Filter.eventually_lt_of_limsup_lt (f := Filter.atTop) (u := V)
        (hV_limsup.trans_lt hY_lt_add) hV_bdd
    have hU_event : ∀ᶠ j : ℕ in Filter.atTop, U j ≤ Y + (ε : ENNReal) := by
      filter_upwards [hV_event_lt] with j hVj
      have hmain : U j ≤ V j +
          (ENNReal.ofReal (((N + 1 : ℕ) : ℝ)))⁻¹ * ENNReal.ofReal C := by
        calc
          U j ≤ V j +
              (ENNReal.ofReal (((N + 1 : ℕ) : ℝ)))⁻¹ *
                ∫⁻ (ω : Ω),
                  (ENNReal.ofReal
                    (mangoldt_adjoint_normalized_hit_count path A (xseq j) ω)) ^ (2 : ℕ) ∂μ := by
            simpa [V] using h_integral_tail N j
          _ ≤ V j +
              (ENNReal.ofReal (((N + 1 : ℕ) : ℝ)))⁻¹ * ENNReal.ofReal C := by
            exact add_le_add (le_refl (V j))
              (mul_le_mul_of_nonneg_left (hC j)
                zero_le)
      calc
        U j ≤ V j + (ENNReal.ofReal (((N + 1 : ℕ) : ℝ)))⁻¹ * ENNReal.ofReal C := hmain
        _ ≤ V j + (η : ENNReal) := add_le_add (le_refl (V j)) htailN
        _ ≤ (Y + (η : ENNReal)) + (η : ENNReal) :=
          add_le_add (le_of_lt hVj) (le_refl (η : ENNReal))
        _ = Y + (ε : ENNReal) := by
          rw [add_assoc, hηsum]
    exact Filter.limsup_le_of_le (f := Filter.atTop) (u := U)
      (a := Y + (ε : ENNReal)) (h := hU_event)
  let B : NNReal := ⟨C + 2, by linarith⟩
  have hU_bound : ∀ j : ℕ, U j ≤ (B : ENNReal) := by
    intro j
    have hmin_le_one :
        (∫⁻ (ω : Ω),
          min (ENNReal.ofReal (mangoldt_adjoint_normalized_hit_count path A (xseq j) ω))
            (ENNReal.ofReal (((0 + 1 : ℕ) : ℝ))) ∂μ) ≤ (1 : ENNReal) := by
      calc
        (∫⁻ (ω : Ω),
          min (ENNReal.ofReal (mangoldt_adjoint_normalized_hit_count path A (xseq j) ω))
            (ENNReal.ofReal (((0 + 1 : ℕ) : ℝ))) ∂μ) ≤
            ∫⁻ (_ : Ω), (1 : ENNReal) ∂μ := by
          refine MeasureTheory.lintegral_mono fun ω => ?_
          simp
        _ = (1 : ENNReal) := by
          simp
    have htailmul :
        (ENNReal.ofReal (((0 + 1 : ℕ) : ℝ)))⁻¹ *
          ∫⁻ (ω : Ω),
            (ENNReal.ofReal
              (mangoldt_adjoint_normalized_hit_count path A (xseq j) ω)) ^ (2 : ℕ) ∂μ ≤
          ENNReal.ofReal C := by
      simpa using hC j
    have hBbound : (1 : ENNReal) + ENNReal.ofReal C ≤ (B : ENNReal) := by
      calc
        (1 : ENNReal) + ENNReal.ofReal C = ENNReal.ofReal (1 + C) := by
          rw [ENNReal.ofReal_add zero_le_one hC_nonneg]
          norm_num
        _ ≤ ENNReal.ofReal (C + 2) := ENNReal.ofReal_le_ofReal (by linarith)
        _ = (B : ENNReal) := by
          change ENNReal.ofReal (B : ℝ) = (B : ENNReal)
          exact ENNReal.ofReal_coe_nnreal
    calc
      U j ≤
          (∫⁻ (ω : Ω),
            min (ENNReal.ofReal (mangoldt_adjoint_normalized_hit_count path A (xseq j) ω))
              (ENNReal.ofReal (((0 + 1 : ℕ) : ℝ))) ∂μ) +
            (ENNReal.ofReal (((0 + 1 : ℕ) : ℝ)))⁻¹ *
              ∫⁻ (ω : Ω),
                (ENNReal.ofReal
                  (mangoldt_adjoint_normalized_hit_count path A (xseq j) ω)) ^ (2 : ℕ) ∂μ := by
        simpa using h_integral_tail 0 j
      _ ≤ (1 : ENNReal) + ENNReal.ofReal C := add_le_add hmin_le_one htailmul
      _ ≤ (B : ENNReal) := hBbound
  have hL_eq :
      ENNReal.ofReal (mangoldt_weight_upper_density A) = Filter.limsup U Filter.atTop := by
    have htmp := chainOfRealLim (f := Filter.atTop) (u := U) (C := B)
      (Filter.Eventually.of_forall hU_bound)
    simpa [U, hlim] using htmp
  have hY_lower : ENNReal.ofReal (mangoldt_weight_upper_density A) ≤ Y := by
    rw [hL_eq]
    exact hL_le_Y
  have hpath_limsup : ∃ ω : Ω, ENNReal.ofReal (mangoldt_weight_upper_density A) ≤ F ω := by
    by_cases hYtop : Y = (⊤ : ENNReal)
    · by_contra hnone
      have hle_point : ∀ ω : Ω, F ω ≤ ENNReal.ofReal (mangoldt_weight_upper_density A) := by
        intro ω
        by_contra hle
        have hge : ENNReal.ofReal (mangoldt_weight_upper_density A) ≤ F ω :=
          le_of_lt (not_le.mp hle)
        exact hnone ⟨ω, hge⟩
      have hYle : Y ≤ ENNReal.ofReal (mangoldt_weight_upper_density A) := by
        dsimp [Y]
        calc
          ∫⁻ (ω : Ω), F ω ∂μ ≤
              ∫⁻ (_ : Ω), ENNReal.ofReal (mangoldt_weight_upper_density A) ∂μ := by
            exact MeasureTheory.lintegral_mono fun ω => hle_point ω
          _ = ENNReal.ofReal (mangoldt_weight_upper_density A) := by
            simp
      have htop_le : (⊤ : ENNReal) ≤ ENNReal.ofReal (mangoldt_weight_upper_density A) := by
        simp [Y, hYtop] at hYle
      have hfinite_top : ENNReal.ofReal (mangoldt_weight_upper_density A) < (⊤ : ENNReal) := by
        simp
      exact (not_lt_of_ge htop_le) hfinite_top
    · have hYne : (∫⁻ (ω : Ω), F ω ∂μ) ≠ (⊤ : ENNReal) := by
        simpa [Y] using hYtop
      rcases MeasureTheory.exists_lintegral_le (μ := μ) (f := F) hYne with ⟨ω, hωY⟩
      exact ⟨ω, hY_lower.trans hωY⟩
  rcases hpath_limsup with ⟨ω, hω⟩
  refine ⟨ω, ?_⟩
  unfold chain_hits_density_at_least upper_chain_hit_density at *
  exact hω.trans (by
    simpa [F, Function.comp_def, mangoldt_adjoint_normalized_hit_count] using
      chainLimCmp hxseq_tendsto
        (u := fun x : ℝ => ENNReal.ofReal
          ((chain_hits_count_up_to (path ω) A x : ℝ) / Real.log (Real.log x))))

lemma mangoldt_adjoint_second_moment_bound_from_constructed_path_data {Ω : Type}
    [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {path : Ω → ℕ → ℕ} :
    mangoldt_adjoint_constructed_path_data μ path ->
      mangoldt_adjoint_second_moment_bound μ path := by
  intro hdata
  exact mangoldt_adjoint_second_moment_bound_from_two_point_divisor_bound
    (mangoldt_adjoint_two_point_divisor_bound_from_constructed_path_data hdata)

lemma mangoldt_adjoint_reverse_fatou_extraction_principle_from_constructed_path_data
    {Ω : Type} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {path : Ω → ℕ → ℕ} :
    mangoldt_adjoint_constructed_path_data μ path ->
      mangoldt_adjoint_second_moment_bound μ path ->
        mangoldt_adjoint_reverse_fatou_extraction_principle μ path := by
  exact fun hdata hsecond =>
    (mangoldt_adjoint_reverse_fatou_bridge_from_uniform_integrability (μ := μ) (path := path))
      hdata.mass hdata.measurable
      (mangoldt_adjoint_hit_count_moment_bridge_from_first_second
        hdata.mass hdata.chain hdata.measurable
        (mangoldt_adjoint_normalized_hit_expectation_limsup_from_visit_identity hdata) hsecond)

lemma mangoldt_adjoint_constructed_path_data_from_kernel_path_data {Ω : Type}
    [MeasurableSpace Ω] {P U : ℕ → ℕ → ℝ} {μ : MeasureTheory.Measure Ω}
    {path : Ω → ℕ → ℕ} :
    mangoldt_adjoint_kernel_package P U ->
      mangoldt_adjoint_kernel_path_data U μ path ->
        mangoldt_adjoint_constructed_path_data μ path := by
  intro hpack hdata
  rcases hdata with ⟨hμ, hstart, hchain, hmeas, hsupp, hmarkov⟩
  exact ⟨hμ, hchain, hmeas,
    mangoldt_adjoint_visit_identity_from_kernel_path_data hpack
      ⟨hμ, hstart, hchain, hmeas, hsupp, hmarkov⟩⟩

lemma mangoldt_adjoint_constructed_path_data_exists :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
      (path : Ω → ℕ → ℕ), @mangoldt_adjoint_constructed_path_data Ω mΩ μ path := by
  rcases mangoldt_adjoint_kernel_path_data_exists with
    ⟨P, U, Ω, mΩ, μ, path, hpack, hdata⟩
  exact ⟨Ω, mΩ, μ, path,
    mangoldt_adjoint_constructed_path_data_from_kernel_path_data hpack hdata⟩

lemma mangoldt_adjoint_random_model_from_constructed_path_data {Ω : Type}
    [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {path : Ω → ℕ → ℕ} :
    mangoldt_adjoint_constructed_path_data μ path ->
      mangoldt_adjoint_second_moment_bound μ path ->
        mangoldt_adjoint_reverse_fatou_extraction_principle μ path ->
          mangoldt_adjoint_random_model μ path := by
  intro hdata hsecond hfatou
  exact ⟨hdata.mass, hdata.chain, hdata.measurable, hdata.visit, hsecond, hfatou⟩

lemma mangoldt_adjoint_reverse_fatou_extraction_principle_from_model {Ω : Type}
    [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {path : Ω → ℕ → ℕ} :
    mangoldt_adjoint_random_model μ path ->
      mangoldt_adjoint_reverse_fatou_extraction_principle μ path := by
  intro hmodel
  exact hmodel.reverse_fatou

lemma mangoldt_adjoint_random_model_exists :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
      (path : Ω → ℕ → ℕ), @mangoldt_adjoint_random_model Ω mΩ μ path := by
  rcases mangoldt_adjoint_constructed_path_data_exists with ⟨Ω, mΩ, μ, path, hdata⟩
  let hsecond := @mangoldt_adjoint_second_moment_bound_from_constructed_path_data
    Ω mΩ μ path hdata
  let hfatou := @mangoldt_adjoint_reverse_fatou_extraction_principle_from_constructed_path_data
    Ω mΩ μ path hdata hsecond
  exact ⟨Ω, mΩ, μ, path,
    @mangoldt_adjoint_random_model_from_constructed_path_data Ω mΩ μ path hdata hsecond hfatou⟩

lemma mangoldt_adjoint_reverse_fatou_path_extraction {Ω : Type} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {path : Ω → ℕ → ℕ} :
    mangoldt_adjoint_random_model μ path ->
      ∀ A : Set ℕ, 0 < mangoldt_weight_upper_density A ->
        ∃ n : ℕ → ℕ,
          strictly_increasing_divisibility_chain n ∧
          chain_hits_density_at_least n A (mangoldt_weight_upper_density A) := by
  intro hmodel A hA
  exact Exists.elim
    (mangoldt_adjoint_reverse_fatou_extraction_principle_from_model hmodel A hA)
    (fun omega hhit =>
      Exists.intro (path omega) (And.intro (hmodel.chain omega) hhit))

lemma mangoldt_adjoint_chain_density_selection :
    ∀ A : Set ℕ, 0 < mangoldt_weight_upper_density A ->
      ∃ n : ℕ → ℕ,
        strictly_increasing_divisibility_chain n ∧
        chain_hits_density_at_least n A (mangoldt_weight_upper_density A) := by
  rcases mangoldt_adjoint_random_model_exists with ⟨Ω, mΩ, μ, path, hmodel⟩
  exact @mangoldt_adjoint_reverse_fatou_path_extraction Ω mΩ μ path hmodel

lemma probabilistic_dense_ambient_chain :
    ∀ A : Set ℕ, 0 < upper_doubly_log_density A ->
      ∃ n : ℕ → ℕ,
        strictly_increasing_divisibility_chain n ∧
        chain_hits_density_at_least n A (upper_doubly_log_density A) := by
  intro A hA
  have hdensity : mangoldt_weight_upper_density A = upper_doubly_log_density A := by
    simpa [mangoldt_weight_upper_density] using mangoldt_weight_aggregate_comparison A
  have hpos : 0 < mangoldt_weight_upper_density A := by
    rwa [hdensity]
  rcases mangoldt_adjoint_chain_density_selection A hpos with ⟨n, hchain, hhit⟩
  exact ⟨n, hchain, by simpa [hdensity] using hhit⟩

lemma dense_hits_subchain_in_set :
    ∀ (A : Set ℕ) (ambient : ℕ → ℕ),
      0 < upper_doubly_log_density A ->
      strictly_increasing_divisibility_chain ambient ->
      chain_hits_density_at_least ambient A (upper_doubly_log_density A) ->
        ∃ n : ℕ → ℕ,
          strictly_increasing_divisibility_chain n ∧
          chain_in_set n A ∧
          upper_chain_density_at_least n (upper_doubly_log_density A) := by
  classical
  intro A ambient hApos hambient hhit
  let p : ℕ → Prop := fun i => ambient i ∈ A
  have hpinf : (setOf p).Infinite := by
    by_contra hpinf
    have hpfin : (setOf p).Finite := Set.not_infinite.mp hpinf
    have hbound : ∀ x : ℝ,
        chain_hits_count_up_to ambient A x ≤ (setOf p).ncard := by
      intro x
      have hsubset : {i : ℕ | ambient i ∈ A ∧ (ambient i : ℝ) ≤ x} ⊆ setOf p := by
        intro i hi
        exact hi.1
      simpa [chain_hits_count_up_to, p] using Set.ncard_le_ncard hsubset hpfin
    have hloglog_tendsto :
        Filter.Tendsto (fun x : ℝ => Real.log (Real.log x)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
    have htend_real :
        Filter.Tendsto
          (fun x : ℝ => ((setOf p).ncard : ℝ) / Real.log (Real.log x))
          Filter.atTop (nhds 0) :=
      Filter.Tendsto.const_div_atTop hloglog_tendsto ((setOf p).ncard : ℝ)
    have htend_bound :
        Filter.Tendsto
          (fun x : ℝ => ENNReal.ofReal
            (((setOf p).ncard : ℝ) / Real.log (Real.log x)))
          Filter.atTop (nhds 0) := by
      change Filter.Tendsto
        (ENNReal.ofReal ∘ fun x : ℝ => ((setOf p).ncard : ℝ) / Real.log (Real.log x))
        Filter.atTop (nhds 0)
      simpa using (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp htend_real
    have hlim_bound :
        Filter.limsup
            (fun x : ℝ => ENNReal.ofReal
              (((setOf p).ncard : ℝ) / Real.log (Real.log x)))
            Filter.atTop = 0 :=
      htend_bound.limsup_eq
    have heventually_le :
        ∀ᶠ x : ℝ in Filter.atTop,
          ENNReal.ofReal
              ((chain_hits_count_up_to ambient A x : ℝ) / Real.log (Real.log x)) ≤
            ENNReal.ofReal
              (((setOf p).ncard : ℝ) / Real.log (Real.log x)) := by
      filter_upwards [Filter.eventually_gt_atTop (Real.exp 1)] with x hx
      apply ENNReal.ofReal_mono
      have hlog_gt_one : 1 < Real.log x := by
        simpa using Real.log_lt_log (Real.exp_pos 1) hx
      have hden_pos : 0 < Real.log (Real.log x) := by
        simpa using Real.log_lt_log (show (0 : ℝ) < 1 by norm_num) hlog_gt_one
      exact div_le_div_of_nonneg_right (by exact_mod_cast hbound x) (le_of_lt hden_pos)
    have hhit_zero : upper_chain_hit_density ambient A = 0 := by
      unfold upper_chain_hit_density
      exact le_antisymm
        ((Filter.limsup_le_limsup heventually_le).trans (le_of_eq hlim_bound)) bot_le
    have hpos_enn : 0 < ENNReal.ofReal (upper_doubly_log_density A) := by
      exact ENNReal.ofReal_pos.mpr hApos
    have hle_zero : ENNReal.ofReal (upper_doubly_log_density A) ≤ 0 := by
      simpa [chain_hits_density_at_least, hhit_zero] using hhit
    exact (not_lt_of_ge hle_zero) hpos_enn
  let e : ℕ → ℕ := Nat.nth p
  let n : ℕ → ℕ := fun k => ambient (e k)
  have he_strict : StrictMono e := by
    simpa [e] using Nat.nth_strictMono hpinf
  have hdvd_le : ∀ {i j : ℕ}, i ≤ j -> ambient i ∣ ambient j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact dvd_rfl
    | succ j _ ih => exact dvd_trans ih (hambient.2 j)
  refine ⟨n, ?_, ?_, ?_⟩
  · constructor
    · simpa [n, Function.comp_def] using hambient.1.comp he_strict
    · intro i
      exact hdvd_le (le_of_lt (he_strict (Nat.lt_succ_self i)))
  · intro i
    simpa [n, e, p] using Nat.nth_mem_of_infinite hpinf i
  · have hcount : ∀ x : ℝ, chain_count_up_to n x = chain_hits_count_up_to ambient A x := by
      intro x
      have himage :
          e '' {k : ℕ | (ambient (e k) : ℝ) ≤ x} =
            {i : ℕ | p i ∧ (ambient i : ℝ) ≤ x} := by
        ext i
        constructor
        · rintro ⟨k, hk, rfl⟩
          exact ⟨by simpa [e, p] using Nat.nth_mem_of_infinite hpinf k, hk⟩
        · intro hi
          have hi_range : i ∈ Set.range e := by
            change i ∈ Set.range (Nat.nth p)
            rw [Nat.range_nth_of_infinite hpinf]
            exact hi.1
          rcases hi_range with ⟨k, rfl⟩
          exact ⟨k, hi.2, rfl⟩
      have hinj : Function.Injective e := by
        simpa [e] using Nat.nth_injective hpinf
      have hncard :
          Set.ncard {k : ℕ | (ambient (e k) : ℝ) ≤ x} =
            Set.ncard {i : ℕ | p i ∧ (ambient i : ℝ) ≤ x} := by
        rw [← himage, Set.ncard_image_of_injective _ hinj]
      simpa [chain_count_up_to, chain_hits_count_up_to, n, p] using hncard
    have hdensity : upper_chain_density n = upper_chain_hit_density ambient A := by
      simp [upper_chain_density, upper_chain_hit_density, hcount]
    simpa [upper_chain_density_at_least, chain_hits_density_at_least, hdensity] using hhit

theorem erdos_sarkozy_szemeredi_1217 :
    ∀ A : Set ℕ, 0 < upper_doubly_log_density A ->
      ∃ n : ℕ → ℕ,
        strictly_increasing_divisibility_chain n ∧
        chain_in_set n A ∧
        upper_chain_density_at_least n (upper_doubly_log_density A) := by
  intro A hA
  rcases probabilistic_dense_ambient_chain A hA with ⟨ambient, hambient, hhit⟩
  exact dense_hits_subchain_in_set A ambient hA hambient hhit

theorem theorem_164 :
    Summable (fun n : ℕ => prime_layer.indicator erdos_weight n) ∧
      ∀ A : Set ℕ, primitive_set A ->
        Summable (fun n : ℕ => A.indicator erdos_weight n) ∧
          erdos_sum A ≤ erdos_sum prime_layer :=
  erdos_primitive_set_conjecture_164

theorem theorem_1217 :
    ∀ A : Set ℕ, 0 < upper_doubly_log_density A ->
      ∃ n : ℕ → ℕ,
        strictly_increasing_divisibility_chain n ∧
        chain_in_set n A ∧
        upper_chain_density_at_least n (upper_doubly_log_density A) :=
  erdos_sarkozy_szemeredi_1217

def omega_layer (k : ℕ) : Set ℕ :=
  {n : ℕ | ArithmeticFunction.cardFactors n = k}

def omega_ge_layer (k : ℕ) : Set ℕ :=
  {n : ℕ | k ≤ ArithmeticFunction.cardFactors n}

lemma omega_layer_subset_omega_ge_layer (k : ℕ) :
    omega_layer k ⊆ omega_ge_layer k :=
  fun _ hn => le_of_eq (Eq.symm hn)

lemma omega_layer_positive_primitive (k : ℕ) :
    primitive_set ({n : ℕ | 0 < n} ∩ omega_layer k) := by
  intro a ha b hb hne hdvd
  have ha_pos : 0 < a := ha.1
  have hb_pos : 0 < b := hb.1
  have hle : a ≤ b := Nat.le_of_dvd hb_pos hdvd
  have hlt : a < b := lt_of_le_of_ne hle hne
  have homega_lt :
      ArithmeticFunction.cardFactors a < ArithmeticFunction.cardFactors b :=
    mangoldt_adjoint_card_factors_strict_of_dvd_lt (Nat.ne_of_gt ha_pos) hdvd hlt
  have haOmega : ArithmeticFunction.cardFactors a = k := ha.2
  have hbOmega : ArithmeticFunction.cardFactors b = k := hb.2
  omega

def restrict_to_primes (A Q : Set ℕ) : Set ℕ :=
  {n : ℕ | n ∈ A ∧ ∀ p : ℕ, Nat.Prime p -> p ∣ n -> p ∈ Q}

lemma restrict_to_primes_subset_left (A Q : Set ℕ) :
    restrict_to_primes A Q ⊆ A :=
  fun _ hn => hn.1

lemma restrict_to_primes_primitive {A Q : Set ℕ} (hA : primitive_set A) :
    primitive_set (restrict_to_primes A Q) :=
  primitive_set_of_subset hA (restrict_to_primes_subset_left A Q)

lemma restrict_to_primes_subset_omega_ge {A Q : Set ℕ} {k : ℕ}
    (hA : A ⊆ omega_ge_layer k) :
    restrict_to_primes A Q ⊆ omega_ge_layer k :=
  fun _ hn => hA hn.1

lemma restrict_to_primes_mono_left {A B Q : Set ℕ} (hAB : A ⊆ B) :
    restrict_to_primes A Q ⊆ restrict_to_primes B Q :=
  fun _ hn => ⟨hAB hn.1, hn.2⟩

lemma restrict_to_primes.divisor_prime_factors {A Q : Set ℕ} {n d : ℕ}
    (hn : n ∈ restrict_to_primes A Q) (hdvd : d ∣ n) :
    ∀ p : ℕ, Nat.Prime p -> p ∣ n / d -> p ∈ Q :=
  fun p hp hpd => hn.2 p hp (dvd_trans hpd (Nat.div_dvd_of_dvd hdvd))

lemma restrict_to_primes.div_mem_univ {A Q : Set ℕ} {n d : ℕ}
    (hn : n ∈ restrict_to_primes A Q) (hdvd : d ∣ n) :
    n / d ∈ restrict_to_primes (Set.univ : Set ℕ) Q :=
  ⟨Set.mem_univ _, restrict_to_primes.divisor_prime_factors hn hdvd⟩

abbrev IsSetOfOddPrimes (Q : Set ℕ) : Prop :=
  ∀ p : ℕ, p ∈ Q -> Nat.Prime p ∧ p ≠ 2

lemma IsSetOfOddPrimes.ne_two {Q : Set ℕ} (hQ : IsSetOfOddPrimes Q) {p : ℕ}
    (hp : p ∈ Q) :
    p ≠ 2 :=
  (hQ p hp).2

lemma IsSetOfOddPrimes.prime {Q : Set ℕ} (hQ : IsSetOfOddPrimes Q) {p : ℕ}
    (hp : p ∈ Q) :
    Nat.Prime p :=
  (hQ p hp).1

lemma IsSetOfOddPrimes.two_lt {Q : Set ℕ} (hQ : IsSetOfOddPrimes Q) {p : ℕ}
    (hp : p ∈ Q) :
    2 < p :=
  lt_of_le_of_ne (hQ.prime hp).two_le (hQ.ne_two hp).symm

lemma IsSetOfOddPrimes.one_lt {Q : Set ℕ} (hQ : IsSetOfOddPrimes Q) {p : ℕ}
    (hp : p ∈ Q) :
    1 < p :=
  lt_trans Nat.one_lt_two (hQ.two_lt hp)

lemma IsSetOfOddPrimes.pos {Q : Set ℕ} (hQ : IsSetOfOddPrimes Q) {p : ℕ}
    (hp : p ∈ Q) :
    0 < p :=
  Nat.lt_trans Nat.zero_lt_one (hQ.one_lt hp)

lemma restrict_to_primes_positive_of_odd_primes {A Q : Set ℕ}
    (hQ : IsSetOfOddPrimes Q) {n : ℕ}
    (hn : n ∈ restrict_to_primes A Q) :
    0 < n := by
  by_contra hnpos
  have hn_zero : n = 0 := Nat.eq_zero_of_not_pos hnpos
  have htwoQ : 2 ∈ Q := by
    exact hn.2 2 Nat.prime_two (by rw [hn_zero]; exact dvd_zero 2)
  exact (hQ.ne_two htwoQ) rfl

def oddBM_state (k : ℕ) (Q : Set ℕ) : Set ℕ :=
  restrict_to_primes (omega_ge_layer k) Q

def oddBM_terminal (k : ℕ) (Q : Set ℕ) : Set ℕ :=
  restrict_to_primes (omega_layer k) Q

lemma omega_ge_layer_antitone {k l : ℕ} (hkl : k ≤ l) :
    omega_ge_layer l ⊆ omega_ge_layer k := by
  intro n hn
  change l ≤ ArithmeticFunction.cardFactors n at hn
  change k ≤ ArithmeticFunction.cardFactors n
  exact hkl.trans hn

lemma oddBM_terminal_subset_state (k : ℕ) (Q : Set ℕ) :
    oddBM_terminal k Q ⊆ oddBM_state k Q :=
  restrict_to_primes_mono_left (omega_layer_subset_omega_ge_layer k)

lemma oddBM_terminal_positive_primitive (k : ℕ) (Q : Set ℕ) :
    primitive_set ({n : ℕ | 0 < n} ∩ oddBM_terminal k Q) := by
  exact primitive_set_of_subset (omega_layer_positive_primitive k) (by
    intro n hn
    exact ⟨hn.1, (restrict_to_primes_subset_left (omega_layer k) Q hn.2)⟩)

lemma oddBM_state_positive_of_odd_primes {k n : ℕ} {Q : Set ℕ}
    (hQ : IsSetOfOddPrimes Q) (hn : n ∈ oddBM_state k Q) :
    0 < n := by
  exact restrict_to_primes_positive_of_odd_primes hQ (by
    simpa [oddBM_state] using hn)

lemma oddBM_terminal_positive_of_odd_primes {k n : ℕ} {Q : Set ℕ}
    (hQ : IsSetOfOddPrimes Q) (hn : n ∈ oddBM_terminal k Q) :
    0 < n := by
  exact restrict_to_primes_positive_of_odd_primes hQ (by
    simpa [oddBM_terminal] using hn)

lemma oddBM_terminal_primitive (k : ℕ) {Q : Set ℕ}
    (hQ : IsSetOfOddPrimes Q) :
    primitive_set (oddBM_terminal k Q) := by
  exact primitive_set_of_subset (oddBM_terminal_positive_primitive k Q) (by
    intro n hn
    exact ⟨oddBM_terminal_positive_of_odd_primes hQ hn, hn⟩)

lemma oddBM_terminal_erdos_bound (k : ℕ) {Q : Set ℕ}
    (hQ : IsSetOfOddPrimes Q) :
    Summable (fun n : ℕ => (oddBM_terminal k Q).indicator erdos_weight n) ∧
      erdos_sum (oddBM_terminal k Q) ≤ erdos_sum prime_layer :=
  (erdos_primitive_set_conjecture_164.2
    (oddBM_terminal k Q) (oddBM_terminal_primitive k hQ))

lemma oddBM_state_antitone {k l : ℕ} (hkl : k ≤ l) (Q : Set ℕ) :
    oddBM_state l Q ⊆ oddBM_state k Q :=
  restrict_to_primes_mono_left (omega_ge_layer_antitone hkl)

lemma oddBM_mul_prime_mem_state_succ {k m p : ℕ} {Q : Set ℕ}
    (hQ : IsSetOfOddPrimes Q) (hm : m ∈ oddBM_state k Q) (hpQ : p ∈ Q) :
    m * p ∈ oddBM_state (k + 1) Q := by
  have hmpos := oddBM_state_positive_of_odd_primes hQ hm
  refine ⟨?_, ?_⟩
  · change k + 1 ≤ ArithmeticFunction.cardFactors (m * p)
    rw [ArithmeticFunction.cardFactors_mul hmpos.ne' (hQ.prime hpQ).ne_zero]
    have hmk : k ≤ ArithmeticFunction.cardFactors m := hm.1
    simpa [hQ.prime hpQ] using Nat.add_le_add_right hmk 1
  · intro q hq hqdiv
    rcases hq.dvd_mul.mp hqdiv with hqm | hqp
    · exact hm.2 q hq hqm
    · have : q = p := (Nat.dvd_prime (hQ.prime hpQ)).mp hqp |>.resolve_left hq.ne_one
      simpa [this] using hpQ

lemma oddBM_mul_prime_not_terminal {k m p : ℕ} {Q : Set ℕ}
    (hQ : IsSetOfOddPrimes Q) (hm : m ∈ oddBM_state k Q) (hpQ : p ∈ Q) :
    m * p ∉ oddBM_terminal k Q := by
  intro hterm
  have hsucc := oddBM_mul_prime_mem_state_succ hQ hm hpQ
  have hk : k + 1 ≤ ArithmeticFunction.cardFactors (m * p) := hsucc.1
  have heq : ArithmeticFunction.cardFactors (m * p) = k := hterm.1
  omega

lemma oddBM_state_div_mem_restrict_to_primes_univ {k n d : ℕ} {Q : Set ℕ}
    (hn : n ∈ oddBM_state k Q) (hdvd : d ∣ n) :
    n / d ∈ restrict_to_primes (Set.univ : Set ℕ) Q :=
  restrict_to_primes.div_mem_univ (by simpa [oddBM_state] using hn) hdvd

noncomputable def oddBM_beta (p : ℕ) : ℝ :=
  (p : ℝ) / ((p : ℝ) - 2)

lemma oddBM_beta_pos {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    0 < oddBM_beta p := by
  have h2 : (2 : ℝ) < (p : ℝ) := by
    exact_mod_cast lt_of_le_of_ne hp.two_le hp2.symm
  exact div_pos (by linarith) (by linarith)

lemma oddBM_beta_one_lt {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    1 < oddBM_beta p := by
  have h2 : (2 : ℝ) < (p : ℝ) := by
    exact_mod_cast lt_of_le_of_ne hp.two_le hp2.symm
  rw [oddBM_beta, lt_div_iff₀ (by linarith)]
  linarith

lemma oddBM_beta_ge_one {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    1 ≤ oddBM_beta p :=
  (oddBM_beta_one_lt hp hp2).le

lemma oddBM_beta_div_eq_sub_one_half {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    oddBM_beta p / (p : ℝ) = (oddBM_beta p - 1) / 2 := by
  have h2 : (2 : ℝ) < (p : ℝ) := by
    exact_mod_cast lt_of_le_of_ne hp.two_le hp2.symm
  rw [oddBM_beta]
  field_simp [show (p : ℝ) ≠ 0 from by linarith,
    show (p : ℝ) - 2 ≠ 0 from by linarith]
  ring

lemma oddBM_beta_pos_of_mem {Q : Set ℕ} (hQ : IsSetOfOddPrimes Q) {p : ℕ}
    (hp : p ∈ Q) :
    0 < oddBM_beta p :=
  oddBM_beta_pos (hQ.prime hp) (hQ.ne_two hp)

lemma oddBM_primeBetaSeries_term_nonneg {p : ℕ} (hp : Nat.Prime p)
    (hp2 : p ≠ 2) (u : ℝ) :
    0 ≤ Real.log (p : ℝ) / (((p : ℝ) - 2) * Real.rpow (p : ℝ) u) := by
  have h2 : (2 : ℝ) < (p : ℝ) := by
    exact_mod_cast lt_of_le_of_ne hp.two_le hp2.symm
  have hrpow_pos : 0 < Real.rpow (p : ℝ) u :=
    Real.rpow_pos_of_pos (by linarith) u
  exact div_nonneg (Real.log_nonneg (by linarith))
    (mul_nonneg (by linarith) hrpow_pos.le)

lemma oddzeta_le_rpow (b c e : ℝ) (k m : ℕ) (hb : 1 ≤ b) (hc : 0 ≤ c)
    (hm : 0 < m) (he : e * (m : ℝ) = (k : ℝ)) (h : c ^ m ≤ b ^ k) :
    c ≤ Real.rpow b e := by
  have hb0 : (0 : ℝ) ≤ b := zero_le_one.trans hb
  have key : Real.rpow b e ^ m = b ^ k := by
    rw [Real.rpow_eq_pow, ← Real.rpow_natCast (b ^ e) m, ← Real.rpow_mul hb0, he,
      Real.rpow_natCast]
  exact (pow_le_pow_iff_left₀ hc (Real.rpow_nonneg hb0 e) hm.ne').mp (key ▸ h)

lemma oddzeta_rpow_le (b c e : ℝ) (k m : ℕ) (hb : 1 ≤ b) (hc : 0 ≤ c)
    (hm : 0 < m) (he : e * (m : ℝ) = (k : ℝ)) (h : b ^ k ≤ c ^ m) :
    Real.rpow b e ≤ c := by
  have hb0 : (0 : ℝ) ≤ b := zero_le_one.trans hb
  have key : Real.rpow b e ^ m = b ^ k := by
    rw [Real.rpow_eq_pow, ← Real.rpow_natCast (b ^ e) m, ← Real.rpow_mul hb0, he,
      Real.rpow_natCast]
  exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg hb0 e) hc hm.ne').mp (key ▸ h)

lemma oddzeta_log_le (x c : ℝ) (k m : ℕ) (hx : 0 < x) (hk : 0 < k)
    (h : x ^ k ≤ 2 ^ m) (hc : (m : ℝ) * 0.6931471808 ≤ (k : ℝ) * c) :
    Real.log x ≤ c := by
  have h1 : Real.log (x ^ k) ≤ Real.log ((2 : ℝ) ^ m) :=
    Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at h1
  have h2 : (m : ℝ) * Real.log 2 ≤ (m : ℝ) * 0.6931471808 :=
    mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg m)
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h3 : (k : ℝ) * Real.log x ≤ (k : ℝ) * c := by linarith
  exact le_of_mul_le_mul_left h3 hk'

lemma oddzeta_le_log (x c : ℝ) (k m : ℕ) (_hx : 0 < x) (hk : 0 < k)
    (h : (2 : ℝ) ^ m ≤ x ^ k) (hc : (k : ℝ) * c ≤ (m : ℝ) * 0.6931471803) :
    c ≤ Real.log x := by
  have h1 : Real.log ((2 : ℝ) ^ m) ≤ Real.log (x ^ k) :=
    Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at h1
  have h2 : (m : ℝ) * 0.6931471803 ≤ (m : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg m)
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h3 : (k : ℝ) * c ≤ (k : ℝ) * Real.log x := by linarith
  exact le_of_mul_le_mul_left h3 hk'

lemma oddzeta_log_three_le : Real.log 3 ≤ 1.0986157 :=
  oddzeta_log_le 3 1.0986157 306 485 (by norm_num) (by norm_num) (by exact_mod_cast (show (3:ℕ)^306 ≤ 2^485 by decide))
    (by norm_num)

lemma oddzeta_le_log_three : 1.0974 ≤ Real.log 3 :=
  oddzeta_le_log 3 1.0974 12 19 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

lemma oddzeta_log_five_le : Real.log 5 ≤ 1.6095113 :=
  oddzeta_log_le 5 1.6095113 59 137 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

lemma oddzeta_log_seven_le : Real.log 7 ≤ 1.9461441 :=
  oddzeta_log_le 7 1.9461441 26 73 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

lemma oddzeta_mangoldt_series_le (u : ℝ) (hu : 0 < u) :
    mangoldt_dirichlet_series u ≤ Real.log 2 / ((2 : ℝ) ^ u - 1) := by
  calc mangoldt_dirichlet_series u
      = ((- deriv riemannZeta ((1 + u : ℝ) : ℂ) /
          riemannZeta ((1 + u : ℝ) : ℂ)).re) := by
        simpa using congrArg Complex.re
          (mangoldt_dirichlet_series_eq_zeta_log_derivative u hu)
    _ ≤ Real.log 2 / ((2 : ℝ) ^ u - 1) := zeta_log_derivative_geometric_bound u hu

lemma oddzeta_pow_rpow (p j : ℕ) (u : ℝ) :
    ((p ^ (j+1) : ℕ) : ℝ) ^ (1+u) = ((p : ℝ) ^ (1+u)) ^ (j+1) := by
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  rw [Nat.cast_pow, ← Real.rpow_natCast ((p : ℝ)) (j+1), ← Real.rpow_mul hp0,
    ← Real.rpow_natCast (((p : ℝ)) ^ (1+u)) (j+1), ← Real.rpow_mul hp0,
    mul_comm ((j+1 : ℕ) : ℝ) (1+u)]

lemma oddzeta_prime_phi_sum_le (u : ℝ) (hu : 0 < u) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p) :
    (∑ p ∈ s, Real.log (p : ℝ) / ((p : ℝ) ^ (1+u) - 1)) ≤
      Real.log 2 / ((2 : ℝ) ^ u - 1) := by
  classical
  have hgeom : ∀ p ∈ s, HasSum
      (fun j : ℕ => Real.log (p : ℝ) * (((p : ℝ) ^ (1+u))⁻¹) ^ (j+1))
      (Real.log (p : ℝ) / ((p : ℝ) ^ (1+u) - 1)) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hs p hp).two_le
    have hR : 1 < (p : ℝ) ^ (1+u) :=
      Real.one_lt_rpow_iff_of_pos (by linarith) |>.mpr
        (Or.inl ⟨by linarith, by linarith⟩)
    have hR0 : (0 : ℝ) < (p : ℝ) ^ (1+u) := by linarith
    have hr0 : 0 ≤ ((p : ℝ) ^ (1+u))⁻¹ := by positivity
    have hr1 : ((p : ℝ) ^ (1+u))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
    have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left
      (Real.log (p : ℝ) * ((p : ℝ) ^ (1+u))⁻¹)
    have h2 : HasSum (fun j : ℕ => Real.log (p : ℝ) * (((p : ℝ) ^ (1+u))⁻¹) ^ (j+1))
        (Real.log (p : ℝ) * ((p : ℝ) ^ (1+u))⁻¹ * (1 - ((p : ℝ) ^ (1+u))⁻¹)⁻¹) := by
      rw [show (fun j : ℕ => Real.log (p : ℝ) * (((p : ℝ) ^ (1+u))⁻¹) ^ (j+1))
          = (fun j : ℕ => Real.log (p : ℝ) * ((p : ℝ) ^ (1+u))⁻¹ *
            (((p : ℝ) ^ (1+u))⁻¹) ^ j) from
        funext fun j => by rw [pow_succ]; ring]
      exact h
    have hval : Real.log (p : ℝ) * ((p : ℝ) ^ (1+u))⁻¹ *
        (1 - ((p : ℝ) ^ (1+u))⁻¹)⁻¹ = Real.log (p : ℝ) / ((p : ℝ) ^ (1+u) - 1) := by
      have hRne : ((p : ℝ) ^ (1+u)) ≠ 0 := ne_of_gt hR0
      have hR1ne : ((p : ℝ) ^ (1+u)) - 1 ≠ 0 := ne_of_gt (by linarith)
      field_simp
    exact hval ▸ h2
  have hFsum : HasSum
      (fun j : ℕ => ∑ p ∈ s, Real.log (p : ℝ) * (((p : ℝ) ^ (1+u))⁻¹) ^ (j+1))
      (∑ p ∈ s, Real.log (p : ℝ) / ((p : ℝ) ^ (1+u) - 1)) :=
    hasSum_sum hgeom
  have hMnonneg : 0 ≤ mangoldt_dirichlet_series u := by
    rw [mangoldt_dirichlet_series]
    exact tsum_nonneg fun q => div_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg q) _)
  have hFle : ∀ J : Finset ℕ,
      (∑ j ∈ J, ∑ p ∈ s, Real.log (p : ℝ) * (((p : ℝ) ^ (1+u))⁻¹) ^ (j+1)) ≤
        mangoldt_dirichlet_series u := by
    intro J
    have hswap : (∑ j ∈ J, ∑ p ∈ s, Real.log (p : ℝ) * (((p : ℝ) ^ (1+u))⁻¹) ^ (j+1))
        = ∑ x ∈ s ×ˢ J, Real.log (x.1 : ℝ) * (((x.1 : ℝ) ^ (1+u))⁻¹) ^ (x.2+1) := by
      rw [Finset.sum_product]
      exact Finset.sum_comm
    have hinj : ∀ x ∈ s ×ˢ J, ∀ y ∈ s ×ˢ J,
        x.1 ^ (x.2+1) = y.1 ^ (y.2+1) → x = y := by
      rintro ⟨p, i⟩ hx ⟨q, j⟩ hy h
      simp only [Finset.mem_product] at hx hy
      have hp := hs p hx.1
      have hq := hs q hy.1
      have hpq : p = q := by
        have hdvd : p ∣ q ^ (j+1) := by
          rw [← h]; exact dvd_pow_self p (by omega)
        exact (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hdvd)
      subst hpq
      have hij : i + 1 = j + 1 := Nat.pow_right_injective hp.two_le h
      exact Prod.ext rfl (by omega)
    have himg : (∑ x ∈ s ×ˢ J, Real.log (x.1 : ℝ) * (((x.1 : ℝ) ^ (1+u))⁻¹) ^ (x.2+1))
        = ∑ q ∈ (s ×ˢ J).image (fun x : ℕ × ℕ => x.1 ^ (x.2+1)),
            ArithmeticFunction.vonMangoldt q / Real.rpow (q : ℝ) (1+u) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl ?_
      rintro ⟨p, j⟩ hx
      simp only [Finset.mem_product] at hx
      have hp := hs p hx.1
      rw [Real.rpow_eq_pow, ArithmeticFunction.vonMangoldt_apply_pow (by omega : j+1 ≠ 0),
        ArithmeticFunction.vonMangoldt_apply_prime hp, oddzeta_pow_rpow,
        div_eq_mul_inv, ← inv_pow]
    rw [hswap, himg, mangoldt_dirichlet_series]
    exact (mangoldt_dirichlet_series_summable_local u hu).sum_le_tsum _
      (fun q _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (Real.rpow_nonneg (Nat.cast_nonneg q) _))
  have hle : (∑ p ∈ s, Real.log (p : ℝ) / ((p : ℝ) ^ (1+u) - 1)) ≤
      mangoldt_dirichlet_series u := by
    rw [← hFsum.tsum_eq]
    exact tsum_le_of_sum_le' hMnonneg hFle
  exact hle.trans (oddzeta_mangoldt_series_le u hu)

lemma oddzeta_odd_phi_sum_le (u : ℝ) (hu : 0 < u) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≠ 2) :
    (∑ p ∈ s, Real.log (p : ℝ) / ((p : ℝ) ^ (1+u) - 1)) ≤
      Real.log 2 / ((2 : ℝ) ^ u - 1) - Real.log 2 / ((2 : ℝ) ^ (1+u) - 1) := by
  classical
  have h2s : (2 : ℕ) ∉ s := fun h => (hs 2 h).2 rfl
  have hall : ∀ p ∈ insert 2 s, Nat.Prime p := by
    intro p hp
    rcases Finset.mem_insert.mp hp with h' | h'
    · exact h' ▸ Nat.prime_two
    · exact (hs p h').1
  have h := oddzeta_prime_phi_sum_le u hu (insert 2 s) hall
  rw [Finset.sum_insert h2s] at h
  push_cast at h
  linarith

noncomputable def oddzeta_corr (P u : ℝ) : ℝ :=
  Real.log P * ((2 * P ^ u - 1) / ((P - 2) * (P ^ u * (P * P ^ u - 1))))

noncomputable def oddzeta_corrMajorant (P x : ℝ) : ℝ :=
  Real.log P * ((2 * x - 1) / ((P - 2) * (x * (P * x - 1))))

lemma oddzeta_phi_aux {P x y : ℝ} (hP : 3 ≤ P) (hx : 1 ≤ x) (hxy : x ≤ y) :
    (2*y - 1) / ((P - 2) * (y * (P*y - 1))) ≤
      (2*x - 1) / ((P - 2) * (x * (P*x - 1))) := by
  have hy : 1 ≤ y := hx.trans hxy
  have hPx : (3:ℝ) * 1 ≤ P * x := mul_le_mul hP hx zero_le_one (by linarith)
  have hPy : (3:ℝ) * 1 ≤ P * y := mul_le_mul hP hy zero_le_one (by linarith)
  have h1 : 0 < (P - 2) * (x * (P*x - 1)) :=
    mul_pos (by linarith) (mul_pos (by linarith) (by linarith))
  have h2 : 0 < (P - 2) * (y * (P*y - 1)) :=
    mul_pos (by linarith) (mul_pos (by linarith) (by linarith))
  rw [div_le_div_iff₀ h2 h1]
  have hkey : 0 ≤ P*x*(y-1) + P*y*(x-1) + 1 := by
    have k1 : 0 ≤ P*x*(y-1) := mul_nonneg (by linarith) (by linarith)
    have k2 : 0 ≤ P*y*(x-1) := mul_nonneg (by linarith) (by linarith)
    linarith
  nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ P - 2)
    (by linarith : (0:ℝ) ≤ y - x)) hkey]

lemma oddzeta_corr_le {P : ℝ} (hP : 3 ≤ P) {x u : ℝ} (hx : 1 ≤ x)
    (hxu : x ≤ P ^ u) :
    oddzeta_corr P u ≤ oddzeta_corrMajorant P x :=
  mul_le_mul_of_nonneg_left (oddzeta_phi_aux hP hx hxu)
    (Real.log_nonneg (by linarith))

lemma oddzeta_corr_nonneg {P : ℝ} (hP : 3 ≤ P) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ oddzeta_corr P u := by
  have hX : 1 ≤ P ^ u := Real.one_le_rpow (by linarith) hu
  have hPX : (3:ℝ) * 1 ≤ P * P ^ u := mul_le_mul hP hX zero_le_one (by linarith)
  have h1 : 0 < (P - 2) * (P ^ u * (P * P ^ u - 1)) :=
    mul_pos (by linarith) (mul_pos (by linarith) (by linarith))
  exact mul_nonneg (Real.log_nonneg (by linarith))
    (div_nonneg (by linarith) h1.le)

lemma oddzeta_corr_le_one {P : ℝ} (hP : 3 ≤ P) {u : ℝ} (hu : 0 ≤ u) :
    oddzeta_corr P u ≤ Real.log P / ((P - 1) * (P - 2)) := by
  have h := oddzeta_corr_le hP le_rfl (Real.one_le_rpow (by linarith) hu)
  calc oddzeta_corr P u
      ≤ oddzeta_corrMajorant P 1 := h
    _ = Real.log P / ((P - 1) * (P - 2)) := by
        rw [oddzeta_corrMajorant]
        rw [show (P - 2) * (1 * (P*1 - 1)) = (P - 1) * (P - 2) by ring,
          show (2*(1:ℝ) - 1) = 1 by norm_num, mul_one_div]

lemma oddzeta_term_split {p : ℕ} (hp3 : 3 ≤ p) {u : ℝ} (hu : 0 < u) :
    Real.log (p : ℝ) / (((p : ℝ) - 2) * (p : ℝ) ^ u)
      = Real.log (p : ℝ) / ((p : ℝ) ^ (1+u) - 1) + oddzeta_corr (p : ℝ) u := by
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hX : 1 ≤ (p : ℝ) ^ u := Real.one_le_rpow (by linarith) hu.le
  have hX0 : (0 : ℝ) < (p : ℝ) ^ u := by linarith
  have hsplit : (p : ℝ) ^ (1+u) = (p : ℝ) * (p : ℝ) ^ u := by
    rw [Real.rpow_add hp0, Real.rpow_one]
  rw [oddzeta_corr, hsplit]
  have h1 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
  have h2 : (0 : ℝ) < (p : ℝ) * (p : ℝ) ^ u - 1 := by nlinarith
  field_simp
  ring

lemma oddzeta_tail_term_le {t : ℝ} (ht : 301 ≤ t) :
    Real.log t / ((t - 1) * (t - 2)) ≤
      2 / (t - 1) ^ ((3:ℝ)/4) - 2 / t ^ ((3:ℝ)/4) := by
  have ht0 : (0 : ℝ) < t := by linarith
  have ht1 : (0 : ℝ) < t - 1 := by linarith
  have ht2 : (0 : ℝ) < t - 2 := by linarith
  set Q := t ^ ((1:ℝ)/4) with hQdef
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos ht0 _
  have hQ4 : Q ^ 4 = t := by
    rw [hQdef, ← Real.rpow_natCast (t ^ ((1:ℝ)/4)) 4, ← Real.rpow_mul ht0.le]
    norm_num
  have hT3 : t ^ ((3:ℝ)/4) = Q ^ 3 := by
    rw [hQdef, ← Real.rpow_natCast (t ^ ((1:ℝ)/4)) 3, ← Real.rpow_mul ht0.le]
    norm_num
  set P := (t - 1) ^ ((3:ℝ)/4) with hPdef
  have hP0 : 0 < P := Real.rpow_pos_of_pos ht1 _
  have hPQ3 : P ≤ Q ^ 3 := by
    rw [hPdef, ← hT3]
    exact Real.rpow_le_rpow ht1.le (by linarith) (by norm_num)
  have hAM : P * Q ≤ t - 3/4 := by
    have h := Real.geom_mean_le_arith_mean2_weighted
      (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num : (0:ℝ) ≤ 1/4) ht1.le ht0.le
      (by norm_num)
    rw [← hPdef, ← hQdef] at h
    linarith
  have hlog : Real.log t ≤ 1.48 * Q := by
    have hQe : Real.log Q = (1/4) * Real.log t := by
      rw [hQdef, Real.log_rpow ht0]
    have h1 : Real.log (0.37 * Q) ≤ 0.37 * Q - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_mul (by norm_num : (0.37:ℝ) ≠ 0) hQ0.ne'] at h1
    have h2 : Real.log ((100:ℝ)/37) ≤ 1 := by
      have h3 : ((100:ℝ)/37) < Real.exp 1 :=
        lt_trans (by norm_num) Real.exp_one_gt_d9
      have h4 := Real.log_lt_log (by norm_num : (0:ℝ) < (100:ℝ)/37) h3
      rw [Real.log_exp] at h4
      exact h4.le
    have h5 : Real.log (0.37 : ℝ) = - Real.log ((100:ℝ)/37) := by
      rw [show (0.37 : ℝ) = ((100:ℝ)/37)⁻¹ by norm_num, Real.log_inv]
    linarith
  have hgap : 3/4 ≤ Q * (Q^3 - P) := by
    have hQQ : Q * Q^3 = t := by rw [← hQ4]; ring
    nlinarith [hAM]
  have hgap2 : (3/4) * Q^3 ≤ t * (Q^3 - P) := by
    nlinarith [mul_le_mul_of_nonneg_right hgap (by positivity : (0:ℝ) ≤ Q^3), hQ4]
  rw [hT3, div_sub_div _ _ hP0.ne' (by positivity : (Q:ℝ)^3 ≠ 0),
    div_le_div_iff₀ (by positivity) (by positivity)]
  
  have hfinal : t * (Real.log t * (P * Q^3)) ≤
      t * ((2 * Q^3 - P * 2) * ((t - 1) * (t - 2))) := by
    have c1 : Real.log t * (P * Q^3) ≤ 1.48 * Q * (P * Q^3) :=
      mul_le_mul_of_nonneg_right hlog (by positivity)
    have c3 : 1.48 * (P * Q) * Q^3 ≤ 1.48 * (t - 3/4) * Q^3 := by
      have := mul_le_mul_of_nonneg_right hAM (by positivity : (0:ℝ) ≤ Q^3)
      nlinarith [this]
    have harith : 1.48 * t^2 ≤ (3/2) * ((t-1) * (t-2)) := by
      nlinarith [sq_nonneg (t - 301)]
    have c6 : 1.48 * t^2 * Q^3 ≤ (3/2) * ((t-1)*(t-2)) * Q^3 :=
      mul_le_mul_of_nonneg_right harith (by positivity)
    have c7 : (3/2) * ((t-1)*(t-2)) * Q^3 ≤
        t * ((2 * Q^3 - P * 2) * ((t-1)*(t-2))) := by
      have h8 := mul_le_mul_of_nonneg_right hgap2
        (by positivity : (0:ℝ) ≤ (t-1)*(t-2))
      nlinarith [h8]
    calc t * (Real.log t * (P * Q^3))
        ≤ t * (1.48 * Q * (P * Q^3)) :=
          mul_le_mul_of_nonneg_left c1 ht0.le
      _ = t * (1.48 * (P * Q) * Q^3) := by ring
      _ ≤ t * (1.48 * (t - 3/4) * Q^3) :=
          mul_le_mul_of_nonneg_left c3 ht0.le
      _ ≤ 1.48 * t^2 * Q^3 := by
          nlinarith [mul_nonneg ht0.le (by positivity : (0:ℝ) ≤ Q^3)]
      _ ≤ (3/2) * ((t-1)*(t-2)) * Q^3 := c6
      _ ≤ t * ((2 * Q^3 - P * 2) * ((t-1)*(t-2))) := c7
  exact le_of_mul_le_mul_left hfinal ht0

lemma oddzeta_tail_sum_le (s : Finset ℕ) (hs : ∀ n ∈ s, 301 ≤ n) :
    (∑ n ∈ s, Real.log (n : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - 2))) ≤ 0.0278 := by
  classical
  set g : ℕ → ℝ := fun m => 2 / (m : ℝ) ^ ((3:ℝ)/4) with hgdef
  have hg300 : g 300 ≤ 0.0278 := by
    simp only [hgdef]
    have h1 : (71.943 : ℝ) ≤ ((300 : ℕ) : ℝ) ^ ((3:ℝ)/4) := by
      have h := oddzeta_le_rpow 300 71.943 ((3:ℝ)/4) 3 4 (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rw [Real.rpow_eq_pow] at h
      have hcast : ((300 : ℕ) : ℝ) = (300 : ℝ) := by norm_num
      rw [hcast]
      exact h
    have h2 : (0 : ℝ) < ((300 : ℕ) : ℝ) ^ ((3:ℝ)/4) :=
      Real.rpow_pos_of_pos (by norm_num) _
    rw [div_le_iff₀ h2]
    nlinarith [h1]
  have hgnonneg : ∀ m : ℕ, 0 ≤ g m := by
    intro m
    simp only [hgdef]
    positivity
  have hganti : ∀ a b : ℕ, 0 < a → a ≤ b → g b ≤ g a := by
    intro a b ha hab
    have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    simp only [hgdef]
    exact div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos ha0 _)
      (Real.rpow_le_rpow ha0.le (by exact_mod_cast hab) (by norm_num))
  have hterm : ∀ n ∈ s, Real.log (n : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) ≤
      g (n - 1) - g n := by
    intro n hn
    have h301 := hs n hn
    have hc : (((n - 1 : ℕ)) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    simp only [hgdef]
    rw [hc]
    exact oddzeta_tail_term_le (by exact_mod_cast h301)
  rcases s.eq_empty_or_nonempty with rfl | hne
  · norm_num
  set M := s.max' hne with hM
  have hsub : s ⊆ Finset.Ico 301 (M + 1) := by
    intro n hn
    rw [Finset.mem_Ico]
    exact ⟨hs n hn, Nat.lt_succ_of_le (Finset.le_max' s n hn)⟩
  calc (∑ n ∈ s, Real.log (n : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - 2)))
      ≤ ∑ n ∈ s, (g (n-1) - g n) := Finset.sum_le_sum hterm
    _ ≤ ∑ n ∈ Finset.Ico 301 (M+1), (g (n-1) - g n) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
        intro n hn _
        have hn301 : 301 ≤ n := (Finset.mem_Ico.mp hn).1
        have := hganti (n-1) n (by omega) (by omega)
        linarith
    _ = g 300 - g (300 + (M + 1 - 301)) := by
        rw [Finset.sum_Ico_eq_sum_range]
        calc (∑ i ∈ Finset.range (M + 1 - 301), (g (301 + i - 1) - g (301 + i)))
            = ∑ i ∈ Finset.range (M + 1 - 301),
                ((fun k => g (300 + k)) i - (fun k => g (300 + k)) (i+1)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have h1 : 301 + i - 1 = 300 + i := by omega
              have h2 : 301 + i = 300 + (i + 1) := by omega
              rw [h1, h2]
          _ = g (300 + 0) - g (300 + (M + 1 - 301)) := Finset.sum_range_sub' _ _
          _ = g 300 - g (300 + (M + 1 - 301)) := by norm_num
    _ ≤ g 300 := by linarith [hgnonneg (300 + (M + 1 - 301))]
    _ ≤ 0.0278 := hg300

set_option maxRecDepth 8000 in

lemma oddzeta_mem_E {p : ℕ} (hp : Nat.Prime p) (h7 : 7 < p) (h300 : p ≤ 300) :
    p ∈ ({11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
      79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
      157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229,
      233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293} : Finset ℕ) := by
  by_contra hpE
  have key : ∀ q : ℕ, q < 301 →
      (q ≤ 7 ∨
        q ∈ ({11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
          73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149,
          151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227,
          229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293} :
          Finset ℕ) ∨
        2 ∣ q ∨ 3 ∣ q ∨ 5 ∣ q ∨ 7 ∣ q ∨ 11 ∣ q ∨ 13 ∣ q ∨ 17 ∣ q) := by decide
  have hdvd : 2 ∣ p ∨ 3 ∣ p ∨ 5 ∣ p ∨ 7 ∣ p ∨ 11 ∣ p ∨ 13 ∣ p ∨ 17 ∣ p := by
    rcases key p (by omega) with h | h | h
    · omega
    · exact absurd h hpE
    · exact h
  rcases hdvd with h | h | h | h | h | h | h
  · rcases hp.eq_one_or_self_of_dvd 2 h with h1 | h1 <;> omega
  · rcases hp.eq_one_or_self_of_dvd 3 h with h1 | h1 <;> omega
  · rcases hp.eq_one_or_self_of_dvd 5 h with h1 | h1 <;> omega
  · rcases hp.eq_one_or_self_of_dvd 7 h with h1 | h1 <;> omega
  · rcases hp.eq_one_or_self_of_dvd 11 h with h1 | h1
    · omega
    · exact hpE (h1 ▸ (by decide))
  · rcases hp.eq_one_or_self_of_dvd 13 h with h1 | h1
    · omega
    · exact hpE (h1 ▸ (by decide))
  · rcases hp.eq_one_or_self_of_dvd 17 h with h1 | h1
    · omega
    · exact hpE (h1 ▸ (by decide))

set_option maxHeartbeats 1600000 in

lemma oddzeta_E_sum_le :
    (∑ p ∈ ({11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
        73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149,
        151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227,
        229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293} :
        Finset ℕ),
      Real.log (p : ℝ) / (((p : ℝ) - 1) * ((p : ℝ) - 2))) ≤ 0.109 := by
  have l11 : Real.log 11 ≤ 2.3979146 :=
    oddzeta_log_le 11 2.3979146 37 128
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l13 : Real.log 13 ≤ 2.5672118 :=
    oddzeta_log_le 13 2.5672118 27 100
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l17 : Real.log 17 ≤ 2.8592322 :=
    oddzeta_log_le 17 2.8592322 8 33
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l19 : Real.log 19 ≤ 2.9458756 :=
    oddzeta_log_le 19 2.9458756 4 17
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l23 : Real.log 23 ≤ 3.1506691 :=
    oddzeta_log_le 23 3.1506691 11 50
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l29 : Real.log 29 ≤ 3.3817181 :=
    oddzeta_log_le 29 3.3817181 33 161
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l31 : Real.log 31 ≤ 3.4342293 :=
    oddzeta_log_le 31 3.4342293 22 109
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l37 : Real.log 37 ≤ 3.6142675 :=
    oddzeta_log_le 37 3.6142675 14 73
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l41 : Real.log 41 ≤ 3.7177895 :=
    oddzeta_log_le 41 3.7177895 11 59
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l43 : Real.log 43 ≤ 3.7627990 :=
    oddzeta_log_le 43 3.7627990 7 38
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l47 : Real.log 47 ≤ 3.8508177 :=
    oddzeta_log_le 47 3.8508177 9 50
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l53 : Real.log 53 ≤ 4.0013497 :=
    oddzeta_log_le 53 4.0013497 22 127
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l59 : Real.log 59 ≤ 4.1181098 :=
    oddzeta_log_le 59 4.1181098 17 101
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l61 : Real.log 61 ≤ 4.1110799 :=
    oddzeta_log_le 61 4.1110799 29 172
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l67 : Real.log 67 ≤ 4.2050929 :=
    oddzeta_log_le 67 4.2050929 15 91
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l71 : Real.log 71 ≤ 4.2628552 :=
    oddzeta_log_le 71 4.2628552 20 123
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l73 : Real.log 73 ≤ 4.2909112 :=
    oddzeta_log_le 73 4.2909112 21 130
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l79 : Real.log 79 ≤ 4.3698410 :=
    oddzeta_log_le 79 4.3698410 23 145
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l83 : Real.log 83 ≤ 4.4404742 :=
    oddzeta_log_le 83 4.4404742 32 205
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l89 : Real.log 89 ≤ 4.5054567 :=
    oddzeta_log_le 89 4.5054567 4 26
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l97 : Real.log 97 ≤ 4.5747714 :=
    oddzeta_log_le 97 4.5747714 10 66
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l101 : Real.log 101 ≤ 4.8520303 :=
    oddzeta_log_le 101 4.8520303 1 7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l103 : Real.log 103 ≤ 4.8520303 :=
    oddzeta_log_le 103 4.8520303 1 7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l107 : Real.log 107 ≤ 4.8520303 :=
    oddzeta_log_le 107 4.8520303 1 7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l109 : Real.log 109 ≤ 4.8520303 :=
    oddzeta_log_le 109 4.8520303 1 7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l113 : Real.log 113 ≤ 4.8520303 :=
    oddzeta_log_le 113 4.8520303 1 7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l127 : Real.log 127 ≤ 4.8520303 :=
    oddzeta_log_le 127 4.8520303 1 7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l131 : Real.log 131 ≤ 5.5451775 :=
    oddzeta_log_le 131 5.5451775 1 8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l137 : Real.log 137 ≤ 5.5451775 :=
    oddzeta_log_le 137 5.5451775 1 8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l139 : Real.log 139 ≤ 5.5451775 :=
    oddzeta_log_le 139 5.5451775 1 8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l149 : Real.log 149 ≤ 5.5451775 :=
    oddzeta_log_le 149 5.5451775 1 8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l151 : Real.log 151 ≤ 5.5451775 :=
    oddzeta_log_le 151 5.5451775 1 8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l157 : Real.log 157 ≤ 5.5451775 :=
    oddzeta_log_le 157 5.5451775 1 8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l163 : Real.log 163 ≤ 5.5451775 :=
    oddzeta_log_le 163 5.5451775 1 8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l167 : Real.log 167 ≤ 5.5451775 :=
    oddzeta_log_le 167 5.5451775 1 8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l173 : Real.log 173 ≤ 5.5451775 :=
    oddzeta_log_le 173 5.5451775 1 8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l179 : Real.log 179 ≤ 5.5451775 :=
    oddzeta_log_le 179 5.5451775 1 8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l181 : Real.log 181 ≤ 5.5451775 :=
    oddzeta_log_le 181 5.5451775 1 8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l191 : Real.log 191 ≤ 5.5451775 :=
    oddzeta_log_le 191 5.5451775 1 8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l193 : Real.log 193 ≤ 5.5451775 :=
    oddzeta_log_le 193 5.5451775 1 8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l197 : Real.log 197 ≤ 5.5451775 :=
    oddzeta_log_le 197 5.5451775 1 8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l199 : Real.log 199 ≤ 5.5451775 :=
    oddzeta_log_le 199 5.5451775 1 8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l211 : Real.log 211 ≤ 5.5451775 :=
    oddzeta_log_le 211 5.5451775 1 8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l223 : Real.log 223 ≤ 5.5451775 :=
    oddzeta_log_le 223 5.5451775 1 8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l227 : Real.log 227 ≤ 5.5451775 :=
    oddzeta_log_le 227 5.5451775 1 8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l229 : Real.log 229 ≤ 5.5451775 :=
    oddzeta_log_le 229 5.5451775 1 8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l233 : Real.log 233 ≤ 5.5451775 :=
    oddzeta_log_le 233 5.5451775 1 8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l239 : Real.log 239 ≤ 5.5451775 :=
    oddzeta_log_le 239 5.5451775 1 8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l241 : Real.log 241 ≤ 5.5451775 :=
    oddzeta_log_le 241 5.5451775 1 8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l251 : Real.log 251 ≤ 5.5451775 :=
    oddzeta_log_le 251 5.5451775 1 8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l257 : Real.log 257 ≤ 6.2383247 :=
    oddzeta_log_le 257 6.2383247 1 9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l263 : Real.log 263 ≤ 6.2383247 :=
    oddzeta_log_le 263 6.2383247 1 9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l269 : Real.log 269 ≤ 6.2383247 :=
    oddzeta_log_le 269 6.2383247 1 9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l271 : Real.log 271 ≤ 6.2383247 :=
    oddzeta_log_le 271 6.2383247 1 9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l277 : Real.log 277 ≤ 6.2383247 :=
    oddzeta_log_le 277 6.2383247 1 9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l281 : Real.log 281 ≤ 6.2383247 :=
    oddzeta_log_le 281 6.2383247 1 9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l283 : Real.log 283 ≤ 6.2383247 :=
    oddzeta_log_le 283 6.2383247 1 9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l293 : Real.log 293 ≤ 6.2383247 :=
    oddzeta_log_le 293 6.2383247 1 9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Finset.sum_insert, Finset.mem_insert, Finset.sum_singleton]
  linarith [l11, l13, l17, l19, l23, l29, l31, l37, l41, l43, l47, l53, l59,
    l61, l67, l71, l73, l79, l83, l89, l97, l101, l103, l107, l109, l113,
    l127, l131, l137, l139, l149, l151, l157, l163, l167, l173, l179, l181,
    l191, l193, l197, l199, l211, l223, l227, l229, l233, l239, l241, l251,
    l257, l263, l269, l271, l277, l281, l283, l293]

set_option maxRecDepth 4000 in

lemma oddzeta_C_bound (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ 7 < p) :
    (∑ p ∈ s, Real.log (p : ℝ) / (((p : ℝ) - 1) * ((p : ℝ) - 2))) ≤ 0.137 := by
  classical
  have hsplit := (Finset.sum_filter_add_sum_filter_not s (fun p => p ≤ 300)
    (fun p => Real.log (p : ℝ) / (((p : ℝ) - 1) * ((p : ℝ) - 2)))).symm
  have hsmall : (∑ p ∈ s.filter (fun p => p ≤ 300),
      Real.log (p : ℝ) / (((p : ℝ) - 1) * ((p : ℝ) - 2))) ≤ 0.109 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) oddzeta_E_sum_le
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hps := hs p hp'.1
      exact oddzeta_mem_E hps.1 hps.2 hp'.2
    · intro p hp _
      have h11 : 11 ≤ p := by
        have hall : ∀ q ∈ ({11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
            61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
            137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
            199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271,
            277, 281, 283, 293} : Finset ℕ), 11 ≤ q := by decide
        exact hall p hp
      have hpR : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h11
      have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
      have hden : (0 : ℝ) ≤ ((p : ℝ) - 1) * ((p : ℝ) - 2) := by nlinarith
      exact div_nonneg hlog hden
  have hbig : (∑ p ∈ s.filter (fun p => ¬ p ≤ 300),
      Real.log (p : ℝ) / (((p : ℝ) - 1) * ((p : ℝ) - 2))) ≤ 0.0278 := by
    refine oddzeta_tail_sum_le _ ?_
    intro p hp
    have h := Finset.mem_filter.mp hp
    omega
  linarith [hsplit, hsmall, hbig]

noncomputable def oddzeta_G (u : ℝ) : ℝ :=
  Real.log 2 * (((2:ℝ) ^ (3*u/4) / 2 + (2:ℝ) ^ (u/2)) / ((2:ℝ) ^ (1+u) - 1))

lemma oddzeta_spot {v : ℝ} (hv : 0 ≤ v) :
    v * Real.log 2 * (2:ℝ) ^ (v/2) ≤ (2:ℝ) ^ v - 1 := by
  have h1 : (2:ℝ) ^ v = Real.exp (v * Real.log 2) := by
    rw [Real.rpow_def_of_pos two_pos, mul_comm]
  have h2 : (2:ℝ) ^ (v/2) = Real.exp (v * Real.log 2 / 2) := by
    rw [Real.rpow_def_of_pos two_pos]
    congr 1
    ring
  rw [h1, h2]
  set y := v * Real.log 2 with hy
  have hy0 : 0 ≤ y := mul_nonneg hv (Real.log_nonneg one_le_two)
  have hsinh : y / 2 ≤ Real.sinh (y/2) := by
    rcases eq_or_lt_of_le (by linarith : (0:ℝ) ≤ y/2) with h | h
    · rw [← h]
      simp
    · exact (Real.self_lt_sinh_iff.mpr h).le
  rw [Real.sinh_eq, Real.exp_neg] at hsinh
  have hE : 0 < Real.exp (y/2) := Real.exp_pos _
  have hsq : Real.exp (y/2) * Real.exp (y/2) = Real.exp y := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hinv : Real.exp (y/2) * (Real.exp (y/2))⁻¹ = 1 := mul_inv_cancel₀ hE.ne'
  nlinarith [mul_le_mul_of_nonneg_left hsinh hE.le]

lemma oddzeta_G_antitone {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    oddzeta_G v ≤ oddzeta_G u := by
  have hl2 : (0:ℝ) ≤ Real.log 2 := Real.log_nonneg one_le_two
  set t := (2:ℝ) ^ (v - u) with htdef
  have ht1 : 1 ≤ t := by
    rw [htdef]
    exact Real.one_le_rpow one_le_two (by linarith)
  have ht0 : (0:ℝ) < t := by linarith
  have h34 : (2:ℝ) ^ (3*v/4) ≤ (2:ℝ) ^ (3*u/4) * t := by
    rw [htdef, ← Real.rpow_add two_pos]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have h12 : (2:ℝ) ^ (v/2) ≤ (2:ℝ) ^ (u/2) * t := by
    rw [htdef, ← Real.rpow_add two_pos]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hDv : (2:ℝ) ^ (1+v) = (2:ℝ) ^ (1+u) * t := by
    rw [htdef, ← Real.rpow_add two_pos]
    congr 1
    ring
  have hDu2 : (2:ℝ) ≤ (2:ℝ) ^ (1+u) := by
    calc (2:ℝ) = (2:ℝ) ^ (1:ℝ) := (Real.rpow_one 2).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hDu : (0:ℝ) < (2:ℝ) ^ (1+u) - 1 := by linarith
  have hNu : (0:ℝ) ≤ (2:ℝ) ^ (3*u/4) / 2 + (2:ℝ) ^ (u/2) := by positivity
  rw [oddzeta_G, oddzeta_G]
  refine mul_le_mul_of_nonneg_left ?_ hl2
  have step1 : ((2:ℝ) ^ (3*v/4) / 2 + (2:ℝ) ^ (v/2)) / ((2:ℝ) ^ (1+v) - 1)
      ≤ (t * ((2:ℝ) ^ (3*u/4) / 2 + (2:ℝ) ^ (u/2))) /
        (t * ((2:ℝ) ^ (1+u) - 1)) := by
    refine div_le_div₀ (mul_nonneg ht0.le hNu) (by nlinarith [h34, h12])
      (mul_pos ht0 hDu) ?_
    rw [hDv]
    nlinarith [ht1]
  have step2 : (t * ((2:ℝ) ^ (3*u/4) / 2 + (2:ℝ) ^ (u/2))) /
      (t * ((2:ℝ) ^ (1+u) - 1))
      = ((2:ℝ) ^ (3*u/4) / 2 + (2:ℝ) ^ (u/2)) / ((2:ℝ) ^ (1+u) - 1) :=
    mul_div_mul_left _ _ ht0.ne'
  exact step1.trans (le_of_eq step2)

lemma oddzeta_G_le {u : ℝ} (hu : 0 < u) :
    oddzeta_G u + Real.log 2 * (2:ℝ) ^ u / (((2:ℝ) ^ u - 1) * ((2:ℝ) ^ (1+u) - 1))
      ≤ 1 / u := by
  set A := (2:ℝ) ^ (u/4) with hA
  have hA1 : 1 < A := by
    rw [hA]
    exact (Real.one_lt_rpow_iff_of_pos two_pos).mpr
      (Or.inl ⟨one_lt_two, by positivity⟩)
  have e2 : (2:ℝ) ^ (u/2) = A * A := by
    rw [hA, ← Real.rpow_add two_pos]
    congr 1
    ring
  have e3 : (2:ℝ) ^ (3*u/4) = A * A * A := by
    rw [hA, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 1
    ring
  have e4 : (2:ℝ) ^ u = A * A * A * A := by
    rw [hA, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
      ← Real.rpow_add two_pos]
    congr 1
    ring
  have e5 : (2:ℝ) ^ (1+u) = 2 * (A * A * A * A) := by
    rw [Real.rpow_add two_pos, Real.rpow_one, e4]
  have spot1 : u * Real.log 2 * (A * A) ≤ A * A * A * A - 1 := by
    have h := oddzeta_spot hu.le
    rwa [e2, e4] at h
  have spot2 : u/2 * Real.log 2 * A ≤ A * A - 1 := by
    have h := oddzeta_spot (v := u/2) (by positivity)
    rw [show u/2/2 = u/4 by ring] at h
    rwa [← hA, e2] at h
  have hAA : (1:ℝ) < A * A := by nlinarith [sq_nonneg (A - 1)]
  have hAAAA : (1:ℝ) < (A * A) * (A * A) := by nlinarith [sq_nonneg (A * A - 1)]
  have hD2 : (0:ℝ) < 2 * (A * A * A * A) - 1 := by nlinarith [hAAAA]
  have hA4 : (0:ℝ) < A * A * A * A - 1 := by nlinarith [hAAAA]
  have huD : (0:ℝ) < u * (2 * (A * A * A * A) - 1) := mul_pos hu hD2
  rw [oddzeta_G, e2, e3, e4, e5]
  have hfirst : Real.log 2 * ((A*A*A/2 + A*A) / (2*(A*A*A*A) - 1))
      = u * Real.log 2 * (A*A*A/2 + A*A) / (u * (2*(A*A*A*A) - 1)) := by
    have hstep : u * Real.log 2 * (A*A*A/2 + A*A) / (u * (2*(A*A*A*A) - 1))
        = (Real.log 2 * (A*A*A/2 + A*A)) / (2*(A*A*A*A) - 1) := by
      rw [show u * Real.log 2 * (A*A*A/2 + A*A)
          = u * (Real.log 2 * (A*A*A/2 + A*A)) by ring,
        mul_div_mul_left _ _ hu.ne']
    rw [hstep]
    exact (mul_div_assoc _ _ _).symm
  have hsecond : Real.log 2 * (A*A*A*A) / ((A*A*A*A - 1) * (2*(A*A*A*A) - 1))
      ≤ A*A / (u * (2*(A*A*A*A) - 1)) := by
    rw [div_le_div_iff₀ (mul_pos hA4 hD2) huD]
    nlinarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right spot1 (by positivity : (0:ℝ) ≤ A*A)) hD2.le]
  have hkey : u * Real.log 2 * (A*A*A/2 + A*A) + A*A ≤ 2*(A*A*A*A) - 1 := by
    nlinarith [spot1, mul_le_mul_of_nonneg_right spot2
      (by positivity : (0:ℝ) ≤ A*A), hA1]
  calc Real.log 2 * ((A*A*A/2 + A*A) / (2*(A*A*A*A) - 1)) +
      Real.log 2 * (A*A*A*A) / ((A*A*A*A - 1) * (2*(A*A*A*A) - 1))
      ≤ u * Real.log 2 * (A*A*A/2 + A*A) / (u * (2*(A*A*A*A) - 1)) +
        A*A / (u * (2*(A*A*A*A) - 1)) := add_le_add (le_of_eq hfirst) hsecond
    _ = (u * Real.log 2 * (A*A*A/2 + A*A) + A*A) / (u * (2*(A*A*A*A) - 1)) :=
        (add_div _ _ _).symm
    _ ≤ (2*(A*A*A*A) - 1) / (u * (2*(A*A*A*A) - 1)) :=
        div_le_div_of_nonneg_right hkey huD.le
    _ = 1 / u := by
        rw [mul_comm u (2*(A*A*A*A) - 1), ← div_div, div_self hD2.ne']

set_option maxHeartbeats 800000 in

lemma oddzeta_interval_step {a b u x3 x5 x7 y34 y12 z : ℝ}
    (ha : 0 ≤ a) (hau : a ≤ u) (hub : u ≤ b)
    (hx3 : 1 ≤ x3) (hx5 : 1 ≤ x5) (hx7 : 1 ≤ x7)
    (_hy34 : 0 ≤ y34) (_hy12 : 0 ≤ y12)
    (hx3' : x3 ≤ Real.rpow 3 a) (hx5' : x5 ≤ Real.rpow 5 a)
    (hx7' : x7 ≤ Real.rpow 7 a)
    (hy34' : y34 ≤ Real.rpow 2 (3 * b / 4))
    (hy12' : y12 ≤ Real.rpow 2 (b / 2))
    (hz' : Real.rpow 2 (1 + b) ≤ z)
    (hnum :
      oddzeta_corrMajorant 3 x3 + oddzeta_corrMajorant 5 x5 +
        oddzeta_corrMajorant 7 x7 + 0.137 ≤
          Real.log 2 * ((y34 / 2 + y12) / (z - 1))) :
    oddzeta_corr 3 u + oddzeta_corr 5 u + oddzeta_corr 7 u + 0.137 ≤
      oddzeta_G u := by
  rw [Real.rpow_eq_pow] at hx3' hx5' hx7' hy34' hy12' hz'
  have hb0 : (0 : ℝ) ≤ b := ha.trans (hau.trans hub)
  have h3 : oddzeta_corr 3 u ≤ oddzeta_corrMajorant 3 x3 :=
    oddzeta_corr_le (by norm_num) hx3
      (hx3'.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hau))
  have h5 : oddzeta_corr 5 u ≤ oddzeta_corrMajorant 5 x5 :=
    oddzeta_corr_le (by norm_num) hx5
      (hx5'.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hau))
  have h7 : oddzeta_corr 7 u ≤ oddzeta_corrMajorant 7 x7 :=
    oddzeta_corr_le (by norm_num) hx7
      (hx7'.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hau))
  have hGb : oddzeta_G b ≤ oddzeta_G u := oddzeta_G_antitone (ha.trans hau) hub
  have h2b : (2 : ℝ) ≤ (2 : ℝ) ^ (1 + b) := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hDb : (0 : ℝ) < (2 : ℝ) ^ (1 + b) - 1 := by linarith
  have hGlow : Real.log 2 * ((y34 / 2 + y12) / (z - 1)) ≤ oddzeta_G b := by
    rw [oddzeta_G]
    refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg one_le_two)
    exact div_le_div₀ (by positivity) (by linarith) hDb (by linarith)
  linarith [h3, h5, h7, hGb, hGlow, hnum]

set_option maxHeartbeats 3200000 in

lemma oddzeta_corr_C_le_G {u : ℝ} (hu0 : 0 ≤ u) (hu92 : u ≤ 0.92) :
    oddzeta_corr 3 u + oddzeta_corr 5 u + oddzeta_corr 7 u + 0.137 ≤
      oddzeta_G u := by
  rcases le_or_gt u (1/16) with hcur | h0
  · exact oddzeta_interval_step (a := 0) (b := 1/16) (by norm_num) hu0 hcur
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (oddzeta_le_rpow 3 1.0000 (0) 0 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 5 1.0000 (0) 0 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 7 1.0000 (0) 0 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 2 1.03302 (3*(1/16)/4) 3 64 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 2 1.02189 ((1/16)/2) 1 32 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_rpow_le 2 2.08855 (1+(1/16)) 17 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (by
        simp only [oddzeta_corrMajorant]
        linarith [Real.log_two_gt_d9, oddzeta_log_three_le, oddzeta_log_five_le,
          oddzeta_log_seven_le])
  rcases le_or_gt u (2/16) with hcur | h1
  · exact oddzeta_interval_step (a := 1/16) (b := 2/16) (by norm_num) h0.le hcur
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (oddzeta_le_rpow 3 1.0710 (1/16) 1 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 5 1.1058 (1/16) 1 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 7 1.1293 (1/16) 1 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 2 1.06714 (3*(2/16)/4) 6 64 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 2 1.04427 ((2/16)/2) 2 32 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_rpow_le 2 2.18102 (1+(2/16)) 18 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (by
        simp only [oddzeta_corrMajorant]
        linarith [Real.log_two_gt_d9, oddzeta_log_three_le, oddzeta_log_five_le,
          oddzeta_log_seven_le])
  rcases le_or_gt u (3/16) with hcur | h2
  · exact oddzeta_interval_step (a := 2/16) (b := 3/16) (by norm_num) h1.le hcur
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (oddzeta_le_rpow 3 1.1472 (2/16) 2 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 5 1.2228 (2/16) 2 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 7 1.2753 (2/16) 2 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 2 1.10238 (3*(3/16)/4) 9 64 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 2 1.06714 ((3/16)/2) 3 32 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_rpow_le 2 2.27758 (1+(3/16)) 19 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (by
        simp only [oddzeta_corrMajorant]
        linarith [Real.log_two_gt_d9, oddzeta_log_three_le, oddzeta_log_five_le,
          oddzeta_log_seven_le])
  rcases le_or_gt u (4/16) with hcur | h3
  · exact oddzeta_interval_step (a := 3/16) (b := 4/16) (by norm_num) h2.le hcur
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (oddzeta_le_rpow 3 1.2287 (3/16) 3 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 5 1.3522 (3/16) 3 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 7 1.4403 (3/16) 3 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 2 1.13878 (3*(4/16)/4) 12 64 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 2 1.09050 ((4/16)/2) 4 32 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_rpow_le 2 2.37842 (1+(4/16)) 20 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (by
        simp only [oddzeta_corrMajorant]
        linarith [Real.log_two_gt_d9, oddzeta_log_three_le, oddzeta_log_five_le,
          oddzeta_log_seven_le])
  rcases le_or_gt u (5/16) with hcur | h4
  · exact oddzeta_interval_step (a := 4/16) (b := 5/16) (by norm_num) h3.le hcur
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (oddzeta_le_rpow 3 1.3160 (4/16) 4 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 5 1.4953 (4/16) 4 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 7 1.6265 (4/16) 4 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 2 1.17639 (3*(5/16)/4) 15 64 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 2 1.11438 ((5/16)/2) 5 32 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_rpow_le 2 2.48372 (1+(5/16)) 21 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (by
        simp only [oddzeta_corrMajorant]
        linarith [Real.log_two_gt_d9, oddzeta_log_three_le, oddzeta_log_five_le,
          oddzeta_log_seven_le])
  rcases le_or_gt u (6/16) with hcur | h5
  · exact oddzeta_interval_step (a := 5/16) (b := 6/16) (by norm_num) h4.le hcur
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (oddzeta_le_rpow 3 1.4096 (5/16) 5 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 5 1.6535 (5/16) 5 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 7 1.8369 (5/16) 5 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 2 1.21524 (3*(6/16)/4) 18 64 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 2 1.13878 ((6/16)/2) 6 32 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_rpow_le 2 2.59368 (1+(6/16)) 22 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (by
        simp only [oddzeta_corrMajorant]
        linarith [Real.log_two_gt_d9, oddzeta_log_three_le, oddzeta_log_five_le,
          oddzeta_log_seven_le])
  rcases le_or_gt u (7/16) with hcur | h6
  · exact oddzeta_interval_step (a := 6/16) (b := 7/16) (by norm_num) h5.le hcur
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (oddzeta_le_rpow 3 1.5098 (6/16) 6 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 5 1.8285 (6/16) 6 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 7 2.0744 (6/16) 6 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 2 1.25538 (3*(7/16)/4) 21 64 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 2 1.16372 ((7/16)/2) 7 32 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_rpow_le 2 2.70852 (1+(7/16)) 23 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (by
        simp only [oddzeta_corrMajorant]
        linarith [Real.log_two_gt_d9, oddzeta_log_three_le, oddzeta_log_five_le,
          oddzeta_log_seven_le])
  rcases le_or_gt u (8/16) with hcur | h7
  · exact oddzeta_interval_step (a := 7/16) (b := 8/16) (by norm_num) h6.le hcur
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (oddzeta_le_rpow 3 1.6171 (7/16) 7 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 5 2.0220 (7/16) 7 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 7 2.3427 (7/16) 7 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 2 1.29683 (3*(8/16)/4) 24 64 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 2 1.18920 ((8/16)/2) 8 32 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_rpow_le 2 2.82843 (1+(8/16)) 24 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (by
        simp only [oddzeta_corrMajorant]
        linarith [Real.log_two_gt_d9, oddzeta_log_three_le, oddzeta_log_five_le,
          oddzeta_log_seven_le])
  rcases le_or_gt u (9/16) with hcur | h8
  · exact oddzeta_interval_step (a := 8/16) (b := 9/16) (by norm_num) h7.le hcur
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (oddzeta_le_rpow 3 1.7320 (8/16) 8 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 5 2.2360 (8/16) 8 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 7 2.6457 (8/16) 8 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 2 1.33966 (3*(9/16)/4) 27 64 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 2 1.21524 ((9/16)/2) 9 32 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_rpow_le 2 2.95366 (1+(9/16)) 25 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (by
        simp only [oddzeta_corrMajorant]
        linarith [Real.log_two_gt_d9, oddzeta_log_three_le, oddzeta_log_five_le,
          oddzeta_log_seven_le])
  rcases le_or_gt u (10/16) with hcur | h9
  · exact oddzeta_interval_step (a := 9/16) (b := 10/16) (by norm_num) h8.le hcur
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (oddzeta_le_rpow 3 1.8551 (9/16) 9 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 5 2.4726 (9/16) 9 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 7 2.9879 (9/16) 9 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 2 1.38390 (3*(10/16)/4) 30 64 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 2 1.24185 ((10/16)/2) 10 32 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_rpow_le 2 3.08443 (1+(10/16)) 26 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (by
        simp only [oddzeta_corrMajorant]
        linarith [Real.log_two_gt_d9, oddzeta_log_three_le, oddzeta_log_five_le,
          oddzeta_log_seven_le])
  rcases le_or_gt u (11/16) with hcur | h10
  · exact oddzeta_interval_step (a := 10/16) (b := 11/16) (by norm_num) h9.le hcur
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (oddzeta_le_rpow 3 1.9870 (10/16) 10 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 5 2.7343 (10/16) 10 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 7 3.3743 (10/16) 10 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 2 1.42961 (3*(11/16)/4) 33 64 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 2 1.26905 ((11/16)/2) 11 32 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_rpow_le 2 3.22099 (1+(11/16)) 27 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (by
        simp only [oddzeta_corrMajorant]
        linarith [Real.log_two_gt_d9, oddzeta_log_three_le, oddzeta_log_five_le,
          oddzeta_log_seven_le])
  rcases le_or_gt u (12/16) with hcur | h11
  · exact oddzeta_interval_step (a := 11/16) (b := 12/16) (by norm_num) h10.le hcur
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (oddzeta_le_rpow 3 2.1282 (11/16) 11 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 5 3.0237 (11/16) 11 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 7 3.8107 (11/16) 11 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 2 1.47682 (3*(12/16)/4) 36 64 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 2 1.29683 ((12/16)/2) 12 32 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_rpow_le 2 3.36359 (1+(12/16)) 28 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (by
        simp only [oddzeta_corrMajorant]
        linarith [Real.log_two_gt_d9, oddzeta_log_three_le, oddzeta_log_five_le,
          oddzeta_log_seven_le])
  rcases le_or_gt u (13/16) with hcur | h12
  · exact oddzeta_interval_step (a := 12/16) (b := 13/16) (by norm_num) h11.le hcur
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (oddzeta_le_rpow 3 2.2795 (12/16) 12 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 5 3.3437 (12/16) 12 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 7 4.3035 (12/16) 12 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 2 1.52559 (3*(13/16)/4) 39 64 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 2 1.32523 ((13/16)/2) 13 32 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_rpow_le 2 3.51251 (1+(13/16)) 29 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (by
        simp only [oddzeta_corrMajorant]
        linarith [Real.log_two_gt_d9, oddzeta_log_three_le, oddzeta_log_five_le,
          oddzeta_log_seven_le])
  rcases le_or_gt u (14/16) with hcur | h13
  · exact oddzeta_interval_step (a := 13/16) (b := 14/16) (by norm_num) h12.le hcur
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (oddzeta_le_rpow 3 2.4415 (13/16) 13 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 5 3.6975 (13/16) 13 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 7 4.8600 (13/16) 13 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 2 1.57598 (3*(14/16)/4) 42 64 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 2 1.35425 ((14/16)/2) 14 32 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_rpow_le 2 3.66802 (1+(14/16)) 30 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (by
        simp only [oddzeta_corrMajorant]
        linarith [Real.log_two_gt_d9, oddzeta_log_three_le, oddzeta_log_five_le,
          oddzeta_log_seven_le])
  · exact oddzeta_interval_step (a := 14/16) (b := 0.92) (by norm_num) h13.le hu92
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (oddzeta_le_rpow 3 2.6150 (14/16) 14 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 5 4.0888 (14/16) 14 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 7 5.4885 (14/16) 14 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 2 1.61328 (3*(0.92)/4) 69 100 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_le_rpow 2 1.37554 ((0.92)/2) 23 50 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (oddzeta_rpow_le 2 3.78424 (1+(0.92)) 48 25 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (by
        simp only [oddzeta_corrMajorant]
        linarith [Real.log_two_gt_d9, oddzeta_log_three_le, oddzeta_log_five_le,
          oddzeta_log_seven_le])

lemma oddzeta_partial_sum_le (u : ℝ) (hu : 0 < u) (hu92 : u ≤ 0.92)
    (s : Finset ℕ) :
    (∑ p ∈ s, if Nat.Prime p ∧ p ≠ 2 then
      Real.log (p : ℝ) / (((p : ℝ) - 2) * Real.rpow (p : ℝ) u) else 0) ≤ 1 / u := by
  classical
  rw [← Finset.sum_filter]
  set s' := s.filter (fun p => Nat.Prime p ∧ p ≠ 2) with hs'def
  have hs'mem : ∀ p ∈ s', Nat.Prime p ∧ p ≠ 2 :=
    fun p hp => (Finset.mem_filter.mp hp).2
  have h3le : ∀ p ∈ s', 3 ≤ p := by
    intro p hp
    have h1 := (hs'mem p hp).1.two_le
    have h2 := (hs'mem p hp).2
    omega
  have hsplit : (∑ p ∈ s', Real.log (p : ℝ) / (((p : ℝ) - 2) * Real.rpow (p : ℝ) u))
      = (∑ p ∈ s', Real.log (p : ℝ) / ((p : ℝ) ^ (1+u) - 1)) +
        ∑ p ∈ s', oddzeta_corr (p : ℝ) u := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p hp => oddzeta_term_split (h3le p hp) hu
  have hphi := oddzeta_odd_phi_sum_le u hu s' hs'mem
  have hcorr : (∑ p ∈ s', oddzeta_corr (p : ℝ) u) ≤
      oddzeta_corr 3 u + oddzeta_corr 5 u + oddzeta_corr 7 u + 0.137 := by
    have hsplit2 := (Finset.sum_filter_add_sum_filter_not s' (fun p => p ≤ 7)
      (fun p => oddzeta_corr (p : ℝ) u)).symm
    have hsmall : (∑ p ∈ s'.filter (fun p => p ≤ 7), oddzeta_corr (p : ℝ) u) ≤
        oddzeta_corr 3 u + oddzeta_corr 5 u + oddzeta_corr 7 u := by
      have hsub : s'.filter (fun p => p ≤ 7) ⊆ ({3, 5, 7} : Finset ℕ) := by
        intro p hp
        have h1 := Finset.mem_filter.mp hp
        have h2 := hs'mem p h1.1
        have h3 := h3le p h1.1
        have h7 : p ≤ 7 := h1.2
        have h4 : p = 3 ∨ p = 5 ∨ p = 7 := by
          have hp' := h2.1
          interval_cases p
          · exact Or.inl rfl
          · exact absurd hp' (by decide)
          · exact Or.inr (Or.inl rfl)
          · exact absurd hp' (by decide)
          · exact Or.inr (Or.inr rfl)
        rcases h4 with rfl | rfl | rfl <;> decide
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_) ?_
      · intro p hp _
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
          fin_cases hp <;> norm_num
        exact oddzeta_corr_nonneg hp3 hu.le
      · have h35 : (3 : ℕ) ∉ ({5, 7} : Finset ℕ) := by decide
        have h57 : (5 : ℕ) ∉ ({7} : Finset ℕ) := by decide
        rw [Finset.sum_insert h35, Finset.sum_insert h57, Finset.sum_singleton]
        push_cast
        linarith
    have hbig : (∑ p ∈ s'.filter (fun p => ¬ p ≤ 7), oddzeta_corr (p : ℝ) u) ≤
        0.137 := by
      have hstep : (∑ p ∈ s'.filter (fun p => ¬ p ≤ 7), oddzeta_corr (p : ℝ) u) ≤
          ∑ p ∈ s'.filter (fun p => ¬ p ≤ 7),
            Real.log (p : ℝ) / (((p : ℝ) - 1) * ((p : ℝ) - 2)) := by
        refine Finset.sum_le_sum ?_
        intro p hp
        have h7 : 7 < p := by
          have := (Finset.mem_filter.mp hp).2
          omega
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
        exact oddzeta_corr_le_one hp3 hu.le
      refine hstep.trans (oddzeta_C_bound _ ?_)
      intro p hp
      have h1 := Finset.mem_filter.mp hp
      exact ⟨(hs'mem p h1.1).1, by omega⟩
    linarith [hsplit2, hsmall, hbig]
  have hG := oddzeta_corr_C_le_G hu.le hu92
  have hGle := oddzeta_G_le hu
  have h2u1 : (1:ℝ) < (2:ℝ) ^ u :=
    (Real.one_lt_rpow_iff_of_pos two_pos).mpr (Or.inl ⟨one_lt_two, hu⟩)
  have h2u1' : (1:ℝ) < (2:ℝ) ^ (1+u) :=
    (Real.one_lt_rpow_iff_of_pos two_pos).mpr (Or.inl ⟨one_lt_two, by linarith⟩)
  have hD : Real.log 2 / ((2:ℝ) ^ u - 1) - Real.log 2 / ((2:ℝ) ^ (1+u) - 1)
      = Real.log 2 * (2:ℝ) ^ u / (((2:ℝ) ^ u - 1) * ((2:ℝ) ^ (1+u) - 1)) := by
    have h3 : (2:ℝ) ^ (1+u) = 2 * (2:ℝ) ^ u := by
      rw [Real.rpow_add two_pos, Real.rpow_one]
    have hne1 : (2:ℝ) ^ u - 1 ≠ 0 := ne_of_gt (by linarith)
    have hne2 : 2 * (2:ℝ) ^ u - 1 ≠ 0 := by
      rw [← h3]
      exact ne_of_gt (by linarith)
    rw [h3, div_sub_div _ _ hne1 hne2]
    congr 1
    ring
  calc (∑ p ∈ s', Real.log (p : ℝ) / (((p : ℝ) - 2) * Real.rpow (p : ℝ) u))
      = (∑ p ∈ s', Real.log (p : ℝ) / ((p : ℝ) ^ (1+u) - 1)) +
        ∑ p ∈ s', oddzeta_corr (p : ℝ) u := hsplit
    _ ≤ (Real.log 2 / ((2:ℝ) ^ u - 1) - Real.log 2 / ((2:ℝ) ^ (1+u) - 1)) +
        (oddzeta_corr 3 u + oddzeta_corr 5 u + oddzeta_corr 7 u + 0.137) :=
      add_le_add hphi hcorr
    _ ≤ Real.log 2 * (2:ℝ) ^ u / (((2:ℝ) ^ u - 1) * ((2:ℝ) ^ (1+u) - 1)) +
        oddzeta_G u := by
      rw [← hD]
      linarith [hG]
    _ ≤ 1 / u := by linarith [hGle]

lemma oddzeta_term_shift {p : ℕ} (hp3 : 3 ≤ p) {u : ℝ} (hu : 0.92 ≤ u) :
    u * (Real.log (p : ℝ) / (((p : ℝ) - 2) * Real.rpow (p : ℝ) u)) ≤
      0.92 * (Real.log (p : ℝ) / (((p : ℝ) - 2) * Real.rpow (p : ℝ) 0.92)) := by
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hlogp : 1.0974 ≤ Real.log (p : ℝ) :=
    le_trans oddzeta_le_log_three (Real.log_le_log (by norm_num) hpR)
  have hsplit : Real.rpow (p : ℝ) u = Real.rpow (p : ℝ) 0.92 * (p : ℝ) ^ (u - 0.92) := by
    rw [Real.rpow_eq_pow, Real.rpow_eq_pow, ← Real.rpow_add hp0]
    congr 1
    ring
  have hexp : 1 + (u - 0.92) * Real.log (p : ℝ) ≤ (p : ℝ) ^ (u - 0.92) := by
    rw [Real.rpow_def_of_pos hp0]
    have h := Real.add_one_le_exp (Real.log (p : ℝ) * (u - 0.92))
    calc 1 + (u - 0.92) * Real.log (p : ℝ)
        = Real.log (p : ℝ) * (u - 0.92) + 1 := by ring
      _ ≤ Real.exp (Real.log (p : ℝ) * (u - 0.92)) := h
  have hkey : u ≤ 0.92 * (p : ℝ) ^ (u - 0.92) := by
    have hcoeff : (0:ℝ) ≤ 0.92 * Real.log (p : ℝ) - 1 := by nlinarith [hlogp]
    have hprod : 0 ≤ (u - 0.92) * (0.92 * Real.log (p : ℝ) - 1) :=
      mul_nonneg (by linarith) hcoeff
    nlinarith [hexp, hprod]
  have hX92 : (0:ℝ) < Real.rpow (p : ℝ) 0.92 := Real.rpow_pos_of_pos hp0 _
  have hY : (0:ℝ) < (p : ℝ) ^ (u - 0.92) := Real.rpow_pos_of_pos hp0 _
  have hT : (0:ℝ) ≤ Real.log (p : ℝ) / (((p : ℝ) - 2) * Real.rpow (p : ℝ) 0.92) := by
    have h1 : (0:ℝ) < (p : ℝ) - 2 := by linarith
    have h2 : (0:ℝ) ≤ Real.log (p : ℝ) := by linarith
    positivity
  have h2 : Real.log (p : ℝ) / (((p : ℝ) - 2) * Real.rpow (p : ℝ) u)
      = (Real.log (p : ℝ) / (((p : ℝ) - 2) * Real.rpow (p : ℝ) 0.92)) /
        (p : ℝ) ^ (u - 0.92) := by
    rw [hsplit]
    have hne1 : ((p : ℝ) - 2) ≠ 0 := ne_of_gt (by linarith)
    have hne2 : Real.rpow (p : ℝ) 0.92 ≠ 0 := ne_of_gt hX92
    have hne3 : ((p : ℝ)) ^ (u - 0.92) ≠ 0 := ne_of_gt hY
    rw [Real.rpow_eq_pow] at hne2 ⊢
    field_simp
  rw [h2, ← mul_div_assoc, div_le_iff₀ hY]
  calc u * (Real.log (p : ℝ) / (((p : ℝ) - 2) * Real.rpow (p : ℝ) 0.92))
      ≤ (0.92 * (p : ℝ) ^ (u - 0.92)) *
        (Real.log (p : ℝ) / (((p : ℝ) - 2) * Real.rpow (p : ℝ) 0.92)) :=
      mul_le_mul_of_nonneg_right hkey hT
    _ = 0.92 * (Real.log (p : ℝ) / (((p : ℝ) - 2) * Real.rpow (p : ℝ) 0.92)) *
        (p : ℝ) ^ (u - 0.92) := by ring

lemma oddzeta_finset_sum_bound (u : ℝ) (hu : 0 < u) (S : Finset ℕ) :
    u * (∑ p ∈ S, if Nat.Prime p ∧ p ≠ 2 then
      Real.log (p : ℝ) / (((p : ℝ) - 2) * Real.rpow (p : ℝ) u) else 0) ≤ 1 := by
  rcases le_or_gt u 0.92 with hu92 | hu92
  · exact (mul_le_mul_of_nonneg_left
      (oddzeta_partial_sum_le u hu hu92 S) hu.le).trans_eq (by field_simp)
  · have hterm : ∀ p : ℕ,
        u * (if Nat.Prime p ∧ p ≠ 2 then
          Real.log (p : ℝ) / (((p : ℝ) - 2) * Real.rpow (p : ℝ) u) else 0) ≤
        0.92 * (if Nat.Prime p ∧ p ≠ 2 then
          Real.log (p : ℝ) / (((p : ℝ) - 2) * Real.rpow (p : ℝ) 0.92) else 0) := by
      intro p
      split_ifs with hp
      · exact oddzeta_term_shift (by have := hp.1.two_le; omega) hu92.le
      · simp
    calc
      u * (∑ p ∈ S, if Nat.Prime p ∧ p ≠ 2 then
          Real.log (p : ℝ) / (((p : ℝ) - 2) * Real.rpow (p : ℝ) u) else 0) =
          ∑ p ∈ S, u * (if Nat.Prime p ∧ p ≠ 2 then
            Real.log (p : ℝ) /
              (((p : ℝ) - 2) * Real.rpow (p : ℝ) u) else 0) := by
        rw [Finset.mul_sum]
      _ ≤ ∑ p ∈ S, 0.92 * (if Nat.Prime p ∧ p ≠ 2 then
            Real.log (p : ℝ) /
              (((p : ℝ) - 2) * Real.rpow (p : ℝ) 0.92) else 0) :=
        Finset.sum_le_sum fun p _ => hterm p
      _ = 0.92 * (∑ p ∈ S, if Nat.Prime p ∧ p ≠ 2 then
            Real.log (p : ℝ) /
              (((p : ℝ) - 2) * Real.rpow (p : ℝ) 0.92) else 0) := by
        rw [Finset.mul_sum]
      _ ≤ 1 := by
        exact (mul_le_mul_of_nonneg_left
          (oddzeta_partial_sum_le 0.92 (by norm_num) le_rfl S)
          (by norm_num)).trans_eq (by norm_num)

noncomputable def oddBM_lambda (Q : Set ℕ) (n : ℕ) : ℝ :=
  by
    classical
    exact
      ∑ p ∈ n.factorization.support,
        if p ∈ Q then (n.factorization p : ℝ) * oddBM_beta p * Real.log (p : ℝ) else 0

lemma oddBM_lambda_nonneg {Q : Set ℕ} (hQ : IsSetOfOddPrimes Q) (n : ℕ) :
    0 ≤ oddBM_lambda Q n := by
  classical
  rw [oddBM_lambda]
  refine Finset.sum_nonneg ?_
  intro p hp
  by_cases hpQ : p ∈ Q
  · have hfac_nonneg : 0 ≤ (n.factorization p : ℝ) := by
      exact_mod_cast Nat.zero_le (n.factorization p)
    have hbeta_nonneg : 0 ≤ oddBM_beta p :=
      le_of_lt (oddBM_beta_pos_of_mem hQ hpQ)
    have hp_one_real : (1 : ℝ) < (p : ℝ) := by
      exact_mod_cast (hQ.one_lt hpQ)
    have hlog_nonneg : 0 ≤ Real.log (p : ℝ) :=
      le_of_lt (Real.log_pos hp_one_real)
    have hterm :
        0 ≤ (n.factorization p : ℝ) * oddBM_beta p * Real.log (p : ℝ) :=
      mul_nonneg (mul_nonneg hfac_nonneg hbeta_nonneg) hlog_nonneg
    simpa [hpQ] using hterm
  · simp [hpQ]

lemma oddBM_lambda_eq_finsupp_sum (Q : Set ℕ) (n : ℕ) :
    oddBM_lambda Q n = n.factorization.sum (fun p e =>
      Q.indicator (fun p => (e : ℝ) * oddBM_beta p * Real.log (p : ℝ)) p) := by
  classical
  rw [oddBM_lambda]
  rfl

lemma oddBM_lambda_prime {Q : Set ℕ} {p : ℕ}
    (hp : Nat.Prime p) (hpQ : p ∈ Q) :
    oddBM_lambda Q p = oddBM_beta p * Real.log (p : ℝ) := by
  classical
  rw [oddBM_lambda_eq_finsupp_sum, hp.factorization,
    Finsupp.sum_single_index (by simp [Set.indicator_of_mem hpQ])]
  simp [Set.indicator_of_mem hpQ]

lemma oddBM_lambda_mul_prime {Q : Set ℕ} {m p : ℕ}
    (hm : m ≠ 0) (hp : Nat.Prime p) (hpQ : p ∈ Q) :
    oddBM_lambda Q (m * p) =
      oddBM_lambda Q m + oddBM_beta p * Real.log (p : ℝ) := by
  classical
  rw [oddBM_lambda_eq_finsupp_sum, Nat.factorization_mul hm hp.ne_zero,
    Finsupp.sum_add_index]
  · rw [← oddBM_lambda_eq_finsupp_sum, ← oddBM_lambda_eq_finsupp_sum,
      oddBM_lambda_prime hp hpQ]
  · intro q hq
    simp [Set.indicator]
  · intro q hq a b
    by_cases hqQ : q ∈ Q
    · simp [Set.indicator_of_mem hqQ, Nat.cast_add]
      ring
    · simp [Set.indicator_of_notMem hqQ]

lemma oddBM_lambda_eq_log_add_correction {Q : Set ℕ} {n : ℕ}
    (hn : n ∈ restrict_to_primes (Set.univ : Set ℕ) Q) :
    oddBM_lambda Q n =
      Real.log (n : ℝ) +
        ∑ p ∈ n.factorization.support,
          (n.factorization p : ℝ) * (oddBM_beta p - 1) *
            Real.log (p : ℝ) := by
  classical
  have hpQ : ∀ p ∈ n.factorization.support, p ∈ Q := by
    intro p hp
    have hp_mem : p ∈ n.primeFactors := by simpa using hp
    exact hn.2 p (Nat.mem_primeFactors.mp hp_mem).1
      (Nat.mem_primeFactors.mp hp_mem).2.1
  rw [oddBM_lambda]
  calc
    (∑ p ∈ n.factorization.support,
        if p ∈ Q then
          (n.factorization p : ℝ) * oddBM_beta p * Real.log (p : ℝ)
        else 0) =
        ∑ p ∈ n.factorization.support,
          ((n.factorization p : ℝ) * Real.log (p : ℝ) +
            (n.factorization p : ℝ) * (oddBM_beta p - 1) *
              Real.log (p : ℝ)) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [if_pos (hpQ p hp)]
      ring
    _ = (∑ p ∈ n.factorization.support,
          (n.factorization p : ℝ) * Real.log (p : ℝ)) +
        ∑ p ∈ n.factorization.support,
          (n.factorization p : ℝ) * (oddBM_beta p - 1) *
            Real.log (p : ℝ) := by
      rw [Finset.sum_add_distrib]
    _ = Real.log (n : ℝ) +
        ∑ p ∈ n.factorization.support,
          (n.factorization p : ℝ) * (oddBM_beta p - 1) *
            Real.log (p : ℝ) := by
      congr 1
      simpa [Finsupp.sum] using (Real.log_nat_eq_sum_factorization n).symm

lemma oddBM_beta_over_prime_sum_eq_half_correction {Q : Set ℕ} {n : ℕ}
    [DecidablePred (fun p : ℕ => p ∈ Q)]
    (hQ : IsSetOfOddPrimes Q)
    (hn : n ∈ restrict_to_primes (Set.univ : Set ℕ) Q) :
    (∑ p ∈ n.factorization.support,
      if p ∈ Q then
        (n.factorization p : ℝ) * oddBM_beta p * Real.log (p : ℝ) / (p : ℝ)
      else 0) =
      (oddBM_lambda Q n - Real.log (n : ℝ)) / 2 := by
  classical
  have hpQ : ∀ p ∈ n.factorization.support, p ∈ Q := by
    intro p hp
    have hp_mem : p ∈ n.primeFactors := by simpa using hp
    exact hn.2 p (Nat.mem_primeFactors.mp hp_mem).1
      (Nat.mem_primeFactors.mp hp_mem).2.1
  rw [oddBM_lambda_eq_log_add_correction hn]
  calc
    (∑ p ∈ n.factorization.support,
        if p ∈ Q then
          (n.factorization p : ℝ) * oddBM_beta p * Real.log (p : ℝ) / (p : ℝ)
        else 0) =
        ∑ p ∈ n.factorization.support,
          ((n.factorization p : ℝ) * (oddBM_beta p - 1) *
            Real.log (p : ℝ)) / 2 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpQ' := hpQ p hp
      rw [if_pos hpQ']
      calc
        (n.factorization p : ℝ) * oddBM_beta p * Real.log (p : ℝ) / (p : ℝ) =
            (n.factorization p : ℝ) * (oddBM_beta p / (p : ℝ)) *
              Real.log (p : ℝ) := by ring
        _ = (n.factorization p : ℝ) * ((oddBM_beta p - 1) / 2) *
              Real.log (p : ℝ) := by
            rw [oddBM_beta_div_eq_sub_one_half
              (hQ.prime hpQ') (hQ.ne_two hpQ')]
        _ = ((n.factorization p : ℝ) * (oddBM_beta p - 1) *
              Real.log (p : ℝ)) / 2 := by ring
    _ = (∑ p ∈ n.factorization.support,
          (n.factorization p : ℝ) * (oddBM_beta p - 1) *
            Real.log (p : ℝ)) / 2 := by
      rw [Finset.sum_div]
    _ = (Real.log (n : ℝ) +
          (∑ p ∈ n.factorization.support,
            (n.factorization p : ℝ) * (oddBM_beta p - 1) *
              Real.log (p : ℝ)) - Real.log (n : ℝ)) / 2 := by
      ring

lemma oddBM_normalized_beta_over_prime_sum {Q : Set ℕ} {n : ℕ}
    [DecidablePred (fun p : ℕ => p ∈ Q)]
    (hQ : IsSetOfOddPrimes Q)
    (hn : n ∈ restrict_to_primes (Set.univ : Set ℕ) Q)
    (hlambda : oddBM_lambda Q n ≠ 0) :
    (∑ p ∈ n.factorization.support,
      if p ∈ Q then
        (n.factorization p : ℝ) * oddBM_beta p * Real.log (p : ℝ) /
          ((p : ℝ) * oddBM_lambda Q n)
      else 0) =
      1 / 2 - Real.log (n : ℝ) / (2 * oddBM_lambda Q n) := by
  classical
  calc
    (∑ p ∈ n.factorization.support,
        if p ∈ Q then
          (n.factorization p : ℝ) * oddBM_beta p * Real.log (p : ℝ) /
            ((p : ℝ) * oddBM_lambda Q n)
        else 0) =
        (∑ p ∈ n.factorization.support,
          if p ∈ Q then
            (n.factorization p : ℝ) * oddBM_beta p * Real.log (p : ℝ) /
              (p : ℝ)
          else 0) / oddBM_lambda Q n := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun p hp => ?_
      by_cases hpQ : p ∈ Q
      · rw [if_pos hpQ, if_pos hpQ]
        ring
      · rw [if_neg hpQ, if_neg hpQ, zero_div]
    _ = ((oddBM_lambda Q n - Real.log (n : ℝ)) / 2) /
        oddBM_lambda Q n := by
      rw [oddBM_beta_over_prime_sum_eq_half_correction hQ hn]
    _ = 1 / 2 - Real.log (n : ℝ) / (2 * oddBM_lambda Q n) := by
      field_simp [hlambda]

noncomputable def oddBM_firstContribution (Q : Set ℕ) (n : ℕ) : ℝ := by
  classical
  exact
    ∑ p ∈ n.factorization.support,
      if p ∈ Q then
        Real.log (n : ℝ) * (n.factorization p : ℝ) * oddBM_beta p *
            Real.log (p : ℝ) /
          ((p : ℝ) * (Real.log (n : ℝ) + Real.log (p : ℝ)) *
            (oddBM_lambda Q n + oddBM_beta p * Real.log (p : ℝ)))
      else 0

lemma oddBM_lambda_pos_of_allowed_factor {Q : Set ℕ} {n p : ℕ}
    (hQ : IsSetOfOddPrimes Q)
    (hp : p ∈ n.factorization.support) (hpQ : p ∈ Q) :
    0 < oddBM_lambda Q n := by
  classical
  rw [oddBM_lambda]
  refine Finset.sum_pos' ?_ ?_
  · intro q hq
    by_cases hqQ : q ∈ Q
    · have hfac_nonneg : 0 ≤ (n.factorization q : ℝ) := by
        exact_mod_cast Nat.zero_le (n.factorization q)
      have hbeta_nonneg : 0 ≤ oddBM_beta q :=
        le_of_lt (oddBM_beta_pos_of_mem hQ hqQ)
      have hq_one_real : (1 : ℝ) < (q : ℝ) := by
        exact_mod_cast (hQ.one_lt hqQ)
      have hlog_nonneg : 0 ≤ Real.log (q : ℝ) :=
        le_of_lt (Real.log_pos hq_one_real)
      have hterm :
          0 ≤ (n.factorization q : ℝ) * oddBM_beta q * Real.log (q : ℝ) :=
        mul_nonneg (mul_nonneg hfac_nonneg hbeta_nonneg) hlog_nonneg
      simpa [hqQ] using hterm
    · simp [hqQ]
  · refine ⟨p, hp, ?_⟩
    have hfac_ne : n.factorization p ≠ 0 :=
      Finsupp.mem_support_iff.mp hp
    have hfac_pos_nat : 0 < n.factorization p :=
      Nat.pos_of_ne_zero hfac_ne
    have hfac_pos : 0 < (n.factorization p : ℝ) := by
      exact_mod_cast hfac_pos_nat
    have hbeta_pos : 0 < oddBM_beta p := oddBM_beta_pos_of_mem hQ hpQ
    have hp_one_real : (1 : ℝ) < (p : ℝ) := by
      exact_mod_cast (hQ.one_lt hpQ)
    have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_one_real
    have hterm :
        0 < (n.factorization p : ℝ) * oddBM_beta p * Real.log (p : ℝ) :=
      mul_pos (mul_pos hfac_pos hbeta_pos) hlog_pos
    simpa [hpQ] using hterm

lemma oddBM_state_succ_exists_allowed_factor {k n : ℕ} {Q : Set ℕ}
    (hn : n ∈ oddBM_state (k + 1) Q) :
    ∃ p : ℕ, p ∈ n.factorization.support ∧ p ∈ Q := by
  have hn' : n ∈ restrict_to_primes (omega_ge_layer (k + 1)) Q := by
    simpa [oddBM_state] using hn
  have hnOmega : k + 1 ≤ ArithmeticFunction.cardFactors n := by
    simpa [omega_ge_layer] using hn'.1
  have hcard_pos : 0 < ArithmeticFunction.cardFactors n := by
    omega
  have hsum_pos :
      0 < n.factorization.sum fun _ k => k := by
    rw [ArithmeticFunction.cardFactors_eq_sum_factorization] at hcard_pos
    exact hcard_pos
  have hsupport_nonempty : ∃ p : ℕ, p ∈ n.factorization.support := by
    by_contra hnone
    have hsum_zero :
        n.factorization.sum (fun _ k => k) = 0 := by
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero ?_
      intro p hp
      exact False.elim (hnone ⟨p, hp⟩)
    exact (Nat.ne_of_gt hsum_pos) hsum_zero
  rcases hsupport_nonempty with ⟨p, hp⟩
  have hp_mem_primeFactors : p ∈ n.primeFactors := by
    simpa using hp
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp_mem_primeFactors).1
  have hp_dvd : p ∣ n := (Nat.mem_primeFactors.mp hp_mem_primeFactors).2.1
  exact ⟨p, hp, hn'.2 p hp_prime hp_dvd⟩

lemma oddBM_state_one_lt {k n : ℕ} {Q : Set ℕ} (hk : 1 ≤ k)
    (hQ : IsSetOfOddPrimes Q) (hn : n ∈ oddBM_state k Q) : 1 < n := by
  have hn' : n ∈ oddBM_state (k - 1 + 1) Q := by
    simpa [Nat.sub_add_cancel hk] using hn
  rcases oddBM_state_succ_exists_allowed_factor hn' with ⟨p, hp, hpQ⟩
  exact (hQ.one_lt hpQ).trans_le (Nat.le_of_dvd
    (oddBM_state_positive_of_odd_primes hQ hn)
    (Nat.mem_primeFactors.mp (by simpa using hp)).2.1)

lemma oddBM_lambda_ne_zero_of_mem_oddBM_state_succ {k n : ℕ} {Q : Set ℕ}
    (hQ : IsSetOfOddPrimes Q) (hn : n ∈ oddBM_state (k + 1) Q) :
    oddBM_lambda Q n ≠ 0 := by
  rcases oddBM_state_succ_exists_allowed_factor hn with ⟨p, hp, hpQ⟩
  exact ne_of_gt (oddBM_lambda_pos_of_allowed_factor hQ hp hpQ)

lemma oddBM_firstContribution_le {k n : ℕ} {Q : Set ℕ}
    (hQ : IsSetOfOddPrimes Q) (hn : n ∈ oddBM_state (k + 1) Q) :
    oddBM_firstContribution Q n ≤
      1 / 2 - Real.log (n : ℝ) / (2 * oddBM_lambda Q n) := by
  classical
  have hn' : n ∈ restrict_to_primes (omega_ge_layer (k + 1)) Q := by
    simpa [oddBM_state] using hn
  have hnQ : n ∈ restrict_to_primes (Set.univ : Set ℕ) Q :=
    ⟨by simp, hn'.2⟩
  rcases oddBM_state_succ_exists_allowed_factor hn with ⟨p₀, hp₀, hp₀Q⟩
  have hn_pos : 0 < n := oddBM_state_positive_of_odd_primes hQ hn
  have hp₀_dvd : p₀ ∣ n :=
    (Nat.mem_primeFactors.mp (by simpa using hp₀)).2.1
  have hn_one : 1 < n :=
    (hQ.one_lt hp₀Q).trans_le (Nat.le_of_dvd hn_pos hp₀_dvd)
  have hlogn : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast hn_one)
  have hlambda : 0 < oddBM_lambda Q n :=
    oddBM_lambda_pos_of_allowed_factor hQ hp₀ hp₀Q
  calc
    oddBM_firstContribution Q n ≤
        ∑ p ∈ n.factorization.support,
          if p ∈ Q then
            (n.factorization p : ℝ) * oddBM_beta p * Real.log (p : ℝ) /
              ((p : ℝ) * oddBM_lambda Q n)
          else 0 := by
      rw [oddBM_firstContribution]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp' := Nat.mem_primeFactors.mp (by simpa using hp)
      have hp_prime : Nat.Prime p := hp'.1
      have hp_dvd : p ∣ n := hp'.2.1
      have hpQ : p ∈ Q := hn'.2 p hp_prime hp_dvd
      rw [if_pos hpQ, if_pos hpQ]
      have hp_pos : 0 < (p : ℝ) := by exact_mod_cast hp_prime.pos
      have hlogp : 0 < Real.log (p : ℝ) :=
        Real.log_pos (by exact_mod_cast hQ.one_lt hpQ)
      have hbeta : 0 < oddBM_beta p := oddBM_beta_pos_of_mem hQ hpQ
      have hbetaLog : 0 ≤ oddBM_beta p * Real.log (p : ℝ) :=
        mul_nonneg hbeta.le hlogp.le
      rw [div_le_div_iff₀
        (mul_pos (mul_pos hp_pos (add_pos hlogn hlogp))
          (add_pos_of_pos_of_nonneg hlambda hbetaLog))
        (mul_pos hp_pos hlambda)]
      have hcore :
          Real.log (n : ℝ) * oddBM_lambda Q n ≤
            (Real.log (n : ℝ) + Real.log (p : ℝ)) *
              (oddBM_lambda Q n + oddBM_beta p * Real.log (p : ℝ)) :=
        mul_le_mul (le_add_of_nonneg_right hlogp.le)
          (le_add_of_nonneg_right hbetaLog) hlambda.le
            (add_pos hlogn hlogp).le
      calc
        Real.log (n : ℝ) * (n.factorization p : ℝ) * oddBM_beta p *
              Real.log (p : ℝ) * ((p : ℝ) * oddBM_lambda Q n) =
            ((n.factorization p : ℝ) * oddBM_beta p *
              Real.log (p : ℝ) * (p : ℝ)) *
                (Real.log (n : ℝ) * oddBM_lambda Q n) := by ring
        _ ≤ ((n.factorization p : ℝ) * oddBM_beta p *
              Real.log (p : ℝ) * (p : ℝ)) *
                ((Real.log (n : ℝ) + Real.log (p : ℝ)) *
                  (oddBM_lambda Q n + oddBM_beta p * Real.log (p : ℝ))) :=
            mul_le_mul_of_nonneg_left hcore (by positivity)
        _ = (n.factorization p : ℝ) * oddBM_beta p * Real.log (p : ℝ) *
              ((p : ℝ) * (Real.log (n : ℝ) + Real.log (p : ℝ)) *
                (oddBM_lambda Q n + oddBM_beta p * Real.log (p : ℝ))) := by ring
    _ = 1 / 2 - Real.log (n : ℝ) / (2 * oddBM_lambda Q n) :=
      oddBM_normalized_beta_over_prime_sum hQ hnQ hlambda.ne'

lemma oddBM_firstContribution_finset_le {k n : ℕ} {Q : Set ℕ}
    (hQ : IsSetOfOddPrimes Q) (hn : n ∈ oddBM_state (k + 1) Q)
    (S : Finset ℕ) :
    (∑ p ∈ S, Q.indicator (fun p =>
      Real.log (n : ℝ) * (n.factorization p : ℝ) * oddBM_beta p *
          Real.log (p : ℝ) /
        ((p : ℝ) * (Real.log (n : ℝ) + Real.log (p : ℝ)) *
          (oddBM_lambda Q n + oddBM_beta p * Real.log (p : ℝ)))) p) ≤
      oddBM_firstContribution Q n := by
  classical
  let f : ℕ → ℝ := fun p => Q.indicator (fun p =>
    Real.log (n : ℝ) * (n.factorization p : ℝ) * oddBM_beta p *
        Real.log (p : ℝ) /
      ((p : ℝ) * (Real.log (n : ℝ) + Real.log (p : ℝ)) *
        (oddBM_lambda Q n + oddBM_beta p * Real.log (p : ℝ)))) p
  have hnonneg : ∀ p, 0 ≤ f p := by
    intro p
    by_cases hpQ : p ∈ Q
    · simp only [f, Set.indicator_of_mem hpQ]
      have hn_pos := oddBM_state_positive_of_odd_primes hQ hn
      have hn_one : 1 < n := by
        rcases oddBM_state_succ_exists_allowed_factor hn with ⟨q, hq, hqQ⟩
        exact (hQ.one_lt hqQ).trans_le (Nat.le_of_dvd hn_pos
          (Nat.mem_primeFactors.mp (by simpa using hq)).2.1)
      have hlogn := Real.log_pos (by exact_mod_cast hn_one : (1 : ℝ) < n)
      have hlogp := Real.log_pos (by exact_mod_cast hQ.one_lt hpQ : (1 : ℝ) < p)
      have hppos : 0 < (p : ℝ) := by exact_mod_cast hQ.pos hpQ
      have hbeta : 0 < oddBM_beta p := oddBM_beta_pos_of_mem hQ hpQ
      have hlambda : 0 < oddBM_lambda Q n := by
        rcases oddBM_state_succ_exists_allowed_factor hn with ⟨q, hq, hqQ⟩
        exact oddBM_lambda_pos_of_allowed_factor hQ hq hqQ
      exact div_nonneg
        (mul_nonneg (mul_nonneg
          (mul_nonneg hlogn.le (Nat.cast_nonneg _)) hbeta.le) hlogp.le)
        (mul_nonneg (mul_pos hppos (add_pos hlogn hlogp)).le
          (add_pos_of_pos_of_nonneg hlambda
            (mul_nonneg hbeta.le hlogp.le)).le)
    · simp [f, Set.indicator_of_notMem hpQ]
  rw [oddBM_firstContribution]
  calc
    (∑ p ∈ S, f p) = ∑ p ∈ S.filter (· ∈ n.factorization.support), f p := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hpS hpnot
      have hpnot' : p ∉ n.factorization.support := fun hps =>
        hpnot (Finset.mem_filter.mpr ⟨hpS, hps⟩)
      by_cases hpQ : p ∈ Q
      · simp only [f, Set.indicator_of_mem hpQ,
          show n.factorization p = 0 from Finsupp.notMem_support_iff.mp hpnot']
        simp
      · simp [f, Set.indicator_of_notMem hpQ]
    _ ≤ ∑ p ∈ n.factorization.support, f p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact (Finset.mem_filter.mp hp).2
      · intro p hp hpnot
        exact hnonneg p
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      by_cases hpQ : p ∈ Q <;> simp [f, hpQ]

lemma integral_mul_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    (∫ t : ℝ in Set.Ioi 0, t * Real.exp (-(a * t))) = 1 / a ^ 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (2 : ℝ)) (r := a) (by norm_num) ha
  norm_num [Real.Gamma_nat_eq_factorial, Real.rpow_one, div_pow] at h ⊢
  exact h

lemma oddBM_resolvent_integrand_eq {C t : ℝ} {p : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    Real.exp (-(C * t)) * t *
        (Real.log (p : ℝ) /
          (((p : ℝ) - 2) * Real.rpow (p : ℝ) t)) =
      (Real.log (p : ℝ) / ((p : ℝ) - 2)) *
        (t * Real.exp (-((C + Real.log (p : ℝ)) * t))) := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2pos : 0 < (p : ℝ) - 2 := by
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    exact sub_pos.mpr (by exact_mod_cast (show 2 < p by omega))
  rw [show Real.rpow (p : ℝ) t =
    Real.exp (Real.log (p : ℝ) * t) from Real.rpow_def_of_pos hp0 t]
  field_simp [ne_of_gt hp2pos, Real.exp_ne_zero]
  have hexp : Real.exp (t * Real.log (p : ℝ)) *
      Real.exp (-(t * (C + Real.log (p : ℝ)))) =
      Real.exp (-(C * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [show t * Real.log (p : ℝ) * Real.exp (t * Real.log (p : ℝ)) *
    Real.exp (-(t * (C + Real.log (p : ℝ)))) =
      t * Real.log (p : ℝ) *
        (Real.exp (t * Real.log (p : ℝ)) *
          Real.exp (-(t * (C + Real.log (p : ℝ))))) by ring, hexp]
  ring

lemma oddBM_resolvent_square_term_integral {C : ℝ} (hC : 0 < C)
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    Real.log (p : ℝ) / (((p : ℝ) - 2) * (C + Real.log (p : ℝ)) ^ 2) =
      ∫ t : ℝ in Set.Ioi 0,
        Real.exp (-(C * t)) * t *
          (Real.log (p : ℝ) /
            (((p : ℝ) - 2) * Real.rpow (p : ℝ) t)) := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : 0 < (p : ℝ) := zero_lt_one.trans hp1
  have hp2pos : 0 < (p : ℝ) - 2 := by
    have hp3 : 3 ≤ p := by
      have hpge := hp.two_le
      omega
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
    linarith
  have hA : 0 < C + Real.log (p : ℝ) :=
    add_pos hC (Real.log_pos hp1)
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    (fun t _ => oddBM_resolvent_integrand_eq hp hp2), MeasureTheory.integral_const_mul,
    integral_mul_exp_neg_mul_Ioi hA]
  field_simp [ne_of_gt hp2pos]

lemma oddBM_resolvent_square_finset_sum_le {C : ℝ} (hC : 0 < C)
    (S : Finset ℕ) :
    (∑ p ∈ S, if Nat.Prime p ∧ p ≠ 2 then
      Real.log (p : ℝ) / (((p : ℝ) - 2) * (C + Real.log (p : ℝ)) ^ 2)
      else 0) ≤ 1 / C := by
  classical
  let F : ℕ → ℝ → ℝ := fun p t =>
    if Nat.Prime p ∧ p ≠ 2 then
      Real.exp (-(C * t)) * t *
        (Real.log (p : ℝ) /
          (((p : ℝ) - 2) * Real.rpow (p : ℝ) t))
    else 0
  have hFint : ∀ p ∈ S, MeasureTheory.IntegrableOn (F p) (Set.Ioi 0) := by
    intro p hp
    by_cases hprime : Nat.Prime p ∧ p ≠ 2
    · have hp1 : 1 < (p : ℝ) := by exact_mod_cast hprime.1.one_lt
      have hA : 0 < C + Real.log (p : ℝ) := add_pos hC (Real.log_pos hp1)
      have hbase : MeasureTheory.IntegrableOn
          (fun t : ℝ => t * Real.exp (-((C + Real.log (p : ℝ)) * t)))
          (Set.Ioi 0) := by
        refine MeasureTheory.Integrable.of_integral_ne_zero ?_
        rw [integral_mul_exp_neg_mul_Ioi hA]
        positivity
      have hcint : MeasureTheory.IntegrableOn
          (fun t : ℝ => (Real.log (p : ℝ) / ((p : ℝ) - 2)) *
            (t * Real.exp (-((C + Real.log (p : ℝ)) * t)))) (Set.Ioi 0) :=
        hbase.const_mul _
      exact hcint.congr_fun (fun t _ => by
        simp only [F, if_pos hprime]
        exact (oddBM_resolvent_integrand_eq hprime.1 hprime.2).symm) measurableSet_Ioi
    · simp [F, hprime]
  calc
    (∑ p ∈ S, if Nat.Prime p ∧ p ≠ 2 then
        Real.log (p : ℝ) / (((p : ℝ) - 2) * (C + Real.log (p : ℝ)) ^ 2)
        else 0) = ∑ p ∈ S, ∫ t : ℝ in Set.Ioi 0, F p t := by
      apply Finset.sum_congr rfl
      intro p hp
      by_cases hprime : Nat.Prime p ∧ p ≠ 2
      · rw [if_pos hprime, oddBM_resolvent_square_term_integral hC hprime.1 hprime.2]
        simp [F, hprime]
      · simp [F, hprime]
    _ = ∫ t : ℝ in Set.Ioi 0, ∑ p ∈ S, F p t := by
      rw [MeasureTheory.integral_finsetSum S hFint]
    _ ≤ ∫ t : ℝ in Set.Ioi 0, Real.exp (-(C * t)) := by
      refine MeasureTheory.integral_mono_of_nonneg ?_ ?_ ?_
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
        exact Finset.sum_nonneg fun p hp => by
          dsimp [F]
          split_ifs with hprime
          · exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) ht.le)
              (oddBM_primeBetaSeries_term_nonneg hprime.1 hprime.2 t)
          · exact le_rfl
      · have h := integrableOn_exp_mul_Ioi (a := -C) (by linarith) 0
        exact h.congr_fun (fun t _ => by simp [neg_mul]) measurableSet_Ioi
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
        have hz := oddzeta_finset_sum_bound t ht S
        have hexp := Real.exp_nonneg (-(C * t))
        calc
          (∑ p ∈ S, F p t) = Real.exp (-(C * t)) *
              (t * ∑ p ∈ S, if Nat.Prime p ∧ p ≠ 2 then
                Real.log (p : ℝ) /
                  (((p : ℝ) - 2) * Real.rpow (p : ℝ) t) else 0) := by
            rw [← mul_assoc, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro p hp
            by_cases hprime : Nat.Prime p ∧ p ≠ 2 <;> simp [F, hprime]
          _ ≤ Real.exp (-(C * t)) * 1 := mul_le_mul_of_nonneg_left hz hexp
          _ = Real.exp (-(C * t)) := mul_one _
    _ = 1 / C := by
      convert integral_exp_mul_Ioi (a := -C) (by linarith) 0 using 1 <;>
        simp [div_eq_mul_inv]

lemma oddBM_secondContribution_term_le {L lambda : ℝ}
    (hL : 0 < L) (hlambda : 0 < lambda) {p : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    L * oddBM_beta p * Real.log (p : ℝ) /
        ((p : ℝ) * (L + Real.log (p : ℝ)) *
          (lambda + oddBM_beta p * Real.log (p : ℝ))) ≤
      L / 2 *
        (Real.log (p : ℝ) /
            (((p : ℝ) - 2) * (L + Real.log (p : ℝ)) ^ 2) +
          Real.log (p : ℝ) /
            (((p : ℝ) - 2) * (lambda + Real.log (p : ℝ)) ^ 2)) := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp2pos : 0 < (p : ℝ) - 2 := by
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    exact sub_pos.mpr (by exact_mod_cast (show 2 < p by omega))
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hbeta : 1 ≤ oddBM_beta p := oddBM_beta_ge_one hp hp2
  let a := L + Real.log (p : ℝ)
  let b := lambda + oddBM_beta p * Real.log (p : ℝ)
  let d := lambda + Real.log (p : ℝ)
  have ha : 0 < a := add_pos hL hlog
  have hd : 0 < d := add_pos hlambda hlog
  have hdb : d ≤ b := by
    dsimp [b, d]
    nlinarith
  have hb : 0 < b := lt_of_lt_of_le hd hdb
  have ham : 1 / (a * b) ≤ (1 / a ^ 2 + 1 / b ^ 2) / 2 := by
    rw [div_le_iff₀ (mul_pos ha hb)]
    field_simp [ha.ne', hb.ne']
    nlinarith [sq_nonneg (a - b)]
  have hbd : 1 / b ^ 2 ≤ 1 / d ^ 2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hb) (sq_pos_of_pos hd)]
    nlinarith
  have hfrac : 1 / (a * b) ≤ (1 / a ^ 2 + 1 / d ^ 2) / 2 :=
    ham.trans (by linarith)
  dsimp [a, b, d] at hfrac
  have heq : L * oddBM_beta p * Real.log (p : ℝ) /
        ((p : ℝ) * (L + Real.log (p : ℝ)) *
          (lambda + oddBM_beta p * Real.log (p : ℝ))) =
      (L * (Real.log (p : ℝ) / ((p : ℝ) - 2))) *
        (1 / ((L + Real.log (p : ℝ)) *
          (lambda + oddBM_beta p * Real.log (p : ℝ)))) := by
    rw [oddBM_beta]
    field_simp [(by exact_mod_cast hp.ne_zero : (p : ℝ) ≠ 0), ne_of_gt hp2pos]
  calc
    L * oddBM_beta p * Real.log (p : ℝ) /
          ((p : ℝ) * (L + Real.log (p : ℝ)) *
            (lambda + oddBM_beta p * Real.log (p : ℝ))) =
        (L * (Real.log (p : ℝ) / ((p : ℝ) - 2))) *
          (1 / ((L + Real.log (p : ℝ)) *
            (lambda + oddBM_beta p * Real.log (p : ℝ)))) := heq
    _ ≤ (L * (Real.log (p : ℝ) / ((p : ℝ) - 2))) *
        ((1 / (L + Real.log (p : ℝ)) ^ 2 +
          1 / (lambda + Real.log (p : ℝ)) ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left hfrac (mul_nonneg hL.le (div_nonneg hlog.le hp2pos.le))
    _ = _ := by
      field_simp [ne_of_gt hp2pos, ne_of_gt (add_pos hL hlog),
        ne_of_gt (add_pos hlambda hlog)]

lemma oddBM_secondContribution_finset_le {Q : Set ℕ}
    (hQ : IsSetOfOddPrimes Q) {n : ℕ}
    (hlog : 0 < Real.log (n : ℝ)) (hlambda : 0 < oddBM_lambda Q n)
    (S : Finset ℕ) :
    (∑ p ∈ S, Q.indicator (fun p =>
      Real.log (n : ℝ) * oddBM_beta p * Real.log (p : ℝ) /
        ((p : ℝ) * (Real.log (n : ℝ) + Real.log (p : ℝ)) *
          (oddBM_lambda Q n + oddBM_beta p * Real.log (p : ℝ)))) p) ≤
        1 / 2 + Real.log (n : ℝ) / (2 * oddBM_lambda Q n) := by
  classical
  let L := Real.log (n : ℝ)
  let lambda := oddBM_lambda Q n
  calc
    (∑ p ∈ S, Q.indicator (fun p =>
        L * oddBM_beta p * Real.log (p : ℝ) /
          ((p : ℝ) * (L + Real.log (p : ℝ)) *
            (lambda + oddBM_beta p * Real.log (p : ℝ)))) p) ≤
        ∑ p ∈ S, L / 2 *
          ((if Nat.Prime p ∧ p ≠ 2 then
            Real.log (p : ℝ) / (((p : ℝ) - 2) * (L + Real.log (p : ℝ)) ^ 2)
            else 0) +
          (if Nat.Prime p ∧ p ≠ 2 then
            Real.log (p : ℝ) /
              (((p : ℝ) - 2) * (lambda + Real.log (p : ℝ)) ^ 2)
            else 0)) := by
      apply Finset.sum_le_sum
      intro p hp
      by_cases hpQ : p ∈ Q
      · rw [Set.indicator_of_mem hpQ, if_pos ⟨hQ.prime hpQ, hQ.ne_two hpQ⟩,
          if_pos ⟨hQ.prime hpQ, hQ.ne_two hpQ⟩]
        exact oddBM_secondContribution_term_le hlog hlambda
          (hQ.prime hpQ) (hQ.ne_two hpQ)
      · rw [Set.indicator_of_notMem hpQ]
        split_ifs with hprime
        · have hp1 : 1 < (p : ℝ) := by exact_mod_cast hprime.1.one_lt
          have hp2pos : 0 < (p : ℝ) - 2 := by
            have hp3 : 3 ≤ p := by have := hprime.1.two_le; omega
            exact sub_pos.mpr (by exact_mod_cast (show 2 < p by omega))
          have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
          positivity
        · norm_num
    _ = L / 2 *
        ((∑ p ∈ S, if Nat.Prime p ∧ p ≠ 2 then
          Real.log (p : ℝ) / (((p : ℝ) - 2) * (L + Real.log (p : ℝ)) ^ 2)
          else 0) +
        ∑ p ∈ S, if Nat.Prime p ∧ p ≠ 2 then
          Real.log (p : ℝ) /
            (((p : ℝ) - 2) * (lambda + Real.log (p : ℝ)) ^ 2)
          else 0) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ L / 2 * (1 / L + 1 / lambda) := by
      apply mul_le_mul_of_nonneg_left
      · exact add_le_add (oddBM_resolvent_square_finset_sum_le hlog S)
          (oddBM_resolvent_square_finset_sum_le hlambda S)
      · exact div_nonneg hlog.le (by norm_num)
    _ = 1 / 2 + Real.log (n : ℝ) / (2 * oddBM_lambda Q n) := by
      dsimp [L, lambda]
      field_simp [ne_of_gt hlog, ne_of_gt hlambda]

lemma oddBM_lambda_normalized_sum {Q : Set ℕ} {n : ℕ}
    [DecidablePred (fun p : ℕ => p ∈ Q)]
    (hlambda : oddBM_lambda Q n ≠ 0) :
    (∑ p ∈ n.factorization.support,
      (if p ∈ Q then
        (n.factorization p : ℝ) * oddBM_beta p * Real.log (p : ℝ)
      else 0) / oddBM_lambda Q n) = 1 := by
  classical
  rw [← Finset.sum_div]
  have hdef : (∑ p ∈ n.factorization.support,
      if p ∈ Q then (n.factorization p : ℝ) * oddBM_beta p * Real.log (p : ℝ)
      else 0) = oddBM_lambda Q n := by
    congr 1
    ext p
    simp
  rw [hdef, div_self hlambda]

noncomputable def oddBM_downward_kernel (k : ℕ) (Q : Set ℕ) (n m : ℕ) : ℝ :=
  by
    classical
    exact
      if n ∈ restrict_to_primes (omega_layer k) Q then
        if m = n then 1 else 0
      else if n ∈ restrict_to_primes (omega_ge_layer (k + 1)) Q then
        ∑ p ∈ n.factorization.support,
          if p ∈ Q ∧ m = n / p then
            (n.factorization p : ℝ) * oddBM_beta p * Real.log (p : ℝ) / oddBM_lambda Q n
          else 0
      else 0

lemma factorization_mul_prime_apply {m p : ℕ} (hm : m ≠ 0)
    (hp : Nat.Prime p) :
    (m * p).factorization p = m.factorization p + 1 := by
  rw [Nat.factorization_mul hm hp.ne_zero, Finsupp.add_apply, hp.factorization]
  simp

lemma oddBM_downward_kernel_mul_prime {k m p : ℕ} {Q : Set ℕ}
    (hQ : IsSetOfOddPrimes Q) (hm : m ∈ oddBM_state k Q) (hpQ : p ∈ Q) :
    oddBM_downward_kernel k Q (m * p) m =
      ((m.factorization p + 1 : ℕ) : ℝ) * oddBM_beta p * Real.log (p : ℝ) /
        (oddBM_lambda Q m + oddBM_beta p * Real.log (p : ℝ)) := by
  classical
  have hmpos := oddBM_state_positive_of_odd_primes hQ hm
  have hp := hQ.prime hpQ
  have hstate := oddBM_mul_prime_mem_state_succ hQ hm hpQ
  have hterm := oddBM_mul_prime_not_terminal hQ hm hpQ
  have hp_support : p ∈ (m * p).factorization.support := by
    rw [Finsupp.mem_support_iff, factorization_mul_prime_apply hmpos.ne' hp]
    omega
  rw [oddBM_downward_kernel, if_neg (by simpa [oddBM_terminal] using hterm),
    if_pos (by simpa [oddBM_state] using hstate)]
  rw [Finset.sum_eq_single p]
  · rw [if_pos ⟨hpQ, by rw [Nat.mul_div_cancel m hp.pos]⟩,
      factorization_mul_prime_apply hmpos.ne' hp,
      oddBM_lambda_mul_prime hmpos.ne' hp hpQ]
  · intro q hq hqp
    have hqprime : Nat.Prime q := by
      have : q ∈ (m * p).primeFactors := by simpa using hq
      exact (Nat.mem_primeFactors.mp this).1
    by_cases hcond : q ∈ Q ∧ m = m * p / q
    · have hqdiv : q ∣ m * p := by
        have : q ∈ (m * p).primeFactors := by simpa using hq
        exact (Nat.mem_primeFactors.mp this).2.1
      have hmul : m * q = m * p := by
        calc
          m * q = (m * p / q) * q := by rw [← hcond.2]
          _ = m * p := Nat.div_mul_cancel hqdiv
      exact False.elim (hqp (Nat.mul_left_cancel hmpos hmul))
    · simp [hcond]
  · intro hpnot
    exact False.elim (hpnot hp_support)

lemma oddBM_weighted_parent_term {k m p : ℕ} {Q : Set ℕ}
    (hQ : IsSetOfOddPrimes Q) (hm : m ∈ oddBM_state k Q)
    (hm1 : 1 < m) (hpQ : p ∈ Q)
    (hlambda : 0 < oddBM_lambda Q m) :
    erdos_weight (m * p) * oddBM_downward_kernel k Q (m * p) m =
      erdos_weight m *
        (Real.log (m : ℝ) * (m.factorization p : ℝ) * oddBM_beta p *
              Real.log (p : ℝ) /
            ((p : ℝ) * (Real.log (m : ℝ) + Real.log (p : ℝ)) *
              (oddBM_lambda Q m + oddBM_beta p * Real.log (p : ℝ))) +
          Real.log (m : ℝ) * oddBM_beta p * Real.log (p : ℝ) /
            ((p : ℝ) * (Real.log (m : ℝ) + Real.log (p : ℝ)) *
              (oddBM_lambda Q m + oddBM_beta p * Real.log (p : ℝ)))) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (by omega : 0 < m))
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hQ.prime hpQ).ne_zero
  have hlogm : 0 < Real.log (m : ℝ) :=
    Real.log_pos (by exact_mod_cast hm1)
  have hlogp : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast hQ.one_lt hpQ)
  have hden : 0 < oddBM_lambda Q m + oddBM_beta p * Real.log (p : ℝ) :=
    add_pos_of_pos_of_nonneg hlambda
      (mul_nonneg (oddBM_beta_pos_of_mem hQ hpQ).le hlogp.le)
  rw [oddBM_downward_kernel_mul_prime hQ hm hpQ, erdos_weight, erdos_weight,
    show (((m * p : ℕ) : ℝ)) = (m : ℝ) * (p : ℝ) by norm_num,
    Real.log_mul hm0 hp0]
  push_cast
  field_simp [hm0, hp0, hlogm.ne', hden.ne']

lemma oddBM_weighted_prime_parents_le {k m : ℕ} {Q : Set ℕ}
    (hk : 1 ≤ k) (hQ : IsSetOfOddPrimes Q) (hm : m ∈ oddBM_state k Q)
    (S : Finset ℕ) :
    (∑ p ∈ S, Q.indicator (fun p =>
      erdos_weight (m * p) * oddBM_downward_kernel k Q (m * p) m) p) ≤
      erdos_weight m := by
  classical
  have hm' : m ∈ oddBM_state (k - 1 + 1) Q := by
    simpa [Nat.sub_add_cancel hk] using hm
  rcases oddBM_state_succ_exists_allowed_factor hm' with ⟨q, hq, hqQ⟩
  have hmpos := oddBM_state_positive_of_odd_primes hQ hm
  have hm1 := oddBM_state_one_lt hk hQ hm
  have hlog : 0 < Real.log (m : ℝ) :=
    Real.log_pos (by exact_mod_cast hm1)
  have hlambda : 0 < oddBM_lambda Q m :=
    oddBM_lambda_pos_of_allowed_factor hQ hq hqQ
  let f₁ : ℕ → ℝ := fun p => Q.indicator (fun p =>
    Real.log (m : ℝ) * (m.factorization p : ℝ) * oddBM_beta p *
        Real.log (p : ℝ) /
      ((p : ℝ) * (Real.log (m : ℝ) + Real.log (p : ℝ)) *
        (oddBM_lambda Q m + oddBM_beta p * Real.log (p : ℝ)))) p
  let f₂ : ℕ → ℝ := fun p => Q.indicator (fun p =>
    Real.log (m : ℝ) * oddBM_beta p * Real.log (p : ℝ) /
      ((p : ℝ) * (Real.log (m : ℝ) + Real.log (p : ℝ)) *
        (oddBM_lambda Q m + oddBM_beta p * Real.log (p : ℝ)))) p
  have hf₁ : (∑ p ∈ S, f₁ p) ≤ oddBM_firstContribution Q m := by
    simpa [f₁] using oddBM_firstContribution_finset_le hQ hm' S
  have hf₂ : (∑ p ∈ S, f₂ p) ≤
      1 / 2 + Real.log (m : ℝ) / (2 * oddBM_lambda Q m) := by
    simpa [f₂] using oddBM_secondContribution_finset_le hQ hlog hlambda S
  have htotal : (∑ p ∈ S, f₁ p) + ∑ p ∈ S, f₂ p ≤ 1 := by
    linarith [oddBM_firstContribution_le hQ hm']
  calc
    (∑ p ∈ S, Q.indicator (fun p =>
        erdos_weight (m * p) * oddBM_downward_kernel k Q (m * p) m) p) =
        ∑ p ∈ S, erdos_weight m * (f₁ p + f₂ p) := by
      apply Finset.sum_congr rfl
      intro p hp
      by_cases hpQ : p ∈ Q
      · rw [Set.indicator_of_mem hpQ]
        simp only [f₁, f₂, Set.indicator_of_mem hpQ]
        exact oddBM_weighted_parent_term hQ hm hm1 hpQ hlambda
      · simp [f₁, f₂, Set.indicator_of_notMem hpQ]
    _ = erdos_weight m * ((∑ p ∈ S, f₁ p) + ∑ p ∈ S, f₂ p) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ erdos_weight m * 1 :=
      mul_le_mul_of_nonneg_left htotal (by
        rw [erdos_weight]
        positivity)
    _ = erdos_weight m := mul_one _

lemma oddBM_downward_kernel_terminal_ne {k n m : ℕ} {Q : Set ℕ}
    (hn : n ∈ oddBM_terminal k Q) (hmn : m ≠ n) :
    oddBM_downward_kernel k Q n m = 0 := by
  have hn' : n ∈ restrict_to_primes (omega_layer k) Q := by
    simpa [oddBM_terminal] using hn
  simp [oddBM_downward_kernel, hn', hmn]

lemma oddBM_downward_kernel_outside {k n m : ℕ} {Q : Set ℕ}
    (hterm : n ∉ oddBM_terminal k Q) (hstate : n ∉ oddBM_state (k + 1) Q) :
    oddBM_downward_kernel k Q n m = 0 := by
  have hterm' : n ∉ restrict_to_primes (omega_layer k) Q := by
    simpa [oddBM_terminal] using hterm
  have hstate' : n ∉ restrict_to_primes (omega_ge_layer (k + 1)) Q := by
    simpa [oddBM_state] using hstate
  simp [oddBM_downward_kernel, hterm', hstate']

lemma oddBM_downward_kernel_no_allowed_step {k n m : ℕ} {Q : Set ℕ}
    (hterm : n ∉ oddBM_terminal k Q) (hstate : n ∈ oddBM_state (k + 1) Q)
    (hno : ∀ p : ℕ, p ∈ n.factorization.support -> p ∈ Q -> m ≠ n / p) :
    oddBM_downward_kernel k Q n m = 0 := by
  classical
  have hterm' : n ∉ restrict_to_primes (omega_layer k) Q := by
    simpa [oddBM_terminal] using hterm
  have hstate' : n ∈ restrict_to_primes (omega_ge_layer (k + 1)) Q := by
    simpa [oddBM_state] using hstate
  have hsum :
      (∑ p ∈ n.factorization.support,
        if p ∈ Q ∧ m = n / p then
          (n.factorization p : ℝ) * oddBM_beta p * Real.log (p : ℝ) / oddBM_lambda Q n
        else 0) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro p hp
    by_cases hpQ : p ∈ Q
    · have hneq : ¬ m = n / p := fun hm => hno p hp hpQ hm
      simp [hpQ, hneq]
    · simp [hpQ]
  simp only [oddBM_downward_kernel, hterm', hstate', ite_false, ite_true]
  convert hsum using 1

lemma oddBM_downward_kernel_support {k n m : ℕ} {Q : Set ℕ}
    (hker : oddBM_downward_kernel k Q n m ≠ 0) :
    (n ∈ oddBM_terminal k Q ∧ m = n) ∨
      (n ∉ oddBM_terminal k Q ∧ n ∈ oddBM_state (k + 1) Q ∧
        ∃ p : ℕ, p ∈ n.factorization.support ∧ p ∈ Q ∧ m = n / p) := by
  classical
  by_cases hterm : n ∈ oddBM_terminal k Q
  · by_cases hmn : m = n
    · exact Or.inl ⟨hterm, hmn⟩
    · exact False.elim (hker (oddBM_downward_kernel_terminal_ne hterm hmn))
  · by_cases hstate : n ∈ oddBM_state (k + 1) Q
    · by_cases hstep :
        ∃ p : ℕ, p ∈ n.factorization.support ∧ p ∈ Q ∧ m = n / p
      · exact Or.inr ⟨hterm, hstate, hstep⟩
      · have hzero : oddBM_downward_kernel k Q n m = 0 := by
          apply oddBM_downward_kernel_no_allowed_step hterm hstate
          intro p hp hpQ hm
          exact hstep ⟨p, hp, hpQ, hm⟩
        exact False.elim (hker hzero)
    · exact False.elim (hker (oddBM_downward_kernel_outside hterm hstate))

lemma oddBM_downward_kernel_support_of_nonterminal {k n m : ℕ} {Q : Set ℕ}
    (hterm : n ∉ oddBM_terminal k Q)
    (hker : oddBM_downward_kernel k Q n m ≠ 0) :
    n ∈ oddBM_state (k + 1) Q ∧
      ∃ p : ℕ, p ∈ n.factorization.support ∧ p ∈ Q ∧ m = n / p := by
  rcases oddBM_downward_kernel_support hker with hterminal | hstep
  · exact False.elim (hterm hterminal.1)
  · exact ⟨hstep.2.1, hstep.2.2⟩

lemma oddBM_downward_kernel_nonneg {k n m : ℕ} {Q : Set ℕ}
    (hQ : IsSetOfOddPrimes Q) :
    0 ≤ oddBM_downward_kernel k Q n m := by
  classical
  rw [oddBM_downward_kernel]
  by_cases hterm : n ∈ restrict_to_primes (omega_layer k) Q
  · rw [if_pos hterm]
    by_cases hmn : m = n
    · simp [hmn]
    · simp [hmn]
  · rw [if_neg hterm]
    by_cases hstate : n ∈ restrict_to_primes (omega_ge_layer (k + 1)) Q
    · rw [if_pos hstate]
      refine Finset.sum_nonneg ?_
      intro p hp
      by_cases hcond : p ∈ Q ∧ m = n / p
      · have hpQ : p ∈ Q := hcond.1
        have hfac_nonneg : 0 ≤ (n.factorization p : ℝ) := by
          exact_mod_cast Nat.zero_le (n.factorization p)
        have hbeta_nonneg : 0 ≤ oddBM_beta p :=
          le_of_lt (oddBM_beta_pos_of_mem hQ hpQ)
        have hp_one_real : (1 : ℝ) < (p : ℝ) := by
          exact_mod_cast (hQ.one_lt hpQ)
        have hlog_nonneg : 0 ≤ Real.log (p : ℝ) :=
          le_of_lt (Real.log_pos hp_one_real)
        have hnum_nonneg :
            0 ≤ (n.factorization p : ℝ) * oddBM_beta p * Real.log (p : ℝ) :=
          mul_nonneg (mul_nonneg hfac_nonneg hbeta_nonneg) hlog_nonneg
        simpa [hcond] using div_nonneg hnum_nonneg (oddBM_lambda_nonneg hQ n)
      · simp [hcond]
    · simp [hstate]

lemma oddBM_downward_kernel_eq_zero_of_not_divisor {k n m : ℕ} {Q : Set ℕ}
    (hQ : IsSetOfOddPrimes Q) (hm : m ∉ n.divisors) :
    oddBM_downward_kernel k Q n m = 0 := by
  classical
  by_cases hterm : n ∈ oddBM_terminal k Q
  · have hn_ne_zero : n ≠ 0 :=
      Nat.ne_of_gt (oddBM_terminal_positive_of_odd_primes hQ hterm)
    by_cases hmn : m = n
    · have hn_div : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hn_ne_zero⟩
      exact False.elim (hm (by simpa [hmn] using hn_div))
    · exact oddBM_downward_kernel_terminal_ne hterm hmn
  · by_cases hstate : n ∈ oddBM_state (k + 1) Q
    · apply oddBM_downward_kernel_no_allowed_step hterm hstate
      intro p hp _hpQ hmp
      have hn_ne_zero : n ≠ 0 :=
        Nat.ne_of_gt (oddBM_state_positive_of_odd_primes hQ hstate)
      have hp_mem_primeFactors : p ∈ n.primeFactors := by
        simpa using hp
      have hp_dvd : p ∣ n := (Nat.mem_primeFactors.mp hp_mem_primeFactors).2.1
      have hdiv_mem : n / p ∈ n.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hp_dvd, hn_ne_zero⟩
      exact hm (by simpa [hmp] using hdiv_mem)
    · exact oddBM_downward_kernel_outside hterm hstate

lemma oddBM_downward_kernel_support_divisor {k n m : ℕ} {Q : Set ℕ}
    (hQ : IsSetOfOddPrimes Q) (hker : oddBM_downward_kernel k Q n m ≠ 0) :
    m ∈ n.divisors := by
  by_contra hm
  exact hker (oddBM_downward_kernel_eq_zero_of_not_divisor hQ hm)

lemma oddBM_downward_kernel_support_dvd {k n m : ℕ} {Q : Set ℕ}
    (hQ : IsSetOfOddPrimes Q) (hker : oddBM_downward_kernel k Q n m ≠ 0) :
    m ∣ n :=
  (Nat.mem_divisors.mp (oddBM_downward_kernel_support_divisor hQ hker)).1

lemma oddBM_downward_kernel_support_lt_of_nonterminal {k n m : ℕ} {Q : Set ℕ}
    (hQ : IsSetOfOddPrimes Q) (hterm : n ∉ oddBM_terminal k Q)
    (hker : oddBM_downward_kernel k Q n m ≠ 0) :
    m < n := by
  rcases oddBM_downward_kernel_support_of_nonterminal hterm hker with
    ⟨hstate, p, _hp, hpQ, rfl⟩
  exact Nat.div_lt_self
    (oddBM_state_positive_of_odd_primes hQ hstate)
    (hQ.one_lt hpQ)

lemma oddBM_div_prime_mem_divisors {n p : ℕ} (hn : n ≠ 0)
    (hp : p ∈ n.factorization.support) :
    n / p ∈ n.divisors := by
  have hp_mem_primeFactors : p ∈ n.primeFactors := by
    simpa using hp
  have hp_dvd : p ∣ n := (Nat.mem_primeFactors.mp hp_mem_primeFactors).2.1
  exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hp_dvd, hn⟩

lemma oddBM_downward_kernel_nonterminal_row_sum {k n : ℕ} {Q : Set ℕ}
    (hQ : IsSetOfOddPrimes Q)
    (hterm : n ∉ oddBM_terminal k Q) (hstate : n ∈ oddBM_state (k + 1) Q) :
    (∑ m ∈ n.divisors, oddBM_downward_kernel k Q n m) = 1 := by
  classical
  have hterm' : n ∉ restrict_to_primes (omega_layer k) Q := by
    simpa [oddBM_terminal] using hterm
  have hstate' : n ∈ restrict_to_primes (omega_ge_layer (k + 1)) Q := by
    simpa [oddBM_state] using hstate
  have hn_pos : 0 < n := restrict_to_primes_positive_of_odd_primes hQ hstate'
  have hn_ne : n ≠ 0 := Nat.ne_of_gt hn_pos
  have hlambda : oddBM_lambda Q n ≠ 0 :=
    oddBM_lambda_ne_zero_of_mem_oddBM_state_succ hQ hstate
  
  have hexpand : ∀ m ∈ n.divisors,
      oddBM_downward_kernel k Q n m =
        ∑ p ∈ n.factorization.support,
          if p ∈ Q ∧ m = n / p then
            (n.factorization p : ℝ) * oddBM_beta p * Real.log (p : ℝ)
              / oddBM_lambda Q n
          else 0 := by
    intro m _
    rw [oddBM_downward_kernel, if_neg hterm', if_pos hstate']
  
  
  have hcollapse : ∀ p ∈ n.factorization.support,
      (∑ m ∈ n.divisors,
        if p ∈ Q ∧ m = n / p then
          (n.factorization p : ℝ) * oddBM_beta p * Real.log (p : ℝ)
            / oddBM_lambda Q n
        else 0) =
      (if p ∈ Q then
        (n.factorization p : ℝ) * oddBM_beta p * Real.log (p : ℝ)
      else 0) / oddBM_lambda Q n := by
    intro p hp
    by_cases hpQ : p ∈ Q
    · have hdiv : n / p ∈ n.divisors := oddBM_div_prime_mem_divisors hn_ne hp
      have hsingle :
          (∑ m ∈ n.divisors,
            if p ∈ Q ∧ m = n / p then
              (n.factorization p : ℝ) * oddBM_beta p * Real.log (p : ℝ)
                / oddBM_lambda Q n
            else 0) =
          (if p ∈ Q ∧ (n / p) = n / p then
              (n.factorization p : ℝ) * oddBM_beta p * Real.log (p : ℝ)
                / oddBM_lambda Q n
            else 0) := by
        refine Finset.sum_eq_single_of_mem (n / p) hdiv ?_
        intro m _ hm
        have hcond : ¬ (p ∈ Q ∧ m = n / p) := fun h => hm h.2
        simp [hcond]
      rw [hsingle]
      simp [hpQ]
    · refine (Finset.sum_eq_zero ?_).trans ?_
      · intro m _
        have hcond : ¬ (p ∈ Q ∧ m = n / p) := fun h => hpQ h.1
        simp [hcond]
      · simp [hpQ]
  calc
    (∑ m ∈ n.divisors, oddBM_downward_kernel k Q n m)
        = ∑ m ∈ n.divisors,
            ∑ p ∈ n.factorization.support,
              if p ∈ Q ∧ m = n / p then
                (n.factorization p : ℝ) * oddBM_beta p * Real.log (p : ℝ)
                  / oddBM_lambda Q n
              else 0 :=
          Finset.sum_congr rfl hexpand
    _ = ∑ p ∈ n.factorization.support,
            ∑ m ∈ n.divisors,
              if p ∈ Q ∧ m = n / p then
                (n.factorization p : ℝ) * oddBM_beta p * Real.log (p : ℝ)
                  / oddBM_lambda Q n
              else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ p ∈ n.factorization.support,
            (if p ∈ Q then
              (n.factorization p : ℝ) * oddBM_beta p * Real.log (p : ℝ)
            else 0) / oddBM_lambda Q n :=
          Finset.sum_congr rfl hcollapse
    _ = 1 := oddBM_lambda_normalized_sum hlambda

lemma oddBM_strict_parent_eq_mul_prime {k m n : ℕ} {Q : Set ℕ}
    (hmn : m < n) (hker : oddBM_downward_kernel k Q n m ≠ 0) :
    ∃ p ∈ Q, n = m * p := by
  rcases oddBM_downward_kernel_support hker with hterm | hstep
  · exact False.elim (Nat.ne_of_lt hmn hterm.2)
  · rcases hstep.2.2 with ⟨p, hp, hpQ, hmp⟩
    have hpdiv : p ∣ n := by
      have : p ∈ n.primeFactors := by simpa using hp
      exact (Nat.mem_primeFactors.mp this).2.1
    refine ⟨p, hpQ, ?_⟩
    calc
      n = n / p * p := (Nat.div_mul_cancel hpdiv).symm
      _ = m * p := by rw [hmp]

lemma oddBM_downward_kernel_support_source_state {k n m : ℕ} {Q : Set ℕ}
    (hQ : IsSetOfOddPrimes Q) (hterm : n ∉ oddBM_terminal k Q)
    (hker : oddBM_downward_kernel k Q n m ≠ 0) :
    m ∈ oddBM_state k Q := by
  rcases oddBM_downward_kernel_support_of_nonterminal hterm hker with
    ⟨hn, p, hp, hpQ, rfl⟩
  have hp' : Nat.Prime p := hQ.prime hpQ
  have hpdiv : p ∣ n :=
    (Nat.mem_primeFactors.mp (by simpa using hp)).2.1
  have hm := oddBM_state_div_mem_restrict_to_primes_univ hn hpdiv
  have hmpos := restrict_to_primes_positive_of_odd_primes hQ hm
  refine ⟨?_, hm.2⟩
  have hcard := hn.1
  change k + 1 ≤ ArithmeticFunction.cardFactors n at hcard
  change k ≤ ArithmeticFunction.cardFactors (n / p)
  rw [← Nat.div_mul_cancel hpdiv,
    ArithmeticFunction.cardFactors_mul hmpos.ne' hp'.ne_zero] at hcard
  simpa [hp'] using hcard

noncomputable def oddBM_upward_kernel (k : ℕ) (Q : Set ℕ) :
    Option ℕ → Option ℕ → ℝ := by
  classical
  exact fun a b => match a, b with
    | some m, some n =>
        if m ∈ oddBM_state k Q ∧ n ∈ oddBM_state (k + 1) Q ∧ m < n then
          erdos_weight n * oddBM_downward_kernel k Q n m / erdos_weight m
        else 0
    | _, _ => 0

lemma oddBM_upward_kernel_nonneg {k : ℕ} {Q : Set ℕ}
    (hk : 1 ≤ k) (hQ : IsSetOfOddPrimes Q) :
    ∀ a b, 0 ≤ oddBM_upward_kernel k Q a b := by
  classical
  intro a b
  rcases a with _ | m <;> rcases b with _ | n
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · simp only [oddBM_upward_kernel]
    split_ifs with h
    · have hm1 := oddBM_state_one_lt hk hQ h.1
      exact div_nonneg
        (mul_nonneg (by rw [erdos_weight]; positivity)
          (oddBM_downward_kernel_nonneg hQ))
        (by rw [erdos_weight]; positivity)
    · exact le_rfl

lemma oddBM_upward_kernel_finite_row {k : ℕ} {Q : Set ℕ}
    (hk : 1 ≤ k) (hQ : IsSetOfOddPrimes Q) :
    ∀ m, 1 ≤ m → ∀ s : Finset ℕ,
      (∑ n ∈ s, if 1 ≤ n then
        oddBM_upward_kernel k Q (some m) (some n) else 0) ≤ 1 := by
  intro m hm s
  classical
  by_cases hmstate : m ∈ oddBM_state k Q
  · have hmpos := oddBM_state_positive_of_odd_primes hQ hmstate
    have hm1 := oddBM_state_one_lt hk hQ hmstate
    have hwpos : 0 < erdos_weight m := by
      rw [erdos_weight]
      exact one_div_pos.mpr (mul_pos (by exact_mod_cast hmpos)
        (Real.log_pos (by exact_mod_cast hm1)))
    let T := s.filter fun n => m < n ∧ oddBM_downward_kernel k Q n m ≠ 0
    let g : ℕ → ℝ := fun p => Q.indicator (fun p =>
      erdos_weight (m * p) * oddBM_downward_kernel k Q (m * p) m) p
    calc
      (∑ n ∈ s, if 1 ≤ n then
          oddBM_upward_kernel k Q (some m) (some n) else 0) =
          ∑ n ∈ T, oddBM_upward_kernel k Q (some m) (some n) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n hn
        by_cases hlt : m < n
        · by_cases hker : oddBM_downward_kernel k Q n m = 0
          · simp [hlt, hker, oddBM_upward_kernel, hmstate]
          · have hnstate : n ∈ oddBM_state (k + 1) Q := by
              rcases oddBM_downward_kernel_support hker with hterm | hstep
              · exact False.elim (Nat.ne_of_lt hlt hterm.2)
              · exact hstep.2.1
            simp [hlt, hker, oddBM_upward_kernel, hmstate, hnstate,
              hm.trans hlt.le]
        · simp [hlt, oddBM_upward_kernel, hmstate]
      _ = ∑ n ∈ T, g (n / m) / erdos_weight m := by
        apply Finset.sum_congr rfl
        intro n hn
        have hn' := (Finset.mem_filter.mp hn).2
        rcases oddBM_strict_parent_eq_mul_prime hn'.1 hn'.2 with ⟨p, hpQ, rfl⟩
        have hdiv : m * p / m = p := Nat.mul_div_cancel_left p hmpos
        have hlt : m < m * p := hn'.1
        have hstate := oddBM_mul_prime_mem_state_succ hQ hmstate hpQ
        simp [oddBM_upward_kernel, hmstate, hstate, hlt, g, hpQ, hdiv]
      _ = (∑ p ∈ T.image (fun n => n / m), g p) / erdos_weight m := by
        rw [← Finset.sum_div, Finset.sum_image]
        intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have hadvd := oddBM_downward_kernel_support_dvd hQ ha'.2
        have hbdvd := oddBM_downward_kernel_support_dvd hQ hb'.2
        calc
          a = m * (a / m) := (Nat.mul_div_cancel' hadvd).symm
          _ = m * (b / m) := congrArg (fun q => m * q) hab
          _ = b := Nat.mul_div_cancel' hbdvd
      _ ≤ erdos_weight m / erdos_weight m := by
        exact div_le_div_of_nonneg_right
          (oddBM_weighted_prime_parents_le hk hQ hmstate
            (T.image fun n => n / m)) hwpos.le
      _ = 1 := div_self hwpos.ne'
  · simp [oddBM_upward_kernel, hmstate]

noncomputable def oddBM_hittingWeight (k : ℕ) (Q : Set ℕ) (n : ℕ) : ℝ :=
  (oddBM_state k Q).indicator erdos_weight n

lemma oddBM_hittingWeight_nonneg {k : ℕ} {Q : Set ℕ}
    (hk : 1 ≤ k) (hQ : IsSetOfOddPrimes Q) (n : ℕ) :
    0 ≤ oddBM_hittingWeight k Q n := by
  classical
  rw [oddBM_hittingWeight]
  by_cases hn : n ∈ oddBM_state k Q
  · rw [Set.indicator_of_mem hn, erdos_weight]
    have hnpos := oddBM_state_positive_of_odd_primes hQ hn
    have hn1 := oddBM_state_one_lt hk hQ hn
    positivity
  · rw [Set.indicator_of_notMem hn]

lemma oddBM_hittingWeight_recurrence {k : ℕ} {Q : Set ℕ}
    (hk : 1 ≤ k) (hQ : IsSetOfOddPrimes Q) : ∀ n, 1 ≤ n →
    oddBM_hittingWeight k Q n =
      (oddBM_terminal k Q).indicator (oddBM_hittingWeight k Q) n +
        ∑' q : ℕ, if 1 < q ∧ q ∣ n ∧ 1 ≤ n / q then
          oddBM_hittingWeight k Q (n / q) *
            oddBM_upward_kernel k Q (some (n / q)) (some n)
        else 0 := by
  intro n hn
  classical
  by_cases hnstate : n ∈ oddBM_state k Q
  · by_cases hterm : n ∈ oddBM_terminal k Q
    · have hnnext : n ∉ oddBM_state (k + 1) Q := by
        intro h
        have hge := h.1
        have heq := hterm.1
        change k + 1 ≤ ArithmeticFunction.cardFactors n at hge
        change ArithmeticFunction.cardFactors n = k at heq
        omega
      have hzero : ∀ q : ℕ, (if 1 < q ∧ q ∣ n ∧ 1 ≤ n / q then
          oddBM_hittingWeight k Q (n / q) *
            oddBM_upward_kernel k Q (some (n / q)) (some n)
        else 0) = 0 := by
        intro q
        split_ifs
        · simp [oddBM_upward_kernel, hnnext]
        · rfl
      rw [tsum_congr hzero, tsum_zero, add_zero,
        Set.indicator_of_mem hterm]
    · have hnnext : n ∈ oddBM_state (k + 1) Q := by
        refine ⟨?_, hnstate.2⟩
        change k + 1 ≤ ArithmeticFunction.cardFactors n
        have hge := hnstate.1
        change k ≤ ArithmeticFunction.cardFactors n at hge
        have hne : ArithmeticFunction.cardFactors n ≠ k := fun h =>
          hterm ⟨h, hnstate.2⟩
        omega
      have hnpos := oddBM_state_positive_of_odd_primes hQ hnstate
      have hn0 : n ≠ 0 := hnpos.ne'
      have hdiag : oddBM_downward_kernel k Q n n = 0 := by
        by_contra h
        exact (Nat.lt_irrefl n)
          (oddBM_downward_kernel_support_lt_of_nonterminal hQ hterm h)
      have hfinite : (∑' q : ℕ, if 1 < q ∧ q ∣ n ∧ 1 ≤ n / q then
          oddBM_hittingWeight k Q (n / q) *
            oddBM_upward_kernel k Q (some (n / q)) (some n)
        else 0) = ∑ q ∈ n.divisors, if 1 < q ∧ q ∣ n ∧ 1 ≤ n / q then
          oddBM_hittingWeight k Q (n / q) *
            oddBM_upward_kernel k Q (some (n / q)) (some n)
        else 0 := by
        refine tsum_eq_sum (L := SummationFilter.unconditional ℕ)
          (s := n.divisors) ?_
        intro q hq
        rw [if_neg]
        exact fun h => hq (Nat.mem_divisors.mpr ⟨h.2.1, hn0⟩)
      have hterm_eq : ∀ q ∈ n.divisors,
          (if 1 < q ∧ q ∣ n ∧ 1 ≤ n / q then
            oddBM_hittingWeight k Q (n / q) *
              oddBM_upward_kernel k Q (some (n / q)) (some n)
          else 0) = erdos_weight n * oddBM_downward_kernel k Q n (n / q) := by
        intro q hq
        have hqdvd := (Nat.mem_divisors.mp hq).1
        have hqpos := Nat.pos_of_mem_divisors hq
        by_cases hq1 : q = 1
        · subst q
          simp [hdiag]
        · have hqgt : 1 < q := by omega
          have hdivpos : 0 < n / q := Nat.div_pos
            (Nat.le_of_dvd hnpos hqdvd) hqpos
          rw [if_pos ⟨hqgt, hqdvd, hdivpos⟩]
          by_cases hker : oddBM_downward_kernel k Q n (n / q) = 0
          · simp [hker, oddBM_upward_kernel]
          · have hmstate := oddBM_downward_kernel_support_source_state hQ hterm hker
            have hlt := oddBM_downward_kernel_support_lt_of_nonterminal hQ hterm hker
            have hwpos : 0 < erdos_weight (n / q) := by
              rw [erdos_weight]
              have hm1 := oddBM_state_one_lt hk hQ hmstate
              exact one_div_pos.mpr (mul_pos (by exact_mod_cast hdivpos)
                (Real.log_pos (by exact_mod_cast hm1)))
            rw [oddBM_hittingWeight, Set.indicator_of_mem hmstate,
              oddBM_upward_kernel, if_pos ⟨hmstate, hnnext, hlt⟩]
            field_simp [hwpos.ne']
      rw [Set.indicator_of_notMem hterm, zero_add, hfinite,
        Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum,
        Nat.sum_div_divisors n (oddBM_downward_kernel k Q n),
        oddBM_downward_kernel_nonterminal_row_sum hQ hterm hnnext, mul_one,
        oddBM_hittingWeight, Set.indicator_of_mem hnstate]
  · have hterm : n ∉ oddBM_terminal k Q := fun h =>
      hnstate (oddBM_terminal_subset_state k Q h)
    have hnnext : n ∉ oddBM_state (k + 1) Q := fun h =>
      hnstate (oddBM_state_antitone (Nat.le_succ k) Q h)
    have hzero : ∀ q : ℕ, (if 1 < q ∧ q ∣ n ∧ 1 ≤ n / q then
        oddBM_hittingWeight k Q (n / q) *
          oddBM_upward_kernel k Q (some (n / q)) (some n)
      else 0) = 0 := by
      intro q
      split_ifs
      · simp [oddBM_upward_kernel, hnnext]
      · rfl
    rw [oddBM_hittingWeight, Set.indicator_of_notMem hnstate,
      Set.indicator_of_notMem hterm, zero_add, tsum_congr hzero, tsum_zero]

abbrev IsLeastPrimeFactor (p n : ℕ) : Prop :=
  n ≠ 0 ∧ Nat.Prime p ∧ p ∣ n ∧ ∀ q : ℕ, Nat.Prime q -> q ∣ n -> p ≤ q

lemma IsLeastPrimeFactor.ne_zero {p n : ℕ} (h : IsLeastPrimeFactor p n) :
    n ≠ 0 :=
  h.1

lemma IsLeastPrimeFactor.prime {p n : ℕ} (h : IsLeastPrimeFactor p n) :
    Nat.Prime p :=
  h.2.1

lemma IsLeastPrimeFactor.dvd {p n : ℕ} (h : IsLeastPrimeFactor p n) :
    p ∣ n :=
  h.2.2.1

lemma IsLeastPrimeFactor.ne_one {p n : ℕ} (h : IsLeastPrimeFactor p n) :
    n ≠ 1 := by
  intro hn
  have hp_dvd_one : p ∣ 1 := by
    simpa [hn] using IsLeastPrimeFactor.dvd h
  have hp_le_one : p ≤ 1 := Nat.le_of_dvd (by norm_num : 0 < (1 : ℕ)) hp_dvd_one
  have hp_two : 2 ≤ p := (IsLeastPrimeFactor.prime h).two_le
  omega

lemma IsLeastPrimeFactor.one_lt {p n : ℕ} (h : IsLeastPrimeFactor p n) :
    1 < n := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (IsLeastPrimeFactor.ne_zero h)
  have hne_one : n ≠ 1 := IsLeastPrimeFactor.ne_one h
  omega

abbrev erdos_strong (p : ℕ) : Prop :=
  Nat.Prime p ∧
    ∀ A : Set ℕ, primitive_set A ->
      (∀ n : ℕ, n ∈ A -> IsLeastPrimeFactor p n) ->
        Summable (fun n : ℕ => A.indicator erdos_weight n) ∧
          erdos_sum A ≤ erdos_weight p

lemma erdos_strong.prime {p : ℕ} (hp : erdos_strong p) :
    Nat.Prime p :=
  hp.1

lemma erdos_strong.bound {p : ℕ} (hp : erdos_strong p) {A : Set ℕ}
    (hA : primitive_set A) (hlpf : ∀ n : ℕ, n ∈ A -> IsLeastPrimeFactor p n) :
    Summable (fun n : ℕ => A.indicator erdos_weight n) ∧
      erdos_sum A ≤ erdos_weight p :=
  hp.2 A hA hlpf

abbrev IsXRough (x : ℝ) (n : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p -> p ∣ n -> x ≤ (p : ℝ)

lemma IsXRough.mono_left {x y : ℝ} {n : ℕ} (hxy : x ≤ y)
    (hn : IsXRough y n) :
    IsXRough x n := by
  intro p hp hpn
  exact le_trans hxy (hn p hp hpn)

abbrev IsSmallPrimePower (x : ℝ) (q : ℕ) : Prop :=
  ∃ p j : ℕ, Nat.Prime p ∧ 1 ≤ j ∧ (p : ℝ) ≤ x ∧ q = p ^ j

lemma IsSmallPrimePower.mono_left {x y : ℝ} {q : ℕ} (hxy : x ≤ y)
    (hq : IsSmallPrimePower x q) :
    IsSmallPrimePower y q := by
  rcases hq with ⟨p, j, hp, hj, hpx, hqeq⟩
  exact ⟨p, j, hp, hj, hpx.trans hxy, hqeq⟩

lemma IsSmallPrimePower.one_lt {x : ℝ} {q : ℕ} (hq : IsSmallPrimePower x q) :
    1 < q := by
  rcases hq with ⟨p, j, hp, hj, _hpx, rfl⟩
  have hj_pos : 0 < j := lt_of_lt_of_le Nat.zero_lt_one hj
  exact Nat.one_lt_pow (Nat.ne_of_gt hj_pos) hp.one_lt

lemma IsSmallPrimePower.pos {x : ℝ} {q : ℕ} (hq : IsSmallPrimePower x q) :
    0 < q :=
  Nat.lt_trans Nat.zero_lt_one (IsSmallPrimePower.one_lt hq)

lemma IsSmallPrimePower.ne_zero {x : ℝ} {q : ℕ} (hq : IsSmallPrimePower x q) :
    q ≠ 0 :=
  Nat.ne_of_gt (IsSmallPrimePower.pos hq)

lemma IsSmallPrimePower.ne_one {x : ℝ} {q : ℕ} (hq : IsSmallPrimePower x q) :
    q ≠ 1 :=
  Nat.ne_of_gt (IsSmallPrimePower.one_lt hq)

structure GenAdjPkg (U : Option ℕ → Option ℕ → ℝ) (lo : ℕ) : Prop where
  nonneg : ∀ a b : Option ℕ, 0 ≤ U a b
  finite_row : ∀ n : ℕ, lo ≤ n → ∀ s : Finset ℕ,
    (∑ m ∈ s, if lo ≤ m then U (some n) (some m) else 0) ≤ 1

structure GenHitting (U : Option ℕ → Option ℕ → ℝ) (h w : ℕ → ℝ)
    (L : Set ℕ) (lo : ℕ) : Prop where
  nonneg : ∀ n : ℕ, 0 ≤ h n
  recurrence : ∀ n : ℕ, lo ≤ n ->
    h n =
      L.indicator h n +
        (∑' q : ℕ,
          if 1 < q ∧ q ∣ n ∧ lo ≤ n / q then
            h (n / q) * U (some (n / q)) (some n)
          else 0)
  equals_w : ∀ n : ℕ, h n = w n
  small_zero : ∀ n : ℕ, ¬ lo ≤ n -> h n = 0
  L_summable : Summable (fun n : ℕ => L.indicator h n)

set_option maxHeartbeats 1600000 in

lemma gen_adjoint_antichain_bound {U : Option ℕ → Option ℕ → ℝ}
    {h w : ℕ → ℝ} {L : Set ℕ} {lo : ℕ} (hlo : 1 ≤ lo)
    (hU : GenAdjPkg U lo) (hh : GenHitting U h w L lo) :
    ∀ A : Set ℕ, primitive_set A ->
      (∀ s : Finset ℕ,
        (∑ n ∈ s, A.indicator h n) ≤
          ∑' n : ℕ, L.indicator h n) ∧
      Summable (fun n : ℕ => A.indicator h n) ∧
        (∑' n : ℕ, A.indicator h n) ≤
          ∑' n : ℕ, L.indicator h n := by
  classical
  have hfinite : ∀ A : Set ℕ, primitive_set A -> ∀ s : Finset ℕ,
      (∑ n ∈ s, A.indicator h n) ≤
        ∑' n : ℕ, L.indicator h n := by
    intro A hA s
    obtain ⟨hU_nonneg, hU_row_fin⟩ := hU
    obtain ⟨hh_nonneg, hh_rec, hh_eq, hh_small, hh_Lsumm⟩ := hh
    let T : Finset ℕ := s.filter (fun n => n ∈ A ∧ lo ≤ n)
    let D : Finset ℕ := T.biUnion (fun a => a.divisors.filter (fun d => lo ≤ d))
    let N : Finset ℕ := D.filter (fun n => n ∉ T)
    have hD_lo : ∀ n : ℕ, n ∈ D -> lo ≤ n := by
      intro n hn
      dsimp [D] at hn
      rcases Finset.mem_biUnion.mp hn with ⟨a, haT, hn⟩
      exact (Finset.mem_filter.mp hn).2
    have hT_subset_D : T ⊆ D := by
      intro n hnT
      have hnT' : n ∈ s ∧ n ∈ A ∧ lo ≤ n := by
        simpa [T] using hnT
      dsimp [D]
      refine Finset.mem_biUnion.mpr ⟨n, hnT, ?_⟩
      have hn_ne : n ≠ 0 := by
        have := hnT'.2.2; omega
      simp [hnT'.2.2, hn_ne]
    have hD_dvd_active : ∀ n : ℕ, n ∈ D -> ∃ a : ℕ, a ∈ T ∧ n ∣ a := by
      intro n hn
      dsimp [D] at hn
      rcases Finset.mem_biUnion.mp hn with ⟨a, haT, hn⟩
      have hn' := Finset.mem_filter.mp hn
      exact ⟨a, haT, (Nat.mem_divisors.mp hn'.1).1⟩
    have hD_pred : ∀ {n p : ℕ}, n ∈ D -> p ∣ n -> lo ≤ p -> p ∈ D := by
      intro n p hnD hpn hp_lo
      rcases hD_dvd_active n hnD with ⟨a, haT, hna⟩
      have hpa : p ∣ a := dvd_trans hpn hna
      have haT' : a ∈ s ∧ a ∈ A ∧ lo ≤ a := by
        simpa [T] using haT
      dsimp [D]
      refine Finset.mem_biUnion.mpr ⟨a, haT, ?_⟩
      have ha_ne : a ≠ 0 := by
        have := haT'.2.2; omega
      simp [hp_lo, Nat.mem_divisors.mpr ⟨hpa, ha_ne⟩]
    have hleft_eq : (∑ n ∈ s, A.indicator h n) = ∑ n ∈ T, h n := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n hn
      by_cases hnA : n ∈ A
      · by_cases hn_lo : lo ≤ n
        · simp [hnA, hn_lo]
        · simp [hnA, hn_lo, hh_small n hn_lo]
      · simp [hnA]
    have hsum_D_split : (∑ n ∈ D, h n) = (∑ n ∈ T, h n) + ∑ n ∈ N, h n := by
      have hfilter_T : D.filter (fun n => n ∈ T) = T := by
        ext n
        by_cases hnT : n ∈ T
        · simp [hnT, hT_subset_D hnT]
        · simp [hnT]
      have hpartition := Finset.sum_filter_add_sum_filter_not
        (s := D) (p := fun n => n ∈ T) (f := fun n => h n)
      rw [hfilter_T] at hpartition
      simpa [N, add_comm] using hpartition.symm
    have hincoming_le_N : ∀ n : ℕ, n ∈ D ->
        (∑' q : ℕ,
          if 1 < q ∧ q ∣ n ∧ lo ≤ n / q then
            h (n / q) * U (some (n / q)) (some n)
          else 0) ≤ ∑ p ∈ N, h p * U (some p) (some n) := by
      intro n hnD
      let f : ℕ → ℝ := fun q =>
        if 1 < q ∧ q ∣ n ∧ lo ≤ n / q then
          h (n / q) * U (some (n / q)) (some n)
        else 0
      let Q : Finset ℕ := n.divisors.filter (fun q => 1 < q ∧ q ∣ n ∧ lo ≤ n / q)
      have hn_ne : n ≠ 0 := by
        have := hD_lo n hnD; omega
      have htsum_eq : (∑' q : ℕ, f q) = ∑ q ∈ n.divisors, f q := by
        exact tsum_eq_sum (s := n.divisors) (fun q hq => by
          dsimp [f]
          by_cases hcond : 1 < q ∧ q ∣ n ∧ lo ≤ n / q
          · exfalso
            exact hq (Nat.mem_divisors.mpr ⟨hcond.2.1, hn_ne⟩)
          · simp [hcond])
      have hsum_filter : (∑ q ∈ n.divisors, f q) =
          ∑ q ∈ Q, h (n / q) * U (some (n / q)) (some n) := by
        dsimp [Q, f]
        exact (Finset.sum_filter (s := n.divisors)
          (p := fun q => 1 < q ∧ q ∣ n ∧ lo ≤ n / q)
          (f := fun q => h (n / q) * U (some (n / q)) (some n))).symm
      have hinj : ∀ q ∈ Q, ∀ r ∈ Q, n / q = n / r -> q = r := by
        intro q hq r hr hqr
        have hq' : 1 < q ∧ q ∣ n ∧ lo ≤ n / q := (Finset.mem_filter.mp hq).2
        have hr' : 1 < r ∧ r ∣ n ∧ lo ≤ n / r := (Finset.mem_filter.mp hr).2
        have hqmul : n / q * q = n := Nat.div_mul_cancel hq'.2.1
        have hrmul : n / r * r = n := Nat.div_mul_cancel hr'.2.1
        have hqpos : 0 < n / q := by
          have := hq'.2.2; omega
        apply Nat.mul_left_cancel hqpos
        calc
          n / q * q = n := hqmul
          _ = n / r * r := hrmul.symm
          _ = n / q * r := by rw [hqr]
      have hsum_image : (∑ q ∈ Q, h (n / q) * U (some (n / q)) (some n)) =
          ∑ p ∈ Q.image (fun q => n / q), h p * U (some p) (some n) := by
        symm
        rw [Finset.sum_image]
        intro q hq r hr hqr
        exact hinj q hq r hr hqr
      have himage_subset : Q.image (fun q => n / q) ⊆ N := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨q, hqQ, rfl⟩
        have hq' : 1 < q ∧ q ∣ n ∧ lo ≤ n / q := (Finset.mem_filter.mp hqQ).2
        have hpred_dvd : n / q ∣ n := ⟨q, (Nat.div_mul_cancel hq'.2.1).symm⟩
        have hpredD : n / q ∈ D := hD_pred hnD hpred_dvd hq'.2.2
        have hpred_not_T : n / q ∉ T := by
          intro hpT
          rcases hD_dvd_active n hnD with ⟨a, haT, hna⟩
          have hpT' : n / q ∈ s ∧ n / q ∈ A ∧ lo ≤ n / q := by
            simpa [T] using hpT
          have haT' : a ∈ s ∧ a ∈ A ∧ lo ≤ a := by
            simpa [T] using haT
          have hp_dvd_a : n / q ∣ a := dvd_trans hpred_dvd hna
          have hpa_eq : n / q = a := hA.eq hpT'.2.1 haT'.2.1 hp_dvd_a
          subst a
          have hpred_lt_n : n / q < n := by
            have hqmul : n / q * q = n := Nat.div_mul_cancel hq'.2.1
            have hpos : 0 < n / q := by
              have := hq'.2.2; omega
            calc
              n / q < n / q * q :=
                (Nat.lt_mul_iff_one_lt_right (a := n / q) (b := q) hpos).mpr hq'.1
              _ = n := hqmul
          have hn_le_pred : n ≤ n / q := Nat.le_of_dvd (by omega) hna
          omega
        simp [N, hpredD, hpred_not_T]
      calc
        (∑' q : ℕ,
          if 1 < q ∧ q ∣ n ∧ lo ≤ n / q then
            h (n / q) * U (some (n / q)) (some n)
          else 0) = ∑' q : ℕ, f q := rfl
        _ = ∑ q ∈ Q, h (n / q) * U (some (n / q)) (some n) := by
          rw [htsum_eq, hsum_filter]
        _ = ∑ p ∈ Q.image (fun q => n / q), h p * U (some p) (some n) := hsum_image
        _ ≤ ∑ p ∈ N, h p * U (some p) (some n) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact himage_subset
          · intro p hpN hpnot
            exact mul_nonneg (hh_nonneg p) (hU_nonneg (some p) (some n))
    have hbalance : (∑ n ∈ D, h n) ≤
        (∑ n ∈ D, L.indicator h n) +
          ∑ p ∈ N, ∑ n ∈ D, h p * U (some p) (some n) := by
      calc
        (∑ n ∈ D, h n) =
            ∑ n ∈ D,
              (L.indicator h n +
                ∑' q : ℕ,
                  if 1 < q ∧ q ∣ n ∧ lo ≤ n / q then
                    h (n / q) * U (some (n / q)) (some n)
                  else 0) := by
              apply Finset.sum_congr rfl
              intro n hnD
              exact hh_rec n (hD_lo n hnD)
        _ ≤ ∑ n ∈ D,
              (L.indicator h n +
                ∑ p ∈ N, h p * U (some p) (some n)) := by
              apply Finset.sum_le_sum
              intro n hnD
              exact add_le_add le_rfl (hincoming_le_N n hnD)
        _ = (∑ n ∈ D, L.indicator h n) +
              ∑ p ∈ N, ∑ n ∈ D, h p * U (some p) (some n) := by
              rw [Finset.sum_add_distrib]
              congr 1
              rw [Finset.sum_comm]
    have hout_le : (∑ p ∈ N, ∑ n ∈ D, h p * U (some p) (some n)) ≤
        ∑ p ∈ N, h p := by
      apply Finset.sum_le_sum
      intro p hpN
      have hpD : p ∈ D := (Finset.mem_filter.mp hpN).1
      have hp_lo : lo ≤ p := hD_lo p hpD
      have hrow : (∑ n ∈ D, U (some p) (some n)) ≤ 1 := by
        have hrow' := hU_row_fin p hp_lo D
        convert hrow' using 1
        apply Finset.sum_congr rfl
        intro n hnD
        simp [hD_lo n hnD]
      calc
        (∑ n ∈ D, h p * U (some p) (some n)) =
            h p * ∑ n ∈ D, U (some p) (some n) := by
              rw [Finset.mul_sum]
        _ ≤ h p * 1 := mul_le_mul_of_nonneg_left hrow (hh_nonneg p)
        _ = h p := by ring
    have hinit_le : (∑ n ∈ D, L.indicator h n) ≤
        ∑' n : ℕ, L.indicator h n := by
      exact hh_Lsumm.sum_le_tsum D (fun n hn => by
        by_cases hnL : n ∈ L
        · rw [Set.indicator_of_mem hnL]
          exact hh_nonneg n
        · rw [Set.indicator_of_notMem hnL])
    have hactive_le_init : (∑ n ∈ T, h n) ≤
        ∑ n ∈ D, L.indicator h n := by
      have hsplit := hsum_D_split
      have hb := hbalance
      have ho := hout_le
      linarith
    rw [hleft_eq]
    exact le_trans hactive_le_init hinit_le
  intro A hA
  have hnonneg : ∀ n : ℕ, 0 ≤ A.indicator h n := by
    intro n
    by_cases hn : n ∈ A
    · rw [Set.indicator_of_mem hn]
      exact hh.nonneg n
    · rw [Set.indicator_of_notMem hn]
  have hsumm : Summable (fun n : ℕ => A.indicator h n) :=
    summable_of_sum_range_le hnonneg (fun N => hfinite A hA (Finset.range N))
  exact ⟨hfinite A hA, hsumm, hsumm.tsum_le_of_sum_range_le
    (fun N => hfinite A hA (Finset.range N))⟩

lemma oddBM_GenAdjPkg {k : ℕ} {Q : Set ℕ}
    (hk : 1 ≤ k) (hQ : IsSetOfOddPrimes Q) :
    GenAdjPkg (oddBM_upward_kernel k Q) 1 :=
  ⟨oddBM_upward_kernel_nonneg hk hQ,
    oddBM_upward_kernel_finite_row hk hQ⟩

lemma oddBM_GenHitting {k : ℕ} {Q : Set ℕ}
    (hk : 1 ≤ k) (hQ : IsSetOfOddPrimes Q) :
    GenHitting (oddBM_upward_kernel k Q) (oddBM_hittingWeight k Q)
      (oddBM_hittingWeight k Q) (oddBM_terminal k Q) 1 := by
  refine ⟨oddBM_hittingWeight_nonneg hk hQ,
    oddBM_hittingWeight_recurrence hk hQ, fun _ => rfl, ?_, ?_⟩
  · intro n hn
    have hn0 : n = 0 := by omega
    subst n
    rw [oddBM_hittingWeight, Set.indicator_of_notMem]
    intro h
    exact (oddBM_state_positive_of_odd_primes hQ h).ne' rfl
  · have hsumm := (oddBM_terminal_erdos_bound k hQ).1
    convert hsumm using 1
    funext n
    by_cases hn : n ∈ oddBM_terminal k Q
    · rw [Set.indicator_of_mem hn, Set.indicator_of_mem hn,
        oddBM_hittingWeight, Set.indicator_of_mem
          (oddBM_terminal_subset_state k Q hn)]
    · simp [Set.indicator_of_notMem hn]

theorem odd_banks_martin_restricted {k : ℕ} {Q A : Set ℕ}
    (hk : 1 ≤ k) (hQ : IsSetOfOddPrimes Q) (hA : primitive_set A)
    (hAQ : A ⊆ oddBM_state k Q) :
    Summable (fun n : ℕ => A.indicator erdos_weight n) ∧
      erdos_sum A ≤ erdos_sum (oddBM_terminal k Q) := by
  obtain ⟨_, hsumm, hle⟩ := gen_adjoint_antichain_bound le_rfl
    (oddBM_GenAdjPkg hk hQ) (oddBM_GenHitting hk hQ) A hA
  have hAeq : A.indicator (oddBM_hittingWeight k Q) =
      A.indicator erdos_weight := by
    funext n
    by_cases hn : n ∈ A
    · rw [Set.indicator_of_mem hn, Set.indicator_of_mem hn,
        oddBM_hittingWeight, Set.indicator_of_mem (hAQ hn)]
    · simp [Set.indicator_of_notMem hn]
  have hLeq : (oddBM_terminal k Q).indicator (oddBM_hittingWeight k Q) =
      (oddBM_terminal k Q).indicator erdos_weight := by
    funext n
    by_cases hn : n ∈ oddBM_terminal k Q
    · rw [Set.indicator_of_mem hn, Set.indicator_of_mem hn,
        oddBM_hittingWeight, Set.indicator_of_mem
          (oddBM_terminal_subset_state k Q hn)]
    · simp [Set.indicator_of_notMem hn]
  rw [hAeq] at hsumm hle
  rw [hLeq] at hle
  exact ⟨hsumm, hle⟩

theorem odd_banks_martin {k : ℕ} {Q A : Set ℕ}
    (hk : 1 ≤ k) (hQ : IsSetOfOddPrimes Q) (hA : primitive_set A)
    (hAk : A ⊆ omega_ge_layer k) :
    Summable (fun n : ℕ => (restrict_to_primes A Q).indicator erdos_weight n) ∧
      erdos_sum (restrict_to_primes A Q) ≤ erdos_sum (oddBM_terminal k Q) := by
  apply odd_banks_martin_restricted hk hQ (restrict_to_primes_primitive hA)
  intro n hn
  exact ⟨restrict_to_primes_subset_omega_ge hAk hn, hn.2⟩

theorem theorem_odd_banks_martin {k : ℕ} {Q A : Set ℕ}
    (hk : 1 ≤ k) (hQ : IsSetOfOddPrimes Q) (hA : primitive_set A)
    (hAk : A ⊆ omega_ge_layer k) :
    erdos_sum (restrict_to_primes A Q) ≤ erdos_sum (oddBM_terminal k Q) :=
  (odd_banks_martin hk hQ hA hAk).2




open scoped ArithmeticFunction BigOperators



open scoped Classical
open List
def intsP (A : Set ℕ) := ∀ a ∈ A, 1 < a
def primA (A : Set ℕ) := intsP A ∧ ∀ a ∈ A, ∀ b ∈ A, a ∣ b → a = b
def lmul (a n : ℕ) : Prop := 1 < a ∧ 1 < n ∧ a.primeFactorsList <+: n.primeFactorsList
def lexP (A : Set ℕ) := intsP A ∧ ∀ a ∈ A, ∀ b ∈ A, lmul a b → a = b
def Lset (a : ℕ) := {n | lmul a n}
def Lsub (A : Set ℕ) (a : ℕ) := A ∩ Lset a
def Lcover (A : Set ℕ) := {n | ∃ a ∈ A, lmul a n}
def minP (a p : ℕ) := p.Prime ∧ p ∣ a ∧ ∀ q : ℕ, q.Prime → q ∣ a → p ≤ q
def quotientP (a n : ℕ) :=
  ∃ b : ℕ, 0 < b ∧ a*b = n ∧ ∀ p ∈ a.primeFactorsList, ∀ q ∈ b.primeFactorsList, p ≤ q

lemma lexIffP {a n : ℕ} (ha : 1 < a) (hn : 1 < n) : lmul a n ↔ quotientP a n := by
  constructor
  · rintro ⟨_,_,b,hb⟩
    have h : a*b.prod = n := by
      conv_lhs => lhs; rw [← Nat.prod_primeFactorsList (by omega : a ≠ 0)]
      rw [←List.prod_append,hb,Nat.prod_primeFactorsList (by omega)]
    have nz : b.prod ≠ 0 := by intro he; rw [he,mul_zero] at h; omega
    have sr := (Nat.primeFactorsList_sorted n).pairwise
    rw [←hb] at sr
    obtain ⟨_,q,p⟩ := pairwise_append.mp sr
    refine ⟨b.prod,Nat.pos_of_ne_zero nz,h,?_⟩
    have pm := Nat.primeFactorsList_unique (n := b.prod) (l := b) rfl
      (fun w hw => Nat.prime_of_mem_primeFactorsList (n := n) (hb ▸ mem_append_right _ hw))
    intro x hx y hy
    exact p x hx y (pm.mem_iff.mpr hy)
  · rintro ⟨b,hb,rfl,le⟩
    refine ⟨ha,hn,b.primeFactorsList,?_⟩
    have pm := Nat.perm_primeFactorsList_mul (by omega : a ≠ 0) hb.ne'
    have s := pairwise_append.mpr ⟨(Nat.primeFactorsList_sorted a).pairwise,
      (Nat.primeFactorsList_sorted b).pairwise,le⟩
    exact (List.sublist_of_subperm_of_pairwise pm.symm.subperm s
      (Nat.primeFactorsList_sorted _).pairwise).eq_of_length pm.symm.length_eq

lemma lmulDvd {a b} (h : lmul a b) : a ∣ b := by
  obtain ⟨m,_,eq,_⟩ := (lexIffP h.1 h.2.1).mp h
  exact ⟨m,eq.symm⟩
lemma reflP {a : ℕ} (h : 1 < a) : lmul a a := ⟨h,h,⟨[],List.append_nil _⟩⟩
lemma transP {a b c} (h : lmul a b) (t : lmul b c) : lmul a c :=
  ⟨h.1,t.2.1,h.2.2.trans t.2.2⟩
lemma antiP {a b} (h : lmul a b) (t : lmul b a) : a = b := Nat.dvd_antisymm (lmulDvd h) (lmulDvd t)
lemma compP {a b n} (h : lmul a n) (k : lmul b n) (le : a.primeFactorsList.length ≤ b.primeFactorsList.length) : lmul a b := by
  refine ⟨h.1,k.1,?_⟩
  obtain ⟨l,e⟩ := k.2.2
  have g := h.2.2
  rw [←e] at g
  exact (List.isPrefix_append_of_length le).mp g

def claim_46 : Prop := ∀ a b, 1 < a → 1 < b → (a ∈ Lset b ↔ Lset a ⊆ Lset b)
theorem prove_claim_46 : claim_46 := by
  intro a b ha hb
  exact ⟨fun h _ hn => transP h hn,fun hs => hs (reflP ha)⟩
def claim_9 : Prop :=
  ∀ a b, 1 < a → 1 < b →
  ((Lset a ∩ Lset b).Nonempty → a ∈ Lset b ∨ b ∈ Lset a) ∧
    (Disjoint (Lset a) (Lset b) ∨ Lset a ⊆ Lset b ∨ Lset b ⊆ Lset a)
theorem prove_claim_9 : claim_9 := by
  intro a b ha hb
  have l : (Lset a ∩ Lset b).Nonempty → a ∈ Lset b ∨ b ∈ Lset a := by
    rintro ⟨n,h,k⟩
    rcases le_total a.primeFactorsList.length b.primeFactorsList.length with u|u
    · exact Or.inr (compP h k u)
    · exact Or.inl (compP k h u)
  refine ⟨l,?_⟩
  by_cases u : (Lset a ∩ Lset b).Nonempty
  · exact Or.inr ((l u).imp (prove_claim_46 a b ha hb).mp (prove_claim_46 b a hb ha).mp)
  · exact Or.inl (Set.disjoint_left.mpr fun _ hx hy => u ⟨_,hx,hy⟩)
def claim_10 : Prop :=
  ∀ A, lexP A → ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Disjoint (Lset a) (Lset b)
theorem prove_claim_10 : claim_10 := by
  intro A h a ha b hb ne
  apply Set.disjoint_left.mpr
  intro n x y
  rcases (prove_claim_9 a b (h.1 _ ha) (h.1 _ hb)).1 ⟨n,x,y⟩ with l|l
  · exact ne (h.2 b hb a ha l).symm
  · exact ne (h.2 a ha b hb l)
def claim_41 : Prop := ∀ A, primA A → lexP A
theorem prove_claim_41 : claim_41 := by
  intro A h
  exact ⟨h.1,fun a ha b hb le => h.2 a ha b hb (lmulDvd le)⟩
def claim_43 : Prop :=
  ∀ d : ℕ → ℕ, 1 < d 0 → StrictMono d → (∀ j, lmul (d j) (d (j+1))) →
    1 < d 0 ∧ StrictMono d ∧ ∀ j, d j ∣ d (j+1)
theorem prove_claim_43 : claim_43 := by
  exact fun _ h m l => ⟨h,m,fun i => lmulDvd (l i)⟩
def claim_31 : Prop := ∀ x : ℝ, 1 ≤ x → primA {n : ℕ | x < n ∧ (n:ℝ) ≤ 2*x}
theorem prove_claim_31 : claim_31 := by
  intro x hx
  constructor
  · rintro a ⟨u,_⟩
    exact_mod_cast (hx.trans_lt u)
  · rintro a ⟨pa,_⟩ b ⟨pb,t⟩ ⟨c,rfl⟩
    have h : c ≤ 1 := by
      by_contra! h
      have two : (2:ℝ) ≤ c := by exact_mod_cast h
      push_cast at t
      nlinarith
    rcases Nat.eq_zero_or_pos c with h'|h'
    · simp [h'] at pb; linarith
    · rw [show c=1 by omega,mul_one]
def claim_32 : Prop := primA {p | Nat.Prime p}
theorem prove_claim_32 : claim_32 := by
  constructor
  · exact fun _ h => Nat.Prime.one_lt h
  · exact fun _ h _ k => (Nat.prime_dvd_prime_iff_eq h k).mp
def claim_33 : Prop := ∀ k : ℕ, 1 ≤ k → primA {n : ℕ | n.primeFactorsList.length = k}
theorem prove_claim_33 : claim_33 := by
  intro k hk
  have pos : intsP {n : ℕ | n.primeFactorsList.length = k} := by
    intro a h
    change a.primeFactorsList.length = k at h
    apply (Nat.primeFactorsList_ne_nil a).mp
    intro t
    simp [t] at h
    omega
  refine ⟨pos,?_⟩
  intro a h b g dv
  have ha := pos a h
  have hb := pos b g
  have s := Nat.primeFactorsList_sublist_of_dvd dv (by omega)
  have e := s.eq_of_length (show a.primeFactorsList.length = b.primeFactorsList.length from Eq.trans h (Eq.symm g))
  have := congrArg List.prod e
  simpa [Nat.prod_primeFactorsList (by omega : a ≠ 0),Nat.prod_primeFactorsList (by omega : b ≠ 0)] using this

def claim_44 : Prop :=
  ∀ a : ℕ, 1 < a → a ∈ Lset a ∧
    (∀ b : ℕ, 1 < b → b*a ∈ Lset a →
     ∀ p, minP b p → ∀ q ∈ a.primeFactorsList, q ≤ p)
theorem prove_claim_44 : claim_44 := by
  intro a ha
  refine ⟨reflP ha,?_⟩
  intro b hb h p hp q hq
  obtain ⟨c,_,e,m⟩ := (lexIffP ha (show 1 < b*a by nlinarith)).mp h
  rw [mul_comm b a] at e
  have eq := Nat.eq_of_mul_eq_mul_left (show 0 < a by omega) e
  subst c
  exact m q hq p ((Nat.mem_primeFactorsList (by omega : b ≠ 0)).mpr ⟨hp.1,hp.2.1⟩)
def claim_45 : Prop :=
  ∀ A, intsP A → ∀ q : ℕ, q.Prime → Lsub A q = {a | a ∈ A ∧ minP a q}
theorem prove_claim_45 : claim_45 := by
  intro A ha q hq
  ext n
  constructor
  · rintro ⟨hn,hl⟩
    have h := ha _ hn
    obtain ⟨b,hb,eq,k⟩ := (lexIffP hq.one_lt h).mp hl
    refine ⟨hn,hq,⟨b,eq.symm⟩,?_⟩
    intro r hr dv
    rw [←eq] at dv
    rcases hr.dvd_mul.mp dv with l|l
    · exact ((Nat.prime_dvd_prime_iff_eq hr hq).mp l).ge
    · exact k q (by simp [Nat.primeFactorsList_prime hq]) r
        ((Nat.mem_primeFactorsList hb.ne').mpr ⟨hr,l⟩)
  · rintro ⟨hn,_,⟨b,rfl⟩,h⟩
    have v := ha _ hn
    refine ⟨hn,(lexIffP hq.one_lt v).mpr ⟨b,?_,rfl,?_⟩⟩
    · exact Nat.pos_of_ne_zero fun z => by simp [z] at v
    · intro i hi r hr
      simp [Nat.primeFactorsList_prime hq] at hi
      subst i
      exact h r (Nat.prime_of_mem_primeFactorsList hr) (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactorsList hr) q)

def claim_59 : Prop :=
  (∀ A, intsP A → (∀ q : ℕ, q.Prime → lexP (Lsub A q)) → lexP A) ∧
  (¬ primA {3,6}) ∧ (∀ q : ℕ, q.Prime → primA (Lsub {3,6} q))
theorem prove_claim_59 : claim_59 := by
  refine ⟨?_,?_,?_⟩
  · intro A hv l
    refine ⟨hv,?_⟩
    intro a ha b hb m
    have u := hv _ ha
    let q := a.minFac
    have pq : q.Prime := Nat.minFac_prime (by omega)
    have a1 : a ∈ Lsub A q := by
      rw [prove_claim_45 A hv q pq]
      exact ⟨ha,pq,Nat.minFac_dvd _,fun r pr d => Nat.minFac_le_of_dvd pr.two_le d⟩
    exact (l q pq).2 a a1 b ⟨hb,transP a1.2 m⟩ m
  · intro h
    exact (by decide : (3:ℕ) ≠ 6) (h.2 3 (by simp) 6 (by simp) (by decide))
  · intro q pq
    have ints : intsP {3,6} := by
      intro a h
      simp at h
      omega
    rw [prove_claim_45 _ ints q pq]
    refine ⟨fun a ha => ints a ha.1,?_⟩
    rintro a ⟨ha,_,da,ma⟩ b ⟨hb,_,db,mb⟩ dv
    have l := pq.two_le
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · rfl
    · have t : q = 3 := (Nat.prime_dvd_prime_iff_eq pq Nat.prime_three).mp da
      have u := mb 2 Nat.prime_two (by decide)
      omega
    · exact (by decide : ¬ (6:ℕ) ∣ 3) dv |>.elim
    · rfl

def perfectP (a : ℕ) := 0 < a ∧ (∑ d ∈ a.properDivisors, d) = a
def claim_34 : Prop := primA {a | perfectP a}
theorem prove_claim_34 : claim_34 := by
  have hp : ∀ a, perfectP a → 1 < a := by
    rintro a ⟨h,g⟩
    by_contra! le
    rw [show a = 1 by omega] at g
    simp at g
  refine ⟨hp,?_⟩
  rintro a ha b hb ⟨k,rfl⟩
  have u := hp a ha
  have v := hp _ hb
  have pos : 0 < k := Nat.pos_of_ne_zero (by intro e; simp [e] at v)
  let S := a.properDivisors.image (fun d => d*k)
  have ss : S ⊆ (a*k).properDivisors := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp hx
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul dv (dvd_refl k),Nat.mul_lt_mul_of_pos_right lt pos⟩
  have se : S = (a*k).properDivisors := by
    apply Nat.eq_properDivisors_of_subset_of_sum_eq_sum ss
    unfold S
    rw [Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right pos h), ← Finset.sum_mul,ha.2,hb.2]
  have one : 1 ∈ S := se.symm ▸ Nat.one_mem_properDivisors_iff_one_lt.mpr v
  obtain ⟨x,_,eq⟩ := Finset.mem_image.mp one
  rw [Nat.eq_one_of_dvd_one (show k ∣ 1 from ⟨x,by rw [←eq,mul_comm]⟩),mul_one]

def restrictedCaseP : Prop :=
  ∀ S, intsP S →
    (∃! A : Set ℕ, A ⊆ S ∧ lexP A ∧ Lcover A = Lcover S) ∧
      (lexP S → ∀ A : Set ℕ, A ⊆ S → lexP A → Lcover A = Lcover S → A = S)
theorem prove_restrictedCaseP : restrictedCaseP := by
  intro S hs
  let A : Set ℕ := {a | a ∈ S ∧ ∀ b ∈ S, lmul b a → b = a}
  have sub : A ⊆ S := fun _ h => h.1
  have l : lexP A := ⟨fun a ha => hs a (sub ha),fun a ha b hb => hb.2 a (sub ha)⟩
  have gen : ∀ n ∈ Lcover S, ∃ a ∈ A, lmul a n := by
    intro n h
    let P := fun b => b ∈ S ∧ lmul b n
    have t : ∃ b, P b := h
    let a := Nat.find t
    have m : P a := Nat.find_spec t
    refine ⟨a,⟨m.1,?_⟩,m.2⟩
    intro b hb h'
    have lo := Nat.find_min' t (show P b from ⟨hb,transP h' m.2⟩)
    exact le_antisymm (Nat.le_of_dvd (Nat.lt_trans Nat.zero_lt_one (hs a m.1)) (lmulDvd h')) lo
  have same : Lcover A = Lcover S := Set.Subset.antisymm
    (by rintro n ⟨a,ha,p⟩; exact ⟨a,sub ha,p⟩) (fun n h => gen n h)
  have uniq : ∀ B : Set ℕ, B ⊆ S → lexP B → Lcover B = Lcover S → B = A := by
    intro B sb lb eq
    have ab : A ⊆ B := by
      intro a ha
      have mm : a ∈ Lcover B := by rw [eq]; exact ⟨a,ha.1,reflP (hs a ha.1)⟩
      obtain ⟨b,hb,le⟩ := mm
      exact ha.2 b (sb hb) le ▸ hb
    apply Set.Subset.antisymm _ ab
    intro b hb
    obtain ⟨a,ha,t⟩ := gen b ⟨b,sb hb,reflP (lb.1 b hb)⟩
    exact lb.2 a (ab ha) b hb t ▸ ha
  exact ⟨⟨A,⟨sub,l,same⟩,fun B h => uniq B h.1 h.2.1 h.2.2⟩,
    fun g B sb lb e => (uniq B sb lb e).trans (uniq S (Set.Subset.refl _) g rfl).symm⟩


open Finset
open scoped Classical
def smallPs (p : ℕ) := (Finset.range p).filter Nat.Prime
noncomputable def invprod (p : ℕ) : ℝ := ∏ q ∈ smallPs p, (1-1/(q:ℝ))
noncomputable def muP (p : ℕ) : ℝ := Real.exp Real.eulerMascheroniConstant * Real.log p * invprod p
def muCells : List (ℕ × ℕ × ℕ × ℕ × ℕ × Bool) :=
  [
   (1, 1, 2, 1235, 1000, false),
   (1, 2, 31, 9660, 10000, true),
   (1, 3, 73, 9766, 10000, false),
   (1, 4, 127, 9902, 10000, false),
   (1, 5, 179, 9909, 10000, false),
   (2, 1, 3, 9784, 10000, false),
   (2, 2, 37, 9831, 10000, false),
   (2, 3, 79, 9809, 10000, false),
   (2, 4, 131, 9887, 10000, false),
   (2, 5, 181, 9874, 10000, false),
   (3, 1, 5, 9555, 10000, false),
   (3, 2, 41, 9836, 10000, false),
   (3, 3, 83, 9795, 10000, false),
   (3, 4, 137, 9902, 10000, false),
   (3, 5, 191, 9921, 10000, false),
   (4, 1, 7, 9242, 10000, true),
   (4, 2, 43, 9720, 10000, false),
   (4, 3, 89, 9829, 10000, false),
   (4, 4, 139, 9858, 10000, false),
   (4, 5, 193, 9889, 10000, false),
   (5, 1, 11, 9762, 10000, false),
   (5, 2, 47, 9718, 10000, true),
   (5, 3, 97, 9906, 10000, false),
   (5, 4, 149, 9925, 10000, false),
   (5, 5, 197, 9876, 10000, false),
   (6, 1, 13, 9492, 10000, false),
   (6, 2, 53, 9808, 10000, false),
   (6, 3, 101, 9890, 10000, false),
   (6, 4, 151, 9885, 10000, false),
   (6, 5, 199, 9844, 10000, true),
   (7, 1, 17, 9679, 10000, false),
   (7, 2, 59, 9883, 10000, false),
   (7, 3, 103, 9834, 10000, false),
   (7, 4, 157, 9896, 10000, false),
   (8, 1, 19, 9467, 10000, true),
   (8, 2, 61, 9795, 10000, false),
   (8, 3, 107, 9818, 10000, false),
   (8, 4, 163, 9906, 10000, false),
   (9, 1, 23, 9551, 10000, true),
   (9, 2, 67, 9854, 10000, false),
   (9, 3, 109, 9765, 10000, false),
   (9, 4, 167, 9892, 10000, false),
   (10, 1, 29, 9811, 10000, false),
   (10, 2, 71, 9841, 10000, false),
   (10, 3, 113, 9749, 10000, true),
   (10, 4, 173, 9900, 10000, false)]
def muEntry (z : ℕ × ℕ × ℕ × ℕ × ℕ × Bool) : Prop :=
  let (_,_,q,a,b,bold) := z
  Nat.Prime q ∧ |muP q - (a:ℝ)/b| ≤ 1/(2*(b:ℝ)) ∧
    (bold = true ↔ ∀ r : ℕ, Nat.Prime r → q ≤ r → muP q ≤ muP r)
def claim_50 : Prop :=
  (∀ c ∈ muCells, muEntry c) ∧
  (∀ q : ℕ, q.Prime → 199 < q → q ≤ 300 → muP 199 < muP q) ∧
  (∀ x : ℝ, 300 < x → muP 199 < 0.9846 ∧ (0.9846:ℝ) < 1-1/(2*(Real.log x)^2))
theorem refute_claim_50 : ¬ claim_50 := by
  intro h
  have u := h.1 (2,1,3,9784,10000,false) (by decide)
  have v := h.1 (6,1,13,9492,10000,false) (by decide)
  have x := (abs_le.mp u.2.1).1
  have y := (abs_le.mp v.2.1).2
  have f3 : smallPs 3 = {2} := by decide
  have f13 : smallPs 13 = {2,3,5,7,11} := by decide
  norm_num [muP,invprod,f3,f13] at x y
  have z : 565 * Real.log 3 < 242 * Real.log 13 := by
    have cmp : (3:ℕ)^565 < 13^242 := by
      rw [show (565:ℕ)=5*113 by decide,pow_mul]
      exact (by decide : (243:ℕ)^113 < 13^242)
    have u' : Real.log (((3:ℕ)^565 : ℕ) : ℝ) < Real.log (((13:ℕ)^242 : ℕ) : ℝ) :=
      Real.log_lt_log (Nat.cast_pos.mpr (pow_pos (by decide : (0:ℕ)<3) _)) (Nat.cast_lt.mpr cmp)
    simp only [Nat.cast_pow,Real.log_pow] at u'
    exact_mod_cast u'
  have q := mul_lt_mul_of_pos_left z (Real.exp_pos Real.eulerMascheroniConstant)
  linarith only [x,y,q]


noncomputable def dPrimeFormula (q : ℕ) := (1 / (q : ℝ)) * invprod q
def claim_47 : Prop :=
  ∀ q : ℕ, q.Prime →
    (1 / ((q:ℝ)*Real.log q) =
     (1/(q:ℝ)) * (Real.exp Real.eulerMascheroniConstant/muP q) * invprod q) ∧
    ((1/(q:ℝ)) * (Real.exp Real.eulerMascheroniConstant/muP q) * invprod q =
      Real.exp Real.eulerMascheroniConstant/muP q*dPrimeFormula q)
theorem prove_claim_47 : claim_47 := by
  intro q h
  have p := Real.log_pos (by exact_mod_cast h.one_lt : 1 < (q:ℝ))
  have v : 0 < invprod q := by
    apply Finset.prod_pos
    intro r hr
    have z : Nat.Prime r := (Finset.mem_filter.mp hr).2
    have e : 1 < (r:ℝ) := by exact_mod_cast z.one_lt
    exact sub_pos.mpr ((div_lt_one (by linarith : 0 < (r:ℝ))).mpr e)
  have u : 0 < (q:ℝ) := by exact_mod_cast h.pos
  constructor
  · unfold muP
    field_simp
  · unfold dPrimeFormula
    ring




open scoped Classical
open Filter Topology MeasureTheory
abbrev EPSet := Set ℕ
def epPos (A : EPSet) : Prop := ∀ a ∈ A, 0 < a
def epDom (A : EPSet) : Prop := ∀ a ∈ A, 1 < a
def epPrim (A : EPSet) : Prop :=
  epDom A ∧ ∀ a ∈ A, ∀ b ∈ A, a ∣ b → a = b
def epP : EPSet := {p | Nat.Prime p}
def epOm (a : ℕ) : ℕ := a.primeFactorsList.length
def epNk (k : ℕ) : EPSet := {n | 1 < n ∧ epOm n = k}
def epMax (a : ℕ) := a.primeFactors.sup id
def epStar (a : ℕ) := a / epMax a
def epL (a : ℕ) : EPSet := {x | ∃ b : ℕ, 0 < b ∧ x = b*a ∧
  ∀ p : ℕ, Nat.Prime p → p ∣ b → epMax a ≤ p}
def epLA (A : EPSet) : EPSet := {x | ∃ a ∈ A, x ∈ epL a}
def epFibre (A : EPSet) (n : ℕ) := A ∩ epL n
def epLP (A : EPSet) : Prop :=
  epDom A ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → b ∉ epL a
noncomputable def epSeg (x : ℝ) (A : EPSet) :=
  (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n ∈ A)
noncomputable def epW (n : ℕ) := 1 / ((n : ℝ) * Real.log n)
def epSum (A : EPSet) (w : ℕ → ℝ) (s : ℝ) := HasSum (fun a : A => w a.val) s
def epF (A : EPSet) (s : ℝ) : Prop := epSum A epW s
def epLE (A B : EPSet) : Prop := ∃ a b, epF A a ∧ epF B b ∧ a ≤ b
noncomputable def epE := Real.exp Real.eulerMascheroniConstant
noncomputable def epRaw (A : EPSet) (x : ℝ) := ((epSeg x A).card : ℝ) / x
noncomputable def epLog (A : EPSet) (x : ℝ) :=
  (∑ n ∈ epSeg x A, 1/(n:ℝ)) / Real.log x
noncomputable def epLL (A : EPSet) (x : ℝ) :=
  (∑ n ∈ epSeg x (A ∩ Set.Ioi 1), epW n) / Real.log (Real.log x)
def epNatD (A : EPSet) (d : ℝ) := Tendsto (epRaw A) atTop (𝓝 d)
def epHigh (g : ℝ → ℝ) (d : ℝ) :=
  (∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → g x ≤ d + ε) ∧
  (∀ ε : ℝ, 0 < ε → ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧ d - ε ≤ g x)
def epLow (g : ℝ → ℝ) (d : ℝ) := epHigh (fun x => -g x) (-d)
def epSupF (P : EPSet → Prop) (F : EPSet → EPSet) (d : ℝ) :=
  (∀ A, P A → ∃ z, epF (F A) z ∧ z ≤ d) ∧
  ∀ ε : ℝ, 0 < ε → ∃ A z, P A ∧ epF (F A) z ∧ d - ε < z
def epTail (P : EPSet → Prop) (F : EPSet → EPSet) (d : ℝ) :=
  ∃ u : ℝ → ℝ, (∀ x : ℝ, epSupF (fun A => P A ∧ ∀ n ∈ A, x ≤ (n : ℝ)) F (u x)) ∧
    Tendsto u atTop (𝓝 d)
def epChain (A : EPSet) (R : ℕ → ℕ → Prop) (D : ℕ → ℕ) :=
  StrictMono D ∧ (∀ j, 1 < D j ∧ D j ∈ A) ∧ (∀ j, R (D j) (D (j+1)))
def epDiv (a b : ℕ) := a ∣ b
def epLd (a b : ℕ) := b ∈ epL a
def epChainBound (R : ℕ → ℕ → Prop) : Prop :=
  ∀ A : EPSet, epPos A → ∀ d, epHigh (epLL A) d → 0 < d →
   ∃ D, epChain A R D ∧ ∀ ε : ℝ, 0 < ε → ∀ Y : ℝ, ∃ y : ℝ, Y ≤ y ∧
    d / epE - ε ≤ ((epSeg y (Set.range D)).card : ℝ) / Real.log (Real.log y)
noncomputable def epProd (x : ℝ) : ℝ :=
  ∏ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, (1-1/(p:ℝ))
noncomputable def epMu (x : ℝ) := epE * Real.log x * epProd x
noncomputable def epDen (a : ℕ) := epProd (epMax a) / (a:ℝ)
def epLowSet (q : ℕ) := {z : ℝ | ∃ p : ℕ, Nat.Prime p ∧ q ≤ p ∧ z = epMu p}
def epUpSet (x : ℝ) := {z : ℝ | ∃ y : ℝ, x ≤ y ∧ 0 < y ∧ z = epMu y}
noncomputable def epm (q : ℕ) : ℝ := sInf (epLowSet q)
noncomputable def epM (x : ℝ) : ℝ := sSup (epUpSet x)
def epMG (q : ℕ) := IsGLB (epLowSet q) (epm q) ∧ 0 < epm q
def epML (x : ℝ) := IsLUB (epUpSet x) (epM x)
def epMQ (q : ℕ) := epMG q ∧ epML q
noncomputable def epB (q : ℕ) := Real.pi / 4 * (epM q / epm q ^ 2) * epMu q
noncomputable def epR (q : ℕ) := epM (max q 3 : ℕ) / epm (max q 3)
def epCv (a : ℕ) (v : ℝ) : EPSet := {c | 0 < c ∧ ∀ p : ℕ, Nat.Prime p → p ∣ c →
  epMax (epStar a) ≤ p ∧ (p:ℝ) < (epMax (epStar a) : ℝ) ^ (1 / Real.sqrt v)}
def epClose (A : EPSet) (v : ℝ) :=
  ∀ a ∈ A, (a:ℝ) < (epMax a:ℝ) ^ (1+v)
def epConstants (C₁ C₂ : ℝ) :=
  (∀ p : ℕ, Nat.Prime p → 2 < p → epMQ p) ∧
  epSum {p | Nat.Prime p ∧ 2 < p ∧ p ≤ 23} (fun p => epB p * epW p) C₁ ∧
  epSum {p | Nat.Prime p ∧ 23 < p} (fun p => epB p * epW p) C₂
def epRestricted (A Q : EPSet) : EPSet := {n | n ∈ A ∧ ∀ p : ℕ, Nat.Prime p → p ∣ n → p ∈ Q}
def epOdd (Q : EPSet) := ∀ q ∈ Q, Nat.Prime q ∧ 2 < q
def epBM (k : ℕ) : Prop :=
  ∀ A, epPrim A → (∀ n ∈ A, k ≤ epOm n) → ∀ Q, epOdd Q →
  epLE (epRestricted A Q) (epRestricted (epNk k) Q)
def epPart (n p : ℕ) := ∏ q ∈ n.primeFactors.filter (· < p), q^(n.factorization q)
noncomputable def epD (v : ℝ) (n : ℕ) := n.primeFactors.filter (fun p => (epPart n p : ℝ) ≤ (p : ℝ)^v)
def epDickman (ρ : ℝ → ℝ) :=
  ContinuousOn ρ (Set.Ici 0) ∧ (∀ x ∈ Set.Icc (0:ℝ) 1, ρ x = 1) ∧
  ∀ x : ℝ, 1 < x → HasDerivAt ρ (-ρ (x-1) / x) x
def epBovey (v : ℝ) (N : EPSet) (ρ : ℝ → ℝ) :=
  epDom N ∧ epNatD N 1 ∧ Tendsto (fun n : ℕ => ((epD v n).card : ℝ) / Real.log (Real.log n))
   (atTop ⊓ Filter.principal N) (𝓝 (Real.exp (-Real.eulerMascheroniConstant) *
      ∫ x in (0:ℝ)..v, ρ x))
def epDecimal (z : ℝ) (a : ℕ) (k : ℕ) :=
  (a : ℝ) ≤ z*10^k ∧ z*10^k < a+1




def claim_1 : Prop := ∀ A, epPrim A → epLE A epP
def claim_2 : Prop := ∀ A, epPrim A → epLE A epP
def claim_3 : Prop := ∀ A, epPrim A → ∀ p : ℕ, Nat.Prime p → 2 < p →
  ∃ s, epF (epFibre A p) s ∧ s ≤ epW p
def claim_4 : Prop := ∃ d, epTail epPrim id d ∧ d ≤ 1
def claim_5 : Prop := ∃ d, epTail epPrim id d ∧ d ≤ epE * Real.pi / 4
def claim_6 : Prop :=
  ∀ A, epPos A → ∀ d, epHigh (epLog A) d → 0 < d → ∃ D, epChain A epLd D
def claim_7 : Prop := epChainBound epDiv
def claim_8 : Prop := epChainBound epLd
def claim_11 : Prop :=
  ∀ A, epLP A → ∀ n, 1 < n → n ∉ A → ∃ s, epF (epFibre A n) s ∧ s < epE * epDen n
def claim_12 : Prop :=
  (∀ q : ℕ, Nat.Prime q → epMG q ∧
   (q ≤ 7 → epMu 7 ≤ epm q) ∧ (7 < q → q ≤ 300 → epMu 19 ≤ epm q) ∧
   (300 < q → 1 - 1 / (2 * (Real.log q)^2) ≤ epm q)) ∧
  (∀ x : ℝ, epML x ∧ (x ≤ 2 → epM x ≤ epMu 2) ∧
   (2 < x → x ≤ 2*10^9 → epM x ≤ 1 + 1 / (2 * (Real.log (2*10^9))^2)) ∧
   (2*10^9 < x → epM x ≤ 1 + 1 / (2 * (Real.log x)^2)))
def claim_13 : Prop :=
  ∀ A, epLP A → ∀ (v : ℝ), 0 ≤ v → ∀ n, 1 < n → n ∉ A →
    (∀ a ∈ epFibre A n, (epMax a : ℝ)^(1+v) ≤ a) →
    epMG (epMax n) ∧ ∃ s d, epF (epFibre A n) s ∧ epNatD (epLA (epFibre A n)) d ∧
     s ≤ (epE / epm (epMax n)) * (d / (1+v))
def claim_14 : Prop :=
  ∀ A, epPrim A → (∀ a ∈ A, ¬ Nat.Prime a) → ∀ v : ℝ, 0 < v → v < 1 → epClose A v →
  ∀ a ∈ A, ∀ c ∈ epCv a v, ∀ a' ∈ A, ∀ c' ∈ epCv a' v,
  (a,c) ≠ (a',c') → Disjoint (epL (a*c)) (epL (a'*c'))
def claim_16 : Prop :=
  ∀ A : EPSet, A.Finite → epPrim A → ∀ v : ℝ, 0 < v → v < 1 → ∀ n, 1 < n → n ∉ A →
  epClose (epFibre A n) v → epMQ (max (epMax n) 3) ∧
   ∃ d, epNatD (epLA (epFibre A n)) d ∧ d ≤ Real.sqrt v * epR (epMax n) * epDen n
def claim_17 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ c D d : ℕ → ℝ,
    (∀ i ≤ k, 0 ≤ c i) → (∀ i < k, c (i+1) ≤ c i) →
    D 0 = 0 → (∀ i < k, D i ≤ D (i+1)) → (∀ i < k, 0 ≤ d (i+1)) →
    (∀ i ≤ k, (∑ j ∈ Finset.range i, d (j+1)) ≤ D i) →
    (∑ i ∈ Finset.range k, c (i+1) * d (i+1)) ≤
      ∑ i ∈ Finset.range k, c (i+1) * (D (i+1)-D i)
def claim_18 : Prop :=
  ∀ A, epPrim A → ∀ n, 1 < n → n ∉ A → 3 ≤ epMax n → epMQ (epMax n) ∧
    ∃ s, epF (epFibre A n) s ∧
      s ≤ (Real.pi / 4) * (epM (epMax n) / epm (epMax n)^2) * epE * epDen n
def claim_19 : Prop :=
  ∀ A, epPrim A →
    (∀ p : ℕ, Nat.Prime p → 2 < p → p ∉ A → ∃ s, epF (epFibre A p) s ∧ s < 0.901 * epW p) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p : ℕ, N ≤ p → Nat.Prime p → 2 < p → p ∉ A →
      ∃ s, epF (epFibre A p) s ∧ s ≤ (Real.pi / 4 + ε) * epW p) ∧
    (∀ p : ℕ, Nat.Prime p → 23 < p → 2*p ∉ A → ∃ s, epF (epFibre A (2*p)) s ∧ s < epW (2*p))
def claim_20 : Prop :=
  ∀ A, epPrim A → 2 ∉ A → ∃ s, epF A s ∧ s < 1.60
def claim_21 : Prop :=
  ∀ A, epPrim A → 2 ∉ A → ∃ C₁ C₂ s, epConstants C₁ C₂ ∧ epF (epFibre A 2) s ∧
    s < C₁+C₂ ∧ C₁+C₂ < 0.80 ∧ epW 2 < C₁+C₂ ∧ C₁+C₂ < epE / 2
def epMult (A : EPSet) : EPSet := {x | ∃ a ∈ A, ∃ b : ℕ, 0 < b ∧ x = b*a}
def epInterval (lo hi : ℝ) : EPSet := {n | 0 < n ∧ lo < n ∧ (n:ℝ) ≤ hi}
def claim_22 : Prop :=
  ∀ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) → ∃ u : ℝ → ℝ,
    (∀ x : ℝ, 1 < x → epHigh (epRaw (epMult (epInterval (x^(1-ε x)) x))) (u x)) ∧
    Tendsto u atTop (𝓝 0)
def claim_23 : Prop :=
  (∀ A, epLP A → ∃ d, epHigh (epRaw A) d ∧ d ≤ 1) ∧
  ∀ ε : ℝ, 0 < ε → ∃ A d, epLP A ∧ epHigh (epRaw A) d ∧ 1-ε < d
noncomputable def epPrimeMax (p : ℕ) := max (epW p) (epE * epDen p)
def claim_24 : Prop :=
  (∃ s, epSum epP epPrimeMax s ∧ epSupF epLP id s) ∧ epTail epLP id epE
def epGen (S G : EPSet) : Prop := G ⊆ S ∧ epLP G ∧ epLA G = epLA S
def claim_26 : Prop :=
  ∀ v : ℝ, 0 < v → ∃ ρ, epDickman ρ ∧ ∃ N, epBovey v N ρ
def claim_27 : Prop :=
  ∀ q : ℕ, Nat.Prime q →
  let P := fun A => epLP A ∧ q ∉ A
  let f := fun A => epFibre A q
  epTail P f (epE * epDen q) ∧ epSupF P f (epE * epDen q)
def claim_28 : Prop :=
  ∀ A, epLP A → ∃ s l, epSum A epDen s ∧ epLow (epRaw (epLA A)) l ∧ s ≤ l ∧
    (Summable (fun a : A => 1/(a.val:ℝ)) → epNatD (epLA A) s)
def claim_29 : Prop :=
  ∀ A, epLP A → ∃ s, epSum A epDen s ∧ Tendsto (epLog (epLA A)) atTop (𝓝 s)
def claim_30 : Prop := ∀ k, 1 ≤ k → epBM k




def claim_35 : Prop :=
  (∃ s, epF epP s ∧ epDecimal s 16366 4) ∧
   (∃ C X : ℝ, 0 < C ∧ 1 < X ∧ ∀ x : ℝ, X ≤ x →
     ∃ s, epF {p : ℕ | Nat.Prime p ∧ x < p} s ∧ |s| ≤ C * |1/Real.log x|) ∧
   (∃ (A : ℝ → EPSet) (g : ℝ → ℝ), (∀ x : ℝ, 1 < x →
      (∀ a ∈ A x, x ≤ a) ∧ epF (A x) (g x)) ∧ Tendsto g atTop (𝓝 1))
noncomputable def epWT (t : ℝ) (a : ℕ) := (a:ℝ)^(-t)
noncomputable def epFT (A : EPSet) (t : ℝ) := ∑' a : A, epWT t a.val
def claim_36 : Prop :=
  (∀ A, epPrim A → (∀ t : ℝ, 1 < t → epSum A (epWT t) (epFT A t)) ∧
    (∀ a ∈ A, IntegrableOn (fun t => epWT t a) (Set.Ioi (1:ℝ)) ∧
      (∫ t in Set.Ioi (1:ℝ), epWT t a) = epW a) ∧
    IntegrableOn (epFT A) (Set.Ioi (1:ℝ)) ∧
    epF A (∫ t in Set.Ioi (1:ℝ), epFT A t) ∧
    epSum A (fun n => ∫ t in Set.Ioi (1:ℝ), epWT t n) (∫ t in Set.Ioi (1:ℝ), epFT A t)) ∧
  ((∀ t : ℝ, 1 < t → ∀ A, epPrim A → epFT A t ≤ epFT epP t) → claim_1)
def epStrong (p : ℕ) := ∀ A, epPrim A → ∃ s, epF (epFibre A p) s ∧ s ≤ epW p
def claim_37 : Prop :=
  (∀ p : ℕ, Nat.Prime p → epStrong p) →
  (∀ A, epPrim A → ∃ (s : ℝ) (u : ℕ → ℝ), epF A s ∧
    (∀ p ∈ epP, epF (epFibre A p) (u p)) ∧ epSum epP u s) ∧
  claim_1
def epMert (p : ℕ) := epE * epProd p ≤ 1 / Real.log p
def claim_38 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p : ℕ, N ≤ p → Nat.Prime p → |epMu p - 1| < ε) ∧
  (∀ p : ℕ, Nat.Prime p → epMert p → epStrong p) ∧
  (∀ p : ℕ, Nat.Prime p → 2 < p →
    ((Finset.range p).filter (fun r => Nat.Prime r ∧ 2 < r)).card < 10^8 → epMert p) ∧
  (¬ epMert 2 ∧ Real.exp (-Real.eulerMascheroniConstant) < Real.log 2)
def epNkBounds : Prop :=
  ∃ g : ℕ → ℝ, (∀ k, 1 ≤ k → epF (epNk k) (g k)) ∧ Tendsto g atTop (𝓝 1) ∧
   (∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ k, N ≤ k → C ≤ g k) ∧
   (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ k, N ≤ k →
     |g k - 1| ≤ C * |(k:ℝ)^(ε-1/2)|)
def claim_39 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∀ a ∈ epNk k, 2^k ≤ a) ∧
  (epNkBounds → claim_4 → epTail epPrim id 1)
def claim_40 : Prop :=
  (∀ a : ℕ, 1 < a → epNatD (epL a) (epDen a)) ∧
  (∀ A, epPrim A → (∀ a ∈ A, ∀ b ∈ A, a ≠ b → Disjoint (epL a) (epL b)) ∧
    ∃ s, epSum A epDen s ∧ s ≤ 1)
def claim_42 : Prop :=
  ∀ A, epPos A → ∀ f ∈ ({epRaw,epLog,epLL} : Set (EPSet → ℝ → ℝ)),
   (∃ x, epHigh (f A) x) ∧ (∃ y, epLow (f A) y)
def claim_48 : Prop :=
  ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p < q →
    (∀ r : ℕ, p < r → r < q → ¬ Nat.Prime r) →
    StrictMonoOn epMu (Set.Ioc (p:ℝ) q)
def claim_49 : Prop :=
  (∀ x : ℝ, 2 < x → x ≤ 2 * 10^9 → epMu x < 1) ∧
  ((Finset.range (2*10^9)).filter Nat.Prime).card < 10^8
def epMuTable : List (ℕ × ℕ) :=
  [(2,1235),(31,9660),(73,9766),(127,9902),(179,9909),
   (3,9784),(37,9831),(79,9809),(131,9887),(181,9874),
   (5,9555),(41,9836),(83,9795),(137,9902),(191,9921),
   (7,9242),(43,9720),(89,9829),(139,9858),(193,9889),
   (11,9762),(47,9718),(97,9906),(149,9925),(197,9876),
   (13,9492),(53,9808),(101,9890),(151,9885),(199,9844),
   (17,9679),(59,9883),(103,9834),(157,9896),
   (19,9467),(61,9795),(107,9818),(163,9906),
   (23,9551),(67,9854),(109,9765),(167,9892),
   (29,9811),(71,9841),(113,9749),(173,9900)]
def epRounded (x : ℝ) (n k : ℕ) := |x * 10^k - n| ≤ 1/2
def claim_51 : Prop :=
  ∀ a : ℕ, 1 < a → ¬ Nat.Prime a → ∀ v : ℝ, 0 < v → v < 1 →
    1 ∈ epCv a v ∧ ((a:ℝ) < (epMax a : ℝ)^(1+v) → ∀ c ∈ epCv a v, 1 < c →
      (epMax c:ℝ) ≤ (epMax (epStar a):ℝ)^(1/Real.sqrt v) ∧
      (epMax (epStar a):ℝ)^(1/v) ≤ (epMax a:ℝ))
def claim_52 : Prop :=
  ∀ A, epPrim A → (∀ a ∈ A, ¬ Nat.Prime a) → ∀ v : ℝ, 0 < v → v < 1 → epClose A v →
    epLP {n | ∃ a ∈ A, ∃ c ∈ epCv a v, n = a*c}




def epBTable : List (ℕ × ℕ) :=
  [(3,9006),(23,8232),(5,8795),(29,8266),(7,8507),(31,8139),
   (11,8564),(37,8184),(13,8327),(41,8189),(17,8491),(43,8092),(19,8305),(47,8090)]
def claim_54 : Prop :=
  ∀ q : ℕ, Nat.Prime q → 2 < q → epMQ q ∧
   (epB q > Real.log q / Real.log (2*(q:ℝ)) ↔ q ≤ 23) ∧
   (47 ≤ q → epMG 47 ∧ epML (2*10^9) ∧
    0.847 ≤ Real.log 47 / Real.log 94 ∧
    Real.log 47 / Real.log 94 ≤ Real.log q / Real.log (2*(q:ℝ)) ∧
    epB q ≤ Real.pi / 4 * (epM (2*10^9) / epm 47)^2 ∧
    Real.pi / 4 * (epM (2*10^9) / epm 47)^2 ≤ 0.834)
noncomputable def epSubD (lo hi : ℕ) :=
  ∑ p ∈ (Finset.Ioc lo hi).filter Nat.Prime, epDen p
noncomputable def epSubM :=
  ∑ p ∈ (Finset.Ioc 2 23).filter Nat.Prime, (1/epm p^2) * epDen p
def epKChoice (A : EPSet) (u v : ℝ) :=
  (∃ k : ℕ, 2 ≤ k ∧ 2^k ∈ A ∧ u = epW (2^k) ∧ v = 1/(2:ℝ)^k) ∨
   ((∀ k : ℕ, 2^k ∉ A) ∧ u = 0 ∧ v = 0)
def claim_56 : Prop :=
  ∃ A a s, epLP A ∧ epF A a ∧ epF epP s ∧ s < a
def claim_57 : Prop :=
  ∃ s b, epF epP s ∧ epSum epP epPrimeMax b ∧ s - epW 2 + epE/2 ≤ b ∧ s < b
def epBeta (v : ℝ) (n b : ℕ) :=
  ∃ p ∈ epD v n, (∀ q ∈ epD v n, q ≤ p) ∧ b = p*epPart n p ∧ n ∈ epL b
def claim_60 : Prop :=
  ∀ A, epLP A → ∀ q : ℕ, Nat.Prime q → ∃ s, epF (epFibre A q) s ∧ s < epPrimeMax q
def claim_61 : Prop :=
  ∀ A, epPos A → ∀ d, epHigh (epLog A) d → 0 < d →
    ∃ a ∈ A, 1 < a ∧ ∃ c, epHigh (epLog (epFibre A a)) c ∧ 0 < c
def claim_62 : Prop :=
  let Q := epP \ ({2} : EPSet)
  ∀ k : ℕ, 2 ≤ k → k ≤ 20 → ∃ a b, epF (epRestricted (epNk k) Q) a ∧
    epF (epRestricted (epNk (k-1)) Q) b ∧ a < b
def claim_63 : Prop := claim_3 → epBM 1
def claim_64 : Prop := claim_30 → claim_4




theorem prove_claim_39 : claim_39 := by
  have lower : ∀ k : ℕ, 1 ≤ k → ∀ a ∈ epNk k, 2^k ≤ a := by
    intro k _ a ha
    have g : ∀ l : List ℕ, (∀ p ∈ l, Nat.Prime p) → 2^l.length ≤ l.prod := by
      intro l
      induction l with
      | nil => simp
      | cons p l ih =>
        intro h
        rw [List.length_cons,List.prod_cons,pow_succ']
        exact Nat.mul_le_mul (h p (by simp)).two_le (ih (fun q hq => h q (by simp [hq])))
    have h := g a.primeFactorsList (fun _ x => Nat.prime_of_mem_primeFactorsList x)
    rw [Nat.prod_primeFactorsList (by have := ha.1; omega : a ≠ 0),show a.primeFactorsList.length = k from ha.2] at h
    exact h
  refine ⟨lower,?_⟩
  rintro ⟨g,sg,tg,_⟩ ⟨x,⟨u,su,tu⟩,hx⟩
  have lim := tu.comp (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num))
  have rev : 1 ≤ x := by
    refine le_of_tendsto_of_tendsto tg lim ?_
    filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
    have p : epPrim (epNk k) := by
      refine ⟨fun _ h => h.1,?_⟩
      intro a ha b hb
      exact (prove_claim_33 k hk).2 a ha.2 b hb.2
    obtain ⟨z,sz,hu⟩ := (su ((2:ℝ)^k)).1 (epNk k) ⟨p, fun a ha => by exact_mod_cast lower k hk a ha⟩
    have e : g k = z := HasSum.unique (sg k hk) sz
    exact e ▸ hu
  exact ⟨u,su,(le_antisymm hx rev) ▸ tu⟩

lemma highMemP {a : ℕ} (ha : 1 < a) : (epMax a).Prime ∧ epMax a ∣ a := by
  obtain ⟨p,hp,he⟩ := Finset.sup_mem_of_nonempty (f := id) (Nat.nonempty_primeFactors.mpr ha)
  change p = epMax a at he
  rw [←he]
  exact ⟨Nat.prime_of_mem_primeFactors hp,Nat.dvd_of_mem_primeFactors hp⟩
lemma highP {a p : ℕ} (ha : 0 < a) (pr : p.Prime) (dv : p ∣ a) : p ≤ epMax a :=
  Finset.le_sup (f := id) (pr.mem_primeFactors dv ha.ne')
lemma starP {a : ℕ} (ha : 1 < a) (hc : ¬a.Prime) : 1 < epStar a ∧ epStar a * epMax a = a := by
  obtain ⟨p,dv⟩ := highMemP ha
  have eq : epStar a * epMax a = a := Nat.div_mul_cancel dv
  refine ⟨?_,eq⟩
  by_contra! h
  rcases Nat.eq_zero_or_pos (epStar a) with u|u
  · rw [u,zero_mul] at eq
    omega
  · rw [show epStar a = 1 by omega,one_mul] at eq
    exact hc (eq ▸ p)
lemma highLtStarP {a : ℕ} (ha : 1 < a) (hc : ¬a.Prime) {v : ℝ} (hv : 0 < v)
    (h : (a:ℝ) < (epMax a:ℝ)^(1+v)) :
    (epMax (epStar a):ℝ)^(1/v) < epMax a := by
  obtain ⟨p,_⟩ := highMemP ha
  obtain ⟨k,e⟩ := starP ha hc
  have pos : 0 < (epMax a:ℝ) := by exact_mod_cast p.pos
  rw [Real.rpow_add pos,Real.rpow_one] at h
  have eq : (epMax a:ℝ) * (epStar a:ℝ) = a := by exact_mod_cast (Nat.mul_comm _ _).trans e
  have l := lt_of_mul_lt_mul_left (eq.trans_lt h) pos.le
  have z : (epMax (epStar a):ℝ) ≤ epStar a :=
    by exact_mod_cast Nat.le_of_dvd (by omega) (highMemP k).2
  have ht := Real.rpow_lt_rpow (by positivity : (0:ℝ) ≤ epMax (epStar a)) (z.trans_lt l)
    (by positivity : 0 < (1:ℝ)/v)
  rwa [← Real.rpow_mul pos.le,mul_one_div_cancel hv.ne',Real.rpow_one] at ht
theorem prove_claim_51 : claim_51 := by
  intro a ha hc v hv _
  constructor
  · exact ⟨Nat.zero_lt_one,fun p hp h => (hp.ne_one (Nat.eq_one_of_dvd_one h)).elim⟩
  · intro h c hcv g
    obtain ⟨p,k⟩ := highMemP g
    exact ⟨(hcv.2 _ p k).2.le,(highLtStarP ha hc hv h).le⟩



lemma lexEpP {a b : ℕ} (ha : 1 < a) (hb : 1 < b) : b ∈ epL a ↔ lmul a b := by
  rw [lexIffP ha hb]
  constructor
  · rintro ⟨c,hc,rfl,u⟩
    refine ⟨c,hc,Nat.mul_comm _ _,?_⟩
    intro p hp q hq
    exact (highP (by omega : 0 < a) (Nat.prime_of_mem_primeFactorsList hp)
      (Nat.dvd_of_mem_primeFactorsList hp)).trans (u q (Nat.prime_of_mem_primeFactorsList hq)
      (Nat.dvd_of_mem_primeFactorsList hq))
  · rintro ⟨c,hc,h,u⟩
    refine ⟨c,hc,h.symm.trans (Nat.mul_comm ..),?_⟩
    intro q hq dv
    obtain ⟨p,w⟩ := highMemP ha
    exact u _ ((Nat.mem_primeFactorsList (by omega : a≠0)).mpr ⟨p,w⟩)
      q ((Nat.mem_primeFactorsList hc.ne').mpr ⟨hq,dv⟩)
lemma extLowP {a c : ℕ} {v : ℝ} (ha : 1 < a) (nc : ¬ a.Prime) (cv : c ∈ epCv a v) :
    lmul (epStar a) (a*c) := by
  obtain ⟨p,dv⟩ := highMemP ha
  obtain ⟨u,e⟩ := starP ha nc
  have h : 1 < a*c := by have := cv.1; nlinarith
  apply (lexEpP u h).mp
  refine ⟨epMax a*c,mul_pos p.pos cv.1,?_,?_⟩
  · calc
      a*c = (epStar a * epMax a)*c := by rw [e]
      _ = _ := by ring
  · intro r hr d
    rcases hr.dvd_mul.mp d with l|l
    · rw [(Nat.prime_dvd_prime_iff_eq hr p).mp l]
      obtain ⟨g,z⟩ := highMemP u
      exact highP (by omega) g (z.trans ⟨_,e.symm⟩)
    · exact (cv.2 r hr l).1

lemma extHighP {a c : ℕ} {v : ℝ} (ha : 1 < a) (nc : ¬ a.Prime) (cv : c ∈ epCv a v)
    (pv : 0 < v) (lv : v < 1) (cl : (a:ℝ) < (epMax a:ℝ)^(1+v)) :
    epMax (a*c) = epMax a ∧ epMax c < epMax a := by
  obtain ⟨p,dv⟩ := highMemP ha
  obtain ⟨u,e⟩ := starP ha nc
  have h : 1 < a*c := by have := cv.1; nlinarith
  have s : v ≤ Real.sqrt v := by
    nlinarith [Real.sq_sqrt pv.le,Real.sqrt_nonneg v]
  have e0 := (highMemP u).1.one_lt
  have t : (epMax (epStar a):ℝ)^(1/Real.sqrt v) ≤ (epMax (epStar a):ℝ)^(1/v) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast e0.le) (one_div_le_one_div_of_le pv s)
  have b : ∀ r : ℕ, r.Prime → r ∣ c → r < epMax a := by
    intro r hr hd
    exact_mod_cast (cv.2 r hr hd).2.trans_le (t.trans (highLtStarP ha nc pv cl).le)
  constructor
  · refine le_antisymm ?_ (highP (by omega) p (dvd_mul_of_dvd_left dv c))
    obtain ⟨w,m⟩ := highMemP h
    rcases w.dvd_mul.mp m with l|l
    · exact highP (by omega) w l
    · exact (b _ w l).le
  · by_cases g : 1 < c
    · exact b _ (highMemP g).1 (highMemP g).2
    · rw [show c=1 by have := cv.1; omega]
      simpa [epMax] using p.pos


lemma prefBaseP {a b c d : ℕ} {v : ℝ} (ha : 1 < a) (na : ¬ a.Prime) (hb : 1 < b)
    (nb : ¬ b.Prime) (cv : c ∈ epCv a v) (dv : d ∈ epCv b v)
    (pv : 0 < v) (lv : v < 1)
    (ca : (a:ℝ) < (epMax a:ℝ)^(1+v)) (cb : (b:ℝ) < (epMax b:ℝ)^(1+v))
    (h : lmul (a*c) (b*d)) (ab : a ∣ b → a = b) (ba : b ∣ a → b = a) : (epMax a ∣ b → a = b) ∧
      (epMax (epStar a):ℝ) ≤ (epMax (epStar a):ℝ)^(1/Real.sqrt v) := by
  obtain ⟨u,e⟩ := starP ha na
  obtain ⟨u',e'⟩ := starP hb nb
  obtain ⟨p,ea⟩ := highMemP ha
  obtain ⟨q,eb⟩ := highMemP hb
  obtain ⟨w,j⟩ := highMemP u'
  have sp : 0 < Real.sqrt v := Real.sqrt_pos.mpr pv
  have sv : v ≤ Real.sqrt v := by nlinarith [Real.sq_sqrt pv.le,sp]
  have ep := (highMemP u).1.one_lt
  have el : (1:ℝ) ≤ epMax (epStar a) := by exact_mod_cast ep.le
  have base : (epMax (epStar a):ℝ) ≤ (epMax (epStar a):ℝ)^(1/Real.sqrt v) :=
    Real.self_le_rpow_of_one_le el (by
      rw [le_div_iff₀ sp]
      nlinarith [Real.sq_sqrt pv.le])
  have power : (epMax (epStar a):ℝ)^(1/Real.sqrt v) ≤ (epMax (epStar a):ℝ)^(1/v) :=
    Real.rpow_le_rpow_of_exponent_le el (one_div_le_one_div_of_le pv sv)
  have pe : epMax (epStar a) < epMax a :=
    by exact_mod_cast (base.trans power).trans_lt (highLtStarP ha na pv ca)
  have nd : ¬ epMax a ∣ epStar a := fun t => pe.not_ge (highP (by omega) p t)
  have l := transP (extLowP ha na cv) h
  have r := extLowP hb nb dv
  have cmp := (prove_claim_9 _ _ u u').1 ⟨_,l,r⟩
  have same : epMax a ∣ b → a = b := by
    intro div
    rcases cmp with x|x
    · have xv := lmulDvd x
      rcases p.dvd_mul.mp (show epMax a ∣ epStar b * epMax b by rw [e'];exact div) with t|t
      · exact (nd (t.trans xv)).elim
      · apply Eq.symm
        apply ba
        have := Nat.mul_dvd_mul xv (dvd_of_eq (Nat.prime_dvd_prime_iff_eq p q |>.mp t).symm)
        simpa only [e,e'] using this
    · have t := lmulDvd x
      have sb : epStar b ∣ b := ⟨_,e'.symm⟩
      obtain ⟨k,hk⟩ := t.trans sb
      rw [hk] at div
      have gg : epMax a ∣ k := (p.dvd_mul.mp div).resolve_left nd
      apply ab
      have z := Nat.mul_dvd_mul (dvd_refl (epStar a)) gg
      rwa [e,←hk] at z
  exact ⟨same,base⟩

lemma prefEqP {a b c d : ℕ} {v : ℝ} (ha : 1 < a) (na : ¬ a.Prime) (hb : 1 < b)
    (nb : ¬ b.Prime) (cv : c ∈ epCv a v) (dv : d ∈ epCv b v)
    (pv : 0 < v) (lv : v < 1)
    (ca : (a:ℝ) < (epMax a:ℝ)^(1+v)) (cb : (b:ℝ) < (epMax b:ℝ)^(1+v))
    (h : lmul (a*c) (b*d)) (ab : a ∣ b → a = b) (ba : b ∣ a → b = a) : a=b → (a,c) = (b,d) := by
  obtain ⟨p,ea⟩ := highMemP ha
  intro eq
  · subst b
    obtain ⟨k,hk,hkd,z⟩ := (lexIffP h.1 h.2.1).mp h
    have kd : c*k = d := Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) (by rw [←mul_assoc,hkd])
    by_cases eq1 : k = 1
    · rw [eq1,mul_one] at kd
      rw [kd]
    have nt := Nat.minFac_prime eq1
    have pm : epMax a ∈ (a*c).primeFactorsList :=
      (Nat.mem_primeFactorsList (by have := h.1;omega : a*c ≠ 0)).mpr ⟨p,dvd_mul_of_dvd_left ea c⟩
    have sm := z _ pm _ ((Nat.mem_primeFactorsList hk.ne').mpr ⟨nt,Nat.minFac_dvd k⟩)
    have maxd := (extHighP ha na dv pv lv cb).2
    have dd : k ∣ d := ⟨c,kd.symm.trans (mul_comm _ _)⟩
    exact (maxd.not_ge (sm.trans (highP dv.1 nt ((Nat.minFac_dvd k).trans dd)))).elim

lemma iterP {v x y : ℝ} (pv : 0 < v) (px : 0 ≤ x) (py : 0 ≤ y)
    (w : y ≤ x^(1/Real.sqrt v)) : y^(1/Real.sqrt v) ≤ x^(1/v) := by
  have k : (1/Real.sqrt v) * (1/Real.sqrt v) = 1 / v := by
    rw [div_mul_div_comm, ←pow_two (Real.sqrt v), Real.sq_sqrt pv.le, mul_one]
  have z := Real.rpow_le_rpow py w (by positivity : 0 ≤ 1/Real.sqrt v)
  rwa [←Real.rpow_mul px,k] at z

lemma breakP {a b c d : ℕ} {v : ℝ} (ha : 1 < a) (na : ¬ a.Prime) (hb : 1 < b)
    (nb : ¬ b.Prime) (cv : c ∈ epCv a v) (dv : d ∈ epCv b v)
    (pv : 0 < v) (lv : v < 1)
    (ca : (a:ℝ) < (epMax a:ℝ)^(1+v)) (cb : (b:ℝ) < (epMax b:ℝ)^(1+v))
    (h : lmul (a*c) (b*d)) (ab : a ∣ b → a = b) (ba : b ∣ a → b = a) : (a,c) = (b,d) := by
  obtain ⟨u,e⟩ := starP ha na
  obtain ⟨u',e'⟩ := starP hb nb
  obtain ⟨p,ea⟩ := highMemP ha
  obtain ⟨q,eb⟩ := highMemP hb
  obtain ⟨w,j⟩ := highMemP u'
  have sp : 0 < Real.sqrt v := Real.sqrt_pos.mpr pv
  obtain ⟨same,base⟩ := prefBaseP ha na hb nb cv dv pv lv ca cb h ab ba
  have r := extLowP hb nb dv
  by_cases eq : a = b
  · exact prefEqP ha na hb nb cv dv pv lv ca cb h ab ba eq
  have pd : epMax a ∣ d := (p.dvd_mul.mp (ea.trans ((dvd_mul_right a c).trans (lmulDvd h)))).resolve_left
    (fun t => eq (same t))
  have gh : (epMax a:ℝ) < (epMax (epStar b):ℝ)^(1/Real.sqrt v) := (dv.2 _ p pd).2
  have sub : epStar b ∣ a*c := by
    rcases (prove_claim_9 _ _ u' h.1).1 ⟨b*d,r,h⟩ with h'|h'
    · have t : a ∣ b := (dvd_mul_right a c).trans ((lmulDvd (a:=a*c) (b:=epStar b) h').trans ⟨epMax b,e'.symm⟩)
      exact (eq (ab t)).elim
    · exact lmulDvd (a:=epStar b) (b:=a*c) h'
  have wup : (epMax (epStar b):ℝ) ≤ (epMax (epStar a):ℝ)^(1/Real.sqrt v) := by
    rcases w.dvd_mul.mp (j.trans sub) with z|z
    · rcases w.dvd_mul.mp (show epMax (epStar b) ∣ epStar a*epMax a by rw [e]; exact z) with y|y
      · exact (show (epMax (epStar b):ℝ) ≤ epMax (epStar a) by exact_mod_cast highP (show 0 < epStar a by omega) w y).trans base
      · have t := (Nat.prime_dvd_prime_iff_eq w p).mp y
        have mem := j.trans (show epStar b ∣ b from ⟨_,e'.symm⟩)
        rw [t] at mem
        exact (eq (same mem)).elim
    · exact (cv.2 _ w z).2.le
  have z := iterP pv (Nat.cast_nonneg _) (Nat.cast_nonneg _) wup
  exact ((gh.trans_le z).asymm (highLtStarP ha na pv ca)).elim

theorem prove_claim_14 : claim_14 := by
  intro A g comp v pv lv ca a ha c hc b hb d hd ne
  have s : 1 < a*c := by have := g.1 a ha; have := hc.1; nlinarith
  have t : 1 < b*d := by have := g.1 b hb; have := hd.1; nlinarith
  apply Set.disjoint_left.mpr
  intro m hm km
  have pm : 1 < m := by
    obtain ⟨k,hk,rfl,_⟩ := hm
    nlinarith
  have l := (lexEpP s pm).mp hm
  have r := (lexEpP t pm).mp km
  rcases (prove_claim_9 _ _ s t).1 ⟨m,l,r⟩ with x|x
  case inr => exact ne (breakP (g.1 a ha) (comp a ha) (g.1 b hb) (comp b hb)
      hc hd pv lv (ca a ha) (ca b hb) x (g.2 _ ha _ hb) (g.2 _ hb _ ha))
  · exact ne (breakP (g.1 b hb) (comp b hb) (g.1 a ha) (comp a ha)
      hd hc pv lv (ca b hb) (ca a ha) x (g.2 _ hb _ ha) (g.2 _ ha _ hb)).symm

theorem prove_claim_52 : claim_52 := by
  intro A p c v hv lv u
  constructor
  · rintro x ⟨a,ha,b,hb,rfl⟩
    have := p.1 a ha
    have := hb.1
    nlinarith
  · rintro x ⟨a,ha,b,hb,rfl⟩ y ⟨e,he,f,hf,rfl⟩ ne h
    have dis := prove_claim_14 A p c v hv lv u a ha b hb e he f hf
      (fun eq => ne (congrArg (fun k : ℕ × ℕ => k.1*k.2) eq))
    exact Set.disjoint_left.mp dis h
      (show e*f ∈ epL (e*f) from ⟨1,by decide,by simp,fun r hr hd => (hr.ne_one (Nat.eq_one_of_dvd_one hd)).elim⟩)



def genDomainP : Prop :=
  ∀ S, epDom S → (∃! G, epGen S G) ∧ (epLP S → epGen S S)
lemma leqcP {A} (h : epDom A) : epLA A = Lcover A := by
  ext x
  constructor
  · rintro ⟨a,ha,hm⟩
    have g : 1 < x := by
      obtain ⟨b,hb,rfl,_⟩ := hm
      have := h a ha
      nlinarith
    exact ⟨a,ha,(lexEpP (h a ha) g).mp hm⟩
  · rintro ⟨a,ha,hm⟩
    exact ⟨a,ha,(lexEpP (h a ha) hm.2.1).mpr hm⟩
lemma toGenDomainP : genDomainP := by
  intro S h
  have c : ∀ A, epGen S A ↔ A ⊆ S ∧ lexP A ∧ Lcover A = Lcover S := by
    intro A
    unfold epGen
    apply and_congr_right
    intro sub
    have d : epDom A := fun a ha => h a (sub ha)
    rw [leqcP h,leqcP d]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro t
      exact ⟨d,fun a ha b hb e => by
        by_contra ne
        exact t.2 a ha b hb ne ((lexEpP (d a ha) (d b hb)).mpr e)⟩
    · intro t
      exact ⟨d,fun a ha b hb ne e => ne (t.2 a ha b hb ((lexEpP (d a ha) (d b hb)).mp e))⟩
  exact ⟨(existsUnique_congr c).mpr (prove_restrictedCaseP S h).1,fun l => ⟨Set.Subset.rfl,l,rfl⟩⟩


def readerTenP : Prop :=
  ∀ A, epLP A → ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Disjoint (epL a) (epL b)
lemma readerFortyOneP : ∀ A, epPrim A → epLP A := by
  intro A ha
  have h := prove_claim_41 A ha
  exact ⟨ha.1,fun a x b y ne t => ne (h.2 a x b y ((lexEpP (ha.1 a x) (ha.1 b y)).mp t))⟩
lemma toReaderTenP : readerTenP := by
  intro A ha a x b y ne
  have h : lexP A := by
    refine ⟨ha.1,?_⟩
    intro i hi j hj q
    by_contra w
    exact ha.2 i hi j hj w ((lexEpP (ha.1 i hi) (ha.1 j hj)).mpr q)
  refine Set.disjoint_left.mpr ?_
  intro m u v
  have hm : 1 < m := by
    obtain ⟨k,hk,rfl,_⟩ := u
    have := ha.1 a x
    nlinarith
  exact Set.disjoint_left.mp (prove_claim_10 A h a x b y ne)
    ((lexEpP (ha.1 a x) hm).mp u) ((lexEpP (ha.1 b y) hm).mp v)
def readerMinP : Prop :=
  ∀ A, epDom A → ∀ q : ℕ, Nat.Prime q → epFibre A q = {a ∈ A | a.minFac = q}
lemma toReaderMinP : readerMinP := by
  intro A hA q hq
  have t : epFibre A q = Lsub A q := by
    ext a
    change (a ∈ A ∧ a ∈ epL q) ↔ (a ∈ A ∧ lmul q a)
    exact and_congr_right (fun ha => lexEpP hq.one_lt (hA a ha))
  rw [t,prove_claim_45 A hA q hq]
  ext a
  change (a ∈ A ∧ minP a q) ↔ (a ∈ A ∧ a.minFac = q)
  apply and_congr_right
  intro ha
  constructor
  · rintro ⟨_,dv,sm⟩
    exact le_antisymm (Nat.minFac_le_of_dvd hq.two_le dv)
      (sm _ (Nat.minFac_prime (hA a ha).ne') (Nat.minFac_dvd a))
  · intro e
    subst q
    exact ⟨hq,Nat.minFac_dvd _,fun r pr dv => Nat.minFac_le_of_dvd pr.two_le dv⟩


theorem prove_claim_17 : claim_17 := by
  intro k _ c D d c0 dec h0 _ _ h
  have aux : ∀ i ≤ k, (∑ j ∈ Finset.range i, c (j+1) * d (j+1)) ≤
      (∑ j ∈ Finset.range i, c (j+1) * (D (j+1) - D j)) +
      c i * ((∑ j ∈ Finset.range i, d (j+1)) - D i) := by
    intro i
    induction i with
    | zero => simp [h0]
    | succ i ih =>
      intro il
      have u : i < k := il
      have h' := ih u.le
      have h'' := mul_le_mul_of_nonpos_right (dec i u) (sub_nonpos.mpr (h i u.le))
      simp only [Finset.sum_range_succ]
      linarith only [h',h'']
  exact (aux k le_rfl).trans (le_of_sub_nonneg (by
    have q := mul_nonpos_of_nonneg_of_nonpos (c0 k le_rfl) (sub_nonpos.mpr (h k le_rfl))
    linarith))

lemma epsLog8 : Real.log 8 = 3 * Real.log 2 := by
  have h := Real.log_pow (2:ℝ) 3
  norm_num at h
  exact h
lemma epsExpEulerBound : epE < 1.90 := by
  have h : Real.eulerMascheroniSeq' 8 = 761 / 280 - Real.log 8 := by
    rw [Real.eulerMascheroniSeq']
    norm_num
  have a : Real.eulerMascheroniConstant < 0.64 := by
    linarith [Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 8,epsLog8,Real.log_two_gt_d9]
  have c := Real.add_one_le_exp (Real.log 2 - Real.eulerMascheroniConstant)
  rw [Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ) < 2)] at c
  have b : (1.053:ℝ) ≤ 2 / epE := by
    unfold epE
    linarith [Real.log_two_gt_d9]
  have g := (le_div_iff₀ (show 0 < epE from Real.exp_pos _)).mp b
  linarith
lemma epsLog7Bound : Real.log 7 < 1.96 := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 7/8 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at h
  linarith [epsLog8, Real.log_two_lt_d9]
lemma epsDen7 : epDen 7 = 4/105 := by
  have mx : epMax 7 = 7 := by simp [epMax,(by decide : Nat.Prime 7).primeFactors]
  have h : ((Finset.range 7).filter Nat.Prime) = {2,3,5} := by decide
  rw [epDen,mx,epProd]
  norm_num [h, Finset.prod_insert]
lemma epsMajor7 : epE * epDen 7 < epW 7 := by
  rw [epsDen7, epW]
  norm_num only [Nat.cast_ofNat]
  have p : 0 < Real.log 7 := Real.log_pos (by norm_num)
  apply (lt_div_iff₀ (by positivity)).mpr
  nlinarith only [mul_lt_mul_of_pos_right epsExpEulerBound p,epsLog7Bound]
lemma epsLself (a : ℕ) : a ∈ epL a := by
  refine ⟨1,by norm_num,by simp,?_⟩
  intro p hp h
  exact (hp.not_dvd_one h).elim
theorem refute_claim_60 : ¬ claim_60 := by
  intro bad
  have lp : epLP {7} := by
    simp [epLP,epDom]
  have eq : epFibre {7} 7 = {7} := by
    exact Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr (epsLself 7))
  obtain ⟨s,hs,lt⟩ := bad _ lp 7 (by decide)
  rw [eq] at hs
  let a : (↑({7} : EPSet)) := ⟨7,rfl⟩
  have h : epF {7} (epW 7) := by
    unfold epF epSum
    exact hasSum_single a (fun b hb => False.elim (hb (Subsingleton.elim _ _)))
  rw [hs.unique h,epPrimeMax,max_eq_left epsMajor7.le] at lt
  exact (lt_irrefl _ lt)

lemma epsProdPos (x : ℝ) : 0 < epProd x := by
  apply Finset.prod_pos
  intro p hp
  have a : 1 < (p:ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt
  exact sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < (p:ℝ))).mpr (by simpa using a))
theorem prove_claim_48 : claim_48 := by
  intro p q h _ _ n x hx y hy hxy
  have ple : 0 < (p:ℝ) := by exact_mod_cast h.pos
  have xp := ple.trans hx.1
  have eq : epProd x = epProd y := by
    have sf : (Finset.range ⌈x⌉₊).filter Nat.Prime = (Finset.range ⌈y⌉₊).filter Nat.Prime := by
      ext r
      simp only [Finset.mem_filter,Finset.mem_range,Nat.lt_ceil]
      refine ⟨fun t => ⟨t.1.trans hxy,t.2⟩,?_⟩
      rintro ⟨ry,hr⟩
      refine ⟨?_,hr⟩
      by_contra! a
      have pr : p < r := by exact_mod_cast (lt_of_lt_of_le hx.1 a)
      have rq : r < q := by exact_mod_cast (lt_of_lt_of_le ry hy.2)
      exact n r pr rq hr
    rw [epProd,epProd,sf]
  rw [epMu,epMu,eq]
  exact mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left (Real.log_lt_log xp hxy) (Real.exp_pos _)) (epsProdPos y)




theorem EprWpos (a : ℕ) (ha : 1 < a) : 0 < epW a := by
  have h : 1 < (a : ℝ) := by exact_mod_cast ha
  have hl := Real.log_pos h
  unfold epW
  positivity

theorem EprLogs :
    Summable (fun n : ℕ => 1 / ((n : ℝ) * Real.log n ^ 2)) := by
  refine (summable_condensed_iff_of_eventually_nonneg ?_ ?_).mp ?_
  · apply Eventually.of_forall
    intro n
    change (0 : ℝ) ≤ 1 / ((n:ℝ) * Real.log n ^ 2)
    positivity
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have h := Real.log_pos hn'
    have hnp : 0 < (n : ℝ) := by linarith
    have hle : (n:ℝ) ≤ ((n+1 : ℕ):ℝ) := by exact_mod_cast Nat.le_succ n
    have hlog := Real.log_le_log hnp hle
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul hle (pow_le_pow_left₀ h.le hlog _) (sq_nonneg _) (by positivity))
  · have h₀ : Summable (fun n : ℕ => 1 / (n:ℝ)^2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    refine (h₀.mul_right (1 / Real.log 2 ^ 2)).congr ?_
    intro n
    push_cast
    rw [Real.log_pow]
    have hp : (2:ℝ)^n ≠ 0 := by positivity
    simp only [one_div, mul_inv_rev, mul_pow]
    calc
      _ = ((2:ℝ)^n * ((2:ℝ)^n)⁻¹) * (((n:ℝ)^2)⁻¹ * (Real.log 2 ^ 2)⁻¹) := by rw [mul_inv_cancel₀ hp, one_mul]
      _ = _ := by ring

theorem EprP : Summable (fun p : epP => epW p.val) := by
  let e : ℕ ≃ epP := {
    toFun := fun n => ⟨Nat.nth Nat.Prime n, Nat.prime_nth_prime n⟩
    invFun := fun p => Nat.primeCounting' p.val
    left_inv := Nat.primeCounting'_nth_eq
    right_inv := fun p => Subtype.ext (Nat.nth_count (show Nat.Prime p.val from p.property)) }
  refine e.summable_iff.mp ?_
  refine (EprLogs.mul_left (Real.log 4 + 1)).of_norm_bounded_eventually_nat ?_
  obtain ⟨X,hX⟩ := eventually_atTop.1 (Chebyshev.eventually_primeCounting_le (show (0:ℝ) < 1 by norm_num))
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop ⌈X⌉₊] with n hn hnX
  let p := Nat.nth Nat.Prime n
  change ‖epW p‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_pos (EprWpos p (Nat.prime_nth_prime n).one_lt)]
  have hne : 1 < n := hn
  have hnp : n ≤ p := (Nat.le_add_right n 2).trans (Nat.add_two_le_nth_prime n)
  have hnR : 1 < (n:ℝ) := by exact_mod_cast hne
  have hnpR : (n:ℝ) ≤ p := by exact_mod_cast hnp
  have hpp := hnR.trans_le hnpR
  have hln := Real.log_pos hnR
  have hlp := Real.log_pos hpp
  have hl := Real.log_le_log (by linarith) hnpR
  have hCp := hX (p:ℝ) ((Nat.le_of_ceil_le hnX).trans hnpR)
  rw [Nat.floor_natCast] at hCp
  have hπ : n ≤ Nat.primeCounting p := calc
    n = Nat.primeCounting' p := (Nat.primeCounting'_nth_eq n).symm
    _ ≤ Nat.primeCounting' (p+1) := Nat.monotone_primeCounting' (Nat.le_succ _)
  have hπR : (n:ℝ) ≤ Nat.primeCounting p := by exact_mod_cast hπ
  have hb := (le_div_iff₀ hlp).mp (hπR.trans hCp)
  unfold epW
  field_simp
  calc
    _ ≤ (n:ℝ) * Real.log p ^ 2 := by gcongr
    _ = (n:ℝ) * Real.log p * Real.log p := by ring
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hb hlp.le]




theorem EprEqv (h45 : readerMinP) (A Q : EPSet) (hA : epDom A)
    (hQ : Q ⊆ epP) (hmin : ∀ a ∈ A, a.minFac ∈ Q)
    : ∃ e : (Σ p : Q, epFibre A p.val) ≃ A, ∀ z, (e z).val = z.2.val := by
  let f : (Σ p : Q, epFibre A p.val) → A :=
    fun z => ⟨z.2.val, z.2.property.1⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨p,a⟩ ⟨q,b⟩ h
      have ea : a.val = b.val := congrArg Subtype.val h
      have hp := ((Set.ext_iff.mp (h45 A hA p.val (hQ p.property)) a.val).mp a.property).2
      have hq := ((Set.ext_iff.mp (h45 A hA q.val (hQ q.property)) b.val).mp b.property).2
      have e : p = q := Subtype.ext (hp.symm.trans ((congrArg Nat.minFac ea).trans hq))
      subst q
      exact congrArg (fun c => Sigma.mk p c) (Subtype.ext ea)
    · intro a
      let p : Q := ⟨a.val.minFac, hmin _ a.property⟩
      have ha : a.val ∈ epFibre A p.val := by
        rw [h45 A hA p.val (hQ p.property)]
        exact ⟨a.property,rfl⟩
      exact ⟨⟨p,⟨a.val,ha⟩⟩,rfl⟩
  exact ⟨Equiv.ofBijective f hf,fun _ => rfl⟩

theorem EprSplit (h45 : readerMinP) (A Q : EPSet) (hA : epDom A)
    (hQ : Q ⊆ epP) (hmin : ∀ a ∈ A, a.minFac ∈ Q)
    (hb : ∀ p ∈ Q, ∃ s, epF (epFibre A p) s ∧ s ≤ epW p) :
    (∃ (s : ℝ) (u : ℕ → ℝ), epF A s ∧
      (∀ p ∈ Q, epF (epFibre A p) (u p)) ∧ epSum Q u s) ∧ epLE A Q := by
  obtain ⟨e,he⟩ := EprEqv h45 A Q hA hQ hmin
  let w : (Σ p : Q, epFibre A p.val) → ℝ := fun z => epW z.2.val
  let u := fun p : ℕ => ∑' a : epFibre A p, epW a.val
  have hsum : ∀ p ∈ Q, epF (epFibre A p) (u p) ∧ u p ≤ epW p := by
    intro p hp
    obtain ⟨s,hs,hu⟩ := hb p hp
    have he : u p = s := HasSum.tsum_eq hs
    rw [he]
    exact ⟨hs,hu⟩
  have hQ' : Summable (fun p : Q => epW p.val) := by
    let incl : Q → epP := fun p => ⟨p.val,hQ p.property⟩
    have hi : Function.Injective incl := fun _ _ h => Subtype.ext (congrArg (fun y : epP => y.val) h)
    have H := EprP.comp_injective hi
    exact H
  have hle : ∀ p : Q, u p.val ≤ epW p.val := fun p => (hsum _ p.property).2
  have hu : Summable (fun p : Q => u p.val) := by
    refine Summable.of_nonneg_of_le ?_ hle hQ'
    intro p
    unfold u
    exact tsum_nonneg fun a => (EprWpos _ (hA _ a.property.1)).le
  have hs : Summable w := by
    refine (summable_sigma_of_nonneg (f := w) (fun z => (EprWpos _ (hA _ z.2.property.1)).le)).mpr ?_
    exact ⟨fun p => HasSum.summable (hsum _ p.property).1,hu⟩
  have hAS : epF A (∑' p : Q, u p.val) := by
    unfold epF epSum
    refine e.hasSum_iff.mp ?_
    simp only [Function.comp_def,he]
    have h := hs.hasSum
    rw [hs.tsum_sigma] at h
    exact h
  exact ⟨⟨_,u,hAS,fun p hp => (hsum p hp).1,hu.hasSum⟩,
         ⟨_,_,hAS,hQ'.hasSum,hu.tsum_le_tsum hle hQ'⟩⟩

theorem prove_claim_37 : claim_37 := by
  have h45 := toReaderMinP
  intro h
  have S := fun A (ha : epPrim A) =>
    EprSplit h45 A epP ha.1 (Set.Subset.refl _)
      (fun a hA => Nat.minFac_prime (ha.1 a hA).ne')
      (fun p hp => h p hp A ha)
  exact ⟨fun A ha => (S A ha).1,fun A ha => (S A ha).2⟩

theorem prove_claim_63 : claim_63 := by
  have h45 := toReaderMinP
  intro h3 A ha _ Q hQ
  have hr : epRestricted (epNk 1) Q = Q := by
    ext n
    constructor
    · rintro ⟨⟨hn,hm⟩,h⟩
      obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp hm
      have hnp := Nat.prod_primeFactorsList (show n ≠ 0 by omega)
      rw [hp,List.prod_singleton] at hnp
      subst p
      exact h n (Nat.prime_of_mem_primeFactorsList (by rw [hp]; simp)) (dvd_refl n)
    · intro hn
      have hp := (hQ n hn).1
      refine ⟨⟨hp.one_lt, by simp [epOm,Nat.primeFactorsList_prime hp]⟩,?_⟩
      intro p hpp hpn
      have he := (hp.eq_one_or_self_of_dvd p hpn).resolve_left hpp.ne_one
      rwa [he]
  rw [hr]
  have har : epPrim (epRestricted A Q) :=
    ⟨fun a h => ha.1 a h.1, fun a h b k hab => ha.2 a h.1 b k.1 hab⟩
  refine (EprSplit h45 (epRestricted A Q) Q har.1 (fun p hp => (hQ p hp).1) ?_ ?_).2
  · exact fun a h => h.2 _ (Nat.minFac_prime (har.1 a h).ne') (Nat.minFac_dvd _)
  · exact fun p hp => h3 _ har p (hQ p hp).1 (hQ p hp).2




theorem EprHigh (g : ℝ → ℝ) (a b : ℝ) (h : ∀ᶠ x in atTop, a ≤ g x ∧ g x ≤ b) :
    epHigh g (limsup g atTop) := by
  have hl : IsBoundedUnder (· ≥ ·) atTop g := ⟨a,h.mono fun x hx => hx.1⟩
  have hu : IsBoundedUnder (· ≤ ·) atTop g := ⟨b,h.mono fun x hx => hx.2⟩
  constructor
  · intro ε hε
    apply eventually_atTop.1
    have he := eventually_lt_of_limsup_lt (lt_add_of_pos_right (limsup g atTop) hε) hu
    exact he.mono fun x hx => hx.le
  · intro ε hε X
    have he := frequently_lt_of_lt_limsup hl.isCoboundedUnder_le
      (sub_lt_self (limsup g atTop) hε)
    obtain ⟨x,hx,hx'⟩ := (he.and_eventually (eventually_ge_atTop X)).exists
    exact ⟨x,hx',hx.le⟩

theorem EprBi (g : ℝ → ℝ) (b : ℝ) (h : ∀ᶠ x in atTop, 0 ≤ g x ∧ g x ≤ b) :
    (∃ x, epHigh g x) ∧ (∃ y, epLow g y) := by
  refine ⟨⟨_,EprHigh g 0 b h⟩,⟨-limsup (fun x => -g x) atTop,?_⟩⟩
  unfold epLow
  rw [neg_neg]
  exact EprHigh _ (-b) (-0) (h.mono fun _ hx => ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩)

theorem EprLogStep {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b-a)/b ≤ Real.log b - Real.log a := by
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h
  rw [sub_div,div_self hb.ne']
  linarith

theorem EprTel (w : ℕ → ℝ) (H : ℝ → ℝ) (n : ℕ) (hn : 2 ≤ n)
    (step : ∀ m : ℕ, 2 ≤ m → w (m+1) ≤ H (m+1) - H m) :
    ∑ j ∈ Finset.Icc 1 n, w j ≤ (∑ j ∈ Finset.Icc 1 2, w j) - H 2 + H n := by
  induction n, hn using Nat.le_induction with
  | base => push_cast; linarith
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    linarith [step n hn]

theorem EprTelD (A : EPSet) (w : ℕ → ℝ) (H : ℝ → ℝ)
    (wn : ∀ n : ℕ, 1 ≤ n → 0 ≤ w n)
    (mono : MonotoneOn H (Set.Ici 2)) (ht : Tendsto H atTop atTop)
    (step : ∀ m : ℕ, 2 ≤ m → w (m+1) ≤ H (m+1) - H m) :
    let g := fun x => (∑ j ∈ epSeg x A, w j) / H x
    (∃ z, epHigh g z) ∧ (∃ z, epLow g z) := by
  let b := (∑ j ∈ Finset.Icc 1 2, w j) - H 2
  apply EprBi _ 2
  filter_upwards [eventually_ge_atTop 2,ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop b)] with x hx hx1 hxb
  have hp : 0 < H x := lt_of_lt_of_le zero_lt_one hx1
  have hx' : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; exact hx)
  have fl : (2:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hx'
  have hH : H ⌊x⌋₊ ≤ H x := mono fl hx (Nat.floor_le (by linarith))
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun j hj => wn j
     (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1) hp.le
  · apply (div_le_iff₀ hp).mpr
    calc
      _ ≤ ∑ j ∈ Finset.Icc 1 ⌊x⌋₊, w j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j hj _ => wn j (Finset.mem_Icc.mp hj).1)
      _ ≤ b + H ⌊x⌋₊ := EprTel w H _ hx' step
      _ ≤ _ := by change b ≤ H x at hxb; linarith

theorem prove_claim_42 : claim_42 := by
  intro A _ f hf
  rcases hf with rfl|rfl|hf
  · have h := EprTelD A (fun _ => 1) id (by simp) (fun _ _ _ _ h => h) tendsto_id
      (by intros; simp)
    unfold epRaw
    simpa using h
  · exact EprTelD A (fun n => 1 / (n:ℝ)) Real.log (fun _ _ => by positivity)
      (fun a ha b _ hab => Real.log_le_log (lt_of_lt_of_le zero_lt_two ha) hab)
      Real.tendsto_log_atTop (by
        intro m hm
        have h : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
        push_cast
        simpa only [add_sub_cancel_left] using EprLogStep h (show 0 < (m:ℝ)+1 by positivity))
  · have he : f = epLL := hf
    subst f
    refine EprTelD (A ∩ Set.Ioi 1) epW (fun x => Real.log (Real.log x)) ?_ ?_
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop) ?_
    · intro n hn
      have h := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
      unfold epW
      positivity
    · intro a ha b _ hab
      have h : (2:ℝ) ≤ a := ha
      exact Real.log_le_log (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) hab)
    · intro m hm
      have h : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
      have h' : 1 < (m:ℝ)+1 := by linarith
      have hs := EprLogStep (Real.log_pos h) (Real.log_pos h')
      have h0 : 0 < (m:ℝ) := by linarith
      have h1 : 0 < (m:ℝ)+1 := by linarith
      have hd := EprLogStep h0 h1
      rw [add_sub_cancel_left] at hd
      unfold epW
      push_cast
      rw [← div_div]
      exact (div_le_div_of_nonneg_right hd (Real.log_pos h').le).trans hs




theorem EprDenDiff (n : ℕ) : epProd n - epProd (↑(n+1 : ℕ)) =
    if Nat.Prime n then epDen n else 0 := by
  by_cases hp : Nat.Prime n
  · rw [if_pos hp,epDen,show epMax n = n by simp [epMax,hp.primeFactors]]
    unfold epProd
    rw [Nat.ceil_natCast,Nat.ceil_natCast,Finset.range_add_one,Finset.filter_insert,
      if_pos hp,Finset.prod_insert (by simp)]
    ring
  · unfold epProd
    rw [Nat.ceil_natCast,Nat.ceil_natCast,Finset.range_add_one,Finset.filter_insert,
      if_neg hp,if_neg hp,sub_self]

theorem EprDenSummable : Summable (fun p : epP => epDen p.val) := by
  let u := fun n : ℕ => epProd n - epProd (↑(n+1 : ℕ))
  have hs : Summable u := by
    refine summable_of_sum_range_le (c := epProd 0) ?_ ?_
    · intro n
      unfold u
      rw [EprDenDiff]
      split
      · exact div_nonneg (epsProdPos _).le (by positivity)
      · exact le_rfl
    · intro n
      have h := Finset.sum_range_sub' (fun k : ℕ => epProd k) n
      unfold u
      rw [h,Nat.cast_zero]
      exact sub_le_self _ (epsProdPos _).le
  have hh := hs.comp_injective (show Function.Injective (fun p : epP => p.val) from Subtype.coe_injective)
  refine hh.congr ?_
  intro p
  change u p.val = _
  exact (EprDenDiff p.val).trans (if_pos p.property)

theorem EprTwoLt : epW 2 < epE / 2 := by
  have hE : 3/2 < epE := by
    unfold epE
    linarith [Real.one_half_lt_eulerMascheroniConstant,Real.add_one_le_exp Real.eulerMascheroniConstant]
  have hl : 2 / 3 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  unfold epW
  norm_num only [Nat.cast_ofNat]
  apply (div_lt_iff₀ (by linarith : 0 < 2 * Real.log 2)).mpr
  nlinarith

theorem prove_claim_57 : claim_57 := by
  have he : 0 < epE := Real.exp_pos _
  have hs : Summable (fun p : epP => epPrimeMax p.val) := by
    refine Summable.of_nonneg_of_le ?_ ?_ (EprP.add (EprDenSummable.mul_left epE))
    · intro p
      exact (EprWpos _ (show Nat.Prime p.val from p.property).one_lt).le.trans (le_max_left _ _)
    · intro p
      have hw := EprWpos _ (show Nat.Prime p.val from p.property).one_lt
      have hd : 0 ≤ epDen p.val := div_nonneg (epsProdPos _).le (by positivity)
      exact max_le (le_add_of_nonneg_right (mul_nonneg he.le hd)) (le_add_of_nonneg_left hw.le)
  let x : epP := ⟨2,Nat.prime_two⟩
  let g := fun p : epP => if p = x then epE/2 - epW 2 else 0
  have hg : HasSum g (epE/2 - epW 2) := by
    have h := hasSum_single (f := g) x (fun p hp => if_neg hp)
    simpa [g] using h
  have hD : epDen 2 = 1/2 := by
    have h : ((Finset.range 2).filter Nat.Prime) = ∅ := by decide
    rw [epDen,show epMax 2 = 2 by simp [epMax,Nat.prime_two.primeFactors],epProd]
    norm_num [h]
  have hcmp : ∀ p : epP, epW p.val + g p ≤ epPrimeMax p.val := by
    intro p
    by_cases hp : p = x
    · subst p
      unfold g epPrimeMax
      rw [if_pos rfl]
      apply le_trans _ (le_max_right _ _)
      change epW 2 + _ ≤ epE * epDen 2
      rw [hD]
      linarith
    · unfold g
      rw [if_neg hp,add_zero]
      exact le_max_left _ _
  have h := hasSum_le hcmp (EprP.hasSum.add hg) hs.hasSum
  refine ⟨_,_,EprP.hasSum,hs.hasSum,?_⟩
  constructor <;> linarith [EprTwoLt]




def EprRough (a : ℕ) (S : Finset ℕ) : EPSet := {n | ∃ b : ℕ, 0 < b ∧
  n = b * a ∧ ∀ p ∈ S, ¬ p ∣ b}

theorem EprSegUnion {A B : EPSet} (h : Disjoint A B) (x : ℝ) :
    epRaw (A ∪ B) x = epRaw A x + epRaw B x := by
  have he : epSeg x (A ∪ B) = epSeg x A ∪ epSeg x B := by
    ext n
    simp only [epSeg,Finset.mem_filter,Set.mem_union,Finset.mem_union,and_or_left]
  have hd : Disjoint (epSeg x A) (epSeg x B) := by
    refine Finset.disjoint_left.mpr ?_
    intro k ha hb
    exact Set.disjoint_left.mp h (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  unfold epRaw
  rw [he,Finset.card_union_of_disjoint hd,Nat.cast_add,add_div]

theorem EprRoughZero {a : ℕ} (ha : 0 < a) {x : ℝ} (hx : 0 ≤ x) :
    epRaw (EprRough a ∅) x = (⌊x / (a:ℝ)⌋₊:ℝ) / x := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have he : epSeg x (EprRough a ∅) =
      (Finset.Icc 1 ⌊x / (a:ℝ)⌋₊).image (fun b : ℕ => b * a) := by
    ext n
    rw [epSeg,Finset.mem_filter]
    simp only [EprRough,Set.mem_ofPred_eq,Finset.mem_image,
      Finset.mem_Icc,Nat.le_floor_iff hx,Nat.le_floor_iff (div_nonneg hx ha'.le),
      le_div_iff₀ ha']
    constructor
    · rintro ⟨⟨_,h⟩,b,hb,rfl,_⟩
      exact ⟨b,⟨hb,by simpa only [Nat.cast_mul] using h⟩,rfl⟩
    · rintro ⟨b,⟨hb,h⟩,rfl⟩
      exact ⟨⟨Nat.mul_pos hb ha,by simpa only [Nat.cast_mul] using h⟩,b,hb,rfl,by simp⟩
  unfold epRaw
  rw [he,Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right ha h)]
  simp

theorem EprRoughZeroD {a : ℕ} (ha : 0 < a) : epNatD (EprRough a ∅) (1/(a:ℝ)) := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hlim : Tendsto (fun x : ℝ => 1/(a:ℝ)-1/x) atTop (𝓝 (1/(a:ℝ))) := by
    simpa using ((tendsto_const_nhds (x := 1/(a:ℝ))).sub
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_id))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [EprRoughZero ha hx.le]
    have h := Nat.lt_floor_add_one (x / (a:ℝ))
    have he : 1 / (a:ℝ) - 1 / x = (x / a - 1) / x := by field_simp
    rw [he]
    exact div_le_div_of_nonneg_right (by linarith) hx.le
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [EprRoughZero ha hx.le]
    calc
      _ ≤ (x / a) / x := div_le_div_of_nonneg_right (Nat.floor_le (div_nonneg hx.le ha'.le)) hx.le
      _ = _ := by field_simp

theorem EprRoughInsert {a p : ℕ} {S : Finset ℕ} (ha : 0 < a) (hp : Nat.Prime p)
    (hS : ∀ q ∈ S, Nat.Prime q) (hnot : p ∉ S) :
    EprRough a S = EprRough a (insert p S) ∪ EprRough (p*a) S ∧
    Disjoint (EprRough a (insert p S)) (EprRough (p*a) S) := by
  constructor
  · ext n
    constructor
    · rintro ⟨b,hb,rfl,h⟩
      by_cases hb' : p ∣ b
      · right
        obtain ⟨d,rfl⟩ := hb'
        refine ⟨d,Nat.pos_of_mul_pos_left hb,by ring,?_⟩
        intro q hq hqd
        exact h q hq (dvd_mul_of_dvd_right hqd p)
      · left
        refine ⟨b,hb,rfl,?_⟩
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl|hqs
        · exact hb'
        · exact h q hqs
    · rintro (⟨b,hb,rfl,h⟩|⟨d,hd,rfl,h⟩)
      · exact ⟨b,hb,rfl,fun q hq => h q (Finset.mem_insert_of_mem hq)⟩
      · refine ⟨d*p,Nat.mul_pos hd hp.pos,by ring,?_⟩
        intro q hq hqd
        rcases (hS q hq).dvd_mul.mp hqd with h₁|h₂
        · exact h q hq h₁
        · exact hnot (((hp.eq_one_or_self_of_dvd q h₂).resolve_left (hS q hq).ne_one) ▸ hq)
  · refine Set.disjoint_left.mpr ?_
    rintro n ⟨b,_,hb,h⟩ ⟨d,_,hd,_⟩
    have hbd : b = d*p := Nat.eq_of_mul_eq_mul_right ha (by rw [← hb,hd,mul_assoc])
    exact h p (Finset.mem_insert_self _ _) (hbd.symm ▸ dvd_mul_left p d)

theorem EprRoughD (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    ∀ a : ℕ, 0 < a → epNatD (EprRough a S) ((∏ p ∈ S, (1-1/(p:ℝ))) / (a:ℝ)) := by
  induction S using Finset.induction_on with
  | empty =>
    intro a ha
    rw [Finset.prod_empty]
    exact EprRoughZeroD ha
  | @insert p S hnot ih =>
    intro a ha
    have hp := hS p (Finset.mem_insert_self _ _)
    have hs := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨he,hd⟩ := EprRoughInsert ha hp hs hnot
    have hi := ih hs
    have hl := Tendsto.sub (hi a ha) (hi (p*a) (Nat.mul_pos hp.pos ha))
    have hfun : (fun x => epRaw (EprRough a S) x - epRaw (EprRough (p*a) S) x) =
        epRaw (EprRough a (insert p S)) := by
      funext x
      rw [he,EprSegUnion hd,add_sub_cancel_right]
    rw [hfun] at hl
    unfold epNatD
    convert hl using 2
    rw [Finset.prod_insert hnot,Nat.cast_mul]
    have hp' := hp.pos
    field_simp

theorem EprSingleD (a : ℕ) (ha : 1 < a) : epNatD (epL a) (epDen a) := by
  have he : epL a = EprRough a ((Finset.range (epMax a)).filter Nat.Prime) := by
    ext n
    constructor
    · rintro ⟨b,hb,rfl,h⟩
      refine ⟨b,hb,rfl,?_⟩
      intro p hp hd
      obtain ⟨hlt,hpr⟩ := Finset.mem_filter.mp hp
      exact (not_lt.mpr (h p hpr hd)) (Finset.mem_range.mp hlt)
    · rintro ⟨b,hb,rfl,h⟩
      exact ⟨b,hb,rfl,fun p hp hd => le_of_not_gt fun hl =>
        h p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl,hp⟩) hd⟩
  rw [he,epDen,epProd,Nat.ceil_natCast]
  exact EprRoughD _ (fun _ h => (Finset.mem_filter.mp h).2) _ (by omega)




def EprUnion (A : EPSet) (s : Finset A) : EPSet := {n | ∃ a ∈ s, n ∈ epL a.val}

theorem EprRawMono {A B : EPSet} (h : A ⊆ B) {x : ℝ} (hx : 0 ≤ x) :
    epRaw A x ≤ epRaw B x := by
  have hs : epSeg x A ⊆ epSeg x B := by
    intro n hn
    obtain ⟨hn',hn''⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hn',h hn''⟩
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hs)) hx

theorem EprRawB (A : EPSet) {x : ℝ} (hx : 0 < x) : 0 ≤ epRaw A x ∧ epRaw A x ≤ 1 := by
  unfold epRaw
  refine ⟨by positivity,(div_le_iff₀ hx).mpr ?_⟩
  rw [one_mul]
  have hs := Finset.card_le_card (show epSeg x A ⊆ Finset.Icc 1 ⌊x⌋₊ from Finset.filter_subset _ _)
  have hk : (epSeg x A).card ≤ ⌊x⌋₊ := by simpa using hs
  exact (Nat.cast_le.mpr hk).trans (Nat.floor_le hx.le)

theorem EprFinite (h10 : readerTenP) (A : EPSet) (ha : epLP A) (s : Finset A) (x : ℝ) :
    epRaw (EprUnion A s) x = ∑ a ∈ s, epRaw (epL a.val) x := by
  induction s using Finset.induction_on with
  | empty =>
    simp [EprUnion,epRaw,epSeg]
  | @insert a s has ih =>
    have he : EprUnion A (insert a s) = epL a.val ∪ EprUnion A s := by
      ext n
      simp [EprUnion]
    have hd : Disjoint (epL a.val) (EprUnion A s) := by
      refine Set.disjoint_left.mpr ?_
      rintro n hn ⟨b,hb,hnb⟩
      have hab : a.val ≠ b.val := fun he' => has ((Subtype.ext he' : a = b).symm ▸ hb)
      exact Set.disjoint_left.mp (h10 _ ha _ a.property _ b.property hab) hn hnb
    rw [he,EprSegUnion hd,Finset.sum_insert has,ih]

theorem EprFiniteD (h10 : readerTenP) (A : EPSet) (ha : epLP A) (s : Finset A) :
    epNatD (EprUnion A s) (∑ a ∈ s, epDen a.val) := by
  have hsum : Tendsto (fun x => ∑ a ∈ s, epRaw (epL a.val) x) atTop
      (𝓝 (∑ a ∈ s, epDen a.val)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℝ)))
    | @insert a s has ih =>
      simp only [Finset.sum_insert has]
      exact Tendsto.add (EprSingleD a.val (ha.1 _ a.property)) ih
  have he := funext (EprFinite h10 A ha s)
  unfold epNatD
  rw [he]
  exact hsum

theorem EprDensSum (h10 : readerTenP) (A : EPSet) (ha : epLP A) :
    Summable (fun a : A => epDen a.val) ∧ (∑' a : A, epDen a.val) ≤ 1 := by
  have hn : 0 ≤ (fun a : A => epDen a.val) := by
    intro a
    exact div_nonneg (epsProdPos _).le (by positivity)
  have h : ∀ s : Finset A, (∑ a ∈ s, epDen a.val) ≤ 1 := by
    intro s
    refine le_of_tendsto (EprFiniteD h10 A ha s) ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact (EprRawB _ hx).2
  exact ⟨summable_of_sum_le hn h,Real.tsum_le_of_sum_le hn h⟩

theorem prove_claim_40 : claim_40 := by
  have h10 := toReaderTenP
  have h41 := readerFortyOneP
  refine ⟨EprSingleD,?_⟩
  intro A ha
  obtain ⟨hs,hl⟩ := EprDensSum h10 A (h41 A ha)
  exact ⟨h10 _ (h41 A ha),_,hs.hasSum,hl⟩




theorem EprMultiple {a n : ℕ} (ha : 1 < a) (hn : n ∈ epL a) : 1 ≤ a ∧ a ≤ n := by
  obtain ⟨b,hb,rfl,_⟩ := hn
  exact ⟨ha.le,by simpa using Nat.mul_le_mul_right a (show 1 ≤ b from hb)⟩

theorem EprRawTS (h10 : readerTenP) (A : EPSet) (ha : epLP A) (x : ℝ) :
    (∑' a : A, epRaw (epL a.val) x) = epRaw (epLA A) x := by
  let s : Finset A := (Finset.Icc 1 ⌊x⌋₊).subtype (fun n => n ∈ A)
  have hs : ∀ a : A, ∀ n ∈ epSeg x (epL a.val), a ∈ s := by
    intro a n hn
    obtain ⟨hn,hna⟩ := Finset.mem_filter.mp hn
    obtain ⟨hl,hu⟩ := EprMultiple (ha.1 _ a.property) hna
    exact Finset.mem_subtype.mpr (Finset.mem_Icc.mpr ⟨hl,hu.trans (Finset.mem_Icc.mp hn).2⟩)
  have he : epSeg x (EprUnion A s) = epSeg x (epLA A) := by
    ext n
    rw [epSeg,epSeg,Finset.mem_filter,Finset.mem_filter]
    constructor
    · rintro ⟨hn,a,_,hna⟩
      exact ⟨hn,a.val,a.property,hna⟩
    · rintro ⟨hn,a,hA,hna⟩
      exact ⟨hn,⟨a,hA⟩,hs ⟨a,hA⟩ n (Finset.mem_filter.mpr ⟨hn,hna⟩),hna⟩
  have hz : ∀ a : A, a ∉ s → epRaw (epL a.val) x = 0 := by
    intro a h
    have h0 : epSeg x (epL a.val) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun n hn => h (hs a n hn)
    simp [epRaw,h0]
  rw [(hasSum_sum_of_ne_finset_zero hz).tsum_eq,← EprFinite h10 A ha s x]
  unfold epRaw
  rw [he]

theorem EprRawUB (a : ℕ) (ha : 1 < a) {x : ℝ} (hx : 0 < x) :
    ‖epRaw (epL a) x‖ ≤ 1/(a:ℝ) := by
  rw [Real.norm_eq_abs,abs_of_nonneg (EprRawB _ hx).1]
  have h : epL a ⊆ EprRough a ∅ := by
    rintro n ⟨b,hb,rfl,_⟩
    exact ⟨b,hb,rfl,by simp⟩
  have ha' : 0 < a := by omega
  refine (EprRawMono h hx.le).trans ?_
  rw [EprRoughZero ha' hx.le]
  calc
    _ ≤ (x / a) / x := div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) hx.le
    _ = _ := by field_simp

theorem EprLowerAux (f g : ℝ → ℝ) (u v : ℝ)
    (ht : Tendsto f atTop (𝓝 u)) (hl : epLow g v)
    (h : ∀ᶠ x in atTop, f x ≤ g x) : u ≤ v := by
  by_contra! bad
  let ε := (u-v)/3
  have he : 0 < ε := by unfold ε; linarith
  have he' : u - ε < u := sub_lt_self _ he
  obtain ⟨X,hX⟩ := eventually_atTop.1 ((ht.eventually (lt_mem_nhds he')).and h)
  obtain ⟨x,hx,hl'⟩ := hl.2 ε he X
  obtain ⟨hx₁,hx₂⟩ := hX x hx
  change u - ε < f x at hx₁
  change -v - ε ≤ -g x at hl'
  unfold ε at *
  linarith

theorem prove_claim_28 : claim_28 := by
  have h10 := toReaderTenP
  intro A ha
  have hs := (EprDensSum h10 A ha).1
  obtain ⟨l,hl⟩ := (EprBi (epRaw (epLA A)) 1
    ((eventually_gt_atTop (0:ℝ)).mono fun _ hx => EprRawB _ hx)).2
  refine ⟨_,l,hs.hasSum,hl,?_,?_⟩
  · refine hs.tsum_le_of_sum_le ?_
    intro s
    refine EprLowerAux _ _ _ _ (EprFiniteD h10 A ha s) hl ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    apply EprRawMono _ hx.le
    rintro n ⟨a,_,hna⟩
    exact ⟨a.val,a.property,hna⟩
  · intro h
    have ht := tendsto_tsum_of_dominated_convergence
      (f := fun (x:ℝ) (a:A) => epRaw (epL a.val) x) (g := fun a : A => epDen a.val)
      h (fun a => EprSingleD a.val (ha.1 _ a.property))
      ((eventually_gt_atTop (0:ℝ)).mono fun _ hx a => EprRawUB _ (ha.1 _ a.property) hx)
    have he := funext (EprRawTS h10 A ha)
    rw [he] at ht
    exact ht




noncomputable def EprWeight (A : EPSet) (x : ℝ) : ℝ := ∑ n ∈ epSeg x A, 1/(n:ℝ)
noncomputable def EprH (S : Finset ℕ) (x : ℝ) : ℝ := EprWeight (EprRough 1 S) x

theorem EprWUnion {A B : EPSet} (h : Disjoint A B) (x : ℝ) :
    EprWeight (A ∪ B) x = EprWeight A x + EprWeight B x := by
  have he : epSeg x (A ∪ B) = epSeg x A ∪ epSeg x B := by
    ext n
    simp only [epSeg,Finset.mem_filter,Set.mem_union,Finset.mem_union,and_or_left]
  have hd : Disjoint (epSeg x A) (epSeg x B) := by
    refine Finset.disjoint_left.mpr ?_
    intro k ha hb
    exact Set.disjoint_left.mp h (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  unfold EprWeight
  rw [he,Finset.sum_union hd]

theorem EprScale {a : ℕ} (ha : 0 < a) (S : Finset ℕ) {x : ℝ} (hx : 0 ≤ x) :
    EprWeight (EprRough a S) x = EprH S (x/a) / (a:ℝ) := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have he : epSeg x (EprRough a S) =
      (epSeg (x / a) (EprRough 1 S)).image (fun b : ℕ => b * a) := by
    ext n
    rw [epSeg,Finset.mem_filter,Finset.mem_image]
    simp only [epSeg,Finset.mem_filter,Finset.mem_Icc,Nat.le_floor_iff hx,
      Nat.le_floor_iff (div_nonneg hx ha'.le),le_div_iff₀ ha']
    constructor
    · rintro ⟨⟨_,h⟩,b,hb,rfl,hS⟩
      exact ⟨b,⟨⟨hb,by simpa only [Nat.cast_mul] using h⟩,b,hb,by simp,hS⟩,rfl⟩
    · rintro ⟨b,⟨⟨hb,h⟩,d,_,hd,hS⟩,rfl⟩
      rw [mul_one] at hd
      subst d
      exact ⟨⟨Nat.mul_pos hb ha,by simpa only [Nat.cast_mul] using h⟩,b,hb,rfl,hS⟩
  unfold EprH EprWeight
  rw [he,Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right ha h),Finset.sum_div]
  simp only [Nat.cast_mul,div_mul_eq_div_div]

theorem EprHPos (S : Finset ℕ) (x : ℝ) : 0 ≤ EprH S x := by
  unfold EprH EprWeight
  exact Finset.sum_nonneg fun _ _ => by positivity

theorem EprHMono (S : Finset ℕ) : Monotone (EprH S) := by
  intro x y h
  unfold EprH EprWeight
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro n hn
  obtain ⟨hn,hf⟩ := Finset.mem_filter.mp hn
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl,hu.trans (Nat.floor_mono h)⟩,hf⟩

theorem EprHRec {S : Finset ℕ} {p : ℕ} (hp : Nat.Prime p) (hS : ∀ q ∈ S, Nat.Prime q)
    (hnot : p ∉ S) {x : ℝ} (hx : 0 ≤ x) :
    EprH S x = EprH (insert p S) x + EprH S (x/p) / (p:ℝ) := by
  obtain ⟨heu,hdu⟩ := EprRoughInsert (show 0 < 1 by decide) hp hS hnot
  rw [mul_one] at heu hdu
  conv_lhs => unfold EprH
  rw [heu,EprWUnion hdu,EprScale hp.pos S hx]
  rfl

theorem EprHEmp (x : ℝ) : EprH ∅ x = harmonic ⌊x⌋₊ := by
  have he : epSeg x (EprRough 1 ∅) = Finset.Icc 1 ⌊x⌋₊ := by
    apply Finset.filter_true_of_mem
    intro n hn
    exact ⟨n,(Finset.mem_Icc.mp hn).1,by simp,by simp⟩
  unfold EprH EprWeight
  rw [he,harmonic_eq_sum_Icc]
  simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]

theorem EprWeightZeroD {a : ℕ} (ha : 0 < a) :
    Tendsto (epLog (EprRough a ∅)) atTop (𝓝 (1/(a:ℝ))) := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hlim (c : ℝ) : Tendsto (fun x : ℝ => ((Real.log x + c)/a)/Real.log x)
      atTop (𝓝 (1/(a:ℝ))) := by
    have h := (tendsto_const_nhds (x := c)).div_atTop Real.tendsto_log_atTop
    have hh := ((tendsto_const_nhds (x := (1:ℝ))).add h).div_const (a:ℝ)
    rw [add_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    have hPos := Real.log_pos hx
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim (-Real.log a)) (hlim (1 - Real.log a)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (1:ℝ),eventually_ge_atTop (a:ℝ)] with x hx hxa
    have hx0 := zero_lt_one.trans hx
    change _ ≤ EprWeight _ x / Real.log x
    rw [EprScale ha _ hx0.le,EprHEmp]
    have h := log_le_harmonic_floor (x / a) (by positivity)
    rw [Real.log_div hx0.ne' ha'.ne'] at h
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h ha'.le) (Real.log_pos hx).le
  · filter_upwards [eventually_gt_atTop (1:ℝ),eventually_ge_atTop (a:ℝ)] with x hx hxa
    have hx0 := zero_lt_one.trans hx
    change EprWeight _ x / Real.log x ≤ _
    rw [EprScale ha _ hx0.le,EprHEmp]
    have h := harmonic_floor_le_one_add_log (x / a) ((one_le_div ha').mpr hxa)
    rw [Real.log_div hx0.ne' ha'.ne'] at h
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) ha'.le) (Real.log_pos hx).le




noncomputable def EprLoss (S : Finset ℕ) :=
  ∑ p ∈ S, Real.log p / ((p:ℝ)-1)
noncomputable def EprPprod (S : Finset ℕ) :=
  ∏ p ∈ S, (1-1/(p:ℝ))

theorem EprFacLog (n : ℕ) (hn : 0 < n) :
    (∑ p ∈ n.primeFactors, (n.factorization p:ℝ) * Real.log p) = Real.log n := by
  have hp : ∀ p ∈ n.primeFactors, 0 < (p:ℝ) := by
    intro p h
    exact_mod_cast (Nat.mem_primeFactors.mp h).1.pos
  nth_rw 1 [show Real.log n = Real.log (∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p) by
    exact congrArg Real.log (by exact_mod_cast Nat.prod_primeFactors_pow_factorization hn.ne')]
  rw [Real.log_prod (fun p h => (pow_pos (hp p h) _).ne')]
  simp only [Real.log_pow]

theorem EprFacWeight {n p : ℕ} (hp : Nat.Prime p) (hle : p ≤ n) :
    (n:ℝ) * (Real.log p / ((p:ℝ)-1)) ≤
      4 * ((n.factorial.factorization p:ℝ) * Real.log p) := by
  have hlo : n/p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (Nat.lt_succ_of_lt (Nat.lt_succ_self (Nat.log p n)))]
    have hmem : 1 ∈ Finset.Ico 1 (Nat.log p n + 1 + 1) := Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩
    simpa using Finset.single_le_sum (s := Finset.Ico 1 (Nat.log p n + 1 + 1))
      (f := fun i => n / p^i) (fun i _ => Nat.zero_le _) hmem
  have hq : 1 ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa)
  have hpr : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hpn : 2 ≤ p := hp.two_le
  have hmin : n ≤ 4 * n.factorial.factorization p * (p-1) := calc
    _ ≤ (n/p+1)*p := by
      have h1 := Nat.mod_lt n hp.pos
      have h2 := Nat.mod_add_div n p
      nlinarith
    _ ≤ (2*n.factorial.factorization p) * (2*(p-1)) :=
      Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring
  have hpr' : (n:ℝ) ≤ 4 * (n.factorial.factorization p:ℝ) * ((p:ℝ)-1) := by
    have hc := Nat.cast_le (α := ℝ) |>.mpr hmin
    simpa only [Nat.cast_mul,Nat.cast_sub hp.one_lt.le,Nat.cast_one,Nat.cast_ofNat] using hc
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by linarith : 0 < (p:ℝ)-1)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hpr' (Real.log_pos hpr).le]

theorem EprLossB (S : Finset ℕ) (n : ℕ) (hn : 0 < n)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ p ≤ n) : EprLoss S ≤ 4 * Real.log n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hf := Nat.factorial_pos n
  have hf' : (0:ℝ) < n.factorial := by exact_mod_cast hf
  have hsub : S ⊆ n.factorial.primeFactors := by
    intro p h
    obtain ⟨hp,hpn⟩ := hS p h
    exact Nat.mem_primeFactors.mpr ⟨hp,Nat.dvd_factorial hp.pos hpn,hf.ne'⟩
  apply le_of_mul_le_mul_left _ hn'
  unfold EprLoss
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ p ∈ S, 4 * ((n.factorial.factorization p:ℝ) * Real.log p) :=
      Finset.sum_le_sum fun p h => EprFacWeight (hS p h).1 (hS p h).2
    _ ≤ ∑ p ∈ n.factorial.primeFactors, 4 * ((n.factorial.factorization p:ℝ) * Real.log p) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro p hp _
      have h := Real.log_pos (show (1:ℝ) < p by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_lt)
      positivity
    _ = 4 * Real.log n.factorial := by rw [← Finset.mul_sum,EprFacLog _ hf]
    _ ≤ _ := by
      have h := Real.log_le_log hf' (show (n.factorial:ℝ) ≤ (n:ℝ)^n by exact_mod_cast Nat.factorial_le_pow n)
      rw [Real.log_pow] at h
      linarith




theorem EprStepAlg (p u w V M h k : ℝ) (hp : 1 < p)
    (h1 : u*V ≤ M*h) (h2 : (u-w-w/(p-1))*V ≤ (1-1/p)*M*k) :
    (u-w/(p-1))*V ≤ (1-1/p)*M*(h+k/p) := by
  have hp' : 0 < p := by linarith
  have hp1 : 0 < p-1 := by linarith
  have hw : 0 ≤ 1-1/p := sub_nonneg.mpr ((div_le_iff₀ hp').mpr (by simpa using hp.le))
  calc
    _ = (1-1/p)*(u*V)+(u-w-w/(p-1))*V/p := by field_simp; ring
    _ ≤ (1-1/p)*(M*h)+(1-1/p)*M*k/p :=
      add_le_add (mul_le_mul_of_nonneg_left h1 hw) (div_le_div_of_nonneg_right h2 hp'.le)
    _ = _ := by ring

theorem EprStep {p : ℕ} {S : Finset ℕ} (hp : Nat.Prime p) (hS : ∀ q ∈ S, Nat.Prime q)
    (hnot : p ∉ S) (u M V X : ℝ) (hu : 0 ≤ u) (hM : 0 ≤ M) (hV : 0 ≤ V)
    (h1 : ∀ y, 0 < y → y ≤ X → (Real.log y-u)*V ≤ M * EprH (insert p S) y) :
    ∀ y, 0 < y → y ≤ X → (Real.log y-u-Real.log p / ((p:ℝ)-1))*V ≤
      (1-1/(p:ℝ))*M*EprH S y := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hpp : (0:ℝ) < p := by linarith
  have hw : 0 ≤ 1-1/(p:ℝ) := sub_nonneg.mpr ((div_le_iff₀ hpp).mpr (by simpa using hp'.le))
  have h : ∀ n : ℕ, ∀ y, 0 < y → y ≤ X → y ≤ (2:ℝ)^n →
      (Real.log y-u-Real.log p / ((p:ℝ)-1))*V ≤ (1-1/(p:ℝ))*M*EprH S y := by
    intro n
    induction n with
    | zero =>
      intro y hy _ hy1
      rw [pow_zero] at hy1
      have hl := Real.log_nonpos hy.le hy1
      have hlo := div_nonneg (Real.log_pos hp').le (sub_nonneg.mpr hp'.le)
      exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hV).trans
        (mul_nonneg (mul_nonneg hw hM) (EprHPos _ _))
    | succ n ih =>
      intro y hy hyX hyp
      have hpr : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hpy := div_le_self hy.le hp'.le
      have hpl : y/(p:ℝ) ≤ 2^n := by
        apply (div_le_iff₀ hpp).mpr
        rw [pow_succ] at hyp
        exact hyp.trans (mul_le_mul_of_nonneg_left hpr (by positivity))
      have h2 := ih (y/p) (div_pos hy hpp) (hpy.trans hyX) hpl
      rw [Real.log_div hy.ne' hpp.ne',sub_right_comm (Real.log y) (Real.log p) u] at h2
      rw [EprHRec hp hS hnot hy.le]
      exact EprStepAlg _ _ _ _ _ _ _ hp' (h1 y hy hyX) h2
  intro y hy hyX
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt y (show (1:ℝ) < 2 by norm_num)
  exact h n y hy hyX hn.le

theorem EprLossPos (R : Finset ℕ) (hR : ∀ p ∈ R, Nat.Prime p) : 0 ≤ EprLoss R := by
  unfold EprLoss
  refine Finset.sum_nonneg ?_
  intro p h
  have hp : (1:ℝ) < p := by exact_mod_cast (hR p h).one_lt
  exact div_nonneg (Real.log_pos hp).le (sub_nonneg.mpr hp.le)

theorem EprPprodPos (R : Finset ℕ) (hR : ∀ p ∈ R, Nat.Prime p) : 0 ≤ EprPprod R := by
  unfold EprPprod
  refine Finset.prod_nonneg ?_
  intro p h
  have hp : (1:ℝ) < p := by exact_mod_cast (hR p h).one_lt
  exact sub_nonneg.mpr ((div_le_iff₀ (by linarith : (0:ℝ)<p)).mpr (by simpa using hp.le))

theorem EprMRec (R : Finset ℕ) (hR : ∀ p ∈ R, Nat.Prime p)
    (x X : ℝ) (hx : 1 ≤ x) (hX : x ≤ X) :
    ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → Disjoint S R →
    ∀ y, 0 < y → y ≤ X →
      (Real.log y - Real.log x - EprLoss R) * EprH (S ∪ R) x ≤
        EprPprod R * (Real.log X - Real.log x) * EprH S y := by
  have hx' : 0 < x := by linarith
  have hw := sub_nonneg.mpr (Real.log_le_log hx' hX)
  induction R using Finset.induction_on with
  | empty =>
    intro S _ _ y hy hyX
    simp only [EprLoss,Finset.sum_empty,sub_zero,Finset.union_empty,EprPprod,Finset.prod_empty,one_mul]
    rcases le_total y x with h|h
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.log_le_log hy h)) (EprHPos _ _)).trans
        (mul_nonneg hw (EprHPos _ _))
    · exact mul_le_mul (sub_le_sub (Real.log_le_log hy hyX) le_rfl)
        (EprHMono S h) (EprHPos _ _) hw
  | @insert p R hpr ih =>
    intro S hS hd y hy hyX
    have hp := hR p (Finset.mem_insert_self _ _)
    have hR' : ∀ q ∈ R, Nat.Prime q := fun q h => hR q (Finset.mem_insert_of_mem h)
    have hnot : p ∉ S := fun hs => Finset.disjoint_left.mp hd hs (Finset.mem_insert_self _ _)
    have hS' : ∀ q ∈ insert p S, Nat.Prime q := by
      intro q h
      rcases Finset.mem_insert.mp h with rfl|hs
      · exact hp
      · exact hS q hs
    have hd' : Disjoint (insert p S) R := by
      refine Finset.disjoint_left.mpr ?_
      intro q h hq
      rcases Finset.mem_insert.mp h with rfl|hs
      · exact hpr hq
      · exact Finset.disjoint_left.mp hd hs (Finset.mem_insert_of_mem hq)
    have h1 := ih hR' (insert p S) hS' hd'
    have he : insert p S ∪ R = S ∪ insert p R := by ext; simp
    rw [he] at h1
    have he1 := EprStep hp hS hnot (Real.log x+EprLoss R)
      (EprPprod R * (Real.log X - Real.log x)) (EprH (S ∪ insert p R) x) X
      (add_nonneg (Real.log_nonneg hx) (EprLossPos R hR'))
      (mul_nonneg (EprPprodPos R hR') hw) (EprHPos _ _)
      (by simpa only [sub_add_eq_sub_sub] using h1) y hy hyX
    unfold EprLoss EprPprod at *
    rw [Finset.sum_insert hpr,Finset.prod_insert hpr]
    rw [add_comm (Real.log p / _),sub_add_eq_sub_sub,mul_assoc (1-1/(p:ℝ))]
    simpa only [sub_add_eq_sub_sub] using he1




theorem EprHU (S : Finset ℕ) (a : ℕ) (ha : 1 < a)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ p ≤ a) {x : ℝ} (hx : 1 ≤ Real.log x)
    (hxa : (a:ℝ) ≤ x) :
    EprH S x ≤ 20 * EprPprod S * Real.log x := by
  have ha' : 1 < (a:ℝ) := by exact_mod_cast ha
  have hxp := ha'.trans_le hxa
  have hx0 := zero_lt_one.trans hxp
  have hn := fun p h => (hS p h).1
  have hp := EprPprodPos S hn
  have hX : x ≤ x^9 := le_self_pow₀ hxp.le (by decide)
  have hX1 := hxp.le.trans hX
  have hX0 := hx0.trans_le hX
  have hm := EprMRec S hn x (x^9) hxp.le hX ∅ (by simp) (by simp) (x^9) hX0 le_rfl
  rw [Finset.empty_union,EprHEmp,Real.log_pow] at hm
  have hh := harmonic_floor_le_one_add_log (x^9) hX1
  rw [Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hm hh
  have hl := EprLossB S a (by omega) hS
  have hla := Real.log_le_log (zero_lt_one.trans ha') hxa
  have hsmall : 4 * Real.log x ≤ 9*Real.log x - Real.log x - EprLoss S := by linarith
  have hbig : (harmonic ⌊x^9⌋₊ : ℝ) ≤ 10 * Real.log x := by linarith
  have hxPos : 0 < Real.log x := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < 4 * Real.log x by positivity)
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (EprHPos S x)
    _ ≤ _ := hm
    _ ≤ _ := mul_le_mul_of_nonneg_left hbig
      (mul_nonneg hp (show 0 ≤ 9 * Real.log x - Real.log x by linarith))
    _ = _ := by ring

theorem EprRep (a : ℕ) : epL a = EprRough a ((Finset.range (epMax a)).filter Nat.Prime) := by
  ext n
  constructor
  · rintro ⟨b,hb,rfl,h⟩
    refine ⟨b,hb,rfl,?_⟩
    intro p hp hd
    obtain ⟨hlt,hpr⟩ := Finset.mem_filter.mp hp
    exact (not_lt.mpr (h p hpr hd)) (Finset.mem_range.mp hlt)
  · rintro ⟨b,hb,rfl,h⟩
    exact ⟨b,hb,rfl,fun p hp hd => le_of_not_gt fun hl =>
      h p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl,hp⟩) hd⟩

theorem EprLogUB (a : ℕ) (ha : 1 < a) {x : ℝ} (hx0 : 0 < x) (hx : 1 ≤ Real.log x) :
    ‖epLog (epL a) x‖ ≤ 20 * epDen a := by
  have ha' : (1:ℝ) < a := by exact_mod_cast ha
  have hpos : 0 < Real.log x := zero_lt_one.trans_le hx
  have hDen : 0 ≤ epDen a := div_nonneg (epsProdPos _).le (by positivity)
  by_cases hxa : (a:ℝ) ≤ x
  · let S := (Finset.range (epMax a)).filter Nat.Prime
    have hS : ∀ p ∈ S, Nat.Prime p ∧ p ≤ a := by
      intro p h
      obtain ⟨hl,hpr⟩ := Finset.mem_filter.mp h
      exact ⟨hpr,(Finset.mem_range.mp hl).le.trans (Finset.sup_le (fun _ hp => Nat.le_of_mem_primeFactors hp))⟩
    have hu := (EprHMono S (div_le_self hx0.le ha'.le)).trans (EprHU S a ha hS hx hxa)
    rw [Real.norm_eq_abs,EprRep]
    change |EprWeight _ x / Real.log x| ≤ _
    rw [EprScale (show 0 < a by omega) S hx0.le,
      abs_of_nonneg (div_nonneg (div_nonneg (EprHPos _ _) (by positivity)) hpos.le),
      epDen,epProd,Nat.ceil_natCast]
    change EprH S (x/a) / a / Real.log x ≤ 20 * (EprPprod S / a)
    apply (div_le_iff₀ hpos).mpr
    calc
      _ ≤ _ := div_le_div_of_nonneg_right hu (by positivity : (0:ℝ) ≤ a)
      _ = _ := by ring
  · have he : epSeg x (epL a) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr ?_
      intro n hn
      obtain ⟨hn,hna⟩ := Finset.mem_filter.mp hn
      have hu := (EprMultiple ha hna).2.trans (Finset.mem_Icc.mp hn).2
      exact hxa ((Nat.cast_le.mpr hu).trans (Nat.floor_le hx0.le))
    simpa only [epLog,he,Finset.sum_empty,zero_div,norm_zero] using
      (show (0:ℝ) ≤ 20 * epDen a by positivity)




theorem EprSegLogUnion {A B : EPSet} (h : Disjoint A B) (x : ℝ) :
    epLog (A ∪ B) x = epLog A x + epLog B x := by
  change EprWeight (A ∪ B) x / Real.log x = _
  rw [EprWUnion h,add_div]
  rfl

theorem EprRoughLogD (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    ∀ a : ℕ, 0 < a → Tendsto (epLog (EprRough a S)) atTop (𝓝 ((∏ p ∈ S, (1-1/(p:ℝ))) / (a:ℝ))) := by
  induction S using Finset.induction_on with
  | empty =>
    intro a ha
    rw [Finset.prod_empty]
    exact EprWeightZeroD ha
  | @insert p S hnot ih =>
    intro a ha
    have hp := hS p (Finset.mem_insert_self _ _)
    have hs := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨he,hd⟩ := EprRoughInsert ha hp hs hnot
    have hi := ih hs
    have hl := Tendsto.sub (hi a ha) (hi (p*a) (Nat.mul_pos hp.pos ha))
    have hfun : (fun x => epLog (EprRough a S) x - epLog (EprRough (p*a) S) x) =
        epLog (EprRough a (insert p S)) := by
      funext x
      rw [he,EprSegLogUnion hd,add_sub_cancel_right]
    rw [hfun] at hl
    convert hl using 2
    rw [Finset.prod_insert hnot,Nat.cast_mul]
    have hp' := hp.pos
    field_simp


theorem EprSingleLogD (a : ℕ) (ha : 1 < a) :
    Tendsto (epLog (epL a)) atTop (𝓝 (epDen a)) := by
  rw [EprRep,epDen,epProd,Nat.ceil_natCast]
  exact EprRoughLogD _ (fun _ h => (Finset.mem_filter.mp h).2) _ (by omega)

theorem EprFiniteLog (h10 : readerTenP) (A : EPSet) (ha : epLP A) (s : Finset A) (x : ℝ) :
    epLog (EprUnion A s) x = ∑ a ∈ s, epLog (epL a.val) x := by
  induction s using Finset.induction_on with
  | empty =>
    simp [EprUnion,epLog,epSeg]
  | @insert a s has ih =>
    have he : EprUnion A (insert a s) = epL a.val ∪ EprUnion A s := by
      ext n
      simp [EprUnion]
    have hd : Disjoint (epL a.val) (EprUnion A s) := by
      refine Set.disjoint_left.mpr ?_
      rintro n hn ⟨b,hb,hnb⟩
      have hab : a.val ≠ b.val := fun he' => has ((Subtype.ext he' : a = b).symm ▸ hb)
      exact Set.disjoint_left.mp (h10 _ ha _ a.property _ b.property hab) hn hnb
    rw [he,EprSegLogUnion hd,Finset.sum_insert has,ih]


theorem EprLogTS (h10 : readerTenP) (A : EPSet) (ha : epLP A) (x : ℝ) :
    (∑' a : A, epLog (epL a.val) x) = epLog (epLA A) x := by
  let s : Finset A := (Finset.Icc 1 ⌊x⌋₊).subtype (fun n => n ∈ A)
  have hs : ∀ a : A, ∀ n ∈ epSeg x (epL a.val), a ∈ s := by
    intro a n hn
    obtain ⟨hn,hna⟩ := Finset.mem_filter.mp hn
    obtain ⟨hl,hu⟩ := EprMultiple (ha.1 _ a.property) hna
    exact Finset.mem_subtype.mpr (Finset.mem_Icc.mpr ⟨hl,hu.trans (Finset.mem_Icc.mp hn).2⟩)
  have he : epSeg x (EprUnion A s) = epSeg x (epLA A) := by
    ext n
    rw [epSeg,epSeg,Finset.mem_filter,Finset.mem_filter]
    constructor
    · rintro ⟨hn,a,_,hna⟩
      exact ⟨hn,a.val,a.property,hna⟩
    · rintro ⟨hn,a,hA,hna⟩
      exact ⟨hn,⟨a,hA⟩,hs ⟨a,hA⟩ n (Finset.mem_filter.mpr ⟨hn,hna⟩),hna⟩
  have hz : ∀ a : A, a ∉ s → epLog (epL a.val) x = 0 := by
    intro a h
    have h0 : epSeg x (epL a.val) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun n hn => h (hs a n hn)
    simp [epLog,h0]
  rw [(hasSum_sum_of_ne_finset_zero hz).tsum_eq,← EprFiniteLog h10 A ha s x]
  unfold epLog
  rw [he]


theorem prove_claim_29 : claim_29 := by
  have h10 := toReaderTenP
  intro A ha
  have hs := (EprDensSum h10 A ha).1
  refine ⟨_,hs.hasSum,?_⟩
  have hbound : ∀ᶠ x : ℝ in atTop, ∀ a : A, ‖epLog (epL a.val) x‖ ≤ 20 * epDen a.val := by
    filter_upwards [eventually_gt_atTop (0:ℝ), Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop 1)] with x hx hlog
    exact fun a => EprLogUB _ (ha.1 _ a.property) hx hlog
  have ht := tendsto_tsum_of_dominated_convergence
    (f := fun (x:ℝ) (a:A) => epLog (epL a.val) x) (g := fun a : A => epDen a.val)
    (hs.mul_left 20) (fun a => EprSingleLogD a.val (ha.1 _ a.property)) hbound
  have he := funext (EprLogTS h10 A ha)
  rw [he] at ht
  exact ht




theorem EprLowerProduct (a : ℕ) (ha : 1 < a) : epW a ≤ 40 * epDen a := by
  let S := (Finset.range (epMax a)).filter Nat.Prime
  have hS : ∀ p ∈ S, Nat.Prime p ∧ p ≤ a := by
    intro p h
    obtain ⟨hl,hpr⟩ := Finset.mem_filter.mp h
    exact ⟨hpr,(Finset.mem_range.mp hl).le.trans (Finset.sup_le (fun _ hp => Nat.le_of_mem_primeFactors hp))⟩
  have ha' : (1:ℝ) < a := by exact_mod_cast ha
  have hpos := Real.log_pos ha'
  have h2 : (2:ℝ) ≤ a := by exact_mod_cast ha
  have he : 1 ≤ Real.log ((a:ℝ)^2) := by
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_le_log (show (0:ℝ) < 2 by norm_num) h2, Real.log_two_gt_d9]
  have hsq : (a:ℝ) ≤ (a:ℝ)^2 := le_self_pow₀ ha'.le (by decide)
  have hu := EprHU S a ha hS he hsq
  have hmem : 1 ∈ epSeg ((a:ℝ)^2) (EprRough 1 S) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,Nat.le_floor
      (by simpa using ha'.le.trans hsq)⟩,1,by decide,rfl,fun p h => (hS p h).1.not_dvd_one⟩
  have hlo : 1 ≤ EprH S ((a:ℝ)^2) := by
    unfold EprH EprWeight
    simpa using (Finset.single_le_sum (f := fun n : ℕ => 1/(n:ℝ)) (fun _ _ => by positivity) hmem)
  have h := hlo.trans hu
  rw [Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  rw [epW,epDen,epProd,Nat.ceil_natCast]
  change 1 / ((a:ℝ)*Real.log a) ≤ 40 * (EprPprod S / a)
  field_simp
  linarith

theorem EprWSum (h10 : readerTenP) (A : EPSet) (ha : epLP A) :
    Summable (fun a : A => epW a.val) := by
  exact Summable.of_nonneg_of_le (fun a => (EprWpos a.val (ha.1 _ a.property)).le)
    (fun a => EprLowerProduct a.val (ha.1 _ a.property))
    ((EprDensSum h10 A ha).1.mul_left 40)

theorem EprWTInt (a : ℕ) (ha : 1 < a) :
    IntegrableOn (fun t => epWT t a) (Set.Ioi (1:ℝ)) ∧
      (∫ t in Set.Ioi (1:ℝ), epWT t a) = epW a := by
  have ha' : (1:ℝ) < a := by exact_mod_cast ha
  have ha0 := zero_lt_one.trans ha'
  have hlog := Real.log_pos ha'
  have he : (fun t => epWT t a) = (fun t => Real.exp ((-Real.log a)*t)) := by
    funext t
    rw [epWT,Real.rpow_def_of_pos ha0,mul_neg,neg_mul]
  constructor
  · rw [he]
    exact integrableOn_exp_mul_Ioi (neg_neg_of_pos hlog) 1
  · change (∫ t in Set.Ioi (1:ℝ), (fun s => epWT s a) t) = _
    simp_rw [show ∀ t, epWT t a = Real.exp ((-Real.log a)*t) from fun t => congrFun he t]
    rw [integral_exp_mul_Ioi (neg_neg_of_pos hlog),mul_one,Real.exp_neg,Real.exp_log ha0,epW]
    field_simp

theorem EprWTSummable (A : EPSet) (t : ℝ) (ht : 1 < t) :
    epSum A (epWT t) (epFT A t) := by
  have h := Real.summable_one_div_nat_rpow.mpr ht
  have hA := h.comp_injective (show Function.Injective (fun a : A => a.val) from Subtype.coe_injective)
  have hg : Summable (fun a : A => epWT t a.val) := by
    refine hA.congr ?_
    intro a
    simp only [epWT,Function.comp_apply,one_div,Real.rpow_neg (Nat.cast_nonneg _)]
  exact hg.hasSum

theorem EprPosInt {ι : Type} [Countable ι] {μ : Measure ℝ} (g : ι → ℝ → ℝ)
    (hp : ∀ i t, 0 ≤ g i t) (hi : ∀ i, Integrable (g i) μ)
    (hs : Summable (fun i => ∫ t, g i t ∂μ))
    (hpt : ∀ᵐ t ∂μ, Summable (fun i => g i t)) :
    Integrable (fun t => ∑' i, g i t) μ := by
  have hm : ∀ i, AEStronglyMeasurable (g i) μ := fun i => (hi i).1
  have hn : 0 ≤ᵐ[μ] (fun t => ∑' i, g i t) := Eventually.of_forall fun t => tsum_nonneg (fun i => hp i t)
  refine ⟨AEStronglyMeasurable.tsum hm, (hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩
  have hme : ∀ i, AEMeasurable (fun t => ENNReal.ofReal (g i t)) μ :=
    fun i => (hm i).aemeasurable.ennreal_ofReal
  have he : (fun t => ENNReal.ofReal (∑' i, g i t)) =ᵐ[μ]
      (fun t => ∑' i, ENNReal.ofReal (g i t)) :=
    hpt.mono fun t ht => ENNReal.ofReal_tsum_of_nonneg (fun i => hp i t) ht
  rw [lintegral_congr_ae he,lintegral_tsum hme]
  have heq (i : ι) : (∫⁻ t, ENNReal.ofReal (g i t) ∂μ) = ENNReal.ofReal (∫ t, g i t ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hi i) (Eventually.of_forall (hp i))).symm
  simp_rw [heq]
  exact hs.tsum_ofReal_lt_top

theorem EprT36Core (h10 : readerTenP) (A : EPSet) (ha : epLP A) :
    IntegrableOn (epFT A) (Set.Ioi (1:ℝ)) ∧
    epF A (∫ t in Set.Ioi (1:ℝ), epFT A t) ∧
    epSum A (fun n => ∫ t in Set.Ioi (1:ℝ), epWT t n) (∫ t in Set.Ioi (1:ℝ), epFT A t) := by
  let μ := volume.restrict (Set.Ioi (1:ℝ))
  let F : A → ℝ → ℝ := fun a t => epWT t a.val
  have hi : ∀ a : A, Integrable (F a) μ := fun a => (EprWTInt _ (ha.1 _ a.property)).1
  have he : (fun a : A => ∫ t, F a t ∂μ) = (fun a : A => epW a.val) := by
    funext a
    exact (EprWTInt _ (ha.1 _ a.property)).2
  have hp : ∀ a t, 0 ≤ F a t := fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hs := EprWSum h10 A ha
  have hs1 : Summable (fun a : A => ∫ t, F a t ∂μ) := he.symm ▸ hs
  have hs2 : Summable (fun a : A => ∫ t, ‖F a t‖ ∂μ) := by
    simpa only [Real.norm_of_nonneg (hp _ _)] using hs1
  have hc := hasSum_integral_of_summable_integral_norm hi hs2
  have hc' := hc
  rw [he] at hc'
  refine ⟨EprPosInt F hp hi hs1 ?_,hc',hc⟩
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1:ℝ)))] with t ht
  exact HasSum.summable (EprWTSummable A t ht)

theorem prove_claim_36 : claim_36 := by
  have h10 := toReaderTenP
  have h41 := readerFortyOneP
  constructor
  · intro A ha
    exact ⟨EprWTSummable A, fun a h => EprWTInt a (ha.1 _ h), EprT36Core h10 A (h41 A ha)⟩
  · intro h A ha
    have hp : epLP epP := by
      apply h41
      refine ⟨fun a h => (show Nat.Prime a from h).one_lt,?_⟩
      intro a h b k hab
      exact ((show Nat.Prime b from k).eq_one_or_self_of_dvd _ hab).resolve_left (show Nat.Prime a from h).ne_one
    have hA := EprT36Core h10 A (h41 A ha)
    have hP := EprT36Core h10 epP hp
    exact ⟨_,_,hA.2.1,hP.2.1,setIntegral_mono_on hA.1 hP.1 measurableSet_Ioi (fun t ht => h t ht A ha)⟩




def EprRich (A : EPSet) := ∃ c : ℝ, 0 < c ∧ ∀ X : ℝ, ∃ x, X ≤ x ∧ c ≤ epLog A x

theorem EprLogNonneg (A : EPSet) {x : ℝ} (hx : 1 ≤ x) : 0 ≤ epLog A x := by
  unfold epLog
  exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (Real.log_nonneg hx)

theorem EprLogMono {A B : EPSet} (hs : A ⊆ B) {x : ℝ} (hx : 1 ≤ x) :
    epLog A x ≤ epLog B x := by
  unfold epLog
  refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg hx)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro n hn
  obtain ⟨hn,hA⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨hn,hs hA⟩

theorem EprRichMono {A B : EPSet} (h : EprRich A) (hs : A ⊆ B) : EprRich B := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c,hc,?_⟩
  intro X
  obtain ⟨x,hx,hc'⟩ := h (max X 1)
  exact ⟨x,(le_max_left _ _).trans hx,hc'.trans (EprLogMono hs ((le_max_right _ _).trans hx))⟩

theorem EprRichOfHigh {A : EPSet} {d : ℝ} (h : epHigh (epLog A) d) (hd : 0 < d) :
    EprRich A := by
  refine ⟨d - d/2,by linarith,h.2 _ (by linarith)⟩

theorem EprNonRich {A : EPSet} (h : ¬ EprRich A) :
    Tendsto (epLog A) atTop (𝓝 0) := by
  unfold EprRich at h
  push Not at h
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨X,hX⟩ := h ε hε
  filter_upwards [eventually_ge_atTop X,eventually_ge_atTop 1] with x hx hx1
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (EprLogNonneg A hx1)]
  exact hX x hx

theorem EprFibreSum (h10 : readerTenP) (A B : EPSet) (hb : epLP B) (s : Finset B) (x : ℝ) :
    epLog (A ∩ EprUnion B s) x = ∑ b ∈ s, epLog (epFibre A b.val) x := by
  induction s using Finset.induction_on with
  | empty => simp [EprUnion,epLog,epSeg]
  | @insert a s has ih =>
    have he : A ∩ EprUnion B (insert a s) = epFibre A a.val ∪ (A ∩ EprUnion B s) := by
      ext n
      simp [EprUnion,epFibre,and_or_left]
    have hd : Disjoint (epFibre A a.val) (A ∩ EprUnion B s) := by
      refine Set.disjoint_left.mpr ?_
      rintro n ⟨_,hn⟩ ⟨_,b,hb',hnb⟩
      have hab : a.val ≠ b.val := fun he' => has ((Subtype.ext he' : a = b).symm ▸ hb')
      exact Set.disjoint_left.mp (h10 _ hb _ a.property _ b.property hab) hn hnb
    rw [he,EprSegLogUnion hd,Finset.sum_insert has,ih]

theorem EprSegMem (x : ℝ) (A : EPSet) (n : ℕ) :
    n ∈ epSeg x A ↔ n ∈ Finset.Icc 1 ⌊x⌋₊ ∧ n ∈ A := Finset.mem_filter

theorem EprFibreTS (h10 : readerTenP) (A B : EPSet) (hb : epLP B) (x : ℝ) :
    (∑' b : B, epLog (epFibre A b.val) x) = epLog (A ∩ epLA B) x := by
  let s : Finset B := (Finset.Icc 1 ⌊x⌋₊).subtype (fun n => n ∈ B)
  have hs : ∀ b : B, ∀ n ∈ epSeg x (epFibre A b.val), b ∈ s := by
    intro b n hn
    obtain ⟨hn,_,hnL⟩ := Finset.mem_filter.mp hn
    obtain ⟨hl,hu⟩ := EprMultiple (hb.1 _ b.property) hnL
    exact Finset.mem_subtype.mpr (Finset.mem_Icc.mpr ⟨hl,hu.trans (Finset.mem_Icc.mp hn).2⟩)
  have he : epSeg x (A ∩ EprUnion B s) = epSeg x (A ∩ epLA B) := by
    ext n
    rw [EprSegMem,EprSegMem]
    constructor
    · rintro ⟨hn,hA,b,_,hnb⟩
      exact ⟨hn,hA,b.val,b.property,hnb⟩
    · rintro ⟨hn,hA,b,hB,hnb⟩
      exact ⟨hn,hA,⟨b,hB⟩,hs ⟨b,hB⟩ n (Finset.mem_filter.mpr ⟨hn,hA,hnb⟩),hnb⟩
  have hz : ∀ b : B, b ∉ s → epLog (epFibre A b.val) x = 0 := by
    intro b h
    have h0 : epSeg x (epFibre A b.val) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun n hn => h (hs b n hn)
    simp [epLog,h0]
  rw [(hasSum_sum_of_ne_finset_zero hz).tsum_eq,← EprFibreSum h10 A B hb s x]
  unfold epLog
  rw [he]

theorem EprZeroFibre (h10 : readerTenP) (A B : EPSet) (hb : epLP B)
    (hz : ∀ b ∈ B, ¬ EprRich (epFibre A b)) :
    Tendsto (epLog (A ∩ epLA B)) atTop (𝓝 0) := by
  have hbound : ∀ᶠ x : ℝ in atTop, ∀ b : B, ‖epLog (epFibre A b.val) x‖ ≤ 20 * epDen b.val := by
    filter_upwards [eventually_ge_atTop (1:ℝ), Real.tendsto_log_atTop.eventually
        (eventually_ge_atTop 1)] with x hx hlog
    intro b
    rw [Real.norm_eq_abs,abs_of_nonneg (EprLogNonneg _ hx)]
    apply le_trans (EprLogMono (Set.inter_subset_right (s := A) (t := epL b.val)) hx)
    exact (le_abs_self _).trans (by
      rw [← Real.norm_eq_abs]
      exact EprLogUB _ (hb.1 _ b.property) (zero_lt_one.trans_le hx) hlog)
  have ht := tendsto_tsum_of_dominated_convergence
    (f := fun (x:ℝ) (b:B) => epLog (epFibre A b.val) x) (g := fun _ : B => (0:ℝ))
    ((EprDensSum h10 B hb).1.mul_left 20) (fun b => EprNonRich (hz b.val b.property)) hbound
  have he := funext (EprFibreTS h10 A B hb)
  rw [he,tsum_zero] at ht
  exact ht




theorem EprZeroSmall (A : EPSet) (N : ℕ) (h : ∀ a ∈ A, a ≤ N) :
    Tendsto (epLog A) atTop (𝓝 0) := by
  have he (x : ℝ) (hx : (N:ℝ) ≤ x) : epSeg x A = epSeg N A := by
    ext n
    simp only [epSeg,Finset.mem_filter,Finset.mem_Icc,Nat.floor_natCast]
    exact ⟨fun hn => ⟨⟨hn.1.1,h _ hn.2⟩,hn.2⟩,
      fun hn => ⟨⟨hn.1.1,hn.1.2.trans (Nat.le_floor hx)⟩,hn.2⟩⟩
  refine ((tendsto_const_nhds (x := EprWeight A N)).div_atTop Real.tendsto_log_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop (N:ℝ)] with x hx
  unfold EprWeight epLog
  rw [he x hx]

theorem EprNext (h10 : readerTenP) (h25 : genDomainP) (A : EPSet) (hA : EprRich A)
    (N : ℕ) (hN : 1 ≤ N) : ∃ a ∈ A, N < a ∧ EprRich (epFibre A a) := by
  let C := A ∩ Set.Ioi N
  have hc : epDom C := fun a h => hN.trans_lt h.2
  obtain ⟨B,⟨hBc,hb,heb⟩,_⟩ := (h25 C hc).1
  by_contra! bad
  have hz : ∀ b ∈ B, ¬ EprRich (epFibre A b) :=
    fun b h => bad b (hBc h).1 (hBc h).2
  have hz1 := EprZeroFibre h10 A B hb hz
  have hsmall : ∀ a ∈ A \ epLA B, a ≤ N := by
    intro a h
    by_contra! hna
    apply h.2
    rw [heb]
    exact ⟨a,⟨h.1,hna⟩,epsLself a⟩
  have hz2 := EprZeroSmall _ N hsmall
  have hsum := hz1.add hz2
  have hd : Disjoint (A ∩ epLA B) (A \ epLA B) :=
    Set.disjoint_left.mpr fun _ h h' => h'.2 h.2
  have he : A ∩ epLA B ∪ (A \ epLA B) = A := by
    ext n
    simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_sdiff]
    tauto
  have hy : (fun x => epLog (A ∩ epLA B) x + epLog (A \ epLA B) x) = epLog A := by
    funext x
    rw [← EprSegLogUnion hd,he]
  rw [hy,add_zero] at hsum
  obtain ⟨c,hc,hcl⟩ := hA
  obtain ⟨X,hX⟩ := eventually_atTop.1 (hsum.eventually (gt_mem_nhds hc))
  obtain ⟨x,hx,hcx⟩ := hcl X
  exact (not_lt.mpr hcx) (hX x hx)

theorem prove_claim_61 : claim_61 := by
  have h10 := toReaderTenP
  have h25 := toGenDomainP
  intro A hA d hd hpos
  obtain ⟨a,ha,ha1,h⟩ := EprNext h10 h25 A (EprRichOfHigh hd hpos) 1 le_rfl
  have hp : epPos (epFibre A a) := fun b hb => hA b hb.1
  obtain ⟨v,hv⟩ := (prove_claim_42 (epFibre A a) hp epLog (by simp)).1
  refine ⟨a,ha,ha1,v,hv,?_⟩
  obtain ⟨c,hc,he⟩ := h
  obtain ⟨X,hX⟩ := hv.1 (c/2) (half_pos hc)
  obtain ⟨x,hx,hl⟩ := he X
  linarith [hX x hx]

theorem prove_claim_6 : claim_6 := by
  have h10 := toReaderTenP
  have h25 := toGenDomainP
  intro A _ d hd hpos
  let S := {a : ℕ // a ∈ A ∧ 1 < a ∧ EprRich (epFibre A a)}
  obtain ⟨a,ha,ha1,ha2⟩ := EprNext h10 h25 A (EprRichOfHigh hd hpos) 1 le_rfl
  let first : S := ⟨a,ha,ha1,ha2⟩
  have hn (s : S) : ∃ t : S, s.val < t.val ∧ t.val ∈ epL s.val := by
    obtain ⟨b,hb,hbs,hr⟩ := EprNext h10 h25 (epFibre A s.val) s.property.2.2
      s.val s.property.2.1.le
    have hr' : EprRich (epFibre A b) := EprRichMono hr (fun _ h => ⟨h.1.1,h.2⟩)
    exact ⟨⟨b,hb.1,s.property.2.1.trans hbs,hr'⟩,hbs,hb.2⟩
  choose step hs using hn
  let seq : ℕ → S := fun n => (step^[n]) first
  have he (n : ℕ) : seq (n+1) = step (seq n) := Function.iterate_succ_apply' step n first
  refine ⟨fun n => (seq n).val,strictMono_nat_of_lt_succ ?_,?_,?_⟩
  · intro n
    rw [he]
    exact (hs (seq n)).1
  · exact fun n => ⟨(seq n).property.2.1,(seq n).property.1⟩
  · intro n
    change (seq (n+1)).val ∈ epL (seq n).val
    rw [he]
    exact (hs (seq n)).2




theorem EprProdAnti : Antitone (fun n : ℕ => epProd n) := by
  apply antitone_nat_of_succ_le
  intro n
  apply sub_nonneg.mp
  rw [EprDenDiff]
  split
  · exact div_nonneg (epsProdPos _).le (by positivity)
  · exact le_rfl

theorem EprProdSmall (δ : ℝ) (hd : 0 < δ) (L : ℕ) : ∃ n : ℕ, L ≤ n ∧ epProd n < δ := by
  by_contra! bad
  have hu : ∀ n : ℕ, δ ≤ epProd n := by
    intro n
    exact (bad (max L n) (le_max_left _ _)).trans (EprProdAnti (le_max_right _ _))
  apply Nat.Primes.not_summable_one_div
  have hS : Summable (fun p : Nat.Primes => epDen p.val) := by
    exact EprDenSummable
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (hS.mul_left (1/δ))
  intro p
  have hp := p.property
  have hm : epMax p.val = p.val := by simp [epMax,hp.primeFactors]
  rw [epDen,hm]
  have hpp := hp.pos
  field_simp
  exact hu _

theorem EprTailSmall (Y : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p ∧ Y < p) ∧ EprPprod S < δ := by
  let P := fun n : ℕ => (Finset.range n).filter Nat.Prime
  obtain ⟨Z,hZ,hp⟩ := EprProdSmall (δ * epProd (↑(Y+1 : ℕ))) (mul_pos hδ (epsProdPos _)) (Y+1)
  have hsub : P (Y+1) ⊆ P Z := by
    intro p h
    obtain ⟨ht,hh⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp ht).trans_le hZ),hh⟩
  refine ⟨P Z \ P (Y+1),?_,?_⟩
  · intro p h
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp h
    have hpr := (Finset.mem_filter.mp h₁).2
    exact ⟨hpr,lt_of_not_ge fun hle => h₂ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle),hpr⟩)⟩
  · apply lt_of_mul_lt_mul_right _ (epsProdPos (↑(Y+1 : ℕ))).le
    unfold EprPprod
    have he : (∏ p ∈ P Z \ P (Y+1), (1-1/(p:ℝ))) * epProd (↑(Y+1 : ℕ)) = epProd Z := by
      simp only [epProd,Nat.ceil_natCast]
      exact Finset.prod_sdiff hsub
    rw [he]
    exact hp

theorem EprFiniteMass (h10 : readerTenP) (A : Finset ℕ) (ha : epLP (A : EPSet)) :
    epNatD (epLA (A : EPSet)) (∑ a ∈ A,epDen a) := by
  have he : EprUnion (A : EPSet) A.attach = epLA (A : EPSet) := by
    ext n
    constructor
    · rintro ⟨a,_,h⟩
      exact ⟨a.val,a.property,h⟩
    · rintro ⟨a,ha',h⟩
      exact ⟨⟨a,ha'⟩,Finset.mem_attach _ _,h⟩
  have h := EprFiniteD h10 (A : EPSet) ha A.attach
  rw [he] at h
  rw [← Finset.sum_attach A epDen]
  exact h

theorem EprBlockTarget (A : Finset ℕ) (S : Finset ℕ) (c : ℝ) (N : ℕ) :
    let B := (Finset.Icc 1 N).filter (fun a : ℕ => c*N < (a:ℝ) ∧ a ∉ epLA (A : EPSet) ∧
       a ∉ EprRough 1 S)
    N ≤ ⌊c*N⌋₊ + (epSeg N (epLA (A : EPSet))).card +
       (epSeg N (EprRough 1 S)).card + B.card := by
  intro B
  let L := Finset.Icc 1 ⌊c*N⌋₊
  let D := epSeg N (epLA (A : EPSet))
  let E := epSeg N (EprRough 1 S)
  have hsub : Finset.Icc 1 N ⊆ L ∪ D ∪ E ∪ B := by
    intro n hn
    by_cases hl : (n:ℝ) ≤ c*N
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,Nat.le_floor hl⟩)))
    have hn' : n ∈ Finset.Icc 1 ⌊(N:ℝ)⌋₊ := by simpa using hn
    by_cases hd : n ∈ epLA (A : EPSet)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        ((EprSegMem _ _ _).mpr ⟨hn',hd⟩)))
    by_cases he : n ∈ EprRough 1 S
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((EprSegMem _ _ _).mpr ⟨hn',he⟩))
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn,lt_of_not_ge hl,hd,he⟩)
  have h := Finset.card_le_card hsub
  have h1 := Finset.card_union_le (L ∪ D ∪ E) B
  have h2 := Finset.card_union_le (L ∪ D) E
  have h3 := Finset.card_union_le L D
  have h4 : L.card = ⌊c*N⌋₊ := by simp [L]
  have h5 : (Finset.Icc 1 N).card = N := by simp
  change N ≤ ⌊c*N⌋₊ + D.card + E.card + B.card
  omega




noncomputable def EprBlock (A : Finset ℕ) (S : Finset ℕ) (c : ℝ) (N : ℕ) :=
  (Finset.Icc 1 N).filter (fun a : ℕ => c*N < (a:ℝ) ∧ a ∉ epLA (A : EPSet) ∧ a ∉ EprRough 1 S)

theorem EprBlockPrime {A S : Finset ℕ} {c : ℝ} {N Y a : ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p ∧ Y < p)
    (ha : a ∈ EprBlock A S c N) : Y < epMax a := by
  obtain ⟨hl,_,_,he⟩ := Finset.mem_filter.mp ha
  have hp : 0 < a := (Finset.mem_Icc.mp hl).1
  by_contra! h
  refine he ⟨a,hp,by simp,?_⟩
  intro p hm hd
  obtain ⟨hpr,hY⟩ := hS p hm
  have hu : p ≤ epMax a := Finset.le_sup (f := id) (hpr.mem_primeFactors hd hp.ne')
  exact hY.not_ge (hu.trans h)

theorem EprBlockGap {A S : Finset ℕ} {c : ℝ} {N Y a b : ℕ}
    (hY : 1 ≤ c*Y) (hS : ∀ p ∈ S, Nat.Prime p ∧ Y < p)
    (ha : a ∈ EprBlock A S c N) (hb : b ≤ N) (hab : a ≠ b) : b ∉ epL a := by
  rintro ⟨d,hd,hbd,hs⟩
  have hd1 : d ≠ 1 := by
    rintro rfl
    exact hab (by simpa using hbd.symm)
  have hdp := Nat.minFac_prime hd1
  have hmin := hs d.minFac hdp (Nat.minFac_dvd _)
  have hmc := (EprBlockPrime hS ha).trans_le (hmin.trans (Nat.minFac_le (by omega)))
  have hha := (Finset.mem_filter.mp ha).2.1
  have ha0 : (0:ℝ) < a := by exact_mod_cast (show 0 < a from
    (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1)
  have hnb : (N:ℝ) < b := calc
    _ ≤ (c*Y)*N := by simpa using mul_le_mul_of_nonneg_right hY (Nat.cast_nonneg (α := ℝ) N)
    _ = (Y:ℝ) * (c*N) := by ring
    _ ≤ (Y:ℝ)*a := mul_le_mul_of_nonneg_left hha.le (by positivity)
    _ < (d:ℝ)*a := mul_lt_mul_of_pos_right (by exact_mod_cast hmc) ha0
    _ = (b:ℝ) := by rw [hbd,Nat.cast_mul]
  exact hnb.not_ge (by exact_mod_cast hb)

theorem EprBlockLP {A S : Finset ℕ} {c : ℝ} {N Y : ℕ}
    (ha : epLP (A : EPSet)) (hY : 1 ≤ c*Y) (hS : ∀ p ∈ S, Nat.Prime p ∧ Y < p)
    (hc : 1 ≤ c*N) (hA : ∀ a ∈ A, (a:ℝ) ≤ c*N) :
    epLP ((A ∪ EprBlock A S c N : Finset ℕ) : EPSet) := by
  let B := EprBlock A S c N
  have hB : ∀ b ∈ B, 1 < b := by
    intro b hb
    exact_mod_cast (hc.trans_lt (Finset.mem_filter.mp hb).2.1)
  constructor
  · intro a h
    rcases Finset.mem_union.mp h with h|h
    · exact ha.1 a h
    · exact hB a h
  · intro a ha' b hb' hab
    rcases Finset.mem_union.mp ha' with h₁|h₁ <;> rcases Finset.mem_union.mp hb' with h₂|h₂
    · exact ha.2 a h₁ b h₂ hab
    · exact fun h => (Finset.mem_filter.mp h₂).2.2.1 ⟨a,h₁,h⟩
    · intro h
      have hle := (EprMultiple (hB a h₁) h).2
      have hlt := (hA b h₂).trans_lt (Finset.mem_filter.mp h₁).2.1
      exact hlt.not_ge (by exact_mod_cast hle)
    · exact EprBlockGap hY hS h₁ (Finset.mem_Icc.mp (Finset.mem_filter.mp h₂).1).2 hab

theorem EprBlockMass {A S : Finset ℕ} {c δ : ℝ} {N Y : ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p ∧ Y < p)
    (hc : 0 < c) (hN : 0 < N) (hδ : 0 < δ) (hY : epProd Y < δ*c) :
    (∑ a ∈ EprBlock A S c N, epDen a) ≤ δ := by
  let B := EprBlock A S c N
  have hcard : B.card ≤ N := by
    have h := Finset.card_le_card (show B ⊆ Finset.Icc 1 N from Finset.filter_subset _ _)
    simpa using h
  have hu : ∀ a ∈ B, epDen a ≤ δ/N := by
    intro a h
    have hpu := (EprProdAnti (EprBlockPrime hS h).le).trans hY.le
    have hal := (Finset.mem_filter.mp h).2.1
    unfold epDen
    calc
      _ ≤ δ*c/(c*N) := div_le_div₀ (by positivity) hpu (by positivity) hal.le
      _ = _ := by field_simp
  calc
    _ ≤ ∑ _a ∈ B, δ/N := Finset.sum_le_sum hu
    _ = (B.card:ℝ) * (δ/N) := by simp
    _ ≤ (N:ℝ) * (δ/N) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = δ := by field_simp




theorem EprBlockHigh {A S : Finset ℕ} {c : ℝ} {N : ℕ} (hN : 0 < N)
    (hc : 0 < c) (h1 : epRaw (epLA (A : EPSet)) N < 2*c) (h2 : epRaw (EprRough 1 S) N < 2*c) :
    1-5*c ≤ epRaw (EprBlock A S c N : EPSet) N := by
  let B := EprBlock A S c N
  have he : epSeg N (B : EPSet) = B := by
    ext n
    rw [EprSegMem,Nat.floor_natCast]
    exact ⟨fun h => h.2,fun h => ⟨(Finset.mem_filter.mp h).1,h⟩⟩
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have h0 : N ≤ ⌊c*N⌋₊ + (epSeg N (epLA (A : EPSet))).card +
       (epSeg N (EprRough 1 S)).card + B.card := EprBlockTarget A S c N
  have hl := (Nat.cast_le (α := ℝ)).mpr h0
  simp only [Nat.cast_add] at hl
  have hf := Nat.floor_le (show 0 ≤ c*N by positivity)
  unfold epRaw at h1 h2 ⊢
  rw [he]
  apply (le_div_iff₀ hN').mpr
  linarith [(div_lt_iff₀ hN').mp h1,(div_lt_iff₀ hN').mp h2]

theorem EprBlockStep (h10 : readerTenP) (c δ : ℝ) (hc : 0 < c) (hd : 0 < δ)
    (A : Finset ℕ) (ha : epLP (A : EPSet)) (hm : (∑ a ∈ A, epDen a) ≤ c) (n : ℕ) :
    ∃ B : Finset ℕ, A ⊆ B ∧ epLP (B : EPSet) ∧ (∀ b ∈ B, b ≤ n → b ∈ A) ∧
      (∑ b ∈ B, epDen b) ≤ (∑ a ∈ A, epDen a) + δ ∧
      ∃ x : ℝ, (n:ℝ) ≤ x ∧ 1 - 5*c ≤ epRaw (B : EPSet) x := by
  obtain ⟨Y,hY,hp⟩ := EprProdSmall (δ*c) (mul_pos hd hc) ⌈1/c⌉₊
  have hcy : 1 ≤ c*Y := (div_le_iff₀' hc).mp (Nat.le_of_ceil_le hY)
  obtain ⟨S,hS,hSm⟩ := EprTailSmall Y c hc
  have hR : epNatD (EprRough 1 S) (EprPprod S) := by
    have h := EprRoughD S (fun p h => (hS p h).1) 1 (by decide)
    simpa only [EprPprod,Nat.cast_one,div_one] using h
  have hA := EprFiniteMass h10 A ha
  have hA' := Tendsto.eventually hA (gt_mem_nhds (show (∑ a ∈ A, epDen a) < 2*c by linarith))
  have hR' := Tendsto.eventually hR (gt_mem_nhds (show EprPprod S < 2*c by linarith))
  let m := max (A.sup id) n + 1
  obtain ⟨X,hX⟩ := eventually_atTop.1 (hA'.and hR')
  obtain ⟨N,hN⟩ := exists_nat_gt (max X (max (n:ℝ) ((m:ℝ)/c)))
  have hxN := (le_max_left _ _).trans_lt hN
  have hnN := (le_max_right _ _).trans_lt hN
  have hnN' := (le_max_left _ _).trans_lt hnN
  have hNp : 0 < N := by exact_mod_cast (Nat.cast_nonneg (α := ℝ) n).trans_lt hnN'
  have hmN := (div_lt_iff₀' hc).mp ((le_max_right _ _).trans_lt hnN)
  have hcN : 1 ≤ c*N := (show 1 ≤ (m:ℝ) by exact_mod_cast Nat.succ_pos _).trans hmN.le
  have hAs : ∀ a ∈ A, (a:ℝ) ≤ c*N := by
    intro a h
    apply le_trans _ hmN.le
    exact_mod_cast (show a ≤ m from (Finset.le_sup (f := id) h).trans ((le_max_left _ _).trans (Nat.le_succ _)))
  let B := EprBlock A S c N
  have hs : A ⊆ A ∪ B := Finset.subset_union_left
  have hs' : B ⊆ A ∪ B := Finset.subset_union_right
  refine ⟨A ∪ B,hs,EprBlockLP ha hcy hS hcN hAs,?_,?_,N,hnN'.le,?_⟩
  · intro b h hbn
    rcases Finset.mem_union.mp h with h|h
    · exact h
    · have hbm : b ≤ m := hbn.trans ((le_max_right _ _).trans (Nat.le_succ _))
      exact False.elim (((Nat.cast_le.mpr hbm).trans hmN.le).not_gt (Finset.mem_filter.mp h).2.1)
  · have hdj : Disjoint A B := by
      refine Finset.disjoint_left.mpr ?_
      intro a h h'
      exact (hAs a h).not_gt (Finset.mem_filter.mp h').2.1
    rw [Finset.sum_union hdj]
    exact add_le_add le_rfl (EprBlockMass hS hc hNp hd hp)
  · obtain ⟨h1,h2⟩ := hX N hxN.le
    have hl := EprBlockHigh (A := A) (S := S) hNp hc h1 h2
    exact hl.trans (EprRawMono (show (B : EPSet) ⊆ (↑(A ∪ B) : EPSet) from hs') (Nat.cast_nonneg _))




structure EprStage (c : ℝ) where
  A : Finset ℕ
  t : ℕ
  lp : epLP (A : EPSet)
  small : (∑ a ∈ A, epDen a) < c

theorem EprAdvance (h10 : readerTenP) (c : ℝ) (hc : 0 < c) (s : EprStage c) :
    ∃ u : EprStage c, s.A ⊆ u.A ∧ s.t < u.t ∧ (∀ a ∈ u.A, a < u.t → a ∈ s.A) ∧
      epRaw (epLA (s.A : EPSet)) (↑(u.t-1 : ℕ)) ≤ 2*c ∧
      ∃ x : ℝ, (s.t:ℝ) ≤ x ∧ 1 - 5*c ≤ epRaw (u.A : EPSet) x := by
  let m := ∑ a ∈ s.A, epDen a
  have hm : m < c := s.small
  have ht := EprFiniteMass h10 s.A s.lp
  obtain ⟨X,hX⟩ := eventually_atTop.1 (Tendsto.eventually ht (gt_mem_nhds (show m < 2*c by linarith)))
  obtain ⟨N,hN⟩ := exists_nat_gt (max X (s.t:ℝ))
  have hN1 : s.t ≤ N := by exact_mod_cast ((le_max_right _ _).trans hN.le)
  have hN2 : epRaw (epLA (s.A : EPSet)) N < 2*c := hX N ((le_max_left _ _).trans hN.le)
  obtain ⟨B,hsub,hlp,havoid,hBound,x,hx,hh⟩ :=
    EprBlockStep h10 c ((c-m)/2) hc (by linarith) s.A s.lp hm.le N
  have hsmall : (∑ a ∈ B, epDen a) < c := hBound.trans_lt (by change m + (c-m)/2 < c; linarith)
  exact ⟨⟨B,N+1,hlp,hsmall⟩,hsub,Nat.lt_succ_of_le hN1,
    fun a h h' => havoid a h (Nat.lt_succ_iff.mp h'),hN2.le,x,(Nat.cast_le.mpr hN1).trans hx,hh⟩

theorem EprWide (h10 : readerTenP) (c : ℝ) (hc : 0 < c) :
    ∃ A, epLP A ∧
      (∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧ 1-5*c ≤ epRaw A x) ∧
      (∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧ epRaw (epLA A) x ≤ 2*c) := by
  let first : EprStage c := ⟨∅,1,by simp [epLP,epDom],by simpa using hc⟩
  choose step hs using EprAdvance h10 c hc
  let T := fun n : ℕ => (step^[n]) first
  have he (n : ℕ) : T (n+1) = step (T n) := Function.iterate_succ_apply' step n first
  have hstep (n : ℕ) :
      (T n).A ⊆ (T (n+1)).A ∧ (T n).t < (T (n+1)).t ∧
      (∀ a ∈ (T (n+1)).A, a < (T (n+1)).t → a ∈ (T n).A) ∧
      epRaw (epLA ((T n).A : EPSet)) (↑((T (n+1)).t-1 : ℕ)) ≤ 2*c ∧
      ∃ x : ℝ, ((T n).t:ℝ) ≤ x ∧ 1 - 5*c ≤ epRaw ((T (n+1)).A : EPSet) x := by
    rw [he]
    exact hs (T n)
  have hsub : Monotone (fun n => (T n).A) := monotone_nat_of_le_succ (fun n => (hstep n).1)
  have ht : StrictMono (fun n => (T n).t) := strictMono_nat_of_lt_succ (fun n => (hstep n).2.1)
  let A : EPSet := {a | ∃ n, a ∈ (T n).A}
  have ha : epLP A := by
    constructor
    · rintro a ⟨n,hn⟩
      exact (T n).lp.1 a hn
    · rintro a ⟨n,hn⟩ b ⟨m,hm⟩
      exact (T (max n m)).lp.2 a (hsub (le_max_left n m) hn) b (hsub (le_max_right n m) hm)
  have hsmall : ∀ n a, a ∈ A → a < (T (n+1)).t → a ∈ (T n).A := by
    rintro n a ⟨m,hm⟩ h
    rcases le_total m n with hmn|hmn
    · exact hsub hmn hm
    induction m, hmn using Nat.le_induction with
    | base => exact hm
    | succ m hnm ih =>
      exact ih ((hstep m).2.2.1 a hm (h.trans_le (ht.monotone (Nat.succ_le_succ hnm))))
  refine ⟨A,ha,?_,?_⟩
  · intro X
    obtain ⟨n,hn⟩ := exists_nat_gt X
    obtain ⟨x,hx,hh⟩ := (hstep n).2.2.2.2
    have hnx : (n:ℝ) ≤ x := (Nat.cast_le.mpr (ht.id_le n)).trans hx
    exact ⟨x,hn.le.trans hnx,hh.trans (EprRawMono (show ((T (n+1)).A : EPSet) ⊆ A from fun _ h => ⟨n+1,h⟩) ((Nat.cast_nonneg n).trans hnx))⟩
  · intro X
    obtain ⟨n,hn⟩ := exists_nat_gt X
    let N := (T (n+1)).t - 1
    have hN : n ≤ N := Nat.le_sub_one_of_lt (ht.id_le (n+1))
    refine ⟨N,hn.le.trans (Nat.cast_le.mpr hN),?_⟩
    have hseg : epSeg N (epLA A) ⊆ epSeg N (epLA ((T n).A : EPSet)) := by
      intro k hk
      obtain ⟨hkk,a,hA,hL⟩ := (EprSegMem _ _ _).mp hk
      have hkn := (Finset.mem_Icc.mp hkk).2
      rw [Nat.floor_natCast] at hkn
      have han := (EprMultiple (ha.1 a hA) hL).2.trans hkn
      have hp := (hstep n).2.1
      have hat : a < (T (n+1)).t := by unfold N at han; omega
      exact (EprSegMem _ _ _).mpr ⟨hkk,a,hsmall n a hA hat,hL⟩
    apply le_trans _ (hstep n).2.2.2.1
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hseg)) (Nat.cast_nonneg _)

theorem EprHighBound (A : EPSet) : ∃ d, epHigh (epRaw A) d ∧ d ≤ 1 := by
  obtain ⟨d,hd⟩ := (EprBi (epRaw A) 1
    ((eventually_gt_atTop (0:ℝ)).mono fun _ hx => EprRawB _ hx)).1
  refine ⟨d,hd,?_⟩
  by_contra! b
  obtain ⟨x,hx,hl⟩ := hd.2 ((d-1)/2) (by linarith) 1
  linarith [(EprRawB A (zero_lt_one.trans_le hx)).2]

theorem prove_claim_23 : claim_23 := by
  have h10 := toReaderTenP
  refine ⟨fun A _ => EprHighBound A,?_⟩
  intro ε hε
  obtain ⟨A,ha,h,_⟩ := EprWide h10 (ε/10) (by linarith)
  obtain ⟨d,hd,_⟩ := EprHighBound A
  obtain ⟨X,hX⟩ := hd.1 (ε/4) (by linarith)
  obtain ⟨x,hx,hl⟩ := h X
  exact ⟨A,d,ha,hd,by linarith [hX x hx]⟩




def EprDB (A : EPSet) : EPSet := (fun a => a*2) '' A

theorem EprDM (a : ℕ) (ha : 1 < a) : epMax (a*2) = epMax a := by
  have hmin : 2 ≤ epMax a := by
    obtain ⟨p,hp⟩ := Nat.nonempty_primeFactors.mpr ha
    exact (Nat.prime_of_mem_primeFactors hp).two_le.trans (Finset.le_sup (f := id) hp)
  unfold epMax
  rw [Nat.primeFactors_mul (by omega) (by decide),Finset.sup_union]
  rw [Nat.prime_two.primeFactors,Finset.sup_singleton]
  exact sup_eq_left.mpr hmin

theorem EprDL (a : ℕ) (ha : 1 < a) : epL (a*2) = EprDB (epL a) := by
  ext n
  constructor
  · rintro ⟨b,hb,rfl,h⟩
    rw [EprDM a ha] at h
    exact ⟨b*a,⟨b,hb,rfl,h⟩,mul_assoc b a 2⟩
  · rintro ⟨m,⟨b,hb,rfl,h⟩,rfl⟩
    refine ⟨b,hb,mul_assoc b a 2,?_⟩
    rw [EprDM a ha]
    exact h

theorem EprDLP (A : EPSet) (ha : epLP A) : epLP (EprDB A) := by
  constructor
  · rintro n ⟨a,h,rfl⟩
    have hl := ha.1 _ h
    change 1 < a*2
    omega
  · rintro n ⟨a,h,rfl⟩ m ⟨b,k,rfl⟩ hne hL
    rw [EprDL a (ha.1 a h)] at hL
    obtain ⟨z,hz,he⟩ := hL
    change z*2 = b*2 at he
    have he' : z = b := by omega
    exact ha.2 a h b k (fun e => hne (congrArg (fun y => y*2) e)) (he' ▸ hz)

theorem EprDUnion (A : EPSet) (ha : epLP A) :
    epLA (EprDB A) = EprDB (epLA A) := by
  ext n
  constructor
  · rintro ⟨m,⟨a,h,rfl⟩,hm⟩
    rw [EprDL a (ha.1 a h)] at hm
    obtain ⟨z,hz,rfl⟩ := hm
    exact ⟨z,⟨a,h,hz⟩,rfl⟩
  · rintro ⟨z,⟨a,h,hz⟩,rfl⟩
    refine ⟨a*2,⟨a,h,rfl⟩,?_⟩
    rw [EprDL a (ha.1 a h)]
    exact ⟨z,hz,rfl⟩

theorem EprDRaw (A : EPSet) {x : ℝ} (hx : 0 < x) :
    epRaw (EprDB A) (x*2) = epRaw A x / 2 := by
  have he : epSeg (x*2) (EprDB A) = (epSeg x A).image (fun n => n*2) := by
    ext n
    rw [EprSegMem,Finset.mem_image]
    constructor
    · rintro ⟨hn,a,h,rfl⟩
      obtain ⟨ha,hx'⟩ := Finset.mem_Icc.mp hn
      change 1 ≤ a*2 at ha
      rw [Nat.le_floor_iff (by positivity)] at hx'
      push_cast at hx'
      exact ⟨a,(EprSegMem _ _ _).mpr ⟨Finset.mem_Icc.mpr
        ⟨by omega,Nat.le_floor (by linarith : (a:ℝ) ≤ x)⟩,h⟩,rfl⟩
    · rintro ⟨a,h,rfl⟩
      obtain ⟨hn,ha⟩ := (EprSegMem _ _ _).mp h
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn
      rw [Nat.le_floor_iff hx.le] at hu
      refine ⟨Finset.mem_Icc.mpr ⟨by omega,Nat.le_floor ?_⟩,a,ha,rfl⟩
      push_cast
      linarith
  unfold epRaw
  rw [he,Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) h)]
  ring

theorem EprCounterDensity (h10 : readerTenP) :
    ∃ A, epLP A ∧ 2 ∉ A ∧ epFibre A 2 = A ∧ ¬∃ d, epNatD (epLA A) d := by
  obtain ⟨A,ha,hh,hl⟩ := EprWide h10 (1/20) (by norm_num)
  have hn : 2 ∉ EprDB A := by
    rintro ⟨a,h,he⟩
    have hs := ha.1 a h
    change a*2 = 2 at he
    omega
  have hf : epFibre (EprDB A) 2 = EprDB A := by
    apply Set.inter_eq_left.mpr
    rintro n ⟨a,h,rfl⟩
    have hp := ha.1 a h
    exact ⟨a,by omega,rfl,fun p hpr _ => by simpa [epMax,Nat.prime_two.primeFactors] using hpr.two_le⟩
  refine ⟨EprDB A,EprDLP A ha,hn,hf,?_⟩
  rintro ⟨d,hd⟩
  rw [EprDUnion A ha] at hd
  obtain ⟨Y,hY⟩ := eventually_atTop.1 (Tendsto.eventually hd
    (Ioo_mem_nhds (show d-1/10<d by linarith) (show d<d+1/10 by linarith)))
  obtain ⟨x,hx,hx'⟩ := hh (max Y 1)
  obtain ⟨y,hy,hy'⟩ := hl (max Y 1)
  have hxp := zero_lt_one.trans_le ((le_max_right _ _).trans hx)
  have hyp := zero_lt_one.trans_le ((le_max_right _ _).trans hy)
  have h1 : epRaw (EprDB (epLA A)) (x*2) < d + 1/10 :=
    (hY (x*2) (by linarith [(le_max_left _ _).trans hx])).2
  have h2 : d - 1/10 < epRaw (EprDB (epLA A)) (y*2) :=
    (hY (y*2) (by linarith [(le_max_left _ _).trans hy])).1
  rw [EprDRaw _ hxp] at h1
  rw [EprDRaw _ hyp] at h2
  have hm := EprRawMono (show A ⊆ epLA A from fun a h => ⟨a,h,epsLself a⟩) hxp.le
  linarith

theorem refute_claim_13 : ¬ claim_13 := by
  have h10 := toReaderTenP
  obtain ⟨A,ha,hn,hf,hd⟩ := EprCounterDensity h10
  intro bad
  have h : ∀ a ∈ epFibre A 2, (epMax a : ℝ)^(1+(0:ℝ)) ≤ a := by
    intro a _
    rw [add_zero,Real.rpow_one]
    exact Nat.cast_le.mpr (Finset.sup_le (fun p hp => Nat.le_of_mem_primeFactors hp))
  obtain ⟨_,_,d,_,hD,_⟩ := bad A ha 0 le_rfl 2 (by decide) hn h
  rw [hf] at hD
  exact hd ⟨d,hD⟩




def cutoffP (x : ℝ) (A : EPSet) := epPrim A ∧ ∀ n ∈ A, x ≤ (n:ℝ)
def tailSetP (x : ℝ) : Set ℝ := {z | ∃ A, cutoffP x A ∧ epF A z}
lemma zeroTailP (x : ℝ) : 0 ∈ tailSetP x := by
  refine ⟨∅,⟨⟨by simp [epDom],by simp⟩,by simp⟩,?_⟩
  have h : HasSum ((∅ : EPSet).indicator epW) 0 := by rw [Set.indicator_empty]; exact hasSum_zero
  exact hasSum_subtype_iff_indicator.mpr h
theorem prove_claim_4 : claim_4 := by
  obtain ⟨C,h⟩ := erdos_sarkozy_szemeredi_1196
  have prim : ∀ {A}, epPrim A → primitive_set A := by
    intro A hA a ha b hb hne hd
    exact hne (hA.2 a ha b hb hd)
  let B := erdos_sum prime_layer
  have hB : ∀ A, epPrim A → ∃ z, epF A z ∧ z ≤ B := by
    intro A hA
    obtain ⟨hs,hle⟩ := theorem_164.2 A (prim hA)
    have he : HasSum (A.indicator erdos_weight) (erdos_sum A) := hs.hasSum
    exact ⟨_,hasSum_subtype_iff_indicator.mpr he,hle⟩
  have bd : ∀ x, BddAbove (tailSetP x) := by
    intro x
    refine ⟨B,?_⟩
    rintro y ⟨A,ha,s⟩
    obtain ⟨z,hz,l⟩ := hB A ha.1
    exact (HasSum.unique s hz).trans_le l
  let u := fun x => sSup (tailSetP x)
  have non : ∀ x, (tailSetP x).Nonempty := fun x => ⟨0,zeroTailP x⟩
  have mn : Antitone u := by
    intro x y l
    refine csSup_le (non y) ?_
    rintro z ⟨A,ha,s⟩
    exact le_csSup (bd x) ⟨A,⟨ha.1,fun n hn => l.trans (ha.2 n hn)⟩,s⟩
  have h0 : BddBelow (Set.range u) := by
    use 0
    rintro _ ⟨x,rfl⟩
    exact le_csSup (bd x) (zeroTailP x)
  refine ⟨⨅ i, u i,⟨u,?_,tendsto_atTop_ciInf mn h0⟩,?_⟩
  · intro x
    constructor
    · intro A g
      obtain ⟨z,hz,_⟩ := hB _ g.1
      exact ⟨z,hz,le_csSup (bd x) ⟨A,g,hz⟩⟩
    · intro ε e
      obtain ⟨z,⟨A,g,s⟩,l⟩ := exists_lt_of_lt_csSup (non x) (sub_lt_self _ e)
      exact ⟨A,z,g,s,l⟩
  · have lim : Tendsto (fun n : ℕ => 1 + C / Real.log n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).add
        ((tendsto_const_nhds (x := C)).div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    refine ge_of_tendsto lim ?_
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    refine (ciInf_le h0 (n:ℝ)).trans (csSup_le (non n) ?_)
    rintro z ⟨A,ha,s⟩
    obtain ⟨_,b⟩ := h.bound n (by exact_mod_cast hn) A (prim ha.1) ha.2
    have t : HasSum (A.indicator epW) z := hasSum_subtype_iff_indicator.mp s
    exact t.tsum_eq.symm.trans_le b
theorem prove_claim_5 : claim_5 := by
  obtain ⟨d,h,g⟩ := prove_claim_4
  have e : 1.5 ≤ epE := by
    unfold epE
    linarith [Real.one_half_lt_eulerMascheroniConstant,Real.add_one_le_exp Real.eulerMascheroniConstant]
  exact ⟨d,h,by nlinarith [Real.pi_gt_three]⟩
theorem prove_claim_64 : claim_64 := fun _ => prove_claim_4



def inclUnitP (threshold : ℕ) (A : EPSet) : EPSet :=
  {n | ∃ a ∈ A, ∃ b : ℕ, 0 < b ∧ n = b*a ∧
    ∀ p : ℕ, p.Prime → p ∣ b → (if a=1 then threshold else epMax a) ≤ p}
def generatorP (threshold : ℕ) : Prop :=
  ∀ S, epPos S →
    (∃! A : EPSet, A ⊆ S ∧ epLP A ∧ inclUnitP threshold A = inclUnitP threshold S) ∧
    (epLP S → ∀ A : EPSet, A ⊆ S → epLP A → inclUnitP threshold A = inclUnitP threshold S → A = S)
def claim_25 : Prop := generatorP 1
lemma impossibleUnitP (t : ℕ) : ¬ generatorP t := by
  intro h
  obtain ⟨A,⟨sub,lp,cov⟩,_⟩ := (h {1} (by simp [epPos])).1
  have m : 1 ∈ inclUnitP t {1} := by
    refine ⟨1,rfl,1,by decide,rfl,?_⟩
    exact fun p hp dv => (hp.ne_one (Nat.eq_one_of_dvd_one dv)).elim
  rw [←cov] at m
  obtain ⟨a,ha,_⟩ := m
  exact (lp.1 a ha).ne' (Set.mem_singleton_iff.mp (sub ha))
theorem refute_claim_25 : ¬ claim_25 := impossibleUnitP 1



open MeasureTheory Set
-- T15 D11 D25. t is the inserted exponent in (3.1); a factor from
-- C has log < t log P(a*). In (3.3), v t is the lower comparison's
-- reciprocal exponent. The terminal case c'=1 has exponent 1/v.
def epAllowed (v t : ℝ) : Prop :=
  0 < t ∧ t ≤ 1 / (v*t) ∧ t ≤ 1 / v

-- D34, D35: normalized cumulative mass H is nondecreasing, total ≤ 1.
-- Summation by parts in (4.2) gives the endpoint H(1)/2
-- plus the integral of H against -d(1/(1+v)).
noncomputable def epFactor (H : ℝ → ℝ) :=
  H 1 / 2 + ∫ v in (0:ℝ)..1, H v / (1+v)^2

def epsUniformGain : Prop :=
  (∀ v : ℝ, 0 < v → v < 1 →
    IsGreatest {t : ℝ | epAllowed v t} (1 / Real.sqrt v)) ∧
  (IntegrableOn (fun v : ℝ => deriv Real.sqrt v / (1+v)) (Ioc 0 1)) ∧
  (∫ v in (0:ℝ)..1, deriv Real.sqrt v / (1+v)) = Real.pi / 4 ∧
  epFactor Real.sqrt = Real.pi / 4 ∧
  ∀ t : ℝ → ℝ, (∀ v ∈ Ioo (0:ℝ) 1, 1 / Real.sqrt v < t v) →
    ∀ H : ℝ → ℝ, MonotoneOn H (Icc 0 1) → H 1 ≤ 1 →
    (∀ v ∈ Ioo (0:ℝ) 1, H v ≤ 1 / t v) →
    IntervalIntegrable (fun v => H v / (1+v)^2) volume 0 1 ∧ epFactor H < Real.pi / 4

lemma epMaxExponent (v : ℝ) (hv : 0 < v) (vl : v < 1) :
    IsGreatest {t : ℝ | epAllowed v t} (1 / Real.sqrt v) := by
  have hs := Real.sqrt_pos.2 hv
  have he := Real.sq_sqrt hv.le
  have hl : v ≤ Real.sqrt v := by nlinarith
  constructor
  · change epAllowed _ _
    refine ⟨by positivity, ?_, one_div_le_one_div_of_le hv hl⟩
    rw [show v * (1 / Real.sqrt v) = Real.sqrt v by field_simp; nlinarith]
  · rintro t ⟨ht,h,_⟩
    have h' := (le_div_iff₀ (by positivity : 0 < v*t)).mp h
    apply (le_div_iff₀ hs).2
    have : (t * Real.sqrt v)^2 ≤ (1:ℝ) := by
      rw [mul_pow, he]
      nlinarith
    nlinarith

private theorem epRootIntegral :
    IntegrableOn (fun v : ℝ => deriv Real.sqrt v / (1+v)) (Ioc 0 1) ∧
    (∫ v in (0:ℝ)..1, deriv Real.sqrt v / (1+v)) = Real.pi/4 ∧
    epFactor Real.sqrt = Real.pi/4 := by
  have hc : ContinuousOn (fun x : ℝ => (1+x)⁻¹) (uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (continuousOn_const.add continuousOn_id).inv₀ fun x hx => by
      change 1 + x ≠ 0
      linarith [hx.1]
  have hi : IntervalIntegrable (fun v => deriv Real.sqrt v / (1+v)) volume 0 1 := by
    simp only [div_eq_mul_inv]
    exact (MonotoneOn.intervalIntegrable_deriv (show MonotoneOn Real.sqrt (uIcc 0 1) from Real.sqrt_monotone.monotoneOn _)).mul_continuousOn hc
  have dc (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun y => Real.arctan (Real.sqrt y)) (deriv Real.sqrt x / (1+x)) x := by
    have h := Real.hasDerivAt_sqrt hx.1.ne'
    have a := (Real.hasDerivAt_arctan (Real.sqrt x)).comp x h
    rw [Real.sq_sqrt hx.1.le, ← h.deriv] at a
    simpa only [Function.comp_def, div_eq_mul_inv, one_mul, mul_comm] using a
  have ca : ContinuousOn (fun x => Real.arctan (Real.sqrt x)) (Icc (0:ℝ) 1) :=
    (Real.continuous_arctan.comp Real.continuous_sqrt).continuousOn
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi, ?_, ?_⟩
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one ca dc hi]
    simp [Real.arctan_one]
  · have cg : ContinuousOn (fun x : ℝ => Real.sqrt x / (1+x)) (Icc 0 1) := by
      refine Real.continuous_sqrt.continuousOn.div (continuousOn_const.add continuousOn_id) ?_
      intro x hx
      change 1 + x ≠ 0
      linarith [hx.1]
    have hi' : IntervalIntegrable (fun x : ℝ => Real.sqrt x / (1+x)^2) volume 0 1 := by
      simp only [div_eq_mul_inv, ← inv_pow]
      exact (Real.continuous_sqrt.intervalIntegrable _ _).mul_continuousOn (hc.pow 2)
    have dg (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
        HasDerivAt (fun y => Real.arctan (Real.sqrt y) - Real.sqrt y / (1+y))
          (Real.sqrt x / (1+x)^2) x := by
      have ne : 1 + x ≠ 0 := by linarith [hx.1]
      have h := Real.hasDerivAt_sqrt hx.1.ne'
      have hd := (dc x hx).sub (h.div ((hasDerivAt_id' x).const_add 1) ne)
      rw [← h.deriv] at hd
      convert hd using 1
      field_simp
      <;> ring
    unfold epFactor
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (ca.sub cg) dg hi']
    simp [Real.arctan_one]
    <;> ring

theorem prove_epsUniformGain : epsUniformGain := by
  obtain ⟨hi,he,hv⟩ := epRootIntegral
  refine ⟨epMaxExponent, hi, he, hv, ?_⟩
  intro t ht H m h1 h
  have hc : ContinuousOn (fun x : ℝ => ((1+x)^2)⁻¹) (uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine ((continuousOn_const.add continuousOn_id).pow 2).inv₀ ?_
    intro x hx
    exact pow_ne_zero _ (show 1+x ≠ 0 by linarith [hx.1])
  have hI : IntervalIntegrable (fun v => H v / (1+v)^2) volume 0 1 := by
    simp only [div_eq_mul_inv]
    exact (MonotoneOn.intervalIntegrable (by rwa [Set.uIcc_of_le zero_le_one] : MonotoneOn H (uIcc 0 1))).mul_continuousOn hc
  have sI : IntervalIntegrable (fun x : ℝ => Real.sqrt x / (1+x)^2) volume 0 1 := by
    simp only [div_eq_mul_inv]
    exact (Real.continuous_sqrt.intervalIntegrable _ _).mul_continuousOn hc
  have strict (v : ℝ) (v1 : v ∈ Ioo (0:ℝ) 1) :
      H v / (1+v)^2 < Real.sqrt v / (1+v)^2 := by
    have vp := Real.sqrt_pos.2 v1.1
    have vl := v1.1
    have w := one_div_lt_one_div_of_lt (by positivity : 0 < 1 / Real.sqrt v) (ht v v1)
    rw [one_div_one_div] at w
    exact div_lt_div_of_pos_right (lt_of_le_of_lt (h v v1) w) (by positivity)
  refine ⟨hI, ?_⟩
  rw [← hv]
  unfold epFactor
  apply add_lt_add_of_le_of_lt (div_le_div_of_nonneg_right (by simpa using h1) (by norm_num))
  apply intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero zero_le_one hI sI
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    rcases hv.2.eq_or_lt with rfl|hr
    · exact div_le_div_of_nonneg_right (by simpa using h1) (by positivity)
    · exact (strict v ⟨hv.1,hr⟩).le
  · intro hz
    have hn : volume.restrict (Ioc (0:ℝ) 1) (Ioo 0 1) = 0 :=
      measure_mono_null (fun v h => strict v h) hz
    rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_self_of_subset_left Set.Ioo_subset_Ioc_self,
      Real.volume_Ioo] at hn
    norm_num at hn


def epsT15part : Prop :=
  (IntegrableOn (fun v : ℝ => deriv Real.sqrt v / (1+v)) (Set.Ioc 0 1)) ∧
  (∫ v in (0:ℝ)..1, deriv Real.sqrt v / (1+v)) = Real.pi/4



def Delta15compatible (v e : ℝ) : Prop :=
  0 < e ∧ (∀ b : ℝ, 1 < b → b^e ≤ b^((1/v)/e)) ∧
          (∀ b : ℝ, 1 < b → b^e ≤ b^(1/v))

def Delta15C (a : ℕ) (e : ℝ) : EPSet := {c | 0 < c ∧ ∀ p : ℕ, Nat.Prime p → p ∣ c →
  epMax (epStar a) ≤ p ∧ (p:ℝ) < (epMax (epStar a) : ℝ) ^ e}

def Delta15Disjoint (v e : ℝ) : Prop :=
  ∀ A, epPrim A → (∀ a ∈ A, ¬ Nat.Prime a) → epClose A v →
  ∀ a ∈ A, ∀ c ∈ Delta15C a e, ∀ a' ∈ A, ∀ c' ∈ Delta15C a' e,
  (a,c) ≠ (a',c') → Disjoint (epL (a*c)) (epL (a'*c'))

noncomputable def Delta15Weight (x : ℝ) := deriv Real.sqrt x / (1+x)
noncomputable def Delta15Gain (v u : ℝ) :=
   (∫ x in (0:ℝ)..u^2, Delta15Weight x) +
    (Real.sqrt v-u)/(1+v) + (∫ x in v..1, Delta15Weight x)

def epsDeltaT15 : Prop :=
  (∀ v : ℝ, 0 < v → v < 1 →
     IsGreatest {e | Delta15compatible v e} (1 / Real.sqrt v)) ∧
  epsT15part ∧
  ∀ v e : ℝ, 0 < v → v < 1 → 1 / Real.sqrt v < e → Delta15Disjoint v e →
     ∃ t : ℝ, 1 / Real.sqrt v < t ∧ t ≤ e ∧ t ≤ 1/v ∧ Delta15Disjoint v t ∧
       Delta15Gain v (1/t) < Real.pi/4

theorem Delta15great {v : ℝ} (hv : 0 < v) (hv1 : v < 1) :
    IsGreatest {e | Delta15compatible v e} (1 / Real.sqrt v) := by
  have hs := Real.sqrt_pos.mpr hv
  have hs2 := Real.sq_sqrt hv.le
  have hlt : v < Real.sqrt v := by
    exact Real.lt_sqrt_of_sq_lt (by nlinarith)
  constructor
  · refine ⟨by positivity,?_,?_⟩
    · intro b hb
      apply Real.rpow_le_rpow_of_exponent_le hb.le
      field_simp
      nlinarith
    · intro b hb
      exact Real.rpow_le_rpow_of_exponent_le hb.le (one_div_le_one_div_of_le hv hlt.le)
  · rintro e ⟨he,h,_⟩
    have hq := (Real.rpow_le_rpow_left_iff (show (1:ℝ)<2 by norm_num)).mp (h 2 (by norm_num))
    field_simp at hq ⊢
    have hx : (e * Real.sqrt v)^2 ≤ 1 := by
      rw [mul_pow,hs2]
      nlinarith
    nlinarith

theorem Delta15der {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z => Real.arctan (Real.sqrt z)) (Delta15Weight x) x := by
  have hs := Real.hasDerivAt_sqrt hx.ne'
  unfold Delta15Weight
  rw [hs.deriv]
  convert hs.arctan using 1
  rw [Real.sq_sqrt hx.le]
  ring

theorem Delta15continuous {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (deriv Real.sqrt) (Set.Icc a b) := by
  have he : Set.EqOn (deriv Real.sqrt) (fun z => 1 / (2 * Real.sqrt z)) (Set.Icc a b) := by
    intro x hx
    exact (Real.hasDerivAt_sqrt (ha.trans_le hx.1).ne').deriv
  apply ContinuousOn.congr _ he
  exact continuousOn_const.div (continuousOn_const.mul Real.continuous_sqrt.continuousOn)
    (fun _ hx => (mul_pos zero_lt_two (Real.sqrt_pos.mpr (ha.trans_le hx.1))).ne')

theorem Delta15integral {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable Delta15Weight volume a b ∧
      (∫ x in a..b, Delta15Weight x) = Real.arctan (Real.sqrt b) - Real.arctan (Real.sqrt a) := by
  have hc := (Real.continuous_arctan.comp Real.continuous_sqrt)
  have hd : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun z => Real.arctan (Real.sqrt z)) (Delta15Weight x) x :=
    fun _ h => Delta15der (ha.trans_lt h.1)
  have hi : IntervalIntegrable Delta15Weight volume a b := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg hc.continuousOn
    · simpa only [Function.comp_def,min_eq_left hab,max_eq_right hab] using hd
    · rw [min_eq_left hab,max_eq_right hab]
      intro x hx
      have hx' := ha.trans_lt hx.1
      rw [Delta15Weight,(Real.hasDerivAt_sqrt hx'.ne').deriv]
      positivity
  exact ⟨hi,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc.continuousOn hd hi⟩

theorem Delta15strict {v u : ℝ} (hv : 0 < v) (hv1 : v < 1) (hu : 0 < u)
    (h : u < Real.sqrt v) : Delta15Gain v u < Real.pi/4 := by
  have hu2 := sq_pos_of_pos hu
  have huv : u^2 < v := by nlinarith [Real.sq_sqrt hv.le]
  let g := fun z => deriv Real.sqrt z / (1+v)
  have hc := Delta15continuous (b := v) hu2
  have hg : ContinuousOn g (Set.Icc (u^2) v) := hc.div_const _
  have hf : ContinuousOn Delta15Weight (Set.Icc (u^2) v) := by
    refine hc.div (continuousOn_const.add continuousOn_id) ?_
    intro z hz
    change 1 + z ≠ 0
    linarith [hz.1]
  have hcmp : (∫ z in u^2..v, g z) < ∫ z in u^2..v, Delta15Weight z := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt huv hg hf
    · intro z hz
      have hz' := hu2.trans hz.1
      unfold g Delta15Weight
      rw [(Real.hasDerivAt_sqrt hz'.ne').deriv]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [hz.2])
    · refine ⟨u^2,⟨le_rfl,huv.le⟩,?_⟩
      unfold g Delta15Weight
      rw [(Real.hasDerivAt_sqrt hu2.ne').deriv]
      exact div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
  have hgint : (∫ z in u^2..v, g z) = Real.sqrt v / (1+v) - Real.sqrt (u^2) / (1+v) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv.le
      (Real.continuous_sqrt.continuousOn.div_const _)
    · intro z hz
      have hs := Real.hasDerivAt_sqrt (hu2.trans hz.1).ne'
      unfold g
      rw [hs.deriv]
      exact hs.div_const _
    · exact hg.intervalIntegrable_of_Icc huv.le
  rw [hgint,(Delta15integral hu2.le huv.le).2,Real.sqrt_sq hu.le] at hcmp
  rw [Delta15Gain,(Delta15integral le_rfl hu2.le).2,(Delta15integral hv.le hv1.le).2,
    Real.sqrt_sq hu.le,Real.sqrt_zero,Real.sqrt_one,Real.arctan_zero,Real.arctan_one,sub_div]
  linarith

theorem prove_epsDeltaT15 : epsDeltaT15 := by
  refine ⟨fun _ hv hv1 => Delta15great hv hv1,?_,?_⟩
  · have hi := Delta15integral (a:=0) le_rfl (b:=1) zero_le_one
    exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi.1,
      by simpa [Delta15Weight] using hi.2⟩
  · intro v e hv hv1 he hd
    have hs := Real.sqrt_pos.mpr hv
    have hv' : v < Real.sqrt v := by
      exact Real.lt_sqrt_of_sq_lt (by nlinarith)
    let t := min e (1/v)
    have ht : 1 / Real.sqrt v < t := lt_min he (one_div_lt_one_div_of_lt hv hv')
    have ht0 := lt_trans (by positivity : 0 < 1/Real.sqrt v) ht
    have hte : t ≤ e := min_le_left _ _
    refine ⟨t,ht,hte,min_le_right _ _,?_,Delta15strict hv hv1 (by positivity) ?_⟩
    · have hc : ∀ a, Delta15C a t ⊆ Delta15C a e := by
        rintro a c ⟨hc,h⟩
        refine ⟨hc,?_⟩
        intro p hp hdiv
        obtain ⟨hL,hU⟩ := h p hp hdiv
        have hpos : 0 < epMax (epStar a) := by
          by_contra! hh
          rw [Nat.eq_zero_of_le_zero hh,Nat.cast_zero,Real.zero_rpow ht0.ne'] at hU
          exact hU.not_ge (Nat.cast_nonneg _)
        exact ⟨hL,hU.trans_le (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpos) hte)⟩
      exact fun A hA hP hClose a ha c hc₁ b hb d hd₁ =>
        hd A hA hP hClose a ha c (hc a hc₁) b hb d (hc b hd₁)
    · exact (div_lt_iff₀ ht0).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hs).mp ht)



def claim_15 : Prop := epsDeltaT15
theorem prove_claim_15 : claim_15 := by exact prove_epsDeltaT15

def epsT53nearest : Prop := ∀ u ∈ epBTable, epMQ u.1 ∧ epRounded (epB u.1) u.2 4

def epsT53trunc : Prop := ∀ u ∈ epBTable, epMQ u.1 ∧ epDecimal (epB u.1) u.2 4



def epsDeltaT53Exact : Prop :=
  ∀ u ∈ epBTable, epMQ u.1 ∧ epB u.1 = (u.2:ℝ)/10000
def epsDeltaT53Upper : Prop :=
  ∀ u ∈ epBTable, epMQ u.1 ∧ epB u.1 ≤ (u.2:ℝ)/10000
noncomputable def DeltaUpper := 1 + 1/(2*(Real.log (2*10^9))^2)
noncomputable def DeltaEstB (q : ℕ) := Real.pi / 4 * (DeltaUpper / epm q^2) * epMu q
def epsDeltaT53UpperRounded : Prop :=
  ∀ u ∈ epBTable, epMQ u.1 ∧ epB u.1 ≤ DeltaEstB u.1 ∧ epRounded (DeltaEstB u.1) u.2 4

theorem Delta53Log7 : Real.log 7 < 1.945911 := by
  have h := (abs_le.mp (Real.abs_log_sub_add_sum_range_le (x := 1/8) (by norm_num) 7)).2
  rw [show (1:ℝ)-1/8 = 7/8 by norm_num,Real.log_div (by norm_num) (by norm_num),
      show Real.log 8 = 3 * Real.log 2 by
        have ht := Real.log_pow (2:ℝ) 3
        norm_num only [Nat.cast_ofNat] at ht
        exact ht] at h
  norm_num [Finset.sum_range_succ] at h
  linarith [Real.log_two_lt_d9]

theorem Delta53Ratio (h5 : epMQ 5) (h7 : epMQ 7)
    (hp : 0 < Real.pi / 4 * (epM 7 / epm 7^2)) :
    Real.pi / 4 * (epM 7 / epm 7^2) ≤ Real.pi / 4 * (epM 5 / epm 5^2) := by
  have hl : epm 5 ≤ epm 7 := by
    refine h7.1.1.2 ?_
    rintro _ ⟨p,hpr,hq,rfl⟩
    exact h5.1.1.1 ⟨p,hpr,by omega,rfl⟩
  have hu : epM 7 ≤ epM 5 := by
    refine h7.2.2 ?_
    rintro _ ⟨x,hx,hx',rfl⟩
    exact h5.2.1 ⟨x,by norm_num at hx ⊢; linarith,hx',rfl⟩
  have hpi : 0 < Real.pi/4 := by positivity
  have hM : 0 < epM 7 := by
    have hh : 0 < epM 7 / epm 7^2 := pos_of_mul_pos_right hp hpi.le
    by_contra! bad
    exact hh.not_ge (div_nonpos_of_nonpos_of_nonneg bad (sq_nonneg _))
  have h5' := h5.1.2
  exact mul_le_mul_of_nonneg_left
    (div_le_div₀ (hM.le.trans hu) hu (by positivity) (pow_le_pow_left₀ h5'.le hl 2)) hpi.le

theorem refute_epsDeltaT53Exact : ¬ epsDeltaT53Exact := by
  intro hf
  obtain ⟨h5,hb5⟩ := hf (5,8795) (by decide)
  obtain ⟨h7,hb7⟩ := hf (7,8507) (by decide)
  change epB 5 = 8795/10000 at hb5
  change epB 7 = 8507/10000 at hb7
  have h5s : (Finset.range 5).filter Nat.Prime = {2,3} := by decide
  have h7s : (Finset.range 7).filter Nat.Prime = {2,3,5} := by decide
  have e5 : epProd 5 = 1/3 := by unfold epProd; norm_num [h5s]
  have e7 : epProd 7 = 4/15 := by unfold epProd; norm_num [h7s]
  let C := fun n : ℕ => Real.pi/4 * (epM n / epm n^2)
  have hw5 : C 5 * (epE * Real.log 5 * (1/3)) = 8795/10000 := by
    simpa only [C,epB,epMu,Nat.cast_ofNat,e5] using hb5
  have hw7 : C 7 * (epE * Real.log 7 * (4/15)) = 8507/10000 := by
    simpa only [C,epB,epMu,Nat.cast_ofNat,e7] using hb7
  have he : 0 < epE := Real.exp_pos _
  have h57 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have h77 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  have hC : 0 < C 7 := pos_of_mul_pos_left
    (show 0 < C 7 * (epE * Real.log 7 * (4/15)) by rw [hw7]; norm_num) (by positivity)
  have hle : C 7 ≤ C 5 := Delta53Ratio h5 h7 hC
  have hB : C 7 * (epE * Real.log 5 * (1/3)) ≤ 8795/10000 :=
    (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq hw5
  nlinarith only [mul_le_mul_of_nonneg_left hB h77.le,
    congrArg (fun z => z * Real.log 5) hw7, Delta53Log7,Real.log_five_gt_d9]



open Filter Set
open scoped Topology

noncomputable def epsRemainder (t : ℝ) := -t/2 + t^2/12 - t^4/120
noncomputable def epsDelta (t : ℝ) := t/(1+t) + epsRemainder (t/(1+t)) -
  epsRemainder t - Real.log (1+t)

private lemma epsRemDeriv (t : ℝ) : HasDerivAt epsRemainder
    (-1/2 + 2*t/12 - 4*t^3/120) t := by
  have h := hasDerivAt_id' t
  unfold epsRemainder
  convert ((((h.neg.div_const 2).add ((h.pow 2).div_const 12))).sub ((h.pow 4).div_const 120)) using 1
  <;> norm_num <;> ring

set_option maxHeartbeats 1000000 in
private lemma epsDeltaDeriv (t : ℝ) (ht : 0 ≤ t) : HasDerivAt epsDelta
    (t^6 * (t^2+5*t+5)/(30*(1+t)^5)) t := by
  have h := hasDerivAt_id' t
  have u := h.const_add 1
  have hn : (1:ℝ) + t ≠ 0 := by positivity
  have d := h.div u hn
  have c := (epsRemDeriv (t/(1+t))).comp t d
  unfold epsDelta
  convert ((d.add c).sub (epsRemDeriv t)).sub (u.log hn) using 1
  · rfl
  · field_simp
    ring

private lemma epsDeltaPos {t : ℝ} (ht : 0 ≤ t) : 0 ≤ epsDelta t := by
  have h : MonotoneOn epsDelta (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x hx => (epsDeltaDeriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (epsDeltaDeriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have h0 : 0 ≤ x := interior_subset hx
      rw [(epsDeltaDeriv x h0).deriv]
      positivity
  simpa [epsDelta,epsRemainder] using h (show (0:ℝ) ∈ Set.Ici 0 by simp) (show t ∈ Set.Ici 0 from ht) ht

noncomputable def epsGammaSeq (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - Real.log n + epsRemainder (1 / (n:ℝ))

set_option maxHeartbeats 700000 in
lemma epsGammaBound : 1.7810724 ≤ Real.exp Real.eulerMascheroniConstant := by
  have he (n : ℕ) (hn : 0 < n) : epsGammaSeq n ≤ epsGammaSeq (n+1) := by
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    have hs : 0 < (n:ℝ)+1 := by positivity
    have w := epsDeltaPos (show 0 ≤ 1/(n:ℝ) by positivity)
    unfold epsDelta at w
    rw [show (1/(n:ℝ))/(1+1/n) = 1/((n:ℝ)+1) by field_simp,
      show 1+1/(n:ℝ) = ((n:ℝ)+1)/n by field_simp,
      Real.log_div hs.ne' hp.ne'] at w
    unfold epsGammaSeq
    rw [harmonic_succ]
    push_cast
    simp only [one_div] at *
    linarith
  have hlim : Tendsto epsGammaSeq atTop (𝓝 Real.eulerMascheroniConstant) := by
    have hr : Continuous epsRemainder := by unfold epsRemainder; fun_prop
    have rz := hr.continuousAt.tendsto.comp
      (tendsto_one_div_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => 1 / (n:ℝ)) atTop (𝓝 0))
    have h := Real.tendsto_harmonic_sub_log.add rz
    rw [show epsRemainder 0 = 0 by norm_num [epsRemainder], add_zero] at h
    exact h
  have hb : epsGammaSeq 10 ≤ Real.eulerMascheroniConstant := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop 10] with n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact ih.trans (he n (by omega))
  have hd : (2.87980075 : ℝ) ≤ Real.eulerMascheroniConstant + Real.log 10 := by
    have hh : epsGammaSeq 10 = 362854895 / 126000000 - Real.log 10 := by
      norm_num [epsGammaSeq,epsRemainder]
      <;> ring
    linarith
  have hx := Real.exp_le_exp.mpr hd
  rw [Real.exp_add, Real.exp_log (by norm_num)] at hx
  have small : 1.4332937161 ≤ Real.exp (2.87980075 / 8) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 10)
    simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
    norm_num
  have hh := pow_le_pow_left₀ (by norm_num) small 8
  rw [← Real.exp_nat_mul] at hh
  norm_num at hh
  linarith

lemma epsLogBound {x a : ℝ} (hx : 0 ≤ x) (h : x ≤ 8) (ha : 0 < a)
    (c : ((∑ m ∈ Finset.range 10, (x/8)^m / (m.factorial:ℝ)) +
      (x/8)^10 * (10+1) / ((Nat.factorial 10:ℝ)*10))^8 ≤ a) : x ≤ Real.log a := by
  rw [Real.le_log_iff_exp_le ha]
  have hs := Real.exp_bound' (show 0 ≤ x/8 by positivity) (by linarith) (n:=10) (by decide)
  have hh := (pow_le_pow_left₀ (Real.exp_pos _).le hs 8).trans c
  rw [← Real.exp_nat_mul, show ((8:ℕ):ℝ)*(x/8) = x by ring] at hh
  exact hh

lemma epLogs₇ : 1.94591014 ≤ Real.log 7 := by
  apply epsLogBound (by norm_num) (by norm_num) (by norm_num)
  simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
  norm_num
lemma epLogs₁₉ : 2.94443897 ≤ Real.log 19 := by
  apply epsLogBound (by norm_num) (by norm_num) (by norm_num)
  simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
  norm_num
lemma epLogs₂₃ : 3.13549421 ≤ Real.log 23 := by
  apply epsLogBound (by norm_num) (by norm_num) (by norm_num)
  simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
  norm_num

private lemma ep55prod3 : epProd 3 = 1/2 := by
  unfold epProd
  rw [show ⌈(3:ℝ)⌉₊ = 3 by norm_num,
    show (Finset.range 3).filter Nat.Prime = {2} by decide]
  norm_num [Finset.prod_insert]
private lemma ep55prod7 : epProd 7 = 4/15 := by
  unfold epProd
  rw [show ⌈(7:ℝ)⌉₊ = 7 by norm_num,
    show (Finset.range 7).filter Nat.Prime = {2,3,5} by decide]
  norm_num [Finset.prod_insert]
private lemma ep55prod8 : epProd 8 = 8/35 := by
  unfold epProd
  rw [show ⌈(8:ℝ)⌉₊ = 8 by norm_num,
    show (Finset.range 8).filter Nat.Prime = {2,3,5,7} by decide]
  norm_num [Finset.prod_insert]
private lemma ep55prod19 : epProd 19 = 3072/17017 := by
  unfold epProd
  rw [show ⌈(19:ℝ)⌉₊ = 19 by norm_num,
    show (Finset.range 19).filter Nat.Prime = {2,3,5,7,11,13,17} by decide]
  norm_num [Finset.prod_insert]
private lemma ep55prod20 : epProd 20 = 55296/323323 := by
  unfold epProd
  rw [show ⌈(20:ℝ)⌉₊ = 20 by norm_num,
    show (Finset.range 20).filter Nat.Prime = {2,3,5,7,11,13,17,19} by decide]
  norm_num [Finset.prod_insert]
private lemma ep55prod23 : epProd 23 = 55296/323323 := by
  unfold epProd
  rw [show ⌈(23:ℝ)⌉₊ = 23 by norm_num,
    show (Finset.range 23).filter Nat.Prime = {2,3,5,7,11,13,17,19} by decide]
  norm_num [Finset.prod_insert]

private lemma ep55Inv {u l : ℝ} (p : 0 < l) (h : l ≤ u) :
    1/u^2 ≤ 1/l^2 :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ p.le h 2)

private theorem ep55decimalFail (d₁ d₂ : ℝ)
    (h₁ : d₁ = epProd 3 - epProd 8) (h₂ : d₂ = epProd 8 - epProd 20) :
    1/(epMu 7)^2 * d₁ + 1/(epMu 19)^2 * d₂ + 1/(epMu 23)^2 * epDen 23 < 0.390126 := by
  have hg : 1.7810724 ≤ epE := epsGammaBound
  have du : (1.7810724 * 1.94591014 * (4/15) : ℝ) ≤ epMu 7 := by
    rw [epMu,ep55prod7]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hg epLogs₇ (by norm_num) (by linarith)) (by norm_num)
  have dv : (1.7810724 * 2.94443897 * (3072/17017) : ℝ) ≤ epMu 19 := by
    rw [epMu,ep55prod19]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hg epLogs₁₉ (by norm_num) (by linarith)) (by norm_num)
  have dw : (1.7810724 * 3.13549421 * (55296/323323) : ℝ) ≤ epMu 23 := by
    rw [epMu,ep55prod23]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hg epLogs₂₃ (by norm_num) (by linarith)) (by norm_num)
  rw [h₁,h₂,ep55prod3,ep55prod8,ep55prod20,epDen,show epMax 23 = 23 by
    rw [epMax, Nat.Prime.primeFactors (by decide : Nat.Prime 23)]; simp,
    Nat.cast_ofNat,ep55prod23]
  refine lt_of_le_of_lt (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (ep55Inv (by norm_num) du) (by norm_num))
    (mul_le_mul_of_nonneg_right (ep55Inv (by norm_num) dv) (by norm_num)))
    (mul_le_mul_of_nonneg_right (ep55Inv (by norm_num) dw) (by norm_num))) ?_
  norm_num


def epsT55digits : Prop :=
  let M := epM (2*10^9)
  let h := Real.pi / 4 * (M * epE / (epMu 23)^2) * epProd 24
  epML (2*10^9) ∧ epDecimal M 1001 3 ∧
  ∃ C₁ C₂, epConstants C₁ C₂ ∧
   (∃ z, epSum {p | Nat.Prime p ∧ 23 < p} (fun p => epM p / epm p^2 * epDen p) z ∧
         C₂ = Real.pi/4 * epE * z) ∧ C₂ ≤ h ∧ epDecimal h 251135 6 ∧
   C₁ = (∑ p ∈ (Finset.Ioc 2 23).filter Nat.Prime, Real.pi/4 * (M / epm p^2) * epE * epDen p) ∧
   C₁ = Real.pi/4 * M * epE * epSubM ∧ epDecimal C₁ 5463 4 ∧
   epSubM = (1/(epMu 7)^2)*epSubD 2 7 + (1/(epMu 19)^2)*epSubD 7 19 +
     (1/(epMu 23)^2)*epDen 23 ∧ epDecimal epSubM 39012 5 ∧ epDecimal epSubM 390126 6 ∧
   (∀ q : ℕ, Nat.Prime q → epSum {p | Nat.Prime p ∧ q < p} epDen (epProd (q+1:ℕ))) ∧
   (∀ q r : ℕ, Nat.Prime q → Nat.Prime r → q < r →
       epSubD q r = epProd (q+1:ℕ) - epProd (r+1:ℕ)) ∧
   0.722 < 2*C₁ ∧ 1/Real.log 4 < 0.722 ∧ 2*(C₁+C₂) ≤ 1.595 ∧
   ∀ A, epPrim A → 2 ∉ A → ∃ s u v, epKChoice A u v ∧ epF A s ∧
    s ≤ u + (2-2*v)*C₁ + 2*C₂ ∧ u + (2-2*v)*C₁ + 2*C₂ ≤ v*(1/Real.log 4 - 2*C₁)+2*(C₁+C₂) ∧
    v*(1/Real.log 4 - 2*C₁)+2*(C₁+C₂) ≤ 2*(C₁+C₂)


def epsDeltaT55 (approx : ℝ → ℕ → ℕ → Prop) : Prop :=
  let M := epM (2*10^9)
  let h := Real.pi / 4 * (M * epE / (epMu 23)^2) * epProd 24
  epML (2*10^9) ∧ approx M 1001 3 ∧
  ∃ C₁ C₂, epConstants C₁ C₂ ∧
   (∃ z, epSum {p | Nat.Prime p ∧ 23 < p} (fun p => epM p / epm p^2 * epDen p) z ∧
         C₂ = Real.pi/4 * epE * z) ∧ C₂ ≤ h ∧ approx h 251135 6 ∧
   C₁ = (∑ p ∈ (Finset.Ioc 2 23).filter Nat.Prime, Real.pi/4 * (M / epm p^2) * epE * epDen p) ∧
   C₁ = Real.pi/4 * M * epE * epSubM ∧ approx C₁ 5463 4 ∧
   epSubM = (1/(epMu 7)^2)*epSubD 2 7 + (1/(epMu 19)^2)*epSubD 7 19 +
     (1/(epMu 23)^2)*epDen 23 ∧ approx epSubM 39012 5 ∧ approx epSubM 390126 6 ∧
   (∀ q : ℕ, Nat.Prime q → epSum {p | Nat.Prime p ∧ q < p} epDen (epProd (q+1:ℕ))) ∧
   (∀ q r : ℕ, Nat.Prime q → Nat.Prime r → q < r →
       epSubD q r = epProd (q+1:ℕ) - epProd (r+1:ℕ)) ∧
   0.722 < 2*C₁ ∧ 1/Real.log 4 < 0.722 ∧ 2*(C₁+C₂) ≤ 1.595 ∧
   ∀ A, epPrim A → 2 ∉ A → ∃ s u v, epKChoice A u v ∧ epF A s ∧
    s ≤ u + (2-2*v)*C₁ + 2*C₂ ∧ u + (2-2*v)*C₁ + 2*C₂ ≤ v*(1/Real.log 4 - 2*C₁)+2*(C₁+C₂) ∧
    v*(1/Real.log 4 - 2*C₁)+2*(C₁+C₂) ≤ 2*(C₁+C₂)

def Delta55Mixed (z : ℝ) (a k : ℕ) := epDecimal z a k ∨ epRounded z a k

theorem Delta55NearestImpossible (z : ℝ) : ¬ (epRounded z 39012 5 ∧ epRounded z 390126 6) := by
  rintro ⟨h₁,h₂⟩
  unfold epRounded at *
  have h := (abs_le.mp h₁).2
  have k := (abs_le.mp h₂).1
  norm_num at h k
  linarith

theorem refute_epsDeltaT55Nearest : ¬ epsDeltaT55 epRounded := by
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,h,k,_⟩
  exact Delta55NearestImpossible epSubM ⟨h,k⟩

theorem Delta55PrefixEq : epsDeltaT55 epDecimal ↔ epsT55digits := Iff.rfl

theorem Delta55SubtotalBothModes :
    epDecimal (39012577/100000000) 39012 5 ∧ epRounded (39012577/100000000) 390126 6 := by
  norm_num [epDecimal,epRounded]



-- T55 decimal continuation as printed. Uniform nearest rounding is separate.
def claim_55 : Prop := epsDeltaT55 epDecimal
theorem refute_claim_55 : ¬ claim_55 := by
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,h,_,k,_,idn,_⟩
  have r₁ := idn 2 7 (by decide) (by decide) (by decide)
  have r₂ := idn 7 19 (by decide) (by decide) (by decide)
  norm_num at r₁ r₂
  have hbad := ep55decimalFail _ _ r₁ r₂
  rw [← h] at hbad
  have hk := k.1
  norm_num at hk
  linarith

open Filter
lemma epDivAntichain {A : EPSet} (h : epPrim A) : primitive_set A := by
  intro a ha b hb hne hd
  exact hne (h.2 a ha b hb hd)

lemma epSumIdentity {A : EPSet} (h : Summable (fun n : ℕ => A.indicator erdos_weight n)) :
    epF A (erdos_sum A) := by
  have h1 : HasSum (A.indicator erdos_weight) (erdos_sum A) := h.hasSum
  exact hasSum_subtype_iff_indicator.mpr h1

theorem prove_claim_2 : claim_2 := by
  intro A hA
  obtain ⟨h,le⟩ := theorem_164.2 A (epDivAntichain hA)
  exact ⟨_,_,epSumIdentity h,epSumIdentity theorem_164.1,le⟩

theorem prove_claim_1 : claim_1 := by
  exact prove_claim_2

private lemma epRestrictedOdd {k : ℕ} (hk : 1 ≤ k) (Q : EPSet) :
    epRestricted (epNk k) Q = oddBM_terminal k Q := by
  ext n
  constructor
  · exact fun h => ⟨h.1.2,h.2⟩
  · exact fun h => ⟨⟨ArithmeticFunction.cardFactors_pos_iff_one_lt.mp
        (show 0 < ArithmeticFunction.cardFactors n from (show ArithmeticFunction.cardFactors n = k from h.1).symm ▸ hk),
       h.1⟩,h.2⟩

theorem prove_claim_30 : claim_30 := by
  intro k hk A hA hΩ Q hQ
  have oddQ : IsSetOfOddPrimes Q := fun q h => ⟨(hQ q h).1,(hQ q h).2.ne'⟩
  have pa := epDivAntichain hA
  have p₁ : primitive_set (restrict_to_primes A Q) := pa.subset (fun _ h => h.1)
  have p₂ := oddBM_terminal_primitive k oddQ
  rw [epRestrictedOdd hk]
  exact ⟨_,_,epSumIdentity (theorem_164.2 _ p₁).1,
    epSumIdentity (theorem_164.2 _ p₂).1,
    theorem_odd_banks_martin hk oddQ pa (fun n h => hΩ n h)⟩

lemma epInSeg (A : EPSet) (x : ℝ) (n : ℕ) :
    n ∈ epSeg x A ↔ (1 ≤ n ∧ n ≤ ⌊x⌋₊) ∧ n ∈ A := by
  rw [epSeg, Finset.mem_filter, Finset.mem_Icc]

lemma epLL_to_u (A : EPSet) (x : ℝ) :
    epLL A x = erdos_sum_up_to (A ∩ Set.Ioi 1) x / Real.log (Real.log x) := by
  unfold epLL erdos_sum_up_to erdos_sum
  congr 1
  symm
  rw [tsum_eq_sum (s := epSeg x (A ∩ Set.Ioi 1)) ?_]
  · apply Finset.sum_congr rfl
    intro n hn
    rw [epInSeg] at hn
    have hm : n ∈ (A ∩ Set.Ioi 1) ∩ real_initial_segment x :=
      ⟨hn.2,hn.1.1, (Nat.cast_le.mpr hn.1.2).trans (Nat.floor_le (by
        by_contra! h
        have he := Nat.floor_of_nonpos h.le
        omega))⟩
    rw [Set.indicator_of_mem hm]
    rfl
  · intro n hn
    apply Set.indicator_of_notMem
    intro hm
    apply hn
    exact (epInSeg _ _ _).mpr ⟨⟨hm.2.1,Nat.le_floor hm.2.2⟩,hm.1⟩

lemma epLL_limsup (A : EPSet) {d : ℝ} (h : epHigh (epLL A) d) :
    d ≤ upper_doubly_log_density (A ∩ Set.Ioi 1) := by
  unfold upper_doubly_log_density
  simp_rw [← epLL_to_u]
  obtain ⟨X,hX⟩ := h.1 1 zero_lt_one
  have hu : IsBoundedUnder (· ≤ ·) atTop (epLL A) := ⟨d+1,eventually_atTop.2 ⟨X,hX⟩⟩
  apply le_limsup_of_le hu
  intro b hb
  obtain ⟨Y,hY⟩ := eventually_atTop.1 hb
  by_contra! ht
  obtain ⟨y,hy,hdy⟩ := h.2 ((d-b)/2) (by linarith) Y
  linarith [hY y hy]

lemma epRangeCard {n : ℕ → ℕ} (h : StrictMono n) (ha : ∀ i, 1 < n i) (x : ℝ) :
    (epSeg x (Set.range n)).card = chain_count_up_to n x := by
  have e : (↑(epSeg x (Set.range n)) : Set ℕ) =
      n '' {i : ℕ | (n i : ℝ) ≤ x} := by
    ext k
    rw [Set.mem_image, Finset.mem_coe, epSeg, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hl,hu⟩,i,rfl⟩
      have hx : 0 ≤ x := by
        by_contra! hx
        have h0 := Nat.floor_of_nonpos hx.le
        omega
      exact ⟨i,(Nat.cast_le.mpr hu).trans (Nat.floor_le hx),rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨(ha i).le,Nat.le_floor hi⟩,i,rfl⟩
  rw [← Set.ncard_coe_finset,e,Set.ncard_image_of_injective _ h.injective]
  rfl

theorem prove_claim_7 : claim_7 := by
  intro A _ d h hd
  have hd' := epLL_limsup A h
  obtain ⟨n,⟨hs,hn⟩,hh,hu⟩ := theorem_1217 _ (hd.trans_le hd')
  have hp : ∀ i, 1 < n i := fun i => (hh i).2
  refine ⟨n,⟨hs,fun i => ⟨hp i,(hh i).1⟩,hn⟩,?_⟩
  intro ε hε Y
  have hg : 1 ≤ epE := Real.one_le_exp (by linarith [Real.one_half_lt_eulerMascheroniConstant])
  have wd : d / epE - ε < upper_doubly_log_density (A ∩ Set.Ioi 1) :=
    (sub_lt_self _ hε).trans_le ((div_le_self hd.le hg).trans hd')
  have hlt := (ENNReal.ofReal_lt_ofReal_iff (hd.trans_le hd')).2 wd
  unfold upper_chain_density_at_least upper_chain_density at hu
  obtain ⟨y,hy,hY⟩ := ((frequently_lt_of_lt_limsup (by isBoundedDefault) (hlt.trans_le hu)).and_eventually
    (eventually_ge_atTop Y)).exists
  refine ⟨y,hY,?_⟩
  rw [epRangeCard hs hp]
  by_contra! hf
  exact hy.not_ge (ENNReal.ofReal_le_ofReal hf.le)




def Delta55Dusart612 : Prop := ∀ k : ℕ, 1 < k →
  epE * Real.log k * epProd (↑(k+1 : ℕ)) ≤ 1 + 0.2 / (Real.log k)^2

theorem Delta55Tighter (hd : Delta55Dusart612) (hM : epML (2*10^9)) :
    epM (2*10^9) ≤ 1.00049 := by
  refine hM.2 ?_
  rintro _ ⟨y,hy,hy',rfl⟩
  let k := ⌈y⌉₊ - 1
  have hc : ⌈y⌉₊ = k+1 := by
    have h : 0 < ⌈y⌉₊ := Nat.ceil_pos.mpr hy'
    unfold k
    omega
  have hyk : y ≤ (k:ℝ) + 1 := by simpa only [hc,Nat.cast_add,Nat.cast_one] using Nat.le_ceil y
  have hkb : (10:ℝ)^9 ≤ k := by linarith
  have hkn : 1 < k := by exact_mod_cast (show (1:ℝ)<k by linarith)
  have hk0 : (0:ℝ)<k := by linarith
  have hl : 20.5 ≤ Real.log k := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<10^9) hkb
    rw [Real.log_pow,Real.log_ten_eq] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith [Real.log_two_gt_d9,Real.log_five_gt_d9]
  have hylog : Real.log y ≤ Real.log k + 0.000000001 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hy' hk0)
    rw [Real.log_div hy'.ne' hk0.ne'] at h
    have hb : y/k ≤ 1.000000001 := (div_le_iff₀ hk0).mpr (by linarith)
    linarith
  have he : epProd y = epProd (↑(k+1 : ℕ)) := by unfold epProd; rw [Nat.ceil_natCast,hc]
  have h0 : 0 < epE := Real.exp_pos _
  have h1 : 0 < epProd y := by
    apply Finset.prod_pos
    intro p hp
    have h : 1 < (p:ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt
    exact sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < (p:ℝ))).mpr (by simpa using h))
  have hd' := hd k hkn
  rw [← he] at hd'
  have hh : 0.2 / (Real.log k)^2 ≤ 0.00048 := by
    apply (div_le_iff₀ (by positivity : 0 < (Real.log k)^2)).mpr
    nlinarith
  have hu : Real.log y ≤ 1.00000001 * Real.log k := by linarith
  unfold epMu
  nlinarith only [hd',hh,mul_le_mul_of_nonneg_right hu (mul_pos h0 h1).le]

theorem Delta55NoPrefix (hd : Delta55Dusart612) : ¬ epsT55digits := by
  rintro ⟨hM,⟨hl,_⟩,_⟩
  norm_num at hl
  linarith [Delta55Tighter hd hM]

theorem Delta55NoMixed (hd : Delta55Dusart612) : ¬ epsDeltaT55 Delta55Mixed := by
  rintro ⟨hM,(⟨hl,_⟩|h),_⟩
  · norm_num at hl
    linarith [Delta55Tighter hd hM]
  · have hl := (abs_le.mp h).1
    norm_num at hl
    linarith [Delta55Tighter hd hM]




def Delta58Lower (v : ℝ) (N : EPSet) :=
  ∃ c : ℝ, 0 < c ∧ ∀ n ∈ N, c * Real.log (Real.log n) ≤ (epD v n).card

def Delta58WithDomain (v : ℝ) (U V : EPSet) :=
  Delta58Lower v V ∧
  ∃ (β : U → ℕ) (B : EPSet), (∀ n : U, epBeta v n.val (β n)) ∧
    let imageV : EPSet := β '' {n : U | n.val ∈ V}
    epGen imageV B ∧ epLA B = epLA imageV ∧ U ⊆ epLA imageV ∧ epNatD (epLA B) 1 ∧
    B ⊆ imageV ∧ (∀ n ∈ imageV, (n:ℝ) ≤ (epMax n:ℝ)^(1+v))

def epsDeltaT58Mixed : Prop :=
  ∀ u v : ℝ, 0 < u → 0 < v → u ≠ v → ∀ ρ U V, epDickman ρ → epBovey u U ρ →
    epBovey v V ρ → Delta58WithDomain v U V

def epsDeltaT58MixedTotal : Prop :=
  ∀ u v : ℝ, 0 < u → 0 < v → u ≠ v → ∀ ρ U V, epDickman ρ → epBovey u U ρ →
    epBovey v V ρ → V ⊆ U ∧ Delta58WithDomain v U V

def epsDeltaT58Same : Prop :=
  ∀ v : ℝ, 0 < v → ∀ ρ V, epDickman ρ → epBovey v V ρ → Delta58WithDomain v V V

theorem Delta58card {A B : EPSet} (k : ℕ) (h : ∀ n, n ≠ k → (n ∈ A ↔ n ∈ B)) (x : ℝ) :
    (epSeg x A).card ≤ (epSeg x B).card + 1 := by
  have hsub : epSeg x A ⊆ insert k (epSeg x B) := by
    intro n hn
    by_cases he : n = k
    · exact Finset.mem_insert.mpr (.inl he)
    obtain ⟨hi,ha⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hi,(h n he).mp ha⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

theorem Delta58Stable {A B : EPSet} {ρ : ℝ → ℝ} {v : ℝ} (hv : epBovey v A ρ)
    (k : ℕ) (hk : 1 < k) (h : ∀ n, n ≠ k → (n ∈ A ↔ n ∈ B)) : epBovey v B ρ := by
  obtain ⟨hA,hD,hT⟩ := hv
  refine ⟨?_,?_,?_⟩
  · intro n hn
    by_cases he : n = k
    · rwa [he]
    exact hA n ((h n he).mpr hn)
  · have hz : Tendsto (fun t : ℝ => 1/t) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_id
    have h₁ := Tendsto.sub hD hz
    have h₂ := Tendsto.add hD hz
    rw [sub_zero] at h₁
    rw [add_zero] at h₂
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      unfold epRaw
      rw [← sub_div]
      refine div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr ?_) hx.le
      exact_mod_cast Delta58card k h x
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      unfold epRaw
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hx.le
      exact_mod_cast Delta58card k (fun n he => (h n he).symm) x
  · apply tendsto_iff_forall_eventually_mem.mpr
    intro s hs
    have he := eventually_inf_principal.mp (tendsto_iff_forall_eventually_mem.mp hT s hs)
    apply eventually_inf_principal.mpr
    filter_upwards [he,eventually_gt_atTop k] with n hn hn' hB
    exact hn ((h n hn'.ne').mpr hB)

theorem Delta58TotalFails {ρ : ℝ → ℝ} {u v : ℝ} {U V : EPSet}
    (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v) (hd : epDickman ρ)
    (hU : epBovey u U ρ) (hV : epBovey v V ρ) : ¬ epsDeltaT58MixedTotal := by
  intro bad
  have hU' : epBovey u (U \ {2}) ρ := Delta58Stable hU 2 (by decide) (fun n h => by simp [h])
  have hV' : epBovey v (insert 2 V) ρ := Delta58Stable hV 2 (by decide) (fun n h => by simp [h])
  have h := (bad _ _ hu hv hne ρ _ _ hd hU' hV').1 (show 2 ∈ insert 2 V from Set.mem_insert _ _)
  exact h.2 rfl

theorem Delta58Tail {V : EPSet} {ρ : ℝ → ℝ} {v : ℝ} (hV : epBovey v V ρ)
    (N : ℕ) : epBovey v (V ∩ Set.Ici N) ρ := by
  induction N with
  | zero =>
    have h : V ∩ Set.Ici 0 = V := by ext n; simp
    rwa [h]
  | succ n ih =>
    by_cases hn : 1 < n
    · exact Delta58Stable ih n hn (fun k hk => by
        simp only [Set.mem_inter_iff,Set.mem_Ici]
        exact and_congr_right fun _ => by omega)
    · have h : V ∩ Set.Ici (n+1) = V ∩ Set.Ici n := by
        ext k
        simp only [Set.mem_inter_iff,Set.mem_Ici]
        exact and_congr_right fun h => by have := hV.1 k h; omega
      rwa [h]

theorem Delta58CrossFails {ρ : ℝ → ℝ} {u v : ℝ} {U V : EPSet}
    (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v) (hd : epDickman ρ)
    (hU : epBovey u U ρ) (hV : epBovey v V ρ) : ¬ epsDeltaT58Mixed := by
  intro bad
  obtain ⟨c,hc,hcV⟩ := (bad _ _ hu hv hne ρ _ _ hd hU hV).1
  have ht : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (eventually_gt_atTop (1/c)))
  have hU' : epBovey u (insert 2 U) ρ := Delta58Stable hU 2 (by decide) (fun n h => by simp [h])
  have hV' := Delta58Tail hV N
  obtain ⟨_,β,B,hβ,_,_,hinc,_,_,_⟩ := bad _ _ hu hv hne ρ _ _ hd hU' hV'
  obtain ⟨a,⟨n,hn,rfl⟩,ha⟩ := hinc (show 2 ∈ insert 2 U from Set.mem_insert _ _)
  obtain ⟨p,hp,hmax,hb,_⟩ := hβ n
  have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors ((Finset.mem_filter.mp hp).1)
  obtain ⟨b,_,he,_⟩ := ha
  have hp2 : p ∣ 2 := by
    rw [he,hb]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have heq := (Nat.prime_two.eq_one_or_self_of_dvd p hp2).resolve_left hpr.ne_one
  have hsub : epD v n.val ⊆ ({2} : Finset ℕ) := by
    intro q hq
    have hqr : Nat.Prime q := Nat.prime_of_mem_primeFactors ((Finset.mem_filter.mp hq).1)
    exact Finset.mem_singleton.mpr (le_antisymm ((hmax q hq).trans heq.le) hqr.two_le)
  have hs : ((epD v n.val).card:ℝ) ≤ 1 := by
    exact_mod_cast (show (epD v n.val).card ≤ 1 by simpa using Finset.card_le_card hsub)
  have hl : 1 < c * Real.log (Real.log n.val) := (div_lt_iff₀' hc).mp (hN n.val hn.2)
  exact hl.not_ge ((hcV n.val hn.1).trans hs)

end Audit.A2728
