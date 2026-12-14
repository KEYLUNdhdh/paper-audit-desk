import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3602

open MeasureTheory

/-! Audit package for arXiv:1910.05575 -/

/-! ### Section 3.1: multiclass analogue of Theorem 3.10 (ii) -/

/-- A probability vector on a two-point space. -/
def IsProb2 (p : Fin 2 → ℝ) : Prop := (∀ y, 0 ≤ p y) ∧ (∑ y, p y) = 1

/-- Profile of a discrete density: mass of the super-level set. -/
noncomputable def profile2 (p : Fin 2 → ℝ) (t : ℝ) : ℝ := ∑ y, if t ≤ p y then p y else 0

/-- Oracle cutoff: largest threshold whose super-level set has coverage at least 1 - alpha. -/
noncomputable def tstar2 (p : Fin 2 → ℝ) (α : ℝ) : ℝ := sSup {t : ℝ | 1 - α ≤ profile2 p t}

/-- Printed profile distance for multiclass classification. -/
def dg2 (p q : Fin 2 → ℝ) : ℝ := ∑ y, (p y - q y) ^ 2

/-- Section 3.1: the classification analogue of Theorem 3.10 (ii):
equal oracle cutoffs force zero printed profile distance. -/
def claim_3 : Prop :=
  ∀ p q : Fin 2 → ℝ, IsProb2 p → IsProb2 q →
    (∀ α : ℝ, 0 < α → α < 1 → tstar2 p α = tstar2 q α) → dg2 p q = 0

/-- Label-swapped probabilities: same profile, different vector. -/
noncomputable def pSwap : Fin 2 → ℝ := ![1 / 5, 4 / 5]

noncomputable def qSwap : Fin 2 → ℝ := ![4 / 5, 1 / 5]

theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  have hp : IsProb2 pSwap := by
    constructor
    · intro y
      fin_cases y <;> norm_num [pSwap]
    · simp [pSwap, Fin.sum_univ_two]
      norm_num
  have hq : IsProb2 qSwap := by
    constructor
    · intro y
      fin_cases y <;> norm_num [qSwap]
    · simp [qSwap, Fin.sum_univ_two]
      norm_num
  have hts : ∀ α : ℝ, 0 < α → α < 1 → tstar2 pSwap α = tstar2 qSwap α := by
    intro α h0 h1
    have hprof : profile2 pSwap = profile2 qSwap := by
      funext t
      simp only [profile2, pSwap, qSwap, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      exact add_comm _ _
    rw [tstar2, tstar2, hprof]
  have hd := h pSwap qSwap hp hq hts
  have hdg : dg2 pSwap qSwap = 18 / 25 := by
    simp [dg2, pSwap, qSwap, Fin.sum_univ_two]
    norm_num
  rw [hdg] at hd
  norm_num at hd

/-! ### Theorem 2.2: marginal coverage of Dist-split -/

/-- 1-based rank of the new calibration value among the calibration values. -/
noncomputable def rankOf {Ω : Type} {n : ℕ} (U : Fin (n + 1) → Ω → ℝ) (ω : Ω) : ℕ :=
  1 + (Finset.univ.filter (fun i : Fin (n + 1) => i ≠ Fin.last n ∧ U i ω < U (Fin.last n) ω)).card

/-- Theorem 2.2 as printed.  The band is the interval between the order statistics with
the indices of the supplementary definition, and the proof of the theorem only uses that the
calibration values are a.s. distinct and exchangeable, which follows from i.i.d. data and
continuity of the conditional cdf and of its estimator. -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (α : ℝ), 1 ≤ n → 0 < α → α < 1 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (U : Fin (n + 1) → Ω → ℝ),
      (∀ i j : Fin (n + 1), i ≠ j → μ {ω | U i ω = U j ω} = 0) →
      (∀ i j : Fin (n + 1), μ {ω | U i ω ≤ U j ω} = μ {ω | U j ω ≤ U i ω}) →
      1 - α ≤ (μ {ω | Nat.floor ((n : ℝ) * α / 2) ≤ rankOf U ω ∧ rankOf U ω ≤ Nat.ceil ((n : ℝ) * (1 - α / 2))}).toReal ∧
        (μ {ω | Nat.floor ((n : ℝ) * α / 2) ≤ rankOf U ω ∧ rankOf U ω ≤ Nat.ceil ((n : ℝ) * (1 - α / 2))}).toReal ≤
          1 - α + 1 / ((n : ℝ) + 1)

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  haveI : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have hρatom : ∀ x : ℝ, (volume.restrict (Set.Ioo (0 : ℝ) 1)) {x} = 0 := by
    intro x
    rw [Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton x)
  let ρ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let μ : Measure (ℝ × ℝ) := ρ.prod ρ
  haveI : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have hdiag : μ (Set.diagonal ℝ) = 0 := by
    show (ρ.prod ρ) (Set.diagonal ℝ) = 0
    rw [Measure.prod_apply measurableSet_diagonal]
    have hslice : ∀ a : ℝ, ρ (Prod.mk a ⁻¹' Set.diagonal ℝ) = 0 := by
      intro a
      have hset : Prod.mk a ⁻¹' Set.diagonal ℝ = {a} := by
        ext b
        simp [Set.mem_diagonal_iff, eq_comm]
      rw [hset]
      exact hρatom a
    simp [hslice]
  have hsymm : μ {ω : ℝ × ℝ | ω.1 ≤ ω.2} = μ {ω : ℝ × ℝ | ω.2 ≤ ω.1} := by
    have hmap : μ.map Prod.swap = μ := by
      show (ρ.prod ρ).map Prod.swap = ρ.prod ρ
      exact Measure.prod_swap
    conv_lhs => rw [← hmap]
    rw [Measure.map_apply (by measurability) (by measurability)]
    congr 1
  have hhalf : (μ {ω : ℝ × ℝ | ω.2 ≤ ω.1}).toReal = 1 / 2 := by
    have hunion : {ω : ℝ × ℝ | ω.1 ≤ ω.2} ∪ {ω : ℝ × ℝ | ω.2 ≤ ω.1} = Set.univ := by
      ext p
      simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact le_total p.1 p.2
    have hinter : {ω : ℝ × ℝ | ω.1 ≤ ω.2} ∩ {ω : ℝ × ℝ | ω.2 ≤ ω.1} = Set.diagonal ℝ := by
      ext p
      simp [Set.mem_diagonal_iff, le_antisymm_iff]
    have hkey := measure_union_add_inter (μ := μ) ({ω : ℝ × ℝ | ω.1 ≤ ω.2})
      (t := {ω : ℝ × ℝ | ω.2 ≤ ω.1}) (by measurability)
    rw [hunion, hinter, hdiag, measure_univ, hsymm] at hkey
    have hfin : μ {ω : ℝ × ℝ | ω.2 ≤ ω.1} ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      calc μ {ω : ℝ × ℝ | ω.2 ≤ ω.1} ≤ μ Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    have hx : (μ {ω : ℝ × ℝ | ω.2 ≤ ω.1}).toReal + (μ {ω : ℝ × ℝ | ω.2 ≤ ω.1}).toReal = 1 := by
      have h2 : (μ {ω : ℝ × ℝ | ω.2 ≤ ω.1} + μ {ω : ℝ × ℝ | ω.2 ≤ ω.1}).toReal = 1 := by
        rw [← hkey]
        norm_num
      rwa [ENNReal.toReal_add hfin hfin] at h2
    linarith
  let U : Fin 2 → ℝ × ℝ → ℝ := fun i => if i = 0 then Prod.fst else Prod.snd
  have hpair : ∀ i j : Fin 2, i ≠ j → μ {ω | U i ω = U j ω} = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [U]
    · simpa [Set.diagonal] using hdiag
    · simpa [Set.diagonal, eq_comm] using hdiag
  have hsym : ∀ i j : Fin 2, μ {ω | U i ω ≤ U j ω} = μ {ω | U j ω ≤ U i ω} := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [U]
    · exact hsymm
    · exact hsymm.symm
  unfold claim_1 at h
  have h1 := h 1 (3 / 10) (by norm_num) (by norm_num) (by norm_num) (ℝ × ℝ) μ U hpair hsym
  have hrank : ∀ ω : ℝ × ℝ, rankOf U ω = if ω.1 < ω.2 then 2 else 1 := by
    intro ω
    simp only [rankOf]
    have hf : (Finset.univ.filter (fun i : Fin 2 => i ≠ Fin.last 1 ∧ U i ω < U (Fin.last 1) ω)) =
        if ω.1 < ω.2 then {0} else ∅ := by
      ext i
      fin_cases i
      · simp [U, Fin.last]
        by_cases h : ω.1 < ω.2 <;> simp [h]
      · simp [U, Fin.last]
        by_cases h : ω.1 < ω.2 <;> simp [h]
    rw [hf]
    by_cases h : ω.1 < ω.2 <;> simp [h]
  have hset : {ω : ℝ × ℝ |
      Nat.floor (((1 : ℕ) : ℝ) * (3 / 10) / 2) ≤ rankOf U ω ∧
        rankOf U ω ≤ Nat.ceil (((1 : ℕ) : ℝ) * (1 - (3 / 10) / 2))} =
      {ω : ℝ × ℝ | ω.2 ≤ ω.1} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [hrank ω]
    norm_num
    constructor
    · intro h2
      by_contra hlt
      rw [not_le] at hlt
      rw [if_pos hlt] at h2
      norm_num at h2
    · intro hle
      rw [if_neg (not_lt.2 hle)]
  rw [hset, hhalf] at h1
  norm_num at h1

/-! ### Theorem 2.5: the limit band is not optimal for the printed loss -/

/-- The interval loss printed in Theorem 2.5 (no factor 1/2 on the width term). -/
noncomputable def lossL (α a b y : ℝ) : ℝ := α * (b - a) + max (a - y) 0 + max (y - b) 0

/-- Expected printed loss when Y is uniform on [0,1]. -/
noncomputable def expLossUnif (α a b : ℝ) : ℝ := ∫ y in (0 : ℝ)..1, lossL α a b y

/-- Theorem 2.5 in the form its proof uses (Lemma 3.15): the band limit
[F^-1(α/2), F^-1(1-α/2)] must be optimal for the printed loss. For F uniform this says
that for every α the interval (α/2, 1-α/2) minimises the expected printed loss. -/
def claim_2 : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
    IsMinOn (fun p : ℝ × ℝ => expLossUnif α p.1 p.2) {p : ℝ × ℝ | p.1 ≤ p.2} (α / 2, 1 - α / 2)

theorem integral_max_sub (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    (∫ y in (0 : ℝ)..1, max (a - y) 0) = a ^ 2 / 2 := by
  have h1 : ∫ y in (0 : ℝ)..a, max (a - y) 0 = ∫ y in (0 : ℝ)..a, (a - y) := by
    apply intervalIntegral.integral_congr
    intro y hy
    dsimp only
    rw [max_eq_left]
    rw [Set.uIcc_of_le ha] at hy
    linarith [hy.2]
  have h2 : ∫ y in a..1, max (a - y) 0 = ∫ y in a..1, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro y hy
    dsimp only
    rw [max_eq_right]
    rw [Set.uIcc_of_le ha1] at hy
    linarith [hy.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (f := fun y => max (a - y) 0)
    ((by fun_prop : Continuous fun y : ℝ => max (a - y) 0).intervalIntegrable 0 a)
    ((by fun_prop : Continuous fun y : ℝ => max (a - y) 0).intervalIntegrable a 1), h1, h2]
  have h3 : ∫ y in (0 : ℝ)..a, (a - y) = a ^ 2 / 2 := by
    have hd : ∀ y ∈ Set.uIcc (0 : ℝ) a, HasDerivAt (fun y : ℝ => a * y - y ^ 2 / 2) (a - y) y := by
      intro y hy
      have h1 : HasDerivAt (fun y : ℝ => a * y) a y := by
        simpa using (hasDerivAt_id y).const_mul a
      have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) y y := by
        simpa using (hasDerivAt_pow 2 y).div_const 2
      exact h1.sub h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
    ring
  simp [h3]

theorem integral_max_sub' (b : ℝ) (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    (∫ y in (0 : ℝ)..1, max (y - b) 0) = (1 - b) ^ 2 / 2 := by
  have h1 : ∫ y in (0 : ℝ)..b, max (y - b) 0 = ∫ y in (0 : ℝ)..b, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro y hy
    dsimp only
    rw [max_eq_right]
    rw [Set.uIcc_of_le hb] at hy
    linarith [hy.2]
  have h2 : ∫ y in b..1, max (y - b) 0 = ∫ y in b..1, (y - b) := by
    apply intervalIntegral.integral_congr
    intro y hy
    dsimp only
    rw [max_eq_left]
    rw [Set.uIcc_of_le hb1] at hy
    linarith [hy.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (f := fun y => max (y - b) 0)
    ((by fun_prop : Continuous fun y : ℝ => max (y - b) 0).intervalIntegrable 0 b)
    ((by fun_prop : Continuous fun y : ℝ => max (y - b) 0).intervalIntegrable b 1), h1, h2]
  have h3 : ∫ y in b..1, (y - b) = (1 - b) ^ 2 / 2 := by
    have hd : ∀ y ∈ Set.uIcc b 1, HasDerivAt (fun y : ℝ => y ^ 2 / 2 - b * y) (y - b) y := by
      intro y hy
      have h1 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) y y := by
        simpa using (hasDerivAt_pow 2 y).div_const 2
      have h2 : HasDerivAt (fun y : ℝ => b * y) b y := by
        simpa using (hasDerivAt_id y).const_mul b
      exact h1.sub h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_id.sub continuous_const).intervalIntegrable _ _)]
    ring
  simp [h3]

theorem expLossUnif_eq (α a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    expLossUnif α a b = α * (b - a) + a ^ 2 / 2 + (1 - b) ^ 2 / 2 := by
  have h1 : IntervalIntegrable (fun y : ℝ => max (a - y) 0) volume 0 1 :=
    (by fun_prop : Continuous fun y : ℝ => max (a - y) 0).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun y : ℝ => max (y - b) 0) volume 0 1 :=
    (by fun_prop : Continuous fun y : ℝ => max (y - b) 0).intervalIntegrable _ _
  simp only [expLossUnif, lossL]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add]
  · rw [integral_max_sub a ha (by linarith), integral_max_sub' b (by linarith) hb,
      intervalIntegral.integral_const]
    ring
  · exact intervalIntegrable_const
  · exact h1
  · exact intervalIntegrable_const.add h1
  · exact h2

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  have hmin : ∀ x ∈ ({p : ℝ × ℝ | p.1 ≤ p.2} : Set (ℝ × ℝ)),
      expLossUnif (1 / 5) (1 / 5 / 2) (1 - 1 / 5 / 2) ≤ expLossUnif (1 / 5) x.1 x.2 := by
    have h' := h (1 / 5) (by norm_num) (by norm_num)
    simpa only [isMinOn_iff] using h'
  have hle := hmin (1 / 5, 4 / 5) (by norm_num : (1 / 5 : ℝ) ≤ 4 / 5)
  have hA : expLossUnif (1 / 5) (1 / 10) (9 / 10) = 17 / 100 := by
    rw [expLossUnif_eq] <;> norm_num
  have hB : expLossUnif (1 / 5) (1 / 5) (4 / 5) = 4 / 25 := by
    rw [expLossUnif_eq] <;> norm_num
  norm_num at hle
  rw [hA, hB] at hle
  norm_num at hle

end Audit.A3602
