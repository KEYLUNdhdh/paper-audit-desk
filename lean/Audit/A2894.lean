import Mathlib

set_option autoImplicit false

namespace Audit.A2894

open scoped BigOperators

/-- Helper: 1-bounded multiplicative function on positive integers. -/
def IsOneBoundedMult (f : ℕ → ℂ) : Prop :=
  f 1 = 1 ∧ (∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n) ∧ ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1

/-- Helper: squared pretentious distance D(f, g; X)^2. -/
noncomputable def pretentiousDistSq (f g : ℕ → ℂ) (X : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
    (1 - (f p * starRingEnd ℂ (g p)).re) / (p : ℝ)

/-- Helper: pretentious distance D(f, g; X). -/
noncomputable def pretentiousDist (f g : ℕ → ℂ) (X : ℝ) : ℝ :=
  Real.sqrt (pretentiousDistSq f g X)

/-- Helper: M(f; X) = inf_{|t| ≤ X} D(f, n ↦ n^{it}; X)^2. -/
noncomputable def MVal (f : ℕ → ℂ) (X : ℝ) : ℝ :=
  sInf { d : ℝ | ∃ t : ℝ, |t| ≤ X ∧
    d = pretentiousDist f (fun n => (n : ℂ) ^ (Complex.I * (t : ℂ))) X ^ 2 }

open Classical in
noncomputable def gJ (P Q : ℕ → ℝ) (𝒥 : Finset ℕ) (n : ℕ) : ℂ :=
  if ∀ j ∈ 𝒥, ∀ p : ℕ, Nat.Prime p → p ∣ n → ¬ (P j < (p : ℝ) ∧ (p : ℝ) ≤ Q j) then 1 else 0

/-- Helper: Appendix A interval conditions (A.1) and (A.2) and maximal index J. -/
def ValidIntervals (η X X₀ : ℝ) (P Q : ℕ → ℝ) (J : ℕ) : Prop :=
  0 < η ∧ η < 1 / 6 ∧
  1 < X ∧ Real.sqrt X ≤ X₀ ∧ X₀ ≤ X ∧
  Real.exp 1 < P 1 ∧
  (∀ j : ℕ, 1 ≤ j → P j < Q j ∧ Q j < P (j + 1)) ∧
  Q 1 ≤ Real.exp (Real.sqrt (Real.log X₀)) ∧
  (∀ j : ℕ, 2 ≤ j →
    Real.log (Real.log (Q j)) / (Real.log (P (j - 1)) - 1) ≤ η / (4 * (j : ℝ) ^ 2)) ∧
  (∀ j : ℕ, 2 ≤ j →
    (η / (j : ℝ) ^ 2) * Real.log (P j) ≥ 8 * Real.log (Q (j - 1)) + 16 * Real.log (j : ℝ)) ∧
  1 ≤ J ∧ Q J ≤ Real.exp (Real.sqrt (Real.log X₀)) ∧
  ∀ j : ℕ, J < j → Real.exp (Real.sqrt (Real.log X₀)) < Q j

/-- Lemma 1.4 (Fourier identity). -/
def claim_1 : Prop :=
  ∀ (f : ℤ → ℂ), (Function.support f).Finite → ∀ H : ℝ, 0 < H →
    ∫ α in (0 : ℝ)..1,
      (∫ x : ℝ, ‖∑' n : ℤ, if x ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + H then
        f n * Complex.exp (2 * Real.pi * Complex.I * ((α : ℂ) * (n : ℂ))) else 0‖ ^ 2) ^ 2
    = ∑' h : ℤ, if |(h : ℝ)| ≤ H then
        (H - |(h : ℝ)|) ^ 2 * ‖∑' n : ℤ, f n * starRingEnd ℂ (f (n + h))‖ ^ 2 else 0

/-- Lemma A.7 (as printed, with X^{i(t-t_1)} / (1 + i(t-t_1)) in (A.6)). -/
def claim_2 : Prop :=
  ∃ C : ℝ,
    ∀ (η X X₀ : ℝ) (P Q : ℕ → ℝ) (J : ℕ), ValidIntervals η X X₀ P Q J →
    ∀ (f : ℕ → ℂ), IsOneBoundedMult f →
    ∀ (T t₁ t : ℝ),
      1 ≤ T → T ≤ X / 2 →
      1 ≤ MVal f X →
      MVal f X < (1 / 8 : ℝ) * Real.log (Real.log X) →
      |t₁| ≤ X →
      pretentiousDist f (fun n => (n : ℂ) ^ (Complex.I * (t₁ : ℂ))) X ^ 2 = MVal f X →
      |t| ≤ T →
      |t - t₁| ≤ (Real.log X) ^ ((1 : ℝ) / 16) →
      ∀ (ℐ : Finset ℕ), ℐ ⊆ Finset.Icc 1 J →
      ∀ (𝒥 : Finset ℕ), 𝒥 ⊆ Finset.Icc 1 J →
        ‖(∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
            gJ P Q 𝒥 n * f n * (n : ℂ) ^ (-Complex.I * (t : ℂ)))
          - ((X : ℂ) ^ (Complex.I * ((t - t₁ : ℝ) : ℂ)) / (1 + Complex.I * ((t - t₁ : ℝ) : ℂ)))
            * (∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
                gJ P Q 𝒥 n * f n * (n : ℂ) ^ (-Complex.I * (t₁ : ℂ)))‖
          ≤ C * (X / (Real.log X) ^ ((1 : ℝ) / 10))

/-- Lemma A.8. -/
def claim_3 : Prop :=
  ∀ α θ : ℝ, Real.exp α + Real.exp (-α) - 2 * Real.cos θ ≤ Real.exp (Real.sqrt (α ^ 2 + θ ^ 2))

-- ============================================================
-- Proof of claim_3 (Lemma A.8)
-- ============================================================

private lemma exp_sqrt_ge_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.exp a + (Real.exp 1 / 2) * b ^ 2 ≤ Real.exp (Real.sqrt (a ^ 2 + b ^ 2)) := by
  by_cases hb0 : b = 0
  · subst hb0
    simp [Real.sqrt_sq ha]
  · have hpos : 0 < b ^ 2 := by positivity
    have hlt : a ^ 2 < a ^ 2 + b ^ 2 := by linarith
    let g : ℝ → ℝ := fun x => Real.exp (Real.sqrt x)
    have hcont : ContinuousOn g (Set.Icc (a ^ 2) (a ^ 2 + b ^ 2)) := by
      exact (Real.continuous_exp.comp Real.continuous_sqrt).continuousOn
    have hderiv : ∀ x ∈ Set.Ioo (a ^ 2) (a ^ 2 + b ^ 2),
        HasDerivAt g (Real.exp (Real.sqrt x) / (2 * Real.sqrt x)) x := by
      intro x hx
      have hxpos : 0 < x := lt_of_le_of_lt (sq_nonneg a) hx.1
      have h1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x :=
        Real.hasDerivAt_sqrt (ne_of_gt hxpos)
      have h2 := h1.exp
      simpa [g, mul_div_assoc, mul_one, div_eq_mul_inv] using h2
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope g (fun x => Real.exp (Real.sqrt x) / (2 * Real.sqrt x))
      hlt hcont hderiv
    have hcpos : 0 < c := lt_of_le_of_lt (sq_nonneg a) hc.1
    have hsqpos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hcpos
    have hexp_ge : Real.exp 1 * Real.sqrt c ≤ Real.exp (Real.sqrt c) := by
      have h1 : Real.sqrt c ≤ Real.exp (Real.sqrt c - 1) := by
        linarith [Real.add_one_le_exp (Real.sqrt c - 1)]
      have h2 : Real.exp 1 * Real.sqrt c ≤ Real.exp 1 * Real.exp (Real.sqrt c - 1) :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos 1))
      rwa [← Real.exp_add, add_sub_cancel] at h2
    have hslope : Real.exp 1 / 2 ≤ Real.exp (Real.sqrt c) / (2 * Real.sqrt c) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity)]
      linarith
    have hdiff : g (a ^ 2 + b ^ 2) - g (a ^ 2) =
        (Real.exp (Real.sqrt c) / (2 * Real.sqrt c)) * b ^ 2 := by
      rw [hmv]
      have hne : (a ^ 2 + b ^ 2) - a ^ 2 ≠ 0 := by linarith
      field_simp [hne]
      ring
    have hga : g (a ^ 2) = Real.exp a := by simp [g, Real.sqrt_sq ha]
    have hgb : g (a ^ 2 + b ^ 2) = Real.exp (Real.sqrt (a ^ 2 + b ^ 2)) := rfl
    nlinarith

theorem prove_claim_3 : claim_3 := by
  intro α θ
  have h1 := exp_sqrt_ge_add |α| |θ| (abs_nonneg α) (abs_nonneg θ)
  rw [sq_abs, sq_abs] at h1
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hcos : 1 - θ ^ 2 / 2 ≤ Real.cos θ := by
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      simpa [sq_abs] using sq_le_sq.mpr hsin
    have hcos_eq : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have htwo : 2 * (θ / 2) = θ := by ring
      have h1 := Real.cos_two_mul (θ / 2)
      rw [htwo] at h1
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    nlinarith
  have hexp_neg : Real.exp (-|α|) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith [abs_nonneg α]
  have hsym : Real.exp α + Real.exp (-α) = Real.exp |α| + Real.exp (-|α|) := by
    rcases le_total 0 α with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, neg_neg, add_comm]
  rw [hsym]
  nlinarith [sq_nonneg θ]

-- ============================================================
-- Helper for norm of n^{it}
-- ============================================================

private lemma norm_cpow_I_mul_real (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    ‖(n : ℂ) ^ (Complex.I * (t : ℂ))‖ = 1 := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Complex.cpow_def_of_ne_zero hn0]
  have hlog_eq : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (le_of_lt hn_pos)]
  rw [hlog_eq]
  have hmul : ((Real.log (n : ℝ) : ℝ) : ℂ) * (Complex.I * (t : ℂ)) =
      Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ) := by push_cast; ring
  rw [hmul, Complex.norm_exp_I_mul_ofReal]

-- ============================================================
-- Proof of claim_1 (Lemma 1.4 - Fourier identity)
-- ============================================================

private lemma integral_exp_two_pi_I_int (k : ℤ) :
    ∫ α in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * ((α : ℂ) * (k : ℂ))) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [if_neg hk]
    let c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc : c ≠ 0 := by
      simp only [c]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hk)
    have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c)
          (Complex.exp (2 * Real.pi * Complex.I * ((α : ℂ) * (k : ℂ)))) α := by
      intro α _
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c α := by
        simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := α)).const_mul c
      have h2 := h1.cexp.div_const c
      have hsimp : Complex.exp (c * (α : ℂ)) * c / c =
          Complex.exp (2 * Real.pi * Complex.I * ((α : ℂ) * (k : ℂ))) := by
        rw [mul_div_cancel_right₀ _ hc]
        congr 1
        simp only [c]
        ring
      rwa [hsimp] at h2
    have hint : IntervalIntegrable
        (fun α : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((α : ℂ) * (k : ℂ))))
        MeasureTheory.volume 0 1 := by
      apply Continuous.intervalIntegrable
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : Complex.exp c = 1 := by
      have : c = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [c]; ring
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [h1, div_eq_mul_inv]

private lemma integral_indicator_Icc_overlap (n n' : ℤ) (H : ℝ) :
    ∫ x : ℝ, (if (x ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + H) ∧ (x ≤ (n' : ℝ) ∧ (n' : ℝ) ≤ x + H)
      then (1 : ℂ) else 0) = ((max 0 (H - |(n : ℝ) - (n' : ℝ)|) : ℝ) : ℂ) := by
  let a : ℝ := max (n : ℝ) (n' : ℝ) - H
  let b : ℝ := min (n : ℝ) (n' : ℝ)
  have hpred : ∀ x : ℝ,
      ((x ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + H) ∧ (x ≤ (n' : ℝ) ∧ (n' : ℝ) ≤ x + H)) ↔
      x ∈ Set.Icc a b := by
    intro x
    simp only [Set.mem_Icc, a, b, sub_le_iff_le_add, max_le_iff, le_min_iff]
    constructor
    · intro h
      exact ⟨⟨h.1.2, h.2.2⟩, ⟨h.1.1, h.2.1⟩⟩
    · intro h
      exact ⟨⟨h.2.1, h.1.1⟩, ⟨h.2.2, h.1.2⟩⟩
  have hfun : (fun x : ℝ => if (x ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + H) ∧ (x ≤ (n' : ℝ) ∧ (n' : ℝ) ≤ x + H)
      then (1 : ℂ) else 0) = Set.indicator (Set.Icc a b) (fun _ => (1 : ℂ)) := by
    ext x
    simp [Set.indicator, hpred x]
  rw [hfun, MeasureTheory.integral_indicator_const (1 : ℂ) measurableSet_Icc,
      MeasureTheory.measureReal_def, Real.volume_Icc]
  simp only [smul_eq_mul, mul_one, Complex.real_smul]
  congr 1
  have hdiff : b - a = H - |(n : ℝ) - (n' : ℝ)| := by
    simp only [a, b]
    rcases le_total (n : ℝ) (n' : ℝ) with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  rw [hdiff]
  rcases le_total 0 (H - |(n : ℝ) - (n' : ℝ)|) with h | h
  · rw [ENNReal.toReal_ofReal h, max_eq_right h]
  · rw [ENNReal.ofReal_of_nonpos h, ENNReal.toReal_zero, max_eq_left h]

private lemma intervalIntegrable_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using intervalIntegrable_const (c := (0 : ℂ))
  | insert i s hi ih =>
    have hf_i : IntervalIntegrable (f i) MeasureTheory.volume a b :=
      hf i (Finset.mem_insert_self i s)
    have hf_s : ∀ j ∈ s, IntervalIntegrable (f j) MeasureTheory.volume a b :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    exact hf_i.add (ih hf_s)

private lemma intervalIntegral_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hf_i : IntervalIntegrable (f i) MeasureTheory.volume a b :=
      hf i (Finset.mem_insert_self i s)
    have hf_s : ∀ j ∈ s, IntervalIntegrable (f j) MeasureTheory.volume a b :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hsum_int : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) MeasureTheory.volume a b :=
      intervalIntegrable_finset_sum_aux s f a b hf_s
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add hf_i hsum_int, ih hf_s]

private lemma integrable_finset_sum_aux {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ)
    (hF : ∀ i ∈ s, MeasureTheory.Integrable (F i)) :
    MeasureTheory.Integrable (fun x : ℝ => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using MeasureTheory.integrable_zero ℝ ℂ MeasureTheory.volume
  | insert i s hi ih =>
    have hFi := hF i (Finset.mem_insert_self i s)
    have hFs : ∀ j ∈ s, MeasureTheory.Integrable (F j) :=
      fun j hj => hF j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    exact hFi.add (ih hFs)

private lemma integral_finset_sum_aux {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ)
    (hF : ∀ i ∈ s, MeasureTheory.Integrable (F i)) :
    ∫ x : ℝ, ∑ i ∈ s, F i x = ∑ i ∈ s, ∫ x : ℝ, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hFi := hF i (Finset.mem_insert_self i s)
    have hFs : ∀ j ∈ s, MeasureTheory.Integrable (F j) :=
      fun j hj => hF j (Finset.mem_insert_of_mem hj)
    have hsum_int : MeasureTheory.Integrable (fun x => ∑ j ∈ s, F j x) :=
      integrable_finset_sum_aux s F hFs
    simp_rw [Finset.sum_insert hi]
    rw [MeasureTheory.integral_add hFi hsum_int, ih hFs]

private lemma inner_integral_eq (f : ℤ → ℂ) (hf : (Function.support f).Finite) (H : ℝ) (α : ℝ) :
    ((∫ x : ℝ, ‖∑' n : ℤ, if x ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + H then
        f n * Complex.exp (2 * Real.pi * Complex.I * ((α : ℂ) * (n : ℂ))) else 0‖ ^ 2 : ℝ) : ℂ)
    = ∑ n ∈ hf.toFinset, ∑ n' ∈ hf.toFinset,
        ((max 0 (H - |(n : ℝ) - (n' : ℝ)|) : ℝ) : ℂ) *
        f n * starRingEnd ℂ (f n') *
        Complex.exp (2 * Real.pi * Complex.I * ((α : ℂ) * ((n - n' : ℤ) : ℂ))) := by
  let S := hf.toFinset
  have hofReal : ((∫ x : ℝ, ‖∑' n : ℤ, if x ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + H then
        f n * Complex.exp (2 * Real.pi * Complex.I * ((α : ℂ) * (n : ℂ))) else 0‖ ^ 2 : ℝ) : ℂ) =
      ∫ x : ℝ, ((‖∑' n : ℤ, if x ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + H then
        f n * Complex.exp (2 * Real.pi * Complex.I * ((α : ℂ) * (n : ℂ))) else 0‖ ^ 2 : ℝ) : ℂ) := by
    exact (integral_ofReal (𝕜 := ℂ)).symm
  rw [hofReal]
  have hpoint : ∀ x : ℝ,
      ((‖∑' n : ℤ, if x ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + H then
          f n * Complex.exp (2 * Real.pi * Complex.I * ((α : ℂ) * (n : ℂ))) else 0‖ ^ 2 : ℝ) : ℂ)
      = ∑ n ∈ S, ∑ n' ∈ S,
          (if (x ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + H) ∧ (x ≤ (n' : ℝ) ∧ (n' : ℝ) ≤ x + H)
            then (1 : ℂ) else 0) *
          (f n * starRingEnd ℂ (f n') *
            Complex.exp (2 * Real.pi * Complex.I * ((α : ℂ) * ((n - n' : ℤ) : ℂ)))) := by
    intro x
    have htsum : (∑' n : ℤ, if x ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + H then
        f n * Complex.exp (2 * Real.pi * Complex.I * ((α : ℂ) * (n : ℂ))) else 0)
        = ∑ n ∈ S, if x ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + H then
            f n * Complex.exp (2 * Real.pi * Complex.I * ((α : ℂ) * (n : ℂ))) else 0 := by
      rw [tsum_eq_sum]
      intro n hn
      have hfn : f n = 0 := by
        by_contra hne
        exact hn (hf.mem_toFinset.mpr hne)
      simp [hfn]
    rw [htsum, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n' _
    have hconj_exp :
        starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((α : ℂ) * (n' : ℂ)))) =
        Complex.exp (-(2 * Real.pi * Complex.I * ((α : ℂ) * (n' : ℂ)))) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
      ring
    by_cases hn : x ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + H
    · by_cases hn' : x ≤ (n' : ℝ) ∧ (n' : ℝ) ≤ x + H
      · simp only [hn, hn', and_self, ↓reduceIte, one_mul, map_mul, hconj_exp]
        have hexp_mul :
            Complex.exp (2 * Real.pi * Complex.I * ((α : ℂ) * (n : ℂ))) *
            Complex.exp (-(2 * Real.pi * Complex.I * ((α : ℂ) * (n' : ℂ)))) =
            Complex.exp (2 * Real.pi * Complex.I * ((α : ℂ) * ((n - n' : ℤ) : ℂ))) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        calc f n * Complex.exp (2 * Real.pi * Complex.I * ((α : ℂ) * (n : ℂ))) *
              (starRingEnd ℂ (f n') * Complex.exp (-(2 * Real.pi * Complex.I * ((α : ℂ) * (n' : ℂ)))))
            = f n * starRingEnd ℂ (f n') *
              (Complex.exp (2 * Real.pi * Complex.I * ((α : ℂ) * (n : ℂ))) *
                Complex.exp (-(2 * Real.pi * Complex.I * ((α : ℂ) * (n' : ℂ))))) := by ring
          _ = f n * starRingEnd ℂ (f n') *
              Complex.exp (2 * Real.pi * Complex.I * ((α : ℂ) * ((n - n' : ℤ) : ℂ))) := by rw [hexp_mul]
      · simp [hn, hn']
    · simp [hn]
  simp_rw [hpoint]
  have hint_term : ∀ n n' : ℤ,
      MeasureTheory.Integrable (fun x : ℝ =>
        (if (x ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + H) ∧ (x ≤ (n' : ℝ) ∧ (n' : ℝ) ≤ x + H)
          then (1 : ℂ) else 0) *
        (f n * starRingEnd ℂ (f n') *
          Complex.exp (2 * Real.pi * Complex.I * ((α : ℂ) * ((n - n' : ℤ) : ℂ))))) := by
    intro n n'
    apply MeasureTheory.Integrable.mul_const
    let a : ℝ := max (n : ℝ) (n' : ℝ) - H
    let b : ℝ := min (n : ℝ) (n' : ℝ)
    have hfun : (fun x : ℝ => if (x ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + H) ∧ (x ≤ (n' : ℝ) ∧ (n' : ℝ) ≤ x + H)
        then (1 : ℂ) else 0) = Set.indicator (Set.Icc a b) (fun _ => (1 : ℂ)) := by
      ext x
      simp only [Set.indicator, Set.mem_Icc, a, b, sub_le_iff_le_add, max_le_iff, le_min_iff]
      by_cases h : (x ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + H) ∧ (x ≤ (n' : ℝ) ∧ (n' : ℝ) ≤ x + H)
      · rw [if_pos h, if_pos ⟨⟨h.1.2, h.2.2⟩, ⟨h.1.1, h.2.1⟩⟩]
      · rw [if_neg h, if_neg]
        intro h2
        exact h ⟨⟨h2.2.1, h2.1.1⟩, ⟨h2.2.2, h2.1.2⟩⟩
    rw [hfun]
    exact MeasureTheory.integrable_indicator_iff measurableSet_Icc |>.mpr
      (MeasureTheory.integrableOn_const (hs := measure_Icc_lt_top.ne))
  let G : ℤ → ℤ → ℝ → ℂ := fun n n' x =>
    (if (x ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + H) ∧ (x ≤ (n' : ℝ) ∧ (n' : ℝ) ≤ x + H)
      then (1 : ℂ) else 0) *
    (f n * starRingEnd ℂ (f n') *
      Complex.exp (2 * Real.pi * Complex.I * ((α : ℂ) * ((n - n' : ℤ) : ℂ))))
  have h1 : (∫ x : ℝ, ∑ n ∈ S, ∑ n' ∈ S, G n n' x) = ∑ n ∈ S, ∫ x : ℝ, ∑ n' ∈ S, G n n' x :=
    integral_finset_sum_aux S (fun n x => ∑ n' ∈ S, G n n' x)
      (fun n _ => integrable_finset_sum_aux S (fun n' => G n n') (fun n' _ => hint_term n n'))
  change (∫ x : ℝ, ∑ n ∈ S, ∑ n' ∈ S, G n n' x) = _
  rw [h1]
  apply Finset.sum_congr rfl
  intro n _
  rw [integral_finset_sum_aux S (fun n' => G n n') (fun n' _ => hint_term n n')]
  apply Finset.sum_congr rfl
  intro n' _
  simp only [G]
  rw [MeasureTheory.integral_mul_const, integral_indicator_Icc_overlap]
  ring

theorem prove_claim_1 : claim_1 := by
  intro f hf H hH
  apply Complex.ofReal_inj.mp
  let S := hf.toFinset
  let w : ℤ → ℂ := fun d => ((max 0 (H - |(d : ℝ)|) : ℝ) : ℂ)
  rw [← intervalIntegral.integral_ofReal]
  have hint_sq : ∀ α : ℝ,
      (((∫ x : ℝ, ‖∑' n : ℤ, if x ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + H then
          f n * Complex.exp (2 * Real.pi * Complex.I * ((α : ℂ) * (n : ℂ))) else 0‖ ^ 2 : ℝ) ^ 2 : ℝ) : ℂ)
      = ∑ n ∈ S, ∑ n' ∈ S, ∑ m ∈ S, ∑ m' ∈ S,
          (w (n - n') * w (m - m') * f n * starRingEnd ℂ (f n') * f m * starRingEnd ℂ (f m')) *
          Complex.exp (2 * Real.pi * Complex.I * ((α : ℂ) * ((n - n' + m - m' : ℤ) : ℂ))) := by
    intro α
    rw [Complex.ofReal_pow, inner_integral_eq f hf H α, sq]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n' _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m' _
    have hw1 : ((max 0 (H - |(n : ℝ) - (n' : ℝ)|) : ℝ) : ℂ) = w (n - n') := by
      simp [w]
    have hw2 : ((max 0 (H - |(m : ℝ) - (m' : ℝ)|) : ℝ) : ℂ) = w (m - m') := by
      simp [w]
    rw [hw1, hw2]
    have hexp :
        Complex.exp (2 * Real.pi * Complex.I * ((α : ℂ) * ((n - n' : ℤ) : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * ((α : ℂ) * ((m - m' : ℤ) : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * ((α : ℂ) * ((n - n' + m - m' : ℤ) : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc w (n - n') * f n * starRingEnd ℂ (f n') *
          Complex.exp (2 * Real.pi * Complex.I * ((α : ℂ) * ((n - n' : ℤ) : ℂ))) *
          (w (m - m') * f m * starRingEnd ℂ (f m') *
            Complex.exp (2 * Real.pi * Complex.I * ((α : ℂ) * ((m - m' : ℤ) : ℂ))))
        = (w (n - n') * w (m - m') * f n * starRingEnd ℂ (f n') * f m * starRingEnd ℂ (f m')) *
          (Complex.exp (2 * Real.pi * Complex.I * ((α : ℂ) * ((n - n' : ℤ) : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * ((α : ℂ) * ((m - m' : ℤ) : ℂ)))) := by ring
      _ = (w (n - n') * w (m - m') * f n * starRingEnd ℂ (f n') * f m * starRingEnd ℂ (f m')) *
          Complex.exp (2 * Real.pi * Complex.I * ((α : ℂ) * ((n - n' + m - m' : ℤ) : ℂ))) := by rw [hexp]
  simp_rw [hint_sq]
  have hint_c : ∀ k : ℤ, ∀ c : ℂ, IntervalIntegrable
      (fun α : ℝ => c * Complex.exp (2 * Real.pi * Complex.I * ((α : ℂ) * (k : ℂ))))
      MeasureTheory.volume 0 1 := by
    intro k c
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral_finset_sum_aux]
  swap
  · intro n _
    apply intervalIntegrable_finset_sum_aux
    intro n' _
    apply intervalIntegrable_finset_sum_aux
    intro m _
    apply intervalIntegrable_finset_sum_aux
    intro m' _
    exact hint_c _ _
  have hquad :
      (∑ n ∈ S, ∫ α in (0 : ℝ)..1,
        ∑ n' ∈ S, ∑ m ∈ S, ∑ m' ∈ S,
          (w (n - n') * w (m - m') * f n * starRingEnd ℂ (f n') * f m * starRingEnd ℂ (f m')) *
          Complex.exp (2 * Real.pi * Complex.I * ((α : ℂ) * ((n - n' + m - m' : ℤ) : ℂ))))
      = ∑ n ∈ S, ∑ n' ∈ S, ∑ m ∈ S, ∑ m' ∈ S,
          if n - n' + m - m' = 0 then
            w (n - n') * w (m - m') * f n * starRingEnd ℂ (f n') * f m * starRingEnd ℂ (f m')
          else 0 := by
    apply Finset.sum_congr rfl
    intro n _
    rw [intervalIntegral_finset_sum_aux]
    · apply Finset.sum_congr rfl
      intro n' _
      rw [intervalIntegral_finset_sum_aux]
      · apply Finset.sum_congr rfl
        intro m _
        rw [intervalIntegral_finset_sum_aux]
        · apply Finset.sum_congr rfl
          intro m' _
          rw [intervalIntegral.integral_const_mul, integral_exp_two_pi_I_int]
          split_ifs <;> simp
        · intro m' _; exact hint_c _ _
      · intro m _
        exact intervalIntegrable_finset_sum_aux _ _ _ _ (fun m' _ => hint_c _ _)
    · intro n' _
      exact intervalIntegrable_finset_sum_aux _ _ _ _ (fun m _ =>
        intervalIntegrable_finset_sum_aux _ _ _ _ (fun m' _ => hint_c _ _))
  rw [hquad]
  let Hset : Finset ℤ := Finset.Icc (-⌊H⌋) ⌊H⌋
  have hHmem : ∀ h : ℤ, |(h : ℝ)| ≤ H ↔ h ∈ Hset := by
    intro h
    simp only [Hset, Finset.mem_Icc, abs_le]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨by
        have : ((-h : ℤ) : ℝ) ≤ H := by push_cast; linarith
        linarith [Int.le_floor.mpr this], Int.le_floor.mpr h2⟩
    · intro ⟨h1, h2⟩
      have hfl : (⌊H⌋ : ℝ) ≤ H := Int.floor_le H
      have h1' : (-(⌊H⌋ : ℝ)) ≤ (h : ℝ) := by exact_mod_cast h1
      have h2' : (h : ℝ) ≤ (⌊H⌋ : ℝ) := by exact_mod_cast h2
      exact ⟨by linarith, by linarith⟩
  have hrhs :
      ((∑' h : ℤ, if |(h : ℝ)| ≤ H then
          (H - |(h : ℝ)|) ^ 2 * ‖∑' n : ℤ, f n * starRingEnd ℂ (f (n + h))‖ ^ 2 else 0 : ℝ) : ℂ)
      = ∑ h ∈ Hset, w h ^ 2 *
          (∑ n ∈ S, f n * starRingEnd ℂ (f (n + h))) *
          (∑ m ∈ S, f (m + h) * starRingEnd ℂ (f m)) := by
    rw [tsum_eq_sum (s := Hset)]
    · rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro h hh
      have hle : |(h : ℝ)| ≤ H := (hHmem h).mpr hh
      rw [if_pos hle, Complex.ofReal_mul, Complex.ofReal_pow]
      have hwh : w h = ((H - |(h : ℝ)| : ℝ) : ℂ) := by
        simp [w, max_eq_right (sub_nonneg.mpr hle)]
      rw [← hwh]
      have htsum_f : (∑' n : ℤ, f n * starRingEnd ℂ (f (n + h))) =
          ∑ n ∈ S, f n * starRingEnd ℂ (f (n + h)) := by
        rw [tsum_eq_sum]
        intro n hn
        have hfn : f n = 0 := by
          by_contra hne
          exact hn (hf.mem_toFinset.mpr hne)
        simp [hfn]
      rw [htsum_f, Complex.ofReal_pow, ← Complex.mul_conj', map_sum]
      have hconj_sum : (∑ m ∈ S, starRingEnd ℂ (f m * starRingEnd ℂ (f (m + h)))) =
          ∑ m ∈ S, f (m + h) * starRingEnd ℂ (f m) := by
        apply Finset.sum_congr rfl
        intro m _
        simp [map_mul, mul_comm]
      rw [hconj_sum]
      ring
    · intro h hh
      rw [if_neg (mt (hHmem h).mp hh)]
  rw [hrhs]
  have hLHS_factor :
      (∑ n ∈ S, ∑ n' ∈ S, ∑ m ∈ S, ∑ m' ∈ S,
        if n - n' + m - m' = 0 then
          w (n - n') * w (m - m') * f n * starRingEnd ℂ (f n') * f m * starRingEnd ℂ (f m')
        else 0)
      = ∑ h ∈ Hset, w h ^ 2 *
          (∑ n ∈ S, f n * starRingEnd ℂ (f (n + h))) *
          (∑ m ∈ S, f (m + h) * starRingEnd ℂ (f m)) := by
    have hstep1 :
        (∑ h ∈ Hset, w h ^ 2 *
          (∑ n ∈ S, f n * starRingEnd ℂ (f (n + h))) *
          (∑ m ∈ S, f (m + h) * starRingEnd ℂ (f m)))
        = ∑ n ∈ S, ∑ m' ∈ S, ∑ h ∈ Hset,
            w h ^ 2 * f n * starRingEnd ℂ (f (n + h)) * f (m' + h) * starRingEnd ℂ (f m') := by
      trans ∑ h ∈ Hset, ∑ n ∈ S, ∑ m' ∈ S,
          w h ^ 2 * f n * starRingEnd ℂ (f (n + h)) * f (m' + h) * starRingEnd ℂ (f m')
      · apply Finset.sum_congr rfl
        intro h _
        calc w h ^ 2 * (∑ n ∈ S, f n * starRingEnd ℂ (f (n + h))) *
              (∑ m ∈ S, f (m + h) * starRingEnd ℂ (f m))
            = (∑ n ∈ S, w h ^ 2 * (f n * starRingEnd ℂ (f (n + h)))) *
              (∑ m ∈ S, f (m + h) * starRingEnd ℂ (f m)) := by
              congr 1
              exact Finset.mul_sum S (fun n => f n * starRingEnd ℂ (f (n + h))) (w h ^ 2)
          _ = ∑ n ∈ S, ∑ m' ∈ S, w h ^ 2 * f n * starRingEnd ℂ (f (n + h)) * f (m' + h) * starRingEnd ℂ (f m') := by
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro n _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro m' _
              ring
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro n _
        rw [Finset.sum_comm]
    rw [hstep1]
    trans ∑ n ∈ S, ∑ m' ∈ S, ∑ n' ∈ S, ∑ m ∈ S,
        if n - n' + m - m' = 0 then
          w (n - n') * w (m - m') * f n * starRingEnd ℂ (f n') * f m * starRingEnd ℂ (f m')
        else 0
    · apply Finset.sum_congr rfl
      intro n _
      trans ∑ n' ∈ S, ∑ m' ∈ S, ∑ m ∈ S,
          if n - n' + m - m' = 0 then
            w (n - n') * w (m - m') * f n * starRingEnd ℂ (f n') * f m * starRingEnd ℂ (f m')
          else 0
      · apply Finset.sum_congr rfl
        intro n' _
        rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
    · apply Finset.sum_congr rfl
      intro n _
      apply Finset.sum_congr rfl
      intro m' _
      have hinner :
          (∑ n' ∈ S, ∑ m ∈ S,
            if n - n' + m - m' = 0 then
              w (n - n') * w (m - m') * f n * starRingEnd ℂ (f n') * f m * starRingEnd ℂ (f m')
            else 0)
          = ∑ n' ∈ S,
              w (n' - n) ^ 2 * f n * starRingEnd ℂ (f n') * f (m' + (n' - n)) * starRingEnd ℂ (f m') := by
        apply Finset.sum_congr rfl
        intro n' _
        have hcond : ∀ m : ℤ, n - n' + m - m' = 0 ↔ m = m' + (n' - n) := by
          intro m; omega
        simp_rw [hcond]
        by_cases hmem : m' + (n' - n) ∈ S
        · rw [Finset.sum_ite_eq' S (m' + (n' - n)), if_pos hmem]
          have hw_neg : w (n - n') = w (n' - n) := by
            simp only [w]
            congr 2
            have : ((n - n' : ℤ) : ℝ) = -((n' - n : ℤ) : ℝ) := by push_cast; ring
            rw [this, abs_neg]
          have hsub : m' + (n' - n) - m' = n' - n := by omega
          rw [hw_neg, hsub]
          ring
        · rw [Finset.sum_ite_eq' S (m' + (n' - n)), if_neg hmem]
          have hfm : f (m' + (n' - n)) = 0 := by
            by_contra hne
            exact hmem (hf.mem_toFinset.mpr hne)
          simp [hfm]
      rw [hinner]
      let U : Finset ℤ := Hset ∪ S.image (fun n' => n' - n)
      have hL : (∑ n' ∈ S,
          w (n' - n) ^ 2 * f n * starRingEnd ℂ (f n') * f (m' + (n' - n)) * starRingEnd ℂ (f m'))
          = ∑ h ∈ U,
              w h ^ 2 * f n * starRingEnd ℂ (f (n + h)) * f (m' + h) * starRingEnd ℂ (f m') := by
        have hSimg : (∑ n' ∈ S,
            w (n' - n) ^ 2 * f n * starRingEnd ℂ (f n') * f (m' + (n' - n)) * starRingEnd ℂ (f m'))
            = ∑ h ∈ S.image (fun n' => n' - n),
                w h ^ 2 * f n * starRingEnd ℂ (f (n + h)) * f (m' + h) * starRingEnd ℂ (f m') := by
          rw [Finset.sum_image]
          · apply Finset.sum_congr rfl
            intro n' _
            have : n + (n' - n) = n' := by omega
            rw [this]
          · intro a _ b _ hab
            dsimp only at hab
            omega
        rw [hSimg]
        apply Finset.sum_subset Finset.subset_union_right
        intro h _ hnot
        have hnh : n + h ∉ S := by
          intro hmem
          apply hnot
          exact Finset.mem_image.mpr ⟨n + h, hmem, by omega⟩
        have hf0 : f (n + h) = 0 := by
          by_contra hne
          exact hnh (hf.mem_toFinset.mpr hne)
        simp [hf0]
      have hR : (∑ h ∈ Hset,
          w h ^ 2 * f n * starRingEnd ℂ (f (n + h)) * f (m' + h) * starRingEnd ℂ (f m'))
          = ∑ h ∈ U,
              w h ^ 2 * f n * starRingEnd ℂ (f (n + h)) * f (m' + h) * starRingEnd ℂ (f m') := by
        apply Finset.sum_subset Finset.subset_union_left
        intro h _ hnot
        have hgt : H < |(h : ℝ)| := not_le.mp (mt (hHmem h).mp hnot)
        have hw0 : w h = 0 := by
          simp [w, max_eq_left (sub_nonpos.mpr (le_of_lt hgt))]
        simp [hw0]
      rw [hL, ← hR]
  exact hLHS_factor

-- ============================================================
-- Refutation of claim_2 (Lemma A.7)
-- ============================================================

private noncomputable def seqA : ℕ → ℝ
  | 0 => 10000
  | 1 => 10000
  | n + 2 => 400 * ((n + 2 : ℝ) ^ 2) * seqA (n + 1)

private noncomputable def seqP (j : ℕ) : ℝ := Real.exp (seqA j)

private noncomputable def seqQ (j : ℕ) : ℝ := Real.exp (2 * seqA j)

private lemma seqA_ge (j : ℕ) : 10000 ≤ seqA j := by
  induction j with
  | zero => norm_num [seqA]
  | succ k ih =>
    cases k with
    | zero => norm_num [seqA]
    | succ m =>
      simp only [seqA]
      have h1 : (2 : ℝ) ≤ (m + 2 : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
      have h2 : (1 : ℝ) ≤ 400 * ((m + 2 : ℝ) ^ 2) := by nlinarith
      nlinarith

private lemma seqA_step (j : ℕ) (hj : 2 ≤ j) :
    seqA j = 400 * ((j : ℝ) ^ 2) * seqA (j - 1) := by
  match j, hj with
  | k + 2, _ =>
    simp only [seqA, Nat.add_sub_cancel]
    push_cast
    ring

private lemma seqA_ge_nat (j : ℕ) : (j : ℝ) ≤ seqA j := by
  induction j with
  | zero => norm_num [seqA]
  | succ k ih =>
    cases k with
    | zero => norm_num [seqA]
    | succ m =>
      have hstep : seqA (m + 2) = 400 * (((m + 2 : ℕ) : ℝ) ^ 2) * seqA (m + 1) := by
        simpa [show m + 2 - 1 = m + 1 by omega] using seqA_step (m + 2) (by omega)
      rw [hstep]
      have hge := seqA_ge (m + 1)
      have hm : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
      nlinarith

private lemma seqA_poly_bound (j : ℕ) (hj : 1 ≤ j) :
    48 * ((j + 1 : ℝ) ^ 2) * (17 + 4 * (j + 1 : ℝ)) ≤ (1 / 2 : ℝ) * seqA j - 1 := by
  induction j, hj using Nat.le_induction with
  | base =>
    norm_num [seqA]
  | succ k hk ih =>
    have hstep : seqA (k + 1) = 400 * ((k + 1 : ℝ) ^ 2) * seqA k := by
      have h := seqA_step (k + 1) (by omega)
      simpa [Nat.add_sub_cancel] using h
    rw [hstep]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have hge := seqA_ge k
    have hsq : ((k + 1 : ℕ) + 1 : ℝ) ^ 2 ≤ 4 * ((k + 1 : ℝ) ^ 2) := by
      push_cast; nlinarith
    have hlin : (17 + 4 * ((k + 1 : ℕ) + 1 : ℝ)) ≤ 2 * (17 + 4 * (k + 1 : ℝ)) := by
      push_cast; linarith
    have hprod : 48 * (((k + 1 : ℕ) + 1 : ℝ) ^ 2) * (17 + 4 * ((k + 1 : ℕ) + 1 : ℝ)) ≤
        8 * (48 * ((k + 1 : ℝ) ^ 2) * (17 + 4 * (k + 1 : ℝ))) := by
      have hpos1 : 0 ≤ 48 * (((k + 1 : ℕ) + 1 : ℝ) ^ 2) := by positivity
      have hpos2 : 0 ≤ 17 + 4 * (k + 1 : ℝ) := by positivity
      nlinarith
    have h4 : 4 ≤ ((k + 1 : ℝ) ^ 2) := by nlinarith
    nlinarith

private lemma log_le_of_lt_two_pow {x : ℝ} {n : ℕ} (hx : 0 < x) (h : x ≤ (2 : ℝ) ^ n) :
    Real.log x ≤ (n : ℝ) := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
    calc (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) he n
      _ = Real.exp ((n : ℝ) * 1) := (Real.exp_nat_mul 1 n).symm
      _ = Real.exp (n : ℝ) := by rw [mul_one]
  exact (Real.log_le_iff_le_exp hx).mpr (le_trans h hpow)

private lemma validIntervals_seq (X : ℝ) (hXlog : 400000000 ≤ Real.log X) (hX1 : 1 < X) :
    ∃ J : ℕ, ValidIntervals (1 / 12) X X seqP seqQ J := by
  have hlog_pos : 0 < Real.log X := by linarith
  have hsqrt_ge : (20000 : ℝ) ≤ Real.sqrt (Real.log X) := by
    rw [Real.le_sqrt (by norm_num) (le_of_lt hlog_pos)]
    norm_num
    linarith
  have hQ1 : seqQ 1 ≤ Real.exp (Real.sqrt (Real.log X)) := by
    simp only [seqQ, seqA]
    exact Real.exp_le_exp.mpr (by linarith)
  have hmono_P : ∀ j : ℕ, 1 ≤ j → seqP j < seqQ j ∧ seqQ j < seqP (j + 1) := by
    intro j hj
    have hge := seqA_ge j
    constructor
    · simp only [seqP, seqQ]
      exact Real.exp_lt_exp.mpr (by linarith)
    · simp only [seqP, seqQ]
      have hstep : seqA (j + 1) = 400 * ((j + 1 : ℝ) ^ 2) * seqA j := by
        have h := seqA_step (j + 1) (by omega)
        simpa [Nat.add_sub_cancel] using h
      rw [hstep]
      have h1 : (4 : ℝ) ≤ (j + 1 : ℝ) ^ 2 := by
        have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
        nlinarith
      exact Real.exp_lt_exp.mpr (by nlinarith)
  have hA1 : ∀ j : ℕ, 2 ≤ j →
      Real.log (Real.log (seqQ j)) / (Real.log (seqP (j - 1)) - 1) ≤ (1 / 12 : ℝ) / (4 * (j : ℝ) ^ 2) := by
    intro j hj
    simp only [seqP, seqQ, Real.log_exp]
    have hge := seqA_ge (j - 1)
    have hden1 : 0 < seqA (j - 1) - 1 := by linarith
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden2 : 0 < 4 * (j : ℝ) ^ 2 := by positivity
    rw [div_le_div_iff₀ hden1 hden2]
    have hstep := seqA_step j hj
    rw [hstep]
    have ha_pos : 0 < seqA (j - 1) := by linarith
    have hlog_prod : Real.log (2 * (400 * (j : ℝ) ^ 2 * seqA (j - 1))) =
        Real.log 800 + Real.log ((j : ℝ) ^ 2) + Real.log (seqA (j - 1)) := by
      have h800 : 2 * (400 * (j : ℝ) ^ 2 * seqA (j - 1)) = 800 * (j : ℝ) ^ 2 * seqA (j - 1) := by ring
      rw [h800, Real.log_mul (by positivity) (ne_of_gt ha_pos),
          Real.log_mul (by norm_num) (by positivity)]
    have hlog800 : Real.log 800 ≤ 10 := log_le_of_lt_two_pow (by norm_num) (by norm_num)
    have hlog100 : Real.log 100 ≤ 7 := log_le_of_lt_two_pow (by norm_num) (by norm_num)
    have hlogj : Real.log (j : ℝ) ≤ (j : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hj_pos]
    have hlogj2 : Real.log ((j : ℝ) ^ 2) ≤ 2 * (j : ℝ) := by
      rw [Real.log_pow]; push_cast; linarith
    have hloga : Real.log (seqA (j - 1)) ≤ seqA (j - 1) / (100 * (j : ℝ) ^ 2) + 7 + 2 * (j : ℝ) := by
      have hc : (0 : ℝ) < 100 * (j : ℝ) ^ 2 := by positivity
      have hsplit : seqA (j - 1) = (seqA (j - 1) / (100 * (j : ℝ) ^ 2)) * (100 * (j : ℝ) ^ 2) := by
        field_simp [ne_of_gt hc]
      conv_lhs => rw [hsplit]
      rw [Real.log_mul (by positivity) (ne_of_gt hc)]
      have h1 : Real.log (seqA (j - 1) / (100 * (j : ℝ) ^ 2)) ≤ seqA (j - 1) / (100 * (j : ℝ) ^ 2) := by
        linarith [Real.log_le_sub_one_of_pos (div_pos ha_pos hc)]
      have h2 : Real.log (100 * (j : ℝ) ^ 2) = Real.log 100 + Real.log ((j : ℝ) ^ 2) :=
        Real.log_mul (by norm_num) (by positivity)
      linarith
    have hpoly := seqA_poly_bound (j - 1) (by omega)
    have hj_cast : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
      have : (j - 1 : ℕ) + 1 = j := by omega
      exact_mod_cast this
    rw [hj_cast] at hpoly
    have h48 : 48 * (j : ℝ) ^ 2 * Real.log (2 * (400 * (j : ℝ) ^ 2 * seqA (j - 1))) ≤ seqA (j - 1) - 1 := by
      rw [hlog_prod]
      have hsum : Real.log 800 + Real.log ((j : ℝ) ^ 2) + Real.log (seqA (j - 1)) ≤
          (17 + 4 * (j : ℝ)) + seqA (j - 1) / (100 * (j : ℝ) ^ 2) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 48 * (j : ℝ) ^ 2)
      have hcancel : 48 * (j : ℝ) ^ 2 * (seqA (j - 1) / (100 * (j : ℝ) ^ 2)) =
          (48 / 100 : ℝ) * seqA (j - 1) := by
        field_simp [ne_of_gt hj_pos]
      nlinarith
    linarith
  have hA2 : ∀ j : ℕ, 2 ≤ j →
      (1 / 12 : ℝ) / (j : ℝ) ^ 2 * Real.log (seqP j) ≥ 8 * Real.log (seqQ (j - 1)) + 16 * Real.log (j : ℝ) := by
    intro j hj
    simp only [seqP, seqQ, Real.log_exp]
    rw [seqA_step j hj]
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlhs : (1 / 12 : ℝ) / (j : ℝ) ^ 2 * (400 * (j : ℝ) ^ 2 * seqA (j - 1)) =
        (100 / 3 : ℝ) * seqA (j - 1) := by
      field_simp [ne_of_gt hj_pos]
      ring
    rw [hlhs]
    have hlogj : Real.log (j : ℝ) ≤ (j : ℝ) := by linarith [Real.log_le_sub_one_of_pos hj_pos]
    have hj_le : (j : ℝ) ≤ seqA (j - 1) := by
      have h1 := seqA_ge_nat (j - 1)
      have hge := seqA_ge (j - 1)
      have hj_cast : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
        have : (j - 1 : ℕ) + 1 = j := by omega
        exact_mod_cast this
      cases (lt_or_ge j 10000) with
      | inl hlt =>
        have : (j : ℝ) < 10000 := Nat.cast_lt.mpr hlt
        linarith
      | inr hbig =>
        have hstep1 : seqA (j - 1) ≥ 400 * ((j - 1 : ℕ) : ℝ) ^ 2 := by
          have h2 : 2 ≤ j - 1 := by omega
          have hs := seqA_step (j - 1) h2
          have hge2 := seqA_ge (j - 1 - 1)
          rw [hs]
          have : 0 ≤ ((j - 1 : ℕ) : ℝ) ^ 2 := sq_nonneg _
          nlinarith
        have : (2 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ j - 1)
        nlinarith
    linarith
  let B : ℝ := Real.sqrt (Real.log X)
  let N : ℕ := ⌊B⌋₊ + 1
  let S : Finset ℕ := (Finset.Icc 1 N).filter (fun j => seqQ j ≤ Real.exp B)
  have h1S : 1 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, by omega⟩, hQ1⟩
  let J : ℕ := S.max' ⟨1, h1S⟩
  have hJS : J ∈ S := Finset.max'_mem S ⟨1, h1S⟩
  have hJ1 : 1 ≤ J := (Finset.mem_Icc.mp (Finset.mem_filter.mp hJS).1).1
  have hQJ : seqQ J ≤ Real.exp B := (Finset.mem_filter.mp hJS).2
  have hJgt : ∀ j : ℕ, J < j → Real.exp B < seqQ j := by
    intro j hj
    by_cases hjN : j ≤ N
    · by_contra hle
      push_neg at hle
      have hjS : j ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, hjN⟩, hle⟩
      exact not_lt_of_ge (Finset.le_max' S j hjS) hj
    · push_neg at hjN
      simp only [seqQ]
      apply Real.exp_lt_exp.mpr
      have h1 : B < (N : ℝ) := by
        simp only [N]
        push_cast
        exact Nat.lt_floor_add_one B
      have h2 : (N : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hjN
      have h3 : (j : ℝ) ≤ seqA j := seqA_ge_nat j
      linarith
  refine ⟨J, by norm_num, by norm_num, hX1, ?_, le_rfl, ?_, hmono_P, hQ1, hA1, hA2, hJ1, hQJ, hJgt⟩
  · have hnn : 0 ≤ X := by linarith
    calc Real.sqrt X ≤ Real.sqrt (X * X) := Real.sqrt_le_sqrt (by nlinarith)
      _ = X := Real.sqrt_mul_self hnn
  · simp only [seqP, seqA]
    exact Real.exp_lt_exp.mpr (by norm_num)

private noncomputable def f30 (n : ℕ) : ℂ :=
  if Nat.Coprime n 30 then 1 else 0

private lemma f30_isOneBoundedMult : IsOneBoundedMult f30 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [f30]
  · intro m n _
    simp only [f30, Nat.coprime_mul_iff_left]
    split_ifs <;> simp_all
  · intro n _
    simp only [f30]
    split_ifs <;> simp

private lemma prime_coprime_30_iff (p : ℕ) (hp : Nat.Prime p) :
    Nat.Coprime p 30 ↔ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 := by
  rw [hp.coprime_iff_not_dvd]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact h (by decide)
  · rintro ⟨h2, h3, h5⟩ hdvd
    have hle : p ≤ 30 := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases p <;> norm_num at hp <;> simp_all

private lemma pretentiousDistSq_f30_ge (X t : ℝ) (hX : 7 ≤ X) :
    (31 / 30 : ℝ) ≤ pretentiousDistSq f30 (fun n => (n : ℂ) ^ (Complex.I * (t : ℂ))) X := by
  unfold pretentiousDistSq
  let Pset := (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime
  let Tset : Finset ℕ := {2, 3, 5}
  have hsub : Tset ⊆ Pset := by
    intro p hp
    have hfl : 7 ≤ ⌊X⌋₊ := Nat.le_floor hX
    simp only [Tset, Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [Pset, Finset.mem_filter, Finset.mem_Icc]
    rcases hp with rfl | rfl | rfl
    · exact ⟨⟨by norm_num, by omega⟩, by decide⟩
    · exact ⟨⟨by norm_num, by omega⟩, by decide⟩
    · exact ⟨⟨by norm_num, by omega⟩, by decide⟩
  have hsum_sub :
      (∑ p ∈ Tset, (1 - (f30 p * starRingEnd ℂ ((p : ℂ) ^ (Complex.I * (t : ℂ)))).re) / (p : ℝ))
      ≤ ∑ p ∈ Pset, (1 - (f30 p * starRingEnd ℂ ((p : ℂ) ^ (Complex.I * (t : ℂ)))).re) / (p : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p hp _
    have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hp1 : 1 ≤ p := le_trans (by norm_num) hp_prime.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    apply div_nonneg _ (le_of_lt hp_pos)
    have hre : (f30 p * starRingEnd ℂ ((p : ℂ) ^ (Complex.I * (t : ℂ)))).re ≤ 1 := by
      calc (f30 p * starRingEnd ℂ ((p : ℂ) ^ (Complex.I * (t : ℂ)))).re
          ≤ ‖f30 p * starRingEnd ℂ ((p : ℂ) ^ (Complex.I * (t : ℂ)))‖ := Complex.re_le_norm _
        _ = ‖f30 p‖ * ‖(p : ℂ) ^ (Complex.I * (t : ℂ))‖ := by rw [norm_mul, RCLike.norm_conj]
        _ ≤ 1 * 1 := mul_le_mul (f30_isOneBoundedMult.2.2 p hp1)
            (le_of_eq (norm_cpow_I_mul_real p hp1 t)) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    linarith
  have hTval : (∑ p ∈ Tset, (1 - (f30 p * starRingEnd ℂ ((p : ℂ) ^ (Complex.I * (t : ℂ)))).re) / (p : ℝ))
      = 31 / 30 := by
    simp only [Tset]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have h2 : f30 2 = 0 := by norm_num [f30, Nat.Coprime]
    have h3 : f30 3 = 0 := by norm_num [f30, Nat.Coprime]
    have h5 : f30 5 = 0 := by norm_num [f30, Nat.Coprime]
    rw [h2, h3, h5]
    norm_num
  linarith

private lemma pretentiousDistSq_f30_zero (X : ℝ) (hX : 7 ≤ X) :
    pretentiousDistSq f30 (fun n => (n : ℂ) ^ (Complex.I * ((0 : ℝ) : ℂ))) X = 31 / 30 := by
  unfold pretentiousDistSq
  let Pset := (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime
  let Tset : Finset ℕ := {2, 3, 5}
  have hsub : Tset ⊆ Pset := by
    intro p hp
    have hfl : 7 ≤ ⌊X⌋₊ := Nat.le_floor hX
    simp only [Tset, Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [Pset, Finset.mem_filter, Finset.mem_Icc]
    rcases hp with rfl | rfl | rfl
    · exact ⟨⟨by norm_num, by omega⟩, by decide⟩
    · exact ⟨⟨by norm_num, by omega⟩, by decide⟩
    · exact ⟨⟨by norm_num, by omega⟩, by decide⟩
  rw [← Finset.sum_subset hsub]
  · simp only [Tset]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have h2 : f30 2 = 0 := by norm_num [f30, Nat.Coprime]
    have h3 : f30 3 = 0 := by norm_num [f30, Nat.Coprime]
    have h5 : f30 5 = 0 := by norm_num [f30, Nat.Coprime]
    rw [h2, h3, h5]
    norm_num
  · intro p hp hnot
    have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hcop : Nat.Coprime p 30 := by
      rw [prime_coprime_30_iff p hp_prime]
      simp only [Tset, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact ⟨hnot.1, hnot.2.1, hnot.2.2⟩
    have hfp : f30 p = 1 := by simp [f30, hcop]
    rw [hfp]
    simp

private lemma MVal_f30 (X : ℝ) (hX : 7 ≤ X) : MVal f30 X = 31 / 30 := by
  unfold MVal
  have h0_mem : (31 / 30 : ℝ) ∈ { d : ℝ | ∃ t : ℝ, |t| ≤ X ∧
      d = pretentiousDist f30 (fun n => (n : ℂ) ^ (Complex.I * (t : ℂ))) X ^ 2 } := by
    refine ⟨0, by simp; linarith, ?_⟩
    unfold pretentiousDist
    rw [pretentiousDistSq_f30_zero X hX, Real.sq_sqrt (by norm_num)]
  have hlb : ∀ d ∈ { d : ℝ | ∃ t : ℝ, |t| ≤ X ∧
      d = pretentiousDist f30 (fun n => (n : ℂ) ^ (Complex.I * (t : ℂ))) X ^ 2 }, (31 / 30 : ℝ) ≤ d := by
    rintro d ⟨t, _, rfl⟩
    unfold pretentiousDist
    have hge := pretentiousDistSq_f30_ge X t hX
    rw [Real.sq_sqrt (by linarith)]
    exact hge
  exact le_antisymm (csInf_le ⟨31 / 30, hlb⟩ h0_mem) (le_csInf ⟨31 / 30, h0_mem⟩ hlb)

private lemma coprime30_block_sum (q : ℕ) :
    (∑ n ∈ Finset.Icc (30 * q + 1) (30 * q + 30), if Nat.Coprime n 30 then (1 : ℝ) else 0) = 8 := by
  have hbij :
      (∑ n ∈ Finset.Icc (30 * q + 1) (30 * q + 30), if Nat.Coprime n 30 then (1 : ℝ) else 0) =
      ∑ r ∈ Finset.Icc 1 30, if Nat.Coprime r 30 then (1 : ℝ) else 0 := by
    refine Finset.sum_nbij (fun n => n - 30 * q) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_Icc] at hn ⊢
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      dsimp only at hab
      omega
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_Icc] at hr
      exact ⟨30 * q + r, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      have hcop : Nat.Coprime n 30 ↔ Nat.Coprime (n - 30 * q) 30 := by
        have heq : n = (n - 30 * q) + 30 * q := by omega
        conv_lhs => rw [heq]
        simpa [Nat.mul_comm 30 q] using Nat.coprime_add_mul_right_left (n - 30 * q) 30 q
      simp [hcop]
  rw [hbij]
  have hnat : (∑ r ∈ Finset.Icc 1 30, if Nat.Coprime r 30 then (1 : ℕ) else 0) = 8 := by decide
  have hcast : ((∑ r ∈ Finset.Icc 1 30, if Nat.Coprime r 30 then (1 : ℕ) else 0 : ℕ) : ℝ) = (8 : ℝ) := by
    exact_mod_cast hnat
  simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hcast

private lemma coprime30_prefix_blocks (q : ℕ) :
    (∑ n ∈ Finset.Icc 1 (30 * q), if Nat.Coprime n 30 then (1 : ℝ) else 0) = 8 * (q : ℝ) := by
  induction q with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (30 * (k + 1)) =
        Finset.Icc 1 (30 * k) ∪ Finset.Icc (30 * k + 1) (30 * k + 30) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (30 * k)) (Finset.Icc (30 * k + 1) (30 * k + 30)) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [Finset.mem_Icc] at h1 h2
      omega
    rw [hsplit, Finset.sum_union hdisj, ih, coprime30_block_sum k]
    push_cast
    ring

private lemma coprime30_sum_approx (M : ℕ) :
    |(∑ n ∈ Finset.Icc 1 M, if Nat.Coprime n 30 then (1 : ℝ) else 0) - (4 / 15 : ℝ) * (M : ℝ)| ≤ 30 := by
  let q := M / 30
  let r := M % 30
  have hM : M = 30 * q + r := (Nat.div_add_mod M 30).symm
  have hr : r < 30 := Nat.mod_lt M (by norm_num)
  have hsplit : Finset.Icc 1 M = Finset.Icc 1 (30 * q) ∪ Finset.Icc (30 * q + 1) M := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (30 * q)) (Finset.Icc (30 * q + 1) M) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_Icc] at h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj, coprime30_prefix_blocks q]
  have hrem_nn : 0 ≤ ∑ n ∈ Finset.Icc (30 * q + 1) M, if Nat.Coprime n 30 then (1 : ℝ) else 0 :=
    Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
  have hrem_le : (∑ n ∈ Finset.Icc (30 * q + 1) M, if Nat.Coprime n 30 then (1 : ℝ) else 0) ≤ (r : ℝ) := by
    calc (∑ n ∈ Finset.Icc (30 * q + 1) M, if Nat.Coprime n 30 then (1 : ℝ) else 0)
        ≤ ∑ _n ∈ Finset.Icc (30 * q + 1) M, (1 : ℝ) :=
          Finset.sum_le_sum (fun _ _ => by split_ifs <;> norm_num)
      _ = ((Finset.Icc (30 * q + 1) M).card : ℝ) := by simp
      _ = (r : ℝ) := by
          rw [Nat.card_Icc]
          exact_mod_cast (by omega : M + 1 - (30 * q + 1) = r)
  have hM_cast : (M : ℝ) = 30 * (q : ℝ) + (r : ℝ) := by exact_mod_cast hM
  have hr_cast : (r : ℝ) < 30 := Nat.cast_lt.mpr hr
  rw [hM_cast, abs_le]
  constructor <;> linarith

private lemma norm_exp_I_sub_le (u v : ℝ) :
    ‖Complex.exp (Complex.I * (u : ℂ)) - Complex.exp (Complex.I * (v : ℂ))‖ ≤ |u - v| := by
  let g : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
  have hderiv : ∀ x : ℝ, HasDerivAt g (Complex.I * Complex.exp (Complex.I * (x : ℂ))) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I x := by
      simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul Complex.I
    simpa [g, mul_comm] using h1.cexp
  have hbound : ∀ x : ℝ, x ∈ Set.univ → ‖Complex.I * Complex.exp (Complex.I * (x : ℂ))‖ ≤ 1 := by
    intro x _
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_I_mul_ofReal]
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun x => Complex.I * Complex.exp (Complex.I * (x : ℂ)))
    (fun x _ => (hderiv x).hasDerivWithinAt) hbound convex_univ (Set.mem_univ v) (Set.mem_univ u)
  simpa [g, Real.norm_eq_abs] using hlip

private lemma norm_cpow_neg_I_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖(a : ℂ) ^ (-Complex.I) - (b : ℂ) ^ (-Complex.I)‖ ≤ (b - a) / a := by
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha)
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hb0 : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hb)
  rw [Complex.cpow_def_of_ne_zero ha0, Complex.cpow_def_of_ne_zero hb0,
      ← Complex.ofReal_log (le_of_lt ha), ← Complex.ofReal_log (le_of_lt hb)]
  have h1 : ((Real.log a : ℝ) : ℂ) * -Complex.I = Complex.I * ((-Real.log a : ℝ) : ℂ) := by
    push_cast; ring
  have h2 : ((Real.log b : ℝ) : ℂ) * -Complex.I = Complex.I * ((-Real.log b : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, h2]
  calc ‖Complex.exp (Complex.I * ((-Real.log a : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((-Real.log b : ℝ) : ℂ))‖
      ≤ |-Real.log a - (-Real.log b)| := norm_exp_I_sub_le (-Real.log a) (-Real.log b)
    _ = |Real.log b - Real.log a| := by congr 1; ring
    _ = Real.log b - Real.log a := abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ha hab))
    _ = Real.log (b / a) := (Real.log_div (ne_of_gt hb) (ne_of_gt ha)).symm
    _ ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
    _ = (b - a) / a := by field_simp [ne_of_gt ha]

private lemma sum_inv_le_two_sqrt (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ) := by
      push_cast
      have hs_pos : 0 < Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ) := by
        have : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr hk1_pos
        linarith [Real.sqrt_nonneg (k : ℝ)]
      have hdiff : (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) = 1 := by
        have h1 : Real.sqrt ((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
        have h2 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
        nlinarith
      have hsq_le : Real.sqrt ((k : ℝ) + 1) ≤ (k : ℝ) + 1 := by
        calc Real.sqrt ((k : ℝ) + 1) ≤ Real.sqrt (((k : ℝ) + 1) * ((k : ℝ) + 1)) := by
              apply Real.sqrt_le_sqrt
              have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
              nlinarith
          _ = (k : ℝ) + 1 := Real.sqrt_mul_self (by positivity)
      have hsq_le2 : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) :=
        Real.sqrt_le_sqrt (by linarith)
      rw [div_le_iff₀ hk1_pos]
      have hmul : (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) *
          ((2 * Real.sqrt ((k : ℝ) + 1) - 2 * Real.sqrt (k : ℝ)) * ((k : ℝ) + 1)) =
          2 * ((k : ℝ) + 1) := by
        nlinarith
      nlinarith
    linarith

private lemma hasDerivAt_F_aux {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ => Complex.exp ((1 - Complex.I) * (Real.log x : ℂ)) / (1 - Complex.I))
      (Complex.exp (-Complex.I * (Real.log u : ℂ))) u := by
  have h1mI : (1 - Complex.I : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have hlog : HasDerivAt (fun x : ℝ => (Real.log x : ℂ)) ((u⁻¹ : ℝ) : ℂ) u :=
    (Real.hasDerivAt_log (ne_of_gt hu)).ofReal_comp
  have hmul : HasDerivAt (fun x : ℝ => (1 - Complex.I) * (Real.log x : ℂ))
      ((1 - Complex.I) * ((u⁻¹ : ℝ) : ℂ)) u := hlog.const_mul (1 - Complex.I)
  have hexp := hmul.cexp.div_const (1 - Complex.I)
  have hsimp : Complex.exp ((1 - Complex.I) * (Real.log u : ℂ)) * ((1 - Complex.I) * ((u⁻¹ : ℝ) : ℂ)) /
      (1 - Complex.I) = Complex.exp (-Complex.I * (Real.log u : ℂ)) := by
    have hsplit : Complex.exp ((1 - Complex.I) * (Real.log u : ℂ)) =
        (u : ℂ) * Complex.exp (-Complex.I * (Real.log u : ℂ)) := by
      have : (1 - Complex.I) * (Real.log u : ℂ) = (Real.log u : ℂ) + (-Complex.I * (Real.log u : ℂ)) := by ring
      rw [this, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hu]
    rw [hsplit]
    have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hu)
    push_cast
    field_simp [h1mI, hu0]
  rwa [hsimp] at hexp

private lemma sum_cpow_neg_I_approx (X : ℝ) (hX : 1 ≤ X) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (n : ℂ) ^ (-Complex.I))
      - (X : ℂ) ^ (1 - Complex.I) / (1 - Complex.I)‖
    ≤ 2 * Real.sqrt X + 2 := by
  let N := ⌊X⌋₊
  let F : ℝ → ℂ := fun x => Complex.exp ((1 - Complex.I) * (Real.log x : ℂ)) / (1 - Complex.I)
  have hF_eq : ∀ u : ℝ, 0 < u → F u = (u : ℂ) ^ (1 - Complex.I) / (1 - Complex.I) := by
    intro u hu
    simp only [F]
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hu)),
        ← Complex.ofReal_log (le_of_lt hu), mul_comm]
  have hterm : ∀ n : ℕ, 1 ≤ n →
      ‖(F ((n + 1 : ℕ) : ℝ) - F (n : ℝ)) - (n : ℂ) ^ (-Complex.I)‖ ≤ (1 : ℝ) / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    let c : ℂ := (n : ℂ) ^ (-Complex.I)
    let h : ℝ → ℂ := fun x => F x - (x : ℂ) * c
    have hderiv : ∀ x ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
        HasDerivWithinAt h (Complex.exp (-Complex.I * (Real.log x : ℂ)) - c)
          (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) x := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1
      have h1 := hasDerivAt_F_aux hx_pos
      have h2 : HasDerivAt (fun y : ℝ => (y : ℂ) * c) c x := by
        simpa [one_mul] using (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const c
      exact (h1.sub h2).hasDerivWithinAt
    have hbound : ∀ x ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
        ‖Complex.exp (-Complex.I * (Real.log x : ℂ)) - c‖ ≤ (1 : ℝ) / (n : ℝ) := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1
      have hx_eq : Complex.exp (-Complex.I * (Real.log x : ℂ)) = (x : ℂ) ^ (-Complex.I) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hx_pos)),
            ← Complex.ofReal_log (le_of_lt hx_pos), mul_comm]
      rw [hx_eq, norm_sub_rev]
      calc ‖(n : ℂ) ^ (-Complex.I) - (x : ℂ) ^ (-Complex.I)‖
          ≤ (x - (n : ℝ)) / (n : ℝ) := norm_cpow_neg_I_sub_le hn_pos hx.1
        _ ≤ (1 : ℝ) / (n : ℝ) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hn_pos)
          have h2 : x ≤ (n : ℝ) + 1 := by exact_mod_cast hx.2
          linarith
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      (convex_Icc _ _)
      (Set.left_mem_Icc.mpr (by push_cast; linarith))
      (Set.right_mem_Icc.mpr (by push_cast; linarith))
    have hdiff : h ((n + 1 : ℕ) : ℝ) - h (n : ℝ) =
        (F ((n + 1 : ℕ) : ℝ) - F (n : ℝ)) - c := by
      simp only [h]; push_cast; ring
    have hnorm1 : ‖((n + 1 : ℕ) : ℝ) - (n : ℝ)‖ = 1 := by
      push_cast; simp
    rw [hdiff, hnorm1, mul_one] at hmv
    exact hmv
  have htele : (∑ n ∈ Finset.Icc 1 N, (F ((n + 1 : ℕ) : ℝ) - F (n : ℝ))) =
      F ((N + 1 : ℕ) : ℝ) - F 1 := by
    have h1 : ∀ k : ℕ, (∑ n ∈ Finset.Icc 1 k, (F ((n + 1 : ℕ) : ℝ) - F (n : ℝ))) =
        F ((k + 1 : ℕ) : ℝ) - F 1 := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
        have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), ih]
        ring
    exact h1 N
  have hsum_err :
      ‖(F ((N + 1 : ℕ) : ℝ) - F 1) - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-Complex.I)‖ ≤
      2 * Real.sqrt X := by
    rw [← htele, ← Finset.sum_sub_distrib]
    calc ‖∑ n ∈ Finset.Icc 1 N, ((F ((n + 1 : ℕ) : ℝ) - F (n : ℝ)) - (n : ℂ) ^ (-Complex.I))‖
        ≤ ∑ n ∈ Finset.Icc 1 N, ‖(F ((n + 1 : ℕ) : ℝ) - F (n : ℝ)) - (n : ℂ) ^ (-Complex.I)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) :=
          Finset.sum_le_sum (fun n hn => hterm n (Finset.mem_Icc.mp hn).1)
      _ ≤ 2 * Real.sqrt (N : ℝ) := sum_inv_le_two_sqrt N
      _ ≤ 2 * Real.sqrt X := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Real.sqrt_le_sqrt (Nat.floor_le (by linarith))
  have htail : ‖F ((N + 1 : ℕ) : ℝ) - F X‖ ≤ 1 := by
    have hX_le : X ≤ ((N + 1 : ℕ) : ℝ) := by
      simp only [N]; push_cast; exact le_of_lt (Nat.lt_floor_add_one X)
    have hderiv : ∀ x ∈ Set.Icc X ((N + 1 : ℕ) : ℝ),
        HasDerivWithinAt F (Complex.exp (-Complex.I * (Real.log x : ℂ)))
          (Set.Icc X ((N + 1 : ℕ) : ℝ)) x := by
      intro x hx
      exact (hasDerivAt_F_aux (by linarith [hx.1])).hasDerivWithinAt
    have hbound : ∀ x ∈ Set.Icc X ((N + 1 : ℕ) : ℝ),
        ‖Complex.exp (-Complex.I * (Real.log x : ℂ))‖ ≤ 1 := by
      intro x _
      have : -Complex.I * (Real.log x : ℂ) = Complex.I * ((-Real.log x : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, Complex.norm_exp_I_mul_ofReal]
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      (convex_Icc _ _) (Set.left_mem_Icc.mpr hX_le) (Set.right_mem_Icc.mpr hX_le)
    have hdist : ‖((N + 1 : ℕ) : ℝ) - X‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hX_le)]
      have hfl : (N : ℝ) ≤ X := Nat.floor_le (by linarith)
      push_cast; linarith
    linarith
  have hF1 : ‖F 1‖ ≤ 1 := by
    simp only [F, Real.log_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, norm_div, norm_one]
    have hnorm : 1 ≤ ‖(1 - Complex.I : ℂ)‖ := by
      have : (1 : ℝ) ≤ (1 - Complex.I : ℂ).re := by simp
      exact le_trans this (Complex.re_le_norm _)
    exact div_le_one_of_le₀ hnorm (norm_nonneg _)
  rw [← hF_eq X (by linarith)]
  have hsplit :
      (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-Complex.I)) - F X =
      -((F ((N + 1 : ℕ) : ℝ) - F 1) - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-Complex.I)) +
      (F ((N + 1 : ℕ) : ℝ) - F X) - F 1 := by ring
  rw [hsplit]
  have hna := norm_add_le
    (-((F ((N + 1 : ℕ) : ℝ) - F 1) - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-Complex.I)))
    (F ((N + 1 : ℕ) : ℝ) - F X)
  calc ‖-((F ((N + 1 : ℕ) : ℝ) - F 1) - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-Complex.I)) +
        (F ((N + 1 : ℕ) : ℝ) - F X) - F 1‖
      ≤ ‖-((F ((N + 1 : ℕ) : ℝ) - F 1) - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-Complex.I)) +
        (F ((N + 1 : ℕ) : ℝ) - F X)‖ + ‖F 1‖ := norm_sub_le _ _
    _ ≤ ‖-((F ((N + 1 : ℕ) : ℝ) - F 1) - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-Complex.I))‖ +
        ‖F ((N + 1 : ℕ) : ℝ) - F X‖ + ‖F 1‖ := by linarith
    _ = ‖(F ((N + 1 : ℕ) : ℝ) - F 1) - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-Complex.I)‖ +
        ‖F ((N + 1 : ℕ) : ℝ) - F X‖ + ‖F 1‖ := by rw [norm_neg]
    _ ≤ 2 * Real.sqrt X + 1 + 1 := by linarith
    _ = 2 * Real.sqrt X + 2 := by ring

private lemma sum_by_parts_aux (E : ℕ → ℂ) (b : ℕ → ℂ) (hE0 : E 0 = 0) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (E n - E (n - 1)) * b n) =
      (if N = 0 then 0 else E N * b N) +
      ∑ n ∈ Finset.Icc 1 (N - 1), E n * (b n - b (n + 1)) := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih]
    cases k with
    | zero =>
      simp [hE0]
    | succ m =>
      have hsplit2 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte]
      rw [hsplit2, Finset.sum_insert (by simp)]
      ring

private lemma sum_f30_cpow_neg_I_approx (X : ℝ) (hX : 1 ≤ X) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f30 n * (n : ℂ) ^ (-Complex.I))
      - ((4 / 15 : ℝ) : ℂ) * ((X : ℂ) ^ (1 - Complex.I) / (1 - Complex.I))‖
    ≤ 65 * Real.sqrt X + 35 := by
  let N := ⌊X⌋₊
  let A : ℕ → ℝ := fun m => ∑ k ∈ Finset.Icc 1 m, if Nat.Coprime k 30 then (1 : ℝ) else 0
  let E : ℕ → ℂ := fun m => ((A m - (4 / 15 : ℝ) * (m : ℝ) : ℝ) : ℂ)
  have hE0 : E 0 = 0 := by simp [E, A]
  have hE_bound : ∀ m : ℕ, ‖E m‖ ≤ 30 := by
    intro m
    simp only [E, Complex.norm_real, Real.norm_eq_abs]
    exact coprime30_sum_approx m
  have hstep_f : ∀ n : ℕ, 1 ≤ n →
      f30 n = ((4 / 15 : ℝ) : ℂ) + (E n - E (n - 1)) := by
    intro n hn
    have hA_diff : A n - A (n - 1) = if Nat.Coprime n 30 then (1 : ℝ) else 0 := by
      have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : n ∉ Finset.Icc 1 (n - 1) := by simp; omega
      simp only [A]
      rw [hsplit, Finset.sum_insert hnot]
      ring
    have hn_cast : ((n : ℝ) - ((n - 1 : ℕ) : ℝ)) = 1 := by
      have : (n - 1 : ℕ) + 1 = n := by omega
      have : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast this
      linarith
    have hreal : ((4 / 15 : ℝ) + ((A n - (4 / 15 : ℝ) * (n : ℝ)) -
        (A (n - 1) - (4 / 15 : ℝ) * ((n - 1 : ℕ) : ℝ)))) =
        if Nat.Coprime n 30 then (1 : ℝ) else 0 := by
      have : (4 / 15 : ℝ) + ((A n - (4 / 15 : ℝ) * (n : ℝ)) -
          (A (n - 1) - (4 / 15 : ℝ) * ((n - 1 : ℕ) : ℝ))) =
          (A n - A (n - 1)) + (4 / 15 : ℝ) * (1 - ((n : ℝ) - ((n - 1 : ℕ) : ℝ))) := by ring
      rw [this, hn_cast, hA_diff]
      ring
    simp only [E, ← Complex.ofReal_sub, ← Complex.ofReal_add, hreal, f30]
    split_ifs <;> simp
  have hsum_split :
      (∑ n ∈ Finset.Icc 1 N, f30 n * (n : ℂ) ^ (-Complex.I)) =
      ((4 / 15 : ℝ) : ℂ) * (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-Complex.I)) +
      ∑ n ∈ Finset.Icc 1 N, (E n - E (n - 1)) * (n : ℂ) ^ (-Complex.I) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    rw [hstep_f n (Finset.mem_Icc.mp hn).1]
    ring
  rw [hsum_split]
  have hmain :
      ‖((4 / 15 : ℝ) : ℂ) * (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-Complex.I)) -
        ((4 / 15 : ℝ) : ℂ) * ((X : ℂ) ^ (1 - Complex.I) / (1 - Complex.I))‖
      ≤ (4 / 15 : ℝ) * (2 * Real.sqrt X + 2) := by
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left (sum_cpow_neg_I_approx X hX) (by norm_num)
  have hparts := sum_by_parts_aux E (fun n => (n : ℂ) ^ (-Complex.I)) hE0 N
  have herr : ‖∑ n ∈ Finset.Icc 1 N, (E n - E (n - 1)) * (n : ℂ) ^ (-Complex.I)‖
      ≤ 30 + 60 * Real.sqrt X := by
    rw [hparts]
    have h1 : ‖(if N = 0 then (0 : ℂ) else E N * (N : ℂ) ^ (-Complex.I))‖ ≤ 30 := by
      split_ifs with hN0
      · simp
      · rw [norm_mul]
        have hcpow : ‖(N : ℂ) ^ (-Complex.I)‖ = 1 := by
          have : (-Complex.I : ℂ) = Complex.I * ((-1 : ℝ) : ℂ) := by simp
          rw [this]
          exact norm_cpow_I_mul_real N (by omega) (-1)
        rw [hcpow, mul_one]
        exact hE_bound N
    have h2 : ‖∑ n ∈ Finset.Icc 1 (N - 1), E n * ((n : ℂ) ^ (-Complex.I) - ((n + 1 : ℕ) : ℂ) ^ (-Complex.I))‖
        ≤ 60 * Real.sqrt X := by
      calc ‖∑ n ∈ Finset.Icc 1 (N - 1), E n * ((n : ℂ) ^ (-Complex.I) - ((n + 1 : ℕ) : ℂ) ^ (-Complex.I))‖
          ≤ ∑ n ∈ Finset.Icc 1 (N - 1), ‖E n * ((n : ℂ) ^ (-Complex.I) - ((n + 1 : ℕ) : ℂ) ^ (-Complex.I))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 (N - 1), 30 * ((1 : ℝ) / (n : ℝ)) := by
            apply Finset.sum_le_sum
            intro n hn
            have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
            have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
            rw [norm_mul]
            have hd : ‖(n : ℂ) ^ (-Complex.I) - ((n + 1 : ℕ) : ℂ) ^ (-Complex.I)‖ ≤ (1 : ℝ) / (n : ℝ) := by
              have h := norm_cpow_neg_I_sub_le (a := (n : ℝ)) (b := ((n + 1 : ℕ) : ℝ))
                hn_pos (by exact_mod_cast (by omega : n ≤ n + 1))
              have hcast1 : (((n : ℝ) : ℂ)) = (n : ℂ) := by simp
              have hcast2 : ((((n + 1 : ℕ) : ℝ) : ℂ)) = ((n + 1 : ℕ) : ℂ) := by simp
              have hdiff : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
              simpa only [hcast1, hcast2, hdiff] using h
            exact mul_le_mul (hE_bound n) hd (norm_nonneg _) (by norm_num)
        _ = 30 * ∑ n ∈ Finset.Icc 1 (N - 1), (1 : ℝ) / (n : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ 30 * (2 * Real.sqrt ((N - 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_le_two_sqrt (N - 1)) (by norm_num)
        _ ≤ 60 * Real.sqrt X := by
            have hle : ((N - 1 : ℕ) : ℝ) ≤ X := by
              calc ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N 1)
                _ ≤ X := Nat.floor_le (by linarith)
            linarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (by norm_num : (0 : ℝ) ≤ 60)]
    calc ‖(if N = 0 then (0 : ℂ) else E N * (N : ℂ) ^ (-Complex.I)) +
          ∑ n ∈ Finset.Icc 1 (N - 1), E n * ((n : ℂ) ^ (-Complex.I) - ((n + 1 : ℕ) : ℂ) ^ (-Complex.I))‖
        ≤ ‖if N = 0 then (0 : ℂ) else E N * (N : ℂ) ^ (-Complex.I)‖ +
          ‖∑ n ∈ Finset.Icc 1 (N - 1), E n * ((n : ℂ) ^ (-Complex.I) - ((n + 1 : ℕ) : ℂ) ^ (-Complex.I))‖ :=
          norm_add_le _ _
      _ ≤ 30 + 60 * Real.sqrt X := by linarith
  have hrew :
      ((4 / 15 : ℝ) : ℂ) * (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-Complex.I)) +
      (∑ n ∈ Finset.Icc 1 N, (E n - E (n - 1)) * (n : ℂ) ^ (-Complex.I)) -
      ((4 / 15 : ℝ) : ℂ) * ((X : ℂ) ^ (1 - Complex.I) / (1 - Complex.I)) =
      (((4 / 15 : ℝ) : ℂ) * (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-Complex.I)) -
        ((4 / 15 : ℝ) : ℂ) * ((X : ℂ) ^ (1 - Complex.I) / (1 - Complex.I))) +
      (∑ n ∈ Finset.Icc 1 N, (E n - E (n - 1)) * (n : ℂ) ^ (-Complex.I)) := by ring
  rw [hrew]
  calc ‖(((4 / 15 : ℝ) : ℂ) * (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-Complex.I)) -
          ((4 / 15 : ℝ) : ℂ) * ((X : ℂ) ^ (1 - Complex.I) / (1 - Complex.I))) +
        (∑ n ∈ Finset.Icc 1 N, (E n - E (n - 1)) * (n : ℂ) ^ (-Complex.I))‖
      ≤ ‖((4 / 15 : ℝ) : ℂ) * (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-Complex.I)) -
          ((4 / 15 : ℝ) : ℂ) * ((X : ℂ) ^ (1 - Complex.I) / (1 - Complex.I))‖ +
        ‖∑ n ∈ Finset.Icc 1 N, (E n - E (n - 1)) * (n : ℂ) ^ (-Complex.I)‖ := norm_add_le _ _
    _ ≤ (4 / 15 : ℝ) * (2 * Real.sqrt X + 2) + (30 + 60 * Real.sqrt X) := by linarith
    _ ≤ 65 * Real.sqrt X + 35 := by linarith [Real.sqrt_nonneg X]

private lemma special_X_main_diff (k : ℕ) :
    let X : ℝ := Real.exp (2 * Real.pi * (k : ℝ) + 3 * Real.pi / 4)
    ‖((4 / 15 : ℝ) : ℂ) * ((X : ℂ) ^ (1 - Complex.I) / (1 - Complex.I)) -
      ((X : ℂ) ^ Complex.I / (1 + Complex.I)) * (((4 / 15 : ℝ) * X : ℝ) : ℂ)‖ =
    (4 * Real.sqrt 2 / 15) * X := by
  intro X
  have hXpos : 0 < X := Real.exp_pos _
  have hX0 : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hXpos)
  have hlogX : Real.log X = 2 * Real.pi * (k : ℝ) + 3 * Real.pi / 4 := Real.log_exp _
  have hexp_pos : (X : ℂ) ^ Complex.I = Complex.exp ((3 * Real.pi / 4 : ℝ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hX0, ← Complex.ofReal_log (le_of_lt hXpos), hlogX]
    have hsplit : ((2 * Real.pi * (k : ℝ) + 3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I =
        (k : ℂ) * (2 * Real.pi * Complex.I) + ((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
  have hexp_neg : (X : ℂ) ^ (1 - Complex.I) =
      (X : ℂ) * Complex.exp ((-(3 * Real.pi / 4) : ℝ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hX0, ← Complex.ofReal_log (le_of_lt hXpos)]
    have h1 : ((Real.log X : ℝ) : ℂ) * (1 - Complex.I) =
        ((Real.log X : ℝ) : ℂ) + ((-(k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
        ((-(3 * Real.pi / 4) : ℝ) : ℂ) * Complex.I := by
      rw [hlogX]; push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hXpos,
        Complex.exp_int_mul_two_pi_mul_I (-(k : ℤ)), mul_one]
  have hval_pos : Complex.exp ((3 * Real.pi / 4 : ℝ) * Complex.I) =
      (-(Real.sqrt 2 / 2) : ℝ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I]
    have hcos : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      have : (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 := by ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_four]
    have hsin : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
      have : (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 := by ring
      rw [this, Real.sin_pi_sub, Real.sin_pi_div_four]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  have hval_neg : Complex.exp ((-(3 * Real.pi / 4) : ℝ) * Complex.I) =
      (-(Real.sqrt 2 / 2) : ℝ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I]
    have hcos : Real.cos (-(3 * Real.pi / 4)) = -(Real.sqrt 2 / 2) := by
      rw [Real.cos_neg]
      have : (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 := by ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_four]
    have hsin : Real.sin (-(3 * Real.pi / 4)) = -(Real.sqrt 2 / 2) := by
      rw [Real.sin_neg]
      have : (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 := by ring
      rw [this, Real.sin_pi_sub, Real.sin_pi_div_four]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    push_cast; ring
  have h1mI : (1 - Complex.I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h1pI : (1 + Complex.I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have halg :
      ((4 / 15 : ℝ) : ℂ) * ((X : ℂ) ^ (1 - Complex.I) / (1 - Complex.I)) -
      ((X : ℂ) ^ Complex.I / (1 + Complex.I)) * (((4 / 15 : ℝ) * X : ℝ) : ℂ) =
      (((4 * Real.sqrt 2 / 15) * X : ℝ) : ℂ) * (-Complex.I) := by
    rw [hexp_pos, hexp_neg, hval_pos, hval_neg]
    push_cast
    field_simp [h1mI, h1pI]
    apply Complex.ext <;> simp <;> ring
  rw [halg, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]

theorem refute_claim_2 : ¬ claim_2 := by
  intro ⟨C, hC⟩
  let M : ℝ := max C 0 + 1
  have hM_pos : 0 < M := by positivity
  let L : ℝ := max 400000000 ((6 * M) ^ 10 + 1)
  obtain ⟨k, hk⟩ := exists_nat_gt (L / (2 * Real.pi))
  let X : ℝ := Real.exp (2 * Real.pi * (k : ℝ) + 3 * Real.pi / 4)
  have hlogX_eq : Real.log X = 2 * Real.pi * (k : ℝ) + 3 * Real.pi / 4 := Real.log_exp _
  have hlogX_gt : L < Real.log X := by
    rw [hlogX_eq]
    have hpi : 0 < 2 * Real.pi := by positivity
    have h1 : L < 2 * Real.pi * (k : ℝ) := by
      have := (div_lt_iff₀ hpi).mp hk
      linarith
    linarith [Real.pi_pos]
  have hlogX_ge_4e8 : 400000000 ≤ Real.log X := le_trans (le_max_left _ _) (le_of_lt hlogX_gt)
  have hlogX_gt_M : (6 * M) ^ 10 < Real.log X := by
    have : (6 * M) ^ 10 + 1 ≤ L := le_max_right _ _
    linarith
  have hX1 : 1 < X := Real.one_lt_exp_iff.mpr (by linarith [hlogX_eq, hlogX_ge_4e8])
  obtain ⟨J, hValid⟩ := validIntervals_seq X hlogX_ge_4e8 hX1
  have hX_ge_1e6 : (1000000 : ℝ) ≤ X := by
    have h1 : (20 : ℝ) ≤ Real.log X := by linarith
    have h2 : (1000000 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (1000000 : ℝ) ≤ (2 : ℝ) ^ 20 := h2
      _ ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) he 20
      _ = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp (Real.log X) := Real.exp_le_exp.mpr h1
      _ = X := Real.exp_log (by linarith)
  have hX7 : 7 ≤ X := by linarith
  have hMval : MVal f30 X = 31 / 30 := MVal_f30 X hX7
  have hM1 : 1 ≤ MVal f30 X := by rw [hMval]; norm_num
  have hM2 : MVal f30 X < (1 / 8 : ℝ) * Real.log (Real.log X) := by
    rw [hMval]
    have hloglog : (10 : ℝ) ≤ Real.log (Real.log X) := by
      have h1 : Real.exp 10 ≤ 400000000 := by
        have he3 : Real.exp 1 ≤ 3 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
        calc Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ 3 ^ 10 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) he3 10
          _ ≤ 400000000 := by norm_num
      exact (Real.le_log_iff_exp_le (by linarith)).mpr (le_trans h1 hlogX_ge_4e8)
    linarith
  have hT1 : (1 : ℝ) ≤ X / 2 := by linarith
  have ht1_abs : |(0 : ℝ)| ≤ X := by simp; linarith
  have ht1_min : pretentiousDist f30 (fun n => (n : ℂ) ^ (Complex.I * ((0 : ℝ) : ℂ))) X ^ 2 = MVal f30 X := by
    rw [hMval]
    unfold pretentiousDist
    rw [pretentiousDistSq_f30_zero X hX7, Real.sq_sqrt (by norm_num)]
  have ht_abs : |(1 : ℝ)| ≤ X / 2 := by simp; linarith
  have ht_diff : |(1 : ℝ) - 0| ≤ (Real.log X) ^ ((1 : ℝ) / 16) := by
    simp only [sub_zero, abs_one]
    exact Real.one_le_rpow (by linarith) (by norm_num)
  have hspec := hC (1 / 12) X X seqP seqQ J hValid f30 f30_isOneBoundedMult
    (X / 2) 0 1 hT1 le_rfl hM1 hM2 ht1_abs ht1_min ht_abs ht_diff
    ∅ (Finset.empty_subset _) ∅ (Finset.empty_subset _)
  have hgJ_empty : ∀ n : ℕ, gJ seqP seqQ ∅ n = 1 := by
    intro n; simp [gJ]
  simp only [hgJ_empty, one_mul, sub_zero, Complex.ofReal_one, Complex.ofReal_zero,
    mul_one, mul_zero, Complex.cpow_zero] at hspec
  have hrhs_approx :
      ‖((X : ℂ) ^ Complex.I / (1 + Complex.I)) * (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f30 n) -
        ((X : ℂ) ^ Complex.I / (1 + Complex.I)) * (((4 / 15 : ℝ) * X : ℝ) : ℂ)‖ ≤ 31 := by
    rw [← mul_sub, norm_mul]
    have hcoeff : ‖(X : ℂ) ^ Complex.I / (1 + Complex.I)‖ ≤ 1 := by
      rw [norm_div]
      have hnum : ‖(X : ℂ) ^ Complex.I‖ = 1 := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith)),
            ← Complex.ofReal_log (by linarith), mul_comm, Complex.norm_exp_I_mul_ofReal]
      have hden : 1 ≤ ‖(1 + Complex.I : ℂ)‖ := by
        have : (1 : ℝ) ≤ (1 + Complex.I : ℂ).re := by simp
        exact le_trans this (Complex.re_le_norm _)
      rw [hnum]
      exact div_le_one_of_le₀ hden (norm_nonneg _)
    have hsum_cast : (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f30 n) =
        (((∑ n ∈ Finset.Icc 1 ⌊X⌋₊, if Nat.Coprime n 30 then (1 : ℝ) else 0) : ℝ) : ℂ) := by
      simp only [f30, Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro n _
      split_ifs <;> simp
    rw [hsum_cast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h1 := coprime30_sum_approx ⌊X⌋₊
    have hfl1 : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
    have hfl2 : X - 1 < (⌊X⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one X]
    have hdiff : |(∑ n ∈ Finset.Icc 1 ⌊X⌋₊, if Nat.Coprime n 30 then (1 : ℝ) else 0) - (4 / 15 : ℝ) * X| ≤ 31 := by
      rw [abs_le] at h1 ⊢
      constructor <;> linarith
    calc ‖(X : ℂ) ^ Complex.I / (1 + Complex.I)‖ *
          |(∑ n ∈ Finset.Icc 1 ⌊X⌋₊, if Nat.Coprime n 30 then (1 : ℝ) else 0) - (4 / 15 : ℝ) * X|
        ≤ 1 * 31 := mul_le_mul hcoeff hdiff (abs_nonneg _) zero_le_one
      _ = 31 := one_mul 31
  have hlhs_approx := sum_f30_cpow_neg_I_approx X (by linarith)
  have hmain_eq := special_X_main_diff k
  change ‖((4 / 15 : ℝ) : ℂ) * ((X : ℂ) ^ (1 - Complex.I) / (1 - Complex.I)) -
      ((X : ℂ) ^ Complex.I / (1 + Complex.I)) * (((4 / 15 : ℝ) * X : ℝ) : ℂ)‖ =
      (4 * Real.sqrt 2 / 15) * X at hmain_eq
  have hmain_ge : (1 / 3 : ℝ) * X ≤ (4 * Real.sqrt 2 / 15) * X := by
    have hsq2 : (5 / 4 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    nlinarith
  have htri :
      ‖((4 / 15 : ℝ) : ℂ) * ((X : ℂ) ^ (1 - Complex.I) / (1 - Complex.I)) -
        ((X : ℂ) ^ Complex.I / (1 + Complex.I)) * (((4 / 15 : ℝ) * X : ℝ) : ℂ)‖ ≤
      ‖(∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f30 n * (n : ℂ) ^ (-Complex.I)) -
        ((X : ℂ) ^ Complex.I / (1 + Complex.I)) * (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f30 n)‖ +
      ‖(∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f30 n * (n : ℂ) ^ (-Complex.I)) -
        ((4 / 15 : ℝ) : ℂ) * ((X : ℂ) ^ (1 - Complex.I) / (1 - Complex.I))‖ +
      ‖((X : ℂ) ^ Complex.I / (1 + Complex.I)) * (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f30 n) -
        ((X : ℂ) ^ Complex.I / (1 + Complex.I)) * (((4 / 15 : ℝ) * X : ℝ) : ℂ)‖ := by
    have hdecomp :
        ((4 / 15 : ℝ) : ℂ) * ((X : ℂ) ^ (1 - Complex.I) / (1 - Complex.I)) -
        ((X : ℂ) ^ Complex.I / (1 + Complex.I)) * (((4 / 15 : ℝ) * X : ℝ) : ℂ) =
        ((∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f30 n * (n : ℂ) ^ (-Complex.I)) -
          ((X : ℂ) ^ Complex.I / (1 + Complex.I)) * (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f30 n)) -
        ((∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f30 n * (n : ℂ) ^ (-Complex.I)) -
          ((4 / 15 : ℝ) : ℂ) * ((X : ℂ) ^ (1 - Complex.I) / (1 - Complex.I))) +
        (((X : ℂ) ^ Complex.I / (1 + Complex.I)) * (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f30 n) -
          ((X : ℂ) ^ Complex.I / (1 + Complex.I)) * (((4 / 15 : ℝ) * X : ℝ) : ℂ)) := by ring
    rw [hdecomp]
    have hns := norm_sub_le
      ((∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f30 n * (n : ℂ) ^ (-Complex.I)) -
        ((X : ℂ) ^ Complex.I / (1 + Complex.I)) * (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f30 n))
      ((∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f30 n * (n : ℂ) ^ (-Complex.I)) -
        ((4 / 15 : ℝ) : ℂ) * ((X : ℂ) ^ (1 - Complex.I) / (1 - Complex.I)))
    calc ‖_‖ ≤ ‖((∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f30 n * (n : ℂ) ^ (-Complex.I)) -
          ((X : ℂ) ^ Complex.I / (1 + Complex.I)) * (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f30 n)) -
        ((∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f30 n * (n : ℂ) ^ (-Complex.I)) -
          ((4 / 15 : ℝ) : ℂ) * ((X : ℂ) ^ (1 - Complex.I) / (1 - Complex.I)))‖ +
        ‖((X : ℂ) ^ Complex.I / (1 + Complex.I)) * (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f30 n) -
          ((X : ℂ) ^ Complex.I / (1 + Complex.I)) * (((4 / 15 : ℝ) * X : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hsqrt_small : 65 * Real.sqrt X + 66 ≤ (1 / 6 : ℝ) * X := by
    have hsq : (1000 : ℝ) ≤ Real.sqrt X := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]
      nlinarith
    have hX_eq : X = Real.sqrt X * Real.sqrt X := (Real.mul_self_sqrt (by linarith)).symm
    nlinarith
  have hlow : (1 / 6 : ℝ) * X ≤ C * (X / (Real.log X) ^ ((1 : ℝ) / 10)) := by
    linarith
  have hrpow_gt : 6 * M < (Real.log X) ^ ((1 : ℝ) / 10) := by
    have h1 : ((6 * M) ^ (10 : ℝ)) ^ ((1 : ℝ) / 10) < (Real.log X) ^ ((1 : ℝ) / 10) := by
      apply Real.rpow_lt_rpow (by positivity) _ (by norm_num)
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact hlogX_gt_M
    rwa [← Real.rpow_mul (by positivity), show (10 : ℝ) * ((1 : ℝ) / 10) = 1 by norm_num,
      Real.rpow_one] at h1
  have hrpow_pos : 0 < (Real.log X) ^ ((1 : ℝ) / 10) := by positivity
  have hCM : C < M := by
    simp only [M]
    linarith [le_max_left C 0]
  have hup : C * (X / (Real.log X) ^ ((1 : ℝ) / 10)) < (1 / 6 : ℝ) * X := by
    have h1 : C * (X / (Real.log X) ^ ((1 : ℝ) / 10)) < M * (X / (Real.log X) ^ ((1 : ℝ) / 10)) :=
      mul_lt_mul_of_pos_right hCM (div_pos (by linarith) hrpow_pos)
    have h2 : M * (X / (Real.log X) ^ ((1 : ℝ) / 10)) < (1 / 6 : ℝ) * X := by
      rw [mul_div_assoc', div_lt_iff₀ hrpow_pos]
      nlinarith
    linarith
  linarith

end Audit.A2894
