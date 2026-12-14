import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3608

noncomputable def repAvg (n : ℕ) (mu k : ℝ) : ℝ := (1 / k) * (1 + k / ((n : ℝ) * mu) * Real.log k)

noncomputable def mdsAvg (n : ℕ) (mu k : ℝ) : ℝ :=
  (1 / k) * (1 + (1 / mu) * Real.log ((n : ℝ) / ((n : ℝ) - k)))

noncomputable def uncodedRate (q s : ℝ) : ℝ := q * (1 - s / q)

noncomputable def pOf (n : ℕ) (s q : ℝ) : ℝ := (s - q / (n : ℝ)) / (q - q / (n : ℝ))

noncomputable def codedRate (n : ℕ) (q p : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 2 n,
    (n.choose i : ℝ) * (q / (n : ℝ)) * (((i : ℝ) - 1) / (n : ℝ)) * p ^ (i - 2) *
      (1 - p) ^ (n - (i - 1))

noncomputable def codedRateClosed (n : ℕ) (q p : ℝ) : ℝ :=
  q / ((n : ℝ) * p) ^ 2 *
    ((1 - p) ^ (n + 1) + ((n : ℝ) - 1) * p * (1 - p) - (1 - p) ^ 2)

noncomputable def shiftedExpCDF (mu t : ℝ) : ℝ :=
  if 1 ≤ t then 1 - Real.exp (-(mu * (t - 1))) else 0

noncomputable def overallRuntime {n : ℕ} (I : Finset (Finset (Fin n))) (hI : I.Nonempty)
    (hI_ne : ∀ s ∈ I, s.Nonempty) (T : Fin n → ℝ) : ℝ :=
  I.attach.inf' (Finset.attach_nonempty_iff.mpr hI) (fun s => s.1.sup' (hI_ne s.1 s.2) T)

def claim_1 : Prop :=
  ∀ (n l : ℕ) (mu : ℝ), 1 ≤ n → 1 ≤ l → l ≤ n → 0 < mu →
    ∀ (I : Finset (Finset (Fin n))) (hI : I.Nonempty) (hI_ne : ∀ s ∈ I, s.Nonempty),
      (∀ s ∈ I, ∀ t ∈ I, s ⊆ t → s = t) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure P] (T : Fin n → Ω → ℝ),
        (∀ j, Measurable (T j)) →
        ProbabilityTheory.iIndepFun T P →
        (∀ j t, P.real {ω | T j ω ≤ t} = shiftedExpCDF mu ((l : ℝ) * t)) →
        1 / (n : ℝ) ≤ MeasureTheory.integral P (fun ω => overallRuntime I hI hI_ne (fun j => T j ω))

lemma measurable_finset_inf'_real {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    (hs : s.Nonempty) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω => s.inf' hs (fun i => f i ω)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have hfun : (fun ω => (Finset.cons a t ha).inf' ⟨a, Finset.mem_cons_self a t⟩ (fun i => f i ω))
        = fun ω => min (f a ω) (t.inf' ht (fun i => f i ω)) := by
      funext ω
      exact Finset.inf'_cons ht (f := fun i => f i ω)
    rw [hfun]
    exact (hf a (Finset.mem_cons_self a t)).min
      (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi)))

lemma shiftedExp_ae_ge {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] {l : ℕ} {mu : ℝ} (hl : 1 ≤ l)
    {X : Ω → ℝ}
    (hcdf : ∀ t : ℝ, P.real {ω | X ω ≤ t} = shiftedExpCDF mu ((l : ℝ) * t)) :
    ∀ᵐ ω ∂P, 1 / (l : ℝ) ≤ X ω := by
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hl)
  have hset : {ω | ¬ (1 / (l : ℝ) ≤ X ω)} =
      ⋃ m : ℕ, {ω | X ω ≤ 1 / (l : ℝ) - 1 / ((m : ℝ) + 1)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, not_le, Set.mem_iUnion]
    constructor
    · intro hlt
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      exact ⟨m, by linarith⟩
    · rintro ⟨m, hm⟩
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
  rw [MeasureTheory.ae_iff, hset]
  refine MeasureTheory.measure_iUnion_null (fun m => ?_)
  have hlt1 : (l : ℝ) * (1 / (l : ℝ) - 1 / ((m : ℝ) + 1)) < 1 := by
    have h1 : (l : ℝ) * (1 / (l : ℝ)) = 1 := mul_one_div_cancel (ne_of_gt hlpos)
    have hpos : (0 : ℝ) < (l : ℝ) * (1 / ((m : ℝ) + 1)) := by positivity
    linarith [mul_sub (l : ℝ) (1 / (l : ℝ)) (1 / ((m : ℝ) + 1))]
  have hreal : P.real {ω | X ω ≤ 1 / (l : ℝ) - 1 / ((m : ℝ) + 1)} = 0 := by
    rw [hcdf, shiftedExpCDF, ite_eq_right (not_le.mpr hlt1)]
  exact (MeasureTheory.measureReal_eq_zero_iff (MeasureTheory.measure_ne_top P _)).mp hreal

lemma shiftedExp_integrable {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] {l : ℕ} {mu : ℝ} (hl : 1 ≤ l) (hmu : 0 < mu)
    {X : Ω → ℝ} (hX : Measurable X)
    (hcdf : ∀ t : ℝ, P.real {ω | X ω ≤ t} = shiftedExpCDF mu ((l : ℝ) * t)) :
    MeasureTheory.Integrable X P := by
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hlpos : (0 : ℝ) < (l : ℝ) := by linarith
  have hae : ∀ᵐ ω ∂P, 0 ≤ X ω := by
    filter_upwards [shiftedExp_ae_ge P hl hcdf] with ω hω
    have hpos : (0 : ℝ) ≤ 1 / (l : ℝ) := by positivity
    linarith
  refine ⟨hX.aestronglyMeasurable, ?_⟩
  rw [MeasureTheory.hasFiniteIntegral_def]
  have hpw : ∀ᵐ ω ∂P, ‖X ω‖ₑ ≤
      1 + ∑' m : ℕ, Set.indicator {ω | (m : ℝ) < X ω} (fun _ => (1 : ENNReal)) ω := by
    filter_upwards [hae] with ω hω
    rw [Real.eNorm_eq_ofReal hω]
    have hlt : X ω ≤ ((Nat.floor (X ω) : ℕ) : ℝ) + 1 := (Nat.lt_floor_add_one (X ω)).le
    have hsum : ((Nat.floor (X ω) : ℕ) : ENNReal) ≤
        ∑' m : ℕ, Set.indicator {ω | (m : ℝ) < X ω} (fun _ => (1 : ENNReal)) ω := by
      calc ((Nat.floor (X ω) : ℕ) : ENNReal)
          = ∑ _m ∈ Finset.range (Nat.floor (X ω)), (1 : ENNReal) := by simp
        _ = ∑ m ∈ Finset.range (Nat.floor (X ω)),
              Set.indicator {ω | (m : ℝ) < X ω} (fun _ => (1 : ENNReal)) ω := by
            refine Finset.sum_congr rfl (fun m hm => ?_)
            have hm_lt : ω ∈ {ω | (m : ℝ) < X ω} := by
              have h1 : m < Nat.floor (X ω) := Finset.mem_range.mp hm
              have h2 : (m : ℝ) < (Nat.floor (X ω) : ℝ) := by exact_mod_cast h1
              exact lt_of_lt_of_le h2 (Nat.floor_le hω)
            rw [Set.indicator_of_mem hm_lt]
        _ ≤ ∑' m : ℕ, Set.indicator {ω | (m : ℝ) < X ω} (fun _ => (1 : ENNReal)) ω :=
            sum_le_tsum _
    calc ENNReal.ofReal (X ω)
        ≤ ENNReal.ofReal (((Nat.floor (X ω) : ℕ) : ℝ) + 1) := ENNReal.ofReal_le_ofReal hlt
      _ = ((Nat.floor (X ω) : ℕ) : ENNReal) + 1 := by
          rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
            ENNReal.ofReal_one]
      _ ≤ 1 + ∑' m : ℕ, Set.indicator {ω | (m : ℝ) < X ω} (fun _ => (1 : ENNReal)) ω := by
          rw [add_comm]
          exact add_le_add le_rfl hsum
  have hle1 : MeasureTheory.lintegral P (fun ω => ‖X ω‖ₑ) ≤
      MeasureTheory.lintegral P
        (fun ω => 1 + ∑' m : ℕ, Set.indicator {ω | (m : ℝ) < X ω} (fun _ => (1 : ENNReal)) ω) :=
    MeasureTheory.lintegral_mono_ae hpw
  have hmeas_ind : ∀ m : ℕ,
      AEMeasurable (Set.indicator {ω | (m : ℝ) < X ω} (fun _ => (1 : ENNReal))) P := by
    intro m
    have hms : MeasurableSet {ω | (m : ℝ) < X ω} := measurableSet_lt measurable_const hX
    exact (measurable_const.indicator hms).aemeasurable
  have hlhs_eq : MeasureTheory.lintegral P
      (fun ω => 1 + ∑' m : ℕ, Set.indicator {ω | (m : ℝ) < X ω} (fun _ => (1 : ENNReal)) ω) =
      1 + ∑' m : ℕ, P {ω | (m : ℝ) < X ω} := by
    rw [MeasureTheory.lintegral_add_left measurable_const, MeasureTheory.lintegral_const,
      MeasureTheory.measure_univ, mul_one, MeasureTheory.lintegral_tsum hmeas_ind]
    congr 1
    refine tsum_congr (fun m => ?_)
    have hms : MeasurableSet {ω | (m : ℝ) < X ω} := measurableSet_lt measurable_const hX
    exact MeasureTheory.lintegral_indicator_fun_one hms
  set r : ENNReal := ENNReal.ofReal (Real.exp (-(mu * (l : ℝ)))) with hr_def
  have hterm : ∀ m : ℕ,
      P {ω | (m : ℝ) < X ω} ≤ ENNReal.ofReal (Real.exp mu) * r ^ m := by
    intro m
    have hcompl : {ω | (m : ℝ) < X ω} = {ω | X ω ≤ (m : ℝ)}ᶜ := by
      ext ω; simp
    have hms : MeasurableSet {ω | X ω ≤ (m : ℝ)} := measurableSet_le hX measurable_const
    have hreal : P.real {ω | (m : ℝ) < X ω} = 1 - shiftedExpCDF mu ((l : ℝ) * (m : ℝ)) := by
      rw [hcompl, MeasureTheory.measureReal_compl hms, MeasureTheory.probReal_univ, hcdf]
    rw [← MeasureTheory.ofReal_measureReal (MeasureTheory.measure_ne_top P _), hreal]
    have hbound : 1 - shiftedExpCDF mu ((l : ℝ) * (m : ℝ)) ≤
        Real.exp mu * (Real.exp (-(mu * (l : ℝ)))) ^ m := by
      by_cases hm : 1 ≤ (l : ℝ) * (m : ℝ)
      · rw [shiftedExpCDF, ite_eq_left hm]
        have hexp : Real.exp (-(mu * ((l : ℝ) * (m : ℝ) - 1))) =
            Real.exp mu * (Real.exp (-(mu * (l : ℝ)))) ^ m := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          ring
        linarith
      · rw [shiftedExpCDF, ite_eq_right hm, sub_zero]
        have hm0 : m = 0 := by
          by_contra hne
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hne)
          have hmul : 1 ≤ (l : ℝ) * (m : ℝ) := one_le_mul_of_one_le_of_one_le hl1 hm1
          exact hm hmul
        subst hm0
        simp only [pow_zero, mul_one]
        exact Real.one_le_exp hmu.le
    calc ENNReal.ofReal (1 - shiftedExpCDF mu ((l : ℝ) * (m : ℝ)))
        ≤ ENNReal.ofReal (Real.exp mu * (Real.exp (-(mu * (l : ℝ)))) ^ m) :=
          ENNReal.ofReal_le_ofReal hbound
      _ = ENNReal.ofReal (Real.exp mu) * r ^ m := by
          rw [ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_pow (Real.exp_nonneg _), hr_def]
  have hr_lt1 : r < 1 := by
    rw [hr_def, ENNReal.ofReal_lt_one]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hmu hlpos))
  have htsum_lt : ∑' m : ℕ, P {ω | (m : ℝ) < X ω} < ⊤ := by
    calc ∑' m : ℕ, P {ω | (m : ℝ) < X ω}
        ≤ ∑' m : ℕ, ENNReal.ofReal (Real.exp mu) * r ^ m :=
          tsum_le_tsum hterm
      _ = ENNReal.ofReal (Real.exp mu) * ∑' m : ℕ, r ^ m := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (Real.exp mu) * (1 - r)⁻¹ := by rw [ENNReal.tsum_geometric]
      _ < ⊤ := by
          refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
          rw [ENNReal.inv_lt_top]
          exact tsub_pos_of_lt hr_lt1
  calc MeasureTheory.lintegral P (fun ω => ‖X ω‖ₑ)
      ≤ 1 + ∑' m : ℕ, P {ω | (m : ℝ) < X ω} := by rwa [hlhs_eq] at hle1
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, htsum_lt⟩

theorem prove_claim_1 : claim_1 := by
  intro n l mu hn hl hln hmu I hI hI_ne _hmin Ω _mΩ P _hP T hT _hindep hcdf
  have hae_all : ∀ᵐ ω ∂P, ∀ j : Fin n, 1 / (l : ℝ) ≤ T j ω :=
    MeasureTheory.ae_all_iff.mpr (fun j => shiftedExp_ae_ge P hl (hcdf j))
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hl)
  have hinv_le : 1 / (n : ℝ) ≤ 1 / (l : ℝ) :=
    one_div_le_one_div_of_le hlpos (by exact_mod_cast hln)
  have hmeas_overall : Measurable (fun ω => overallRuntime I hI hI_ne (fun j => T j ω)) := by
    unfold overallRuntime
    refine measurable_finset_inf'_real I.attach (Finset.attach_nonempty_iff.mpr hI)
      (fun s ω => s.1.sup' (hI_ne s.1 s.2) (fun j => T j ω)) (fun s _ => ?_)
    have hsup := Finset.measurable_sup' (hI_ne s.1 s.2) (f := T) (fun j _ => hT j)
    have heq : (fun ω => s.1.sup' (hI_ne s.1 s.2) (fun j => T j ω)) =
        s.1.sup' (hI_ne s.1 s.2) T := by
      funext ω
      exact (Finset.sup'_apply (H := hI_ne s.1 s.2) (f := T) (b := ω)).symm
    rw [heq]
    exact hsup
  have hint_T : ∀ j : Fin n, MeasureTheory.Integrable (T j) P :=
    fun j => shiftedExp_integrable P hl hmu (hT j) (hcdf j)
  have hint_sum : MeasureTheory.Integrable (fun ω => ∑ j : Fin n, T j ω) P :=
    MeasureTheory.integrable_finsetSum Finset.univ (fun j _ => hint_T j)
  have hdom : ∀ᵐ ω ∂P,
      ‖overallRuntime I hI hI_ne (fun j => T j ω)‖ ≤ ∑ j : Fin n, T j ω := by
    filter_upwards [hae_all] with ω hω
    have hnonneg_j : ∀ j : Fin n, 0 ≤ T j ω := fun j =>
      le_trans (by positivity) (hω j)
    have hlb : 0 ≤ overallRuntime I hI hI_ne (fun j => T j ω) := by
      unfold overallRuntime
      rw [Finset.le_inf'_iff]
      intro s _
      obtain ⟨j, hj⟩ := hI_ne s.1 s.2
      exact le_trans (hnonneg_j j) (Finset.le_sup' (fun j => T j ω) hj)
    have hub : overallRuntime I hI hI_ne (fun j => T j ω) ≤ ∑ j : Fin n, T j ω := by
      unfold overallRuntime
      obtain ⟨s0, hs0⟩ := hI
      refine le_trans (Finset.inf'_le _ (Finset.mem_attach I ⟨s0, hs0⟩)) ?_
      rw [Finset.sup'_le_iff]
      intro j _
      exact Finset.single_le_sum (fun i _ => hnonneg_j i) (Finset.mem_univ j)
    rw [Real.norm_of_nonneg hlb]
    exact hub
  have hint_overall :
      MeasureTheory.Integrable (fun ω => overallRuntime I hI hI_ne (fun j => T j ω)) P :=
    hint_sum.mono' hmeas_overall.aestronglyMeasurable hdom
  have hge_ae : ∀ᵐ ω ∂P, 1 / (n : ℝ) ≤ overallRuntime I hI hI_ne (fun j => T j ω) := by
    filter_upwards [hae_all] with ω hω
    unfold overallRuntime
    rw [Finset.le_inf'_iff]
    intro s _
    obtain ⟨j, hj⟩ := hI_ne s.1 s.2
    exact le_trans hinv_le (le_trans (hω j) (Finset.le_sup' (fun j => T j ω) hj))
  have hmono := MeasureTheory.integral_mono_ae
    (MeasureTheory.integrable_const (1 / (n : ℝ))) hint_overall hge_ae
  rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul] at hmono
  exact hmono

lemma log_ge_one_sub_inv (x : ℝ) (hx : 0 < x) : 1 - 1 / x ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (x := x⁻¹) (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  simp only [one_div]
  linarith

lemma repAvg_eq (n : ℕ) (mu k : ℝ) (hk : 0 < k) :
    repAvg n mu k = 1 / k + Real.log k / ((n : ℝ) * mu) := by
  unfold repAvg
  have hkne : k ≠ 0 := ne_of_gt hk
  field_simp

def claim_2 : Prop :=
  (∀ (n : ℕ) (mu k : ℝ), 1 ≤ n → 1 ≤ mu → 0 < k → k ≤ (n : ℝ) → repAvg n mu n ≤ repAvg n mu k)
  ∧ (∀ (n v : ℕ) (k : ℝ), 2 ≤ v → 2 ≤ n → 0 < k → k ≤ (n : ℝ) →
      repAvg n (1 / (v : ℝ)) ((1 / (v : ℝ)) * (n : ℝ)) ≤ repAvg n (1 / (v : ℝ)) k
      ∧ repAvg n (1 / (v : ℝ)) ((1 / (v : ℝ)) * (n : ℝ))
          = 1 / ((n : ℝ) * (1 / (v : ℝ))) * (1 + Real.log ((n : ℝ) * (1 / (v : ℝ)))))

theorem prove_claim_2 : claim_2 := by
  constructor
  · intro n mu k hn1 hmu hk hkn
    have hn0 : (0 : ℝ) < (n : ℝ) := by
      have h : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    have hmu0 : (0 : ℝ) < mu := by linarith
    have hnmu : (0 : ℝ) < (n : ℝ) * mu := by positivity
    rw [repAvg_eq n mu (n : ℝ) hn0, repAvg_eq n mu k hk]
    have hlog : Real.log ((n : ℝ) / k) ≤ (n : ℝ) / k - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hsplit : Real.log ((n : ℝ) / k) = Real.log (n : ℝ) - Real.log k :=
      Real.log_div (ne_of_gt hn0) (ne_of_gt hk)
    have h1 : Real.log (n : ℝ) - Real.log k ≤ (n : ℝ) / k - 1 := by
      rw [← hsplit]
      exact hlog
    have hpos : (0 : ℝ) ≤ (n : ℝ) / k - 1 := by
      have hr : (1 : ℝ) ≤ (n : ℝ) / k := by
        rw [one_le_div hk]
        exact hkn
      linarith
    have hkey : (Real.log (n : ℝ) - Real.log k) / ((n : ℝ) * mu) ≤ 1 / k - 1 / (n : ℝ) := by
      rw [div_le_iff₀ hnmu]
      have h2 : (1 / k - 1 / (n : ℝ)) * ((n : ℝ) * mu) = mu * ((n : ℝ) / k - 1) := by
        field_simp
      rw [h2]
      linarith [mul_le_mul_of_nonneg_left hmu hpos]
    have e3 : Real.log (n : ℝ) / ((n : ℝ) * mu) - Real.log k / ((n : ℝ) * mu)
        = (Real.log (n : ℝ) - Real.log k) / ((n : ℝ) * mu) := by ring
    linarith
  · intro n v k hv hn hk hkn
    have hv0 : (0 : ℝ) < (v : ℝ) := by
      have h : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
      linarith
    have hn0 : (0 : ℝ) < (n : ℝ) := by
      have h : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    set mu : ℝ := 1 / (v : ℝ) with hmu_def
    set k0 : ℝ := mu * (n : ℝ) with hk0_def
    have hk0pos : (0 : ℝ) < k0 := by rw [hk0_def]; positivity
    have hk0C : k0 = (n : ℝ) * mu := by rw [hk0_def]; ring
    have hlog : Real.log (k0 / k) ≤ k0 / k - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hsp : Real.log (k0 / k) = Real.log k0 - Real.log k :=
      Real.log_div (ne_of_gt hk0pos) (ne_of_gt hk)
    constructor
    · rw [repAvg_eq n mu k0 hk0pos, repAvg_eq n mu k hk]
      have hkey : (Real.log k0 - Real.log k) / ((n : ℝ) * mu) ≤ 1 / k - 1 / k0 := by
        rw [← hk0C]
        rw [div_le_iff₀ hk0pos]
        have h2 : (1 / k - 1 / k0) * k0 = k0 / k - 1 := by
          field_simp
        rw [h2, ← hsp]
        exact hlog
      have e3 : Real.log k0 / ((n : ℝ) * mu) - Real.log k / ((n : ℝ) * mu)
          = (Real.log k0 - Real.log k) / ((n : ℝ) * mu) := by ring
      linarith
    · rw [repAvg_eq n mu k0 hk0pos, hk0C]
      field_simp

def claim_3 : Prop :=
  ∀ (n : ℕ) (mu w : ℝ), 2 ≤ n → 0 < mu → w ≤ -1 → w * Real.exp w = -Real.exp (-(mu + 1)) →
    (∀ k : ℝ, 0 < k → k < (n : ℝ) → mdsAvg n mu ((1 + 1 / w) * (n : ℝ)) ≤ mdsAvg n mu k)
    ∧ mdsAvg n mu ((1 + 1 / w) * (n : ℝ)) = -w / (mu * (n : ℝ))

theorem prove_claim_3 : claim_3 := by
  intro n mu w hn hmu hw1 hw2
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    have h : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  set beta : ℝ := -w with hbeta
  have hbetapos : (0 : ℝ) < beta := by rw [hbeta]; linarith
  have hlogbeta : beta - Real.log beta = mu + 1 := by
    have h2 : beta * Real.exp w = Real.exp (-(mu + 1)) := by
      rw [hbeta]
      rw [show -w * Real.exp w = -(w * Real.exp w) by ring, hw2]
      ring
    have h3 := congrArg Real.log h2
    rw [Real.log_mul (ne_of_gt hbetapos) (Real.exp_ne_zero w)] at h3
    simp only [Real.log_exp] at h3
    have hw : w = -beta := by linarith
    linarith
  have hb1 : (1 : ℝ) < beta := by
    have hge : 1 ≤ beta := by rw [hbeta]; linarith
    rcases lt_or_eq_of_le hge with h | h
    · exact h
    · exfalso
      have hlog1 : Real.log beta = 0 := by rw [← h]; simp
      linarith
  have hcw : 1 + 1 / w = 1 - 1 / beta := by
    rw [hbeta]
    field_simp <;> ring
  have hcn : (1 + 1 / w) * (n : ℝ) = (1 - 1 / beta) * (n : ℝ) := by rw [hcw]
  have hratio : (n : ℝ) / ((n : ℝ) - (1 - 1 / beta) * (n : ℝ)) = beta := by
    have hden : (n : ℝ) - (1 - 1 / beta) * (n : ℝ) = (n : ℝ) / beta := by
      field_simp
      ring
    rw [hden]
    field_simp
  have keyB : mdsAvg n mu ((1 + 1 / w) * (n : ℝ)) = beta / (mu * (n : ℝ)) := by
    unfold mdsAvg
    rw [hcn, hratio]
    have hmul : mu + Real.log beta = beta - 1 := by linarith
    have h1 : 1 + 1 / mu * Real.log beta = (mu + Real.log beta) / mu := by
      field_simp <;> ring
    rw [h1, hmul]
    have hc : 1 - 1 / beta = (beta - 1) / beta := by
      field_simp <;> ring
    rw [hc]
    field_simp <;> ring
  constructor
  · intro k hk hkn
    set alpha : ℝ := k / (n : ℝ) with halpha
    have halphapos : (0 : ℝ) < alpha := by rw [halpha]; positivity
    have halpha1 : alpha < 1 := by
      rw [halpha, div_lt_one hn0]
      exact hkn
    have hken : k = alpha * (n : ℝ) := by
      rw [halpha]
      field_simp <;> ring
    have h1a : (0 : ℝ) < 1 - alpha := by linarith
    have hu : (n : ℝ) / ((n : ℝ) - k) = (1 - alpha)⁻¹ := by
      rw [hken]
      field_simp <;> ring
    have eR : mdsAvg n mu k = (mu - Real.log (1 - alpha)) / (alpha * (n : ℝ) * mu) := by
      unfold mdsAvg
      rw [hu, Real.log_inv, hken]
      field_simp <;> ring
    rw [keyB, eR]
    have hkey : beta * alpha ≤ mu - Real.log (1 - alpha) := by
      have hx : (0 : ℝ) < 1 / ((1 - alpha) * beta) := by positivity
      have h := log_ge_one_sub_inv (1 / ((1 - alpha) * beta)) hx
      have e1 : 1 / (1 / ((1 - alpha) * beta)) = (1 - alpha) * beta := by field_simp <;> ring
      have e2 : Real.log (1 / ((1 - alpha) * beta))
          = -Real.log (1 - alpha) - Real.log beta := by
        rw [one_div, Real.log_inv, Real.log_mul (ne_of_gt h1a) (ne_of_gt hbetapos)]
        ring
      rw [e1, e2] at h
      linarith
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < mu * (n : ℝ))
      (by positivity : (0 : ℝ) < alpha * (n : ℝ) * mu)]
    have h2 : (0 : ℝ) < (n : ℝ) * mu := by positivity
    have h3 : beta * alpha * ((n : ℝ) * mu) ≤ (mu - Real.log (1 - alpha)) * ((n : ℝ) * mu) :=
      mul_le_mul_of_nonneg_right hkey h2.le
    calc beta * (alpha * (n : ℝ) * mu) = beta * alpha * ((n : ℝ) * mu) := by ring
      _ ≤ (mu - Real.log (1 - alpha)) * ((n : ℝ) * mu) := h3
      _ = (mu - Real.log (1 - alpha)) * (mu * (n : ℝ)) := by ring
  · have hwb : beta = -w := by linarith
    rw [keyB, hwb]

def claim_4 : Prop :=
  ∀ (n : ℕ) (s q : ℝ), 2 ≤ n → pOf n s q ≠ 0 →
    codedRate n q (pOf n s q) = codedRateClosed n q (pOf n s q)

def claim_5 : Prop :=
  ∀ (n : ℕ) (s q : ℝ), 2 ≤ n → 1 ≤ q → s = q / (n : ℝ) →
    codedRate n q (pOf n s q) = uncodedRate q s / 2

theorem prove_claim_5 : claim_5 := by
  intro n s q hn hq hs
  subst hs
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    have h : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hqpos : (0 : ℝ) < q := by linarith
  have hp : pOf n (q / (n : ℝ)) q = 0 := by
    unfold pOf
    rw [sub_self, zero_div]
  rw [hp]
  have hval : codedRate n q 0 = q * ((n : ℝ) - 1) / (2 * (n : ℝ)) := by
    unfold codedRate
    rw [Finset.sum_eq_single 2]
    · have hc2 : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := Nat.cast_choose_two ℝ n
      rw [hc2]
      norm_num
      field_simp <;> ring
    · intro i hi hne
      obtain ⟨h2i, hin⟩ := Finset.mem_Icc.mp hi
      have hpos : 0 < i - 2 := by omega
      rw [zero_pow (Nat.ne_of_gt hpos)]
      ring
    · intro hmem
      exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) hmem
  rw [hval]
  have hrhs : uncodedRate q (q / (n : ℝ)) / 2 = q * ((n : ℝ) - 1) / (2 * (n : ℝ)) := by
    unfold uncodedRate
    field_simp <;> ring
  rw [hrhs]

def claim_6 : Prop :=
  ∀ (n : ℕ → ℕ) (s q : ℕ → ℝ),
    Filter.Tendsto (fun j => (n j : ℝ)) Filter.atTop Filter.atTop →
    Filter.Tendsto s Filter.atTop Filter.atTop →
    Filter.Tendsto q Filter.atTop Filter.atTop →
    (∀ j, 2 ≤ n j) →
    (∀ j, 0 < q j) →
    Filter.Tendsto (fun j => (n j : ℝ) / q j) Filter.atTop (nhds 0) →
    (∀ j, 1 / (n j : ℝ) ≤ s j / q j ∧ s j / q j ≤ 1) →
    (∃ c : ℝ, 0 < c ∧ Filter.Tendsto (fun j => s j / q j) Filter.atTop (nhds c)) →
    Asymptotics.IsEquivalent Filter.atTop
      (fun j => codedRateClosed (n j) (q j) (pOf (n j) (s j) (q j)))
      (fun j => uncodedRate (q j) (s j) / ((n j : ℝ) * (s j / q j)))

theorem prove_claim_6 : claim_6 := by
  intro n s q hn_top _hs_top _hq_top hn2 hqpos _hnq hsq_bounds ⟨c, hcpos, hsq_lim⟩
  let a : ℕ → ℝ := fun j => s j / q j
  let p : ℕ → ℝ := fun j => pOf (n j) (s j) (q j)
  let f : ℕ → ℝ := fun j => codedRateClosed (n j) (q j) (p j)
  let g : ℕ → ℝ := fun j => uncodedRate (q j) (s j) / ((n j : ℝ) * a j)
  have hn_ge2 : ∀ j, (2 : ℝ) ≤ (n j : ℝ) := fun j => by exact_mod_cast hn2 j
  have hn_pos : ∀ j, (0 : ℝ) < (n j : ℝ) := fun j => by linarith [hn_ge2 j]
  have hnm1_pos : ∀ j, (0 : ℝ) < (n j : ℝ) - 1 := fun j => by linarith [hn_ge2 j]
  have ha_pos : ∀ j, 0 < a j := fun j => by
    have h1 : 0 < 1 / (n j : ℝ) := one_div_pos.mpr (hn_pos j)
    linarith [(hsq_bounds j).1]
  have ha_le1 : ∀ j, a j ≤ 1 := fun j => (hsq_bounds j).2
  have hp_eq : ∀ j, p j = (a j - 1 / (n j : ℝ)) / (1 - 1 / (n j : ℝ)) := by
    intro j
    show pOf (n j) (s j) (q j) = (s j / q j - 1 / (n j : ℝ)) / (1 - 1 / (n j : ℝ))
    unfold pOf
    have hqne : q j ≠ 0 := ne_of_gt (hqpos j)
    have hnne : (n j : ℝ) ≠ 0 := ne_of_gt (hn_pos j)
    have hnm1 : (n j : ℝ) - 1 ≠ 0 := ne_of_gt (hnm1_pos j)
    field_simp
  have h1mp : ∀ j, 1 - p j = (n j : ℝ) * (1 - a j) / ((n j : ℝ) - 1) := by
    intro j
    rw [hp_eq j]
    have hnne : (n j : ℝ) ≠ 0 := ne_of_gt (hn_pos j)
    have hnm1 : (n j : ℝ) - 1 ≠ 0 := ne_of_gt (hnm1_pos j)
    field_simp
    ring
  have h1mp_nonneg : ∀ j, 0 ≤ 1 - p j := by
    intro j
    rw [h1mp j]
    exact div_nonneg (mul_nonneg (hn_pos j).le (sub_nonneg.mpr (ha_le1 j))) (hnm1_pos j).le
  have h1mp_le1 : ∀ j, 1 - p j ≤ 1 := by
    intro j
    have hden : 0 < 1 - 1 / (n j : ℝ) := by
      have h1 : 1 / (n j : ℝ) < 1 := by
        rw [div_lt_one (hn_pos j)]
        linarith [hn_ge2 j]
      linarith
    have hp0 : 0 ≤ p j := by
      rw [hp_eq j]
      exact div_nonneg (sub_nonneg.mpr (hsq_bounds j).1) hden.le
    linarith
  have hinv_n : Filter.Tendsto (fun j => 1 / (n j : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hn_top
  have hden_lim : Filter.Tendsto (fun j => 1 - 1 / (n j : ℝ)) Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv_n
  have hp_lim : Filter.Tendsto p Filter.atTop (nhds c) := by
    have hlim : Filter.Tendsto (fun j => (a j - 1 / (n j : ℝ)) / (1 - 1 / (n j : ℝ)))
        Filter.atTop (nhds ((c - 0) / 1)) :=
      (hsq_lim.sub hinv_n).div hden_lim one_ne_zero
    simp only [sub_zero, div_one] at hlim
    exact hlim.congr (fun j => (hp_eq j).symm)
  have hnm1_top : Filter.Tendsto (fun j => (n j : ℝ) - 1) Filter.atTop Filter.atTop := by
    have h := Filter.tendsto_atTop_add_const_right Filter.atTop (-1 : ℝ) hn_top
    exact h.congr (fun j => by ring)
  let M : ℕ → ℝ := fun j =>
    (a j / p j - 1) + a j * ((1 - p j) ^ (n j) - (1 - p j)) / (((n j : ℝ) - 1) * (p j) ^ 2)
  have hp_ev : ∀ᶠ j in Filter.atTop, 0 < p j :=
    hp_lim.eventually (Ioi_mem_nhds hcpos)
  have hterm1 : Filter.Tendsto (fun j => a j / p j - 1) Filter.atTop (nhds 0) := by
    have h := (hsq_lim.div hp_lim (ne_of_gt hcpos)).sub (tendsto_const_nhds (x := (1 : ℝ)))
    rwa [div_self (ne_of_gt hcpos), sub_self] at h
  have hterm2 : Filter.Tendsto
      (fun j => a j * ((1 - p j) ^ (n j) - (1 - p j)) / (((n j : ℝ) - 1) * (p j) ^ 2))
      Filter.atTop (nhds 0) := by
    have hupper : Filter.Tendsto
        (fun j => ((n j : ℝ) - 1)⁻¹ * ((p j) ^ 2)⁻¹) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun j => ((n j : ℝ) - 1)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp hnm1_top
      have h2 : Filter.Tendsto (fun j => ((p j) ^ 2)⁻¹) Filter.atTop (nhds ((c ^ 2)⁻¹)) :=
        (hp_lim.pow 2).inv₀ (pow_ne_zero 2 (ne_of_gt hcpos))
      simpa only [zero_mul] using h1.mul h2
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [hp_ev] with j hjp
    rw [Real.norm_eq_abs, abs_div, abs_mul]
    have hpow0 : 0 ≤ (1 - p j) ^ (n j) := pow_nonneg (h1mp_nonneg j) (n j)
    have hpow1 : (1 - p j) ^ (n j) ≤ 1 := pow_le_one₀ (h1mp_nonneg j) (h1mp_le1 j)
    have hdiff : |(1 - p j) ^ (n j) - (1 - p j)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [h1mp_le1 j], by linarith [h1mp_nonneg j]⟩
    have ha_abs : |a j| ≤ 1 := by
      rw [abs_of_pos (ha_pos j)]
      exact ha_le1 j
    have hnum : |a j| * |(1 - p j) ^ (n j) - (1 - p j)| ≤ 1 := by
      have h1 := mul_le_mul ha_abs hdiff (abs_nonneg _) zero_le_one
      linarith
    have hden_pos : 0 < ((n j : ℝ) - 1) * (p j) ^ 2 := mul_pos (hnm1_pos j) (pow_pos hjp 2)
    rw [abs_of_pos hden_pos]
    calc |a j| * |(1 - p j) ^ (n j) - (1 - p j)| / (((n j : ℝ) - 1) * (p j) ^ 2)
        ≤ 1 / (((n j : ℝ) - 1) * (p j) ^ 2) := div_le_div_of_nonneg_right hnum hden_pos.le
      _ = ((n j : ℝ) - 1)⁻¹ * ((p j) ^ 2)⁻¹ := by
          rw [one_div, mul_inv]
  have hM_lim : Filter.Tendsto M Filter.atTop (nhds 0) := by
    simpa only [add_zero] using hterm1.add hterm2
  have hfactor : ∀ j, 0 < p j → f j - g j = M j * g j := by
    intro j hjp
    have hf_eq : f j = (q j * (1 - p j) / ((n j : ℝ) * p j) ^ 2) *
        ((1 - p j) ^ (n j) + ((n j : ℝ) - 1) * p j - (1 - p j)) := by
      show codedRateClosed (n j) (q j) (p j) = _
      unfold codedRateClosed
      rw [pow_succ]
      ring
    have houter : q j * (1 - p j) / ((n j : ℝ) * p j) ^ 2 =
        q j * (1 - a j) / ((n j : ℝ) * ((n j : ℝ) - 1) * (p j) ^ 2) := by
      rw [h1mp j]
      have hnne : (n j : ℝ) ≠ 0 := ne_of_gt (hn_pos j)
      have hnm1 : (n j : ℝ) - 1 ≠ 0 := ne_of_gt (hnm1_pos j)
      have hpne : p j ≠ 0 := ne_of_gt hjp
      field_simp
    rw [hf_eq, houter]
    show _ - uncodedRate (q j) (s j) / ((n j : ℝ) * a j) =
      M j * (uncodedRate (q j) (s j) / ((n j : ℝ) * a j))
    unfold uncodedRate
    change q j * (1 - a j) / ((n j : ℝ) * ((n j : ℝ) - 1) * (p j) ^ 2) *
        ((1 - p j) ^ (n j) + ((n j : ℝ) - 1) * p j - (1 - p j)) -
        q j * (1 - a j) / ((n j : ℝ) * a j) =
      ((a j / p j - 1) + a j * ((1 - p j) ^ (n j) - (1 - p j)) / (((n j : ℝ) - 1) * (p j) ^ 2)) *
        (q j * (1 - a j) / ((n j : ℝ) * a j))
    have hnne : (n j : ℝ) ≠ 0 := ne_of_gt (hn_pos j)
    have hnm1 : (n j : ℝ) - 1 ≠ 0 := ne_of_gt (hnm1_pos j)
    have hpne : p j ≠ 0 := ne_of_gt hjp
    have hane : a j ≠ 0 := ne_of_gt (ha_pos j)
    field_simp
    ring
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro ε hε
  have hM_ev : ∀ᶠ j in Filter.atTop, ‖M j‖ ≤ ε := by
    have h := hM_lim.norm.eventually (ge_mem_nhds (by simpa using hε))
    exact h
  filter_upwards [hp_ev, hM_ev] with j hjp hjM
  change ‖f j - g j‖ ≤ ε * ‖g j‖
  rw [hfactor j hjp, norm_mul]
  exact mul_le_mul_of_nonneg_right hjM (norm_nonneg _)

lemma binom_two (N : ℕ) (p : ℝ) :
    ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * p ^ i * (1 - p) ^ (N - i) = 1 := by
  have h := add_pow p (1 - p) N
  rw [show p + (1 - p) = 1 by ring, one_pow] at h
  exact (Finset.sum_congr rfl (fun i _ => by ring)).trans h.symm

lemma binom_mean (n : ℕ) (p : ℝ) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range (n + 1), (i : ℝ) * (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i)
      = (n : ℝ) * p := by
  have hn1 : n - 1 + 1 = n := by omega
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, pow_zero, mul_one, add_zero]
  have hterm : ∀ k ∈ Finset.range n,
      (((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (n - (k + 1)))
        = (n : ℝ) * p * (((n - 1).choose k : ℝ) * p ^ k * (1 - p) ^ (n - 1 - k)) := by
    intro k hk
    have hchoose : (((k + 1 : ℕ) : ℝ)) * (n.choose (k + 1) : ℝ)
        = (n : ℝ) * ((n - 1).choose k : ℝ) := by
      have h := Nat.add_one_mul_choose_eq (n - 1) k
      rw [hn1] at h
      have h2 := congrArg (fun x : ℕ => (x : ℝ)) h
      push_cast at h2 ⊢
      linarith [h2]
    have hexp : n - (k + 1) = n - 1 - k := by omega
    rw [hchoose, pow_succ, hexp]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hbin : ∑ k ∈ Finset.range n, ((n - 1).choose k : ℝ) * p ^ k * (1 - p) ^ (n - 1 - k) = 1 := by
    have h := binom_two (n - 1) p
    rwa [hn1] at h
  rw [hbin, mul_one]

lemma sum_range_split2 (f : ℕ → ℝ) (n : ℕ) (hn : 2 ≤ n) :
    ∑ i ∈ Finset.range (n + 1), f i = f 0 + f 1 + ∑ i ∈ Finset.Icc 2 n, f i := by
  have hstep : ∑ k ∈ Finset.range n, f (k + 1)
      = f 1 + ∑ k ∈ Finset.range (n - 1), f (k + 1 + 1) := by
    conv_lhs => rw [show n = n - 1 + 1 by omega]
    rw [Finset.sum_range_succ']
    ring
  have hIcc : ∑ k ∈ Finset.range (n - 1), f (k + 1 + 1) = ∑ i ∈ Finset.Icc 2 n, f i := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp only [Order.succ_eq_add_one]
    have h2 : n + 1 - 2 = n - 1 := by omega
    simp_rw [h2]
    exact Finset.sum_congr rfl (fun k _ => by congr 1; omega)
  rw [Finset.sum_range_succ', hstep, hIcc]
  ring

lemma core_sum (n : ℕ) (p : ℝ) (hn : 2 ≤ n) :
    ∑ i ∈ Finset.Icc 2 n, (n.choose i : ℝ) * ((i : ℝ) - 1) * p ^ i * (1 - p) ^ (n - i)
      = (n : ℝ) * p - 1 + (1 - p) ^ n := by
  have hmean : ∑ i ∈ Finset.range (n + 1), (i : ℝ) * (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i)
      = (n : ℝ) * p := binom_mean n p (by omega)
  have hbin : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) = 1 :=
    binom_two n p
  have hF : ∑ i ∈ Finset.range (n + 1),
      ((i : ℝ) - 1) * (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) = (n : ℝ) * p - 1 := by
    have e : ∀ i ∈ Finset.range (n + 1),
        ((i : ℝ) - 1) * (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i)
          = (i : ℝ) * (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i)
            - (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) := by
      intro i hi
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, hmean, hbin]
  have hsplit : ∑ i ∈ Finset.range (n + 1),
      ((i : ℝ) - 1) * (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i)
      = ((0 : ℝ) - 1) * (n.choose 0 : ℝ) * p ^ 0 * (1 - p) ^ (n - 0)
        + ((1 : ℝ) - 1) * (n.choose 1 : ℝ) * p ^ 1 * (1 - p) ^ (n - 1)
        + ∑ i ∈ Finset.Icc 2 n, ((i : ℝ) - 1) * (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) := by
    rw [sum_range_split2 (fun i => ((i : ℝ) - 1) * (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i)) n hn]
    norm_num
  rw [hF] at hsplit
  have h0 : ((0 : ℝ) - 1) * (n.choose 0 : ℝ) * p ^ 0 * (1 - p) ^ (n - 0) = -((1 - p) ^ n) := by
    simp
  have h1 : ((1 : ℝ) - 1) * (n.choose 1 : ℝ) * p ^ 1 * (1 - p) ^ (n - 1) = 0 := by
    simp
  rw [h0, h1] at hsplit
  have h2 : ∑ i ∈ Finset.Icc 2 n,
      ((i : ℝ) - 1) * (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i)
      = (n : ℝ) * p - 1 + (1 - p) ^ n := by
    linarith
  rw [← h2]
  exact Finset.sum_congr rfl (fun i hi => by ring)

theorem prove_claim_4 : claim_4 := by
  intro n s q hn hp
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    have h : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  set p : ℝ := pOf n s q with hpdef
  have hpp : p ≠ 0 := by rw [hpdef]; exact hp
  have hc1 : codedRate n q p = (q / (n : ℝ) ^ 2) *
      ∑ i ∈ Finset.Icc 2 n,
        (n.choose i : ℝ) * ((i : ℝ) - 1) * p ^ (i - 2) * (1 - p) ^ (n - (i - 1)) := by
    unfold codedRate
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i hi => by ring)
  have hcore : ∑ i ∈ Finset.Icc 2 n,
      (n.choose i : ℝ) * ((i : ℝ) - 1) * p ^ (i - 2) * (1 - p) ^ (n - (i - 1))
      = ((1 - p) ^ (n + 1) + ((n : ℝ) - 1) * p * (1 - p) - (1 - p) ^ 2) / p ^ 2 := by
    have e2 : ∀ i ∈ Finset.Icc 2 n,
        (n.choose i : ℝ) * ((i : ℝ) - 1) * p ^ (i - 2) * (1 - p) ^ (n - (i - 1))
          = (1 / p ^ 2) *
            ((n.choose i : ℝ) * ((i : ℝ) - 1) * p ^ i * (1 - p) ^ (n + 1 - i)) := by
      intro i hi
      obtain ⟨h2i, hin⟩ := Finset.mem_Icc.mp hi
      have hexp2 : n - (i - 1) = n + 1 - i := by omega
      have hp2 : p ^ i = p ^ (i - 2) * p ^ 2 := by
        rw [← pow_add]
        congr 1
        omega
      rw [hexp2, hp2]
      field_simp
    have h1 : ∑ i ∈ Finset.Icc 2 n,
        (n.choose i : ℝ) * ((i : ℝ) - 1) * p ^ i * (1 - p) ^ (n + 1 - i)
        = (1 - p) * ((n : ℝ) * p - 1 + (1 - p) ^ n) := by
      have e3 : ∀ i ∈ Finset.Icc 2 n,
          (n.choose i : ℝ) * ((i : ℝ) - 1) * p ^ i * (1 - p) ^ (n + 1 - i)
            = (1 - p) * ((n.choose i : ℝ) * ((i : ℝ) - 1) * p ^ i * (1 - p) ^ (n - i)) := by
        intro i hi
        obtain ⟨h2i, hin⟩ := Finset.mem_Icc.mp hi
        have h3 : n + 1 - i = (n - i) + 1 := by omega
        rw [h3, pow_succ]
        ring
      rw [Finset.sum_congr rfl e3, ← Finset.mul_sum, core_sum n p hn]
    rw [Finset.sum_congr rfl e2, ← Finset.mul_sum, h1]
    field_simp
    rw [pow_succ]
    ring
  rw [hc1, hcore]
  unfold codedRateClosed
  field_simp

end Audit.A3608
