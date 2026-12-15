import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4021

open Filter MeasureTheory Set Complex
open scoped Topology Real

def good (l : ℝ) : Prop := 0 < l ∧ l < 1
noncomputable def param (l : ℝ) : ℂ := (l : ℂ)⁻¹
def stripG (l : ℝ) (s : ℂ) : Prop := 0 < s.re ∧ s.re < l⁻¹
def regG (s : ℂ) : Prop := ∀ k : ℕ, s ≠ -(k:ℂ)
def regD (l : ℝ) (s : ℂ) : Prop := regG s ∧ regG (param l - s)

noncomputable def betaC (s t : ℂ) : ℂ := Gamma s * Gamma t * (Gamma (s+t))⁻¹
noncomputable def dgamma (l : ℝ) (s : ℂ) : ℂ :=
  (l:ℂ)^(-s) * (Gamma s * Gamma (param l - s)) / Gamma (param l)

noncomputable def dkernel (l : ℝ) (s : ℂ) (t : ℝ) : ℂ :=
  (1+(l:ℂ)*t)^(-param l) * (t:ℂ)^(s-1)
noncomputable def dint (l : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Ioi (0:ℝ), dkernel l s t
noncomputable def bkernel (s t : ℂ) (u : ℝ) : ℂ :=
  (u:ℂ)^(s-1) / (1+(u:ℂ))^(s+t)

theorem p_re (l : ℝ) : (param l).re = l⁻¹ := by
  rw [param, ← ofReal_inv, ofReal_re]

theorem par_pos {l : ℝ} (hl : 0 < l) : 0 < (param l).re := by rw [p_re]; positivity
theorem par_gamma_ne {l : ℝ} (hl : 0 < l) : Gamma (param l) ≠ 0 :=
  Gamma_ne_zero_of_re_pos (par_pos hl)
theorem re_reg {z : ℂ} (hz : 0 < z.re) : regG z := by
  intro n he
  rw [he, neg_re, natCast_re] at hz
  exact (neg_nonpos.mpr (Nat.cast_nonneg n)).not_gt hz

theorem reg_ne {z : ℂ} (hz : regG z) : z ≠ 0 := by simpa using hz 0
theorem reg_gamma {z : ℂ} (hz : regG z) : Gamma z ≠ 0 := Gamma_ne_zero hz

theorem strip_reg {l : ℝ} {s : ℂ} (hs : stripG l s) : regD l s :=
  ⟨re_reg hs.1, re_reg (by rw [sub_re, p_re]; exact sub_pos.mpr hs.2)⟩

theorem dgamma_ne {l : ℝ} {s : ℂ} (hl : 0 < l) (hs : regD l s) : dgamma l s ≠ 0 :=
  div_ne_zero (mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr hl.ne')))
    (mul_ne_zero (reg_gamma hs.1) (reg_gamma hs.2))) (par_gamma_ne hl)

theorem regD_iff (l : ℝ) (z : ℂ) :
    regD l z ↔ (∀ k : ℕ, z ≠ -(k:ℂ)) ∧ ∀ k : ℕ, z ≠ param l + k := by
  unfold regD regG
  exact and_congr_right fun _ => forall_congr' fun k => not_congr (by constructor <;> intro h <;> linear_combination -h)

def claim_1 : Prop :=
  (∀ s : ℂ, 0 < s.re →
    IntegrableOn (fun t : ℝ => (Real.exp (-t) : ℂ) * (t:ℂ)^(s-1)) (Ioi 0) volume ∧
    Gamma s = ∫ t in Ioi (0:ℝ), (Real.exp (-t) : ℂ) * (t:ℂ)^(s-1)) ∧
  (∀ s : ℂ, 0 < s.re → Gamma (s+1) = s * Gamma s) ∧
  ∀ n : ℕ, 0 < n → Gamma n = ((n-1).factorial : ℂ)

theorem prove_claim_1 : claim_1 := by
  refine ⟨fun _ hs => ⟨GammaIntegral_convergent hs, Gamma_eq_integral hs⟩,
    fun _ hs => Gamma_add_one _ (reg_ne (re_reg hs)), ?_⟩
  rintro (_|n) hn
  · omega
  simpa using Gamma_nat_eq_factorial n

noncomputable def frac (x : ℝ) := x/(1+x)

theorem frac_domain : frac '' Ioi 0 = Ioo 0 1 := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change 0 < x at hx
    change 0 < x/(1+x) ∧ x/(1+x) < 1
    exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
  · rintro ⟨h0,h1⟩
    have hy : 0 < 1-y := by linarith
    refine ⟨y/(1-y), div_pos h0 hy, ?_⟩
    unfold frac
    have hp : 0 < 1+y/(1-y) := by positivity
    field_simp
    ring

theorem frac_inj : Set.InjOn frac (Ioi 0) := by
  intro x hx y hy h
  change 0 < x at hx
  change 0 < y at hy
  unfold frac at h
  have := (div_eq_div_iff (by positivity : (1+x) ≠ 0) (by positivity : (1+y) ≠ 0)).mp h
  linarith

theorem frac_deriv (x : ℝ) (hx : x ∈ Ioi 0) :
    HasDerivWithinAt frac (1/(1+x)^2) (Ioi 0) x := by
  change 0 < x at hx
  have h := (hasDerivAt_id' x).div ((hasDerivAt_id' x).const_add 1) (by dsimp; positivity)
  convert h.hasDerivWithinAt using 1
  <;> first | rfl | simp

noncomputable def bunit (s t : ℂ) (u : ℝ) : ℂ :=
  (u:ℂ)^(s-1) * (1-(u:ℂ))^(t-1)

theorem frac_identity (s t : ℂ) :
    Set.EqOn (fun x : ℝ => |1/(1+x)^2| • bunit s t (frac x)) (bkernel s t) (Ioi 0) := by
  intro x hx
  change 0 < x at hx
  have hpos : 0 < 1+x := by positivity
  have hne : ((1+x:ℝ):ℂ) ≠ 0 := ofReal_ne_zero.mpr hpos.ne'
  have hnum : (1:ℂ) - (↑(frac x) : ℂ) = (↑(1:ℝ):ℂ) / ((1+x:ℝ):ℂ) := by
    rw [frac, ofReal_div]
    field_simp
    push_cast
    ring
  dsimp only
  rw [real_smul, abs_of_pos (by positivity), bunit, hnum, frac, ofReal_div, ofReal_div,
    ofReal_pow, div_cpow_ofReal_nonneg hx.le hpos.le,
    div_cpow_ofReal_nonneg (by norm_num : (0:ℝ) ≤ 1) hpos.le, ofReal_one, one_cpow]
  unfold bkernel
  rw [show 1+(x:ℂ) = ((1+x:ℝ):ℂ) by push_cast; rfl,
    cpow_sub _ _ hne, cpow_sub _ _ hne, cpow_add _ _ hne, cpow_one]
  have hs : ((1+x:ℝ):ℂ)^s ≠ 0 := cpow_ne_zero_iff.mpr (.inl hne)
  have ht : ((1+x:ℝ):ℂ)^t ≠ 0 := cpow_ne_zero_iff.mpr (.inl hne)
  field_simp

theorem beta_subst (s t : ℂ) (hs : 0 < s.re) (ht : 0 < t.re) :
    IntegrableOn (bkernel s t) (Ioi 0) volume ∧
    betaIntegral s t = ∫ u in Ioi (0:ℝ), bkernel s t u := by
  have hint : IntegrableOn (bunit s t) (Ioo 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0:ℝ) ≤ 1)).mp
      (betaIntegral_convergent hs ht)
  rw [← frac_domain, integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi frac_deriv frac_inj] at hint
  refine ⟨hint.congr_fun (frac_identity s t) measurableSet_Ioi, ?_⟩
  rw [betaIntegral, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo, ← frac_domain,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi frac_deriv frac_inj]
  exact setIntegral_congr_fun measurableSet_Ioi (frac_identity s t)

def claim_2 : Prop :=
  ∀ a b : ℂ, 0 < a.re → 0 < b.re →
    IntervalIntegrable (bunit a b) volume 0 1 ∧ IntegrableOn (bkernel a b) (Ioi 0) volume ∧
    betaIntegral a b = (∫ u in Ioi (0:ℝ), bkernel a b u) ∧
    betaIntegral a b = Gamma a * Gamma b / Gamma (a+b)

theorem prove_claim_2 : claim_2 := by
  intro a b ha hb
  have h := beta_subst a b ha hb
  exact ⟨betaIntegral_convergent ha hb,h.1,h.2,betaIntegral_eq_Gamma_mul_div a b ha hb⟩

theorem change_dkernel {l : ℝ} (hl : 0 < l) (s : ℂ) :
    Set.EqOn (dkernel l s) (fun t =>
      (l:ℂ)^(1-s) * bkernel s (param l - s) (l*t)) (Ioi 0) := by
  intro t ht
  change 0 < t at ht
  have hn := ofReal_ne_zero.mpr hl.ne'
  dsimp only [dkernel,bkernel]
  rw [ofReal_mul, mul_cpow_ofReal_nonneg hl.le ht.le, add_sub_cancel, cpow_neg]
  rw [show (1:ℂ)-s = -(s-1) by ring, cpow_neg]
  have h1 : (l:ℂ)^(s-1) ≠ 0 := cpow_ne_zero_iff.mpr (.inl hn)
  rw [div_eq_mul_inv, ← mul_assoc _ _ (_ ^ _ )⁻¹, ← mul_assoc, inv_mul_cancel₀ h1,
    one_mul, mul_comm]

theorem scale_identity {l : ℝ} (hl : 0 < l) (s : ℂ) :
    (l:ℂ)^(1-s) * (↑(l⁻¹):ℂ) = (l:ℂ)^(-s) := by
  have hn := ofReal_ne_zero.mpr hl.ne'
  rw [ofReal_inv, sub_eq_add_neg, add_comm, cpow_add _ _ hn, cpow_one,
    mul_assoc, mul_inv_cancel₀ hn, mul_one]

theorem dint_beta {l : ℝ} {s : ℂ} (hl : 0 < l) (hs : stripG l s) :
    IntegrableOn (dkernel l s) (Ioi 0) volume ∧
    dint l s = (l:ℂ)^(-s) * betaIntegral s (param l - s) := by
  have hu : 0 < (param l - s).re := by rw [sub_re, p_re]; exact sub_pos.mpr hs.2
  obtain ⟨hint,hb⟩ := beta_subst _ _ hs.1 hu
  have hh := (integrableOn_Ioi_comp_mul_left_iff (bkernel s (param l - s)) 0 hl).mpr
    (by simpa using hint)
  refine ⟨IntegrableOn.congr_fun (Integrable.const_mul hh ((l:ℂ)^(1-s)))
    (change_dkernel hl s).symm measurableSet_Ioi, ?_⟩
  rw [dint, setIntegral_congr_fun measurableSet_Ioi (change_dkernel hl s), integral_const_mul,
    integral_comp_mul_left_Ioi (bkernel s (param l - s)) 0 hl, mul_zero, real_smul,
    ← mul_assoc, scale_identity hl, hb]

theorem dint_dgamma {l : ℝ} {s : ℂ} (hl : 0 < l) (hs : stripG l s) :
    dint l s = dgamma l s := by
  have ht : 0 < (param l-s).re := by rw [sub_re,p_re]; exact sub_pos.mpr hs.2
  rw [(dint_beta hl hs).2, betaIntegral_eq_Gamma_mul_div s _ hs.1 ht, add_sub_cancel,
    dgamma, ← mul_div_assoc]

noncomputable def hankelKernel (l : ℝ) (s : ℂ) (u : ℝ) : ℂ :=
  (u:ℂ)^(s-1) / (1+(u:ℂ))^(param l)

theorem scaled_integral {l : ℝ} {s : ℂ} (hl : 0 < l) (hs : stripG l s) :
    IntegrableOn (hankelKernel l s) (Ioi 0) volume ∧
    (l:ℂ)^s * dgamma l s = (∫ u in Ioi (0:ℝ), hankelKernel l s u) := by
  have ht : 0 < (param l-s).re := by rw [sub_re,p_re]; exact sub_pos.mpr hs.2
  have h := beta_subst _ _ hs.1 ht
  have heq : bkernel s (param l - s) = hankelKernel l s := by
    funext u
    rw [bkernel, hankelKernel, add_sub_cancel]
  rw [heq] at h
  have hn : (l:ℂ)^s ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hl.ne'))
  refine ⟨h.1, ?_⟩
  rw [← dint_dgamma hl hs, (dint_beta hl hs).2, cpow_neg, ← mul_assoc, mul_inv_cancel₀ hn,
    one_mul, h.2]

def proofStep3917_3 : Prop :=
  ∀ l : ℝ, good l → ∀ s : ℂ, stripG l s →
    IntegrableOn (dkernel l s) (Ioi 0) volume ∧
    IntegrableOn (hankelKernel l s) (Ioi 0) volume ∧
    dint l s = (l:ℂ)^(-s) * (∫ u in Ioi (0:ℝ), hankelKernel l s u) ∧
    dint l s = (l:ℂ)^(-s) * betaIntegral s (param l-s) ∧
    dint l s = (l:ℂ)^(-s) * (Gamma s * Gamma (param l - s)) / Gamma (param l) ∧
    (l:ℂ)^s * dgamma l s = (∫ u in Ioi (0:ℝ), hankelKernel l s u)

theorem prove_proofStep3917_3 : proofStep3917_3 := by
  intro l hl s hs
  obtain ⟨hi,hb⟩ := dint_beta hl.1 hs
  obtain ⟨hi',he⟩ := scaled_integral hl.1 hs
  refine ⟨hi,hi',?_,hb,dint_dgamma hl.1 hs,he⟩
  have hn : (l:ℂ)^s ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hl.1.ne'))
  rw [← he, cpow_neg, inv_mul_cancel_left₀ hn, dint_dgamma hl.1 hs]

theorem scaled_formula {l : ℝ} (hl : 0 < l) (s : ℂ) :
    (l:ℂ)^s * dgamma l s = Gamma s * Gamma (param l - s) / Gamma (param l) := by
  have hn : (l:ℂ)^s ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hl.ne'))
  rw [dgamma, cpow_neg, ← mul_div_assoc, mul_inv_cancel_left₀ hn]

def claim_4 : Prop :=
  ∀ l : ℝ, good l → ∀ s : ℂ, regD l s →
    regD l (param l-s) ∧ dgamma l s ≠ 0 ∧
    dgamma l s = (l:ℂ)^(-s) * (Gamma s * Gamma (param l - s)) / Gamma (param l) ∧
    dgamma l s = (l:ℂ)^(-s) * betaC s (param l-s) ∧
    (l:ℂ)^s * dgamma l s = (l:ℂ)^(param l-s) * dgamma l (param l-s)

theorem prove_claim_4 : claim_4 := by
  intro l hl s hs
  refine ⟨⟨hs.2, by rw [sub_sub_cancel]; exact hs.1⟩, dgamma_ne hl.1 hs, rfl, ?_, ?_⟩
  · rw [dgamma, betaC, add_sub_cancel, div_eq_mul_inv, mul_assoc]
  · rw [scaled_formula hl.1, scaled_formula hl.1, sub_sub_cancel, mul_comm]

theorem gamma_analytic {s : ℂ} (hs : regG s) : AnalyticAt ℂ Gamma s :=
  (Meromorphic.Gamma s).analyticAt (differentiableAt_Gamma s hs).continuousAt

theorem power_analytic {l : ℝ} (hl : 0 < l) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => (l:ℂ)^(-z)) s :=
  analyticAt_const.cpow analyticAt_id.neg (ofReal_mem_slitPlane.mpr hl)

theorem refl_analytic (a s : ℂ) : AnalyticAt ℂ (fun z => a-z) s :=
  analyticAt_const.sub analyticAt_id

theorem mer_d {l : ℝ} (hl : 0 < l) : Meromorphic (dgamma l) := by
  intro s
  have hg : MeromorphicAt (fun z => Gamma (param l-z)) s :=
    (Meromorphic.Gamma _).comp_analyticAt (refl_analytic _ _)
  exact ((power_analytic hl s).meromorphicAt.mul ((Meromorphic.Gamma s).mul hg)).div
    ((analyticAt_const (v := Gamma (param l)) (𝕜 := ℂ)).meromorphicAt)

theorem ana_d {l : ℝ} {s : ℂ} (hl : 0 < l) (hs : regD l s) :
    AnalyticAt ℂ (dgamma l) s := by
  have hg : AnalyticAt ℂ (fun z => Gamma (param l-z)) s :=
    (gamma_analytic hs.2).comp (refl_analytic _ _)
  exact ((power_analytic hl s).mul ((gamma_analytic hs.1).mul hg)).div
    (analyticAt_const (v := Gamma (param l))) (par_gamma_ne hl)

def simpleAt (F : ℂ → ℂ) (p r : ℂ) : Prop :=
  meromorphicOrderAt F p = ((-1:ℤ) : WithTop ℤ) ∧ r ≠ 0 ∧
    Tendsto (fun z => (z-p)*F z) (𝓝[≠] p) (𝓝 r)

theorem make_simple {F : ℂ → ℂ} {p r : ℂ} (hF : MeromorphicAt F p) (hr : r ≠ 0)
    (h : Tendsto (fun z => (z-p)*F z) (𝓝[≠] p) (𝓝 r)) : simpleAt F p r := by
  refine ⟨?_,hr,h⟩
  have hg : MeromorphicAt (fun z => z-p) p :=
    (analyticAt_id.sub analyticAt_const).meromorphicAt
  have he := (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hg.mul hF)).mp ⟨r,hr,h⟩
  rw [meromorphicOrderAt_mul hg hF, meromorphicOrderAt_id_sub_const] at he
  apply WithTop.add_left_cancel (by simp : (1:WithTop ℤ) ≠ ⊤)
  rw [he]
  exact (show (1:WithTop ℤ) + ((-1:ℤ) : WithTop ℤ) = 0 by
    exact_mod_cast (show (1:ℤ) + -1 = 0 by norm_num)).symm

theorem avoid_pole {F : ℂ → ℂ} {p r : ℂ} (h : simpleAt F p r) :
    ¬ AnalyticAt ℂ F p := by
  intro ha
  have ht : Tendsto (fun z => (z-p)*F z) (𝓝[≠] p) (𝓝 ((p-p)*F p)) :=
    ((continuousAt_id.sub continuousAt_const).mul ha.continuousAt).continuousWithinAt
  exact h.2.1 (by simpa using tendsto_nhds_unique h.2.2 ht)

theorem map_puncture {g : ℂ → ℂ} {a b : ℂ} (hc : ContinuousAt g a)
    (hi : Function.Injective g) (hab : g a = b) : Tendsto g (𝓝[≠] a) (𝓝[≠] b) := by
  subst b
  refine tendsto_nhdsWithin_iff.mpr ⟨hc.continuousWithinAt, ?_⟩
  filter_upwards [eventually_mem_nhdsWithin] with z hz
  exact hi.ne hz

theorem gamma_pole_limit (k : ℕ) :
    Tendsto (fun z => (z - (-(k:ℂ))) * Gamma z) (𝓝[≠] (-(k:ℂ)))
      (𝓝 ((-1:ℂ)^k / k.factorial)) := by
  induction k with
  | zero => simpa using tendsto_self_mul_Gamma_nhds_zero
  | succ k ih =>
    let p := -((k+1:ℕ):ℂ)
    have hp : p ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
    have hm : Tendsto (fun z : ℂ => z+1) (𝓝[≠] p) (𝓝[≠] (-(k:ℂ))) :=
      map_puncture (by fun_prop) (fun _ _ h => add_right_cancel h) (by simp [p])
    have hz : Tendsto (fun z : ℂ => z) (𝓝[≠] p) (𝓝 p) := nhdsWithin_le_nhds
    have he : ((-1:ℂ)^k / k.factorial) / p = (-1:ℂ)^(k+1) / (k+1).factorial := by
      rw [Nat.factorial_succ,pow_succ]
      unfold p
      rw [div_neg, div_div, Nat.cast_mul, mul_neg_one, neg_div, mul_comm (k.factorial:ℂ)]
    rw [← he]
    apply ((ih.comp hm).div hz hp).congr'
    filter_upwards [(continuousAt_id.eventually_ne hp).filter_mono
      (nhdsWithin_le_nhds (s := {p}ᶜ))] with z h
    change z ≠ 0 at h
    change ((z+1 - -↑k) * Gamma (z+1)) / z = (z - -↑(k+1)) * Gamma z
    rw [Gamma_add_one _ h]
    push_cast
    field_simp
    ring

noncomputable def leftRes (l : ℝ) (k : ℕ) : ℂ :=
  (-1:ℂ)^k * (l:ℂ)^k * Gamma (param l+k) / ((k.factorial:ℂ) * Gamma (param l))
noncomputable def rightRes (l : ℝ) (k : ℕ) : ℂ :=
  (-1:ℂ)^((k:ℤ)-1) * (l:ℂ)^(-(k:ℂ)-param l) * Gamma (param l+k) /
    ((k.factorial:ℂ) * Gamma (param l))

theorem gamma_shift {l : ℝ} (hl : 0 < l) (k : ℕ) : regG (param l + k) := by
  apply re_reg
  rw [add_re, natCast_re]
  exact add_pos_of_pos_of_nonneg (par_pos hl) (Nat.cast_nonneg _)

theorem left_pole {l : ℝ} (hl : 0 < l) (k : ℕ) :
    simpleAt (dgamma l) (-(k:ℂ)) (leftRes l k) := by
  apply make_simple (mer_d hl _)
  · have h1 := reg_gamma (gamma_shift hl k)
    have h2 := par_gamma_ne hl
    have h3 : (l:ℂ) ≠ 0 := ofReal_ne_zero.mpr hl.ne'
    unfold leftRes
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by simp) (pow_ne_zero _ h3)) h1)
      (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero k) h2)
  have hp : Tendsto (fun z : ℂ => (l:ℂ)^(-z)) (𝓝[≠] (-(k:ℂ))) (𝓝 ((l:ℂ)^k)) := by
    simpa only [neg_neg, cpow_natCast] using
      (power_analytic hl (-(k:ℂ))).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := {-(k:ℂ)}ᶜ))
  have hG : Tendsto (fun z : ℂ => Gamma (param l-z)) (𝓝[≠] (-(k:ℂ)))
      (𝓝 (Gamma (param l+k))) := by
    have hh : Tendsto (fun z => param l-z) (𝓝[≠] (-(k:ℂ))) (𝓝 (param l + k)) := by
      rw [← sub_neg_eq_add]
      exact (refl_analytic _ _).continuousAt.continuousWithinAt
    exact (gamma_analytic (gamma_shift hl k)).continuousAt.tendsto.comp hh
  have ht := (hp.mul ((gamma_pole_limit k).mul hG)).div_const (Gamma (param l))
  have he : leftRes l k =
      (l:ℂ)^k * ((-1:ℂ)^k/k.factorial * Gamma (param l+k)) / Gamma (param l) := by
    rw [leftRes, div_eq_mul_inv, mul_inv]
    simp only [div_eq_mul_inv]
    ring
  rw [he]
  exact ht.congr (fun z => by dsimp [dgamma]; ring)

theorem right_pole {l : ℝ} (hl : 0 < l) (k : ℕ) :
    simpleAt (dgamma l) (param l+k) (rightRes l k) := by
  apply make_simple (mer_d hl _)
  · have hn : (l:ℂ)^(-(k:ℂ)-param l) ≠ 0 :=
      cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hl.ne'))
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (by simp)) hn)
      (reg_gamma (gamma_shift hl k))) (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero k)
        (par_gamma_ne hl))
  let p := param l+(k:ℂ)
  have hp : Tendsto (fun z : ℂ => (l:ℂ)^(-z)) (𝓝[≠] p) (𝓝 ((l:ℂ)^(-p))) :=
    (power_analytic hl p).continuousAt.continuousWithinAt
  have hG : Tendsto Gamma (𝓝[≠] p) (𝓝 (Gamma p)) :=
    (gamma_analytic (gamma_shift hl k)).continuousAt.continuousWithinAt
  have hm : Tendsto (fun z : ℂ => param l-z) (𝓝[≠] p) (𝓝[≠] (-(k:ℂ))) :=
    map_puncture (refl_analytic _ _).continuousAt (fun _ _ h => sub_right_injective h)
      (by unfold p; ring)
  have hr := ((gamma_pole_limit k).comp hm).neg
  have ht := (hp.mul (hG.mul hr)).div_const (Gamma (param l))
  have he : rightRes l k =
      (l:ℂ)^(-p) * (Gamma p * -((-1:ℂ)^k/k.factorial)) / Gamma (param l) := by
    rw [rightRes, zpow_sub₀ (by norm_num : (-1:ℂ) ≠ 0), zpow_one, zpow_natCast,
      div_neg, div_one, show -(k:ℂ)-param l = -p by unfold p; ring]
    change _ * _ * Gamma p / _ = _
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [he]
  exact ht.congr (fun z => by dsimp [Function.comp_def, dgamma,p]; ring)

theorem d_analytic_iff {l : ℝ} (hl : 0 < l) (s : ℂ) :
    AnalyticAt ℂ (dgamma l) s ↔ regD l s := by
  refine ⟨fun ha => ?_, ana_d hl⟩
  rw [regD_iff]
  constructor
  · intro n h
    exact avoid_pole (left_pole hl n) (h ▸ ha)
  · intro n h
    exact avoid_pole (right_pole hl n) (h ▸ ha)

def claim_5 : Prop :=
  ∀ l : ℝ, good l →
    (∀ s : ℂ, stripG l s → dint l s = dgamma l s) ∧ Meromorphic (dgamma l) ∧
    (∀ s : ℂ, AnalyticAt ℂ (dgamma l) s ↔
      (∀ k : ℕ, s ≠ -(k:ℂ)) ∧ ∀ k : ℕ, s ≠ param l + k) ∧
    ∀ k : ℕ, simpleAt (dgamma l) (-(k:ℂ)) (leftRes l k) ∧
      simpleAt (dgamma l) (param l+k) (rightRes l k)

theorem prove_claim_5 : claim_5 := by
  intro l hl
  exact ⟨fun s => dint_dgamma hl.1, mer_d hl.1,
    fun s => (d_analytic_iff hl.1 s).trans (regD_iff l s),
    fun k => ⟨left_pole hl.1 k,right_pole hl.1 k⟩⟩

def diffDomain (l : ℝ) (s : ℂ) : Prop := regD l s ∧ s ≠ param l - 1

theorem subsucc_ne {l : ℝ} {s : ℂ} (hs : s ≠ param l - 1) :
    param l - s - 1 ≠ 0 := by
  intro h
  apply hs
  linear_combination -h

theorem d_shift_reg {l : ℝ} {s : ℂ} (h : diffDomain l s) : regD l (s+1) := by
  rw [regD_iff]
  constructor
  · intro k e
    apply h.1.1 (k+1)
    push_cast
    linear_combination e
  · rintro (_|k) e
    · apply h.2
      push_cast at e
      linear_combination e
    apply ((regD_iff l s).mp h.1).2 k
    push_cast at e
    linear_combination e

theorem diff_denom {l : ℝ} (hl : 0 < l) (s : ℂ) :
    1 - (l:ℂ)*(s+1) = (l:ℂ)*(param l - s - 1) := by
  have h := ofReal_ne_zero.mpr hl.ne'
  unfold param
  field_simp
  ring

theorem d_diff {l : ℝ} (hl : 0 < l) {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ param l - 1) :
    dgamma l (s+1) = s / (1-(l:ℂ)*(s+1)) * dgamma l s := by
  have hne := ofReal_ne_zero.mpr hl.ne'
  have h := subsucc_ne h1
  have hp : Gamma (param l - s) = (param l - s - 1) * Gamma (param l - s - 1) := by
    simpa using Gamma_add_one (param l-s-1) h
  rw [dgamma, dgamma, diff_denom hl, Gamma_add_one s h0, hp, ← sub_sub, neg_add,
    show -s + -(1:ℂ) = -s-1 by ring, cpow_sub _ _ hne, cpow_one]
  field_simp

def claim_6 : Prop :=
  ∀ l : ℝ, good l → ∀ s : ℂ, diffDomain l s →
    regD l (s+1) ∧ 1 - (l:ℂ)*(s+1) ≠ 0 ∧
    dgamma l (s+1) = s / ((l:ℂ)*(param l-s-1)) * (l:ℂ)^(-s) *
      (Gamma s * Gamma (param l-s) / Gamma (param l)) ∧
    dgamma l (s+1) = s / (1-(l:ℂ)*(s+1)) * dgamma l s

theorem prove_claim_6 : claim_6 := by
  intro l hl s hs
  have h := d_diff hl.1 (reg_ne hs.1.1) hs.2
  refine ⟨d_shift_reg hs, ?_, ?_, h⟩
  · rw [diff_denom hl.1]
    exact mul_ne_zero (ofReal_ne_zero.mpr hl.1.ne') (subsucc_ne hs.2)
  rw [h,diff_denom hl.1,dgamma]
  ring

noncomputable def middleLine (l : ℝ) (s : ℂ) : ℂ :=
  (s * (l:ℂ)^(-s)) / ((l:ℂ)*(param l - s - 1)) *
    (Gamma s * (param l - s - 1) * Gamma (param l - s) / Gamma (param l))

theorem extra_factor {l : ℝ} (hl : 0 < l) {s : ℂ} (hs : diffDomain l s) :
    middleLine l s = (param l - s - 1) * dgamma l (s+1) := by
  rw [middleLine, d_diff hl (reg_ne hs.1.1) hs.2, diff_denom hl, dgamma]
  ring

def claim_7 : Prop :=
  ∀ l : ℝ, good l → ∀ s : ℂ, diffDomain l s →
    dgamma l (s+1) = middleLine l s

theorem refute_claim_7 : ¬ claim_7 := by
  intro h
  have hg : good (1/4) := by norm_num [good]
  have hp : param (1/4) = 4 := by norm_num [param]
  have hs : diffDomain (1/4) 1 := by
    refine ⟨strip_reg ?_,?_⟩
    · norm_num [stripG]
    rw [hp]; norm_num
  have e := h _ hg _ hs
  rw [extra_factor hg.1 hs] at e
  have hne := dgamma_ne hg.1 (d_shift_reg hs)
  apply hne
  rw [hp] at e
  linear_combination -e

noncomputable def oneFall (l : ℝ) (n : ℕ) : ℂ :=
  ∏ i ∈ Finset.range n, (1 - (i:ℂ)*l)

theorem d_one {l : ℝ} (hl : good l) : dgamma l 1 = 1/(1-(l:ℂ)) := by
  have hp : 0 < (param l - 1).re := by
    rw [sub_re, p_re, one_re]
    exact sub_pos.mpr (one_lt_inv₀ hl.1 |>.mpr hl.2)
  have h1 := reg_ne (re_reg hp)
  have h2 := Gamma_ne_zero_of_re_pos hp
  have h3 : Gamma (param l) = (param l-1)*Gamma (param l-1) := by
    simpa using Gamma_add_one (param l-1) h1
  have hn := ofReal_ne_zero.mpr hl.1.ne'
  have hden : 1-(l:ℂ) = (l:ℂ)*(param l-1) := by
    rw [mul_sub, param, mul_inv_cancel₀ hn, mul_one]
  rw [dgamma, Gamma_one, cpow_neg, cpow_one, h3, hden]
  field_simp

theorem fall_ne_iff {l : ℝ} (hl : 0 < l) {k : ℕ} (hk : 0 < k) :
    oneFall l (k+1) ≠ 0 ↔ regD l k := by
  have hp := ofReal_ne_zero.mpr hl.ne'
  have ha := par_pos hl
  have h0 : regG k := re_reg (by rw [natCast_re]; exact_mod_cast hk)
  unfold regG at h0
  rw [oneFall, Finset.prod_ne_zero_iff, regD_iff, and_iff_right h0]
  constructor
  · intro h i hi
    have hi' := congrArg re hi
    rw [add_re, natCast_re, natCast_re] at hi'
    have hik : i ≤ k := by exact_mod_cast (show (i:ℝ) ≤ k by linarith)
    apply h (k-i) (Finset.mem_range.mpr (by omega))
    rw [Nat.cast_sub hik, hi, add_sub_cancel_right, param, inv_mul_cancel₀ hp, sub_self]
  intro h i hi he
  have hik := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hx : (i:ℂ) = param l := by
    rw [param, ← one_div, eq_div_iff hp]
    exact (sub_eq_zero.mp he).symm
  apply h (k-i)
  rw [Nat.cast_sub hik, hx]
  ring

theorem d_nat {l : ℝ} (hl : good l) {k : ℕ} (hk : 0 < k) (hr : regD l k) :
    dgamma l k = Gamma k / oneFall l (k+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst k
      simp [d_one hl, oneFall, Gamma_one, Finset.prod_range_succ]
    have hkp := Nat.pos_of_ne_zero hk0
    have hprev : regD l k := by
      refine ⟨re_reg (by rw [natCast_re]; exact_mod_cast hkp), fun i hi => ?_⟩
      apply hr.2 (i+1)
      push_cast
      linear_combination hi
    have hh : (k:ℂ) ≠ param l - 1 := by
      intro h
      apply hr.2 0
      push_cast
      linear_combination -h
    have h0 : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
    rw [Nat.cast_succ, d_diff hl.1 h0 hh, ih hkp hprev, Gamma_add_one _ h0,
      oneFall, oneFall, Finset.prod_range_succ _ (k+1), Nat.cast_succ]
    rw [mul_comm ((k:ℂ)+1)]
    simp only [div_eq_mul_inv, mul_inv]
    ring

theorem before_pole {l : ℝ} {k : ℕ} (hk : 0 < k) (hl : 0 < l) (hlt : l < (k:ℝ)⁻¹) :
    stripG l k := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  exact ⟨by rw [natCast_re]; exact hp, by
    rw [natCast_re]; exact (lt_inv_comm₀ hp hl).mpr hlt⟩

def claim_8 : Prop :=
  ∀ l : ℝ, good l →
    dgamma l 1 = 1 / ((l:ℂ)*(param l - 1)) ∧ dgamma l 1 = 1 / (1-(l:ℂ)) ∧
    ∀ k : ℕ, 0 < k → l < (k:ℝ)⁻¹ →
      oneFall l (k+1) ≠ 0 ∧
      dint l k = ((k-1).factorial : ℂ) /
        (∏ i ∈ Finset.range k, (1-((i:ℂ)+1)*l))

theorem prove_claim_8 : claim_8 := by
  intro l hl
  refine ⟨?_, d_one hl, ?_⟩
  · rw [d_one hl, mul_sub, param, mul_inv_cancel₀ (ofReal_ne_zero.mpr hl.1.ne'), mul_one]
  intro k hk hlt
  have hs := before_pole hk hl.1 hlt
  have hr := strip_reg hs
  refine ⟨(fall_ne_iff hl.1 hk).mpr hr, ?_⟩
  rw [dint_dgamma hl.1 hs, d_nat hl hk hr, prove_claim_1.2.2 k hk,
    oneFall, Finset.prod_range_succ']
  simp

def finiteNaturalD : Prop :=
  ∀ l : ℝ, good l → ∀ k : ℕ, 0 < k → ∃ w : ℂ,
    Tendsto (dgamma l) (𝓝[≠] (k:ℂ)) (𝓝 w) ∧ oneFall l (k+1) * w = Gamma k

theorem refute_finiteNaturalD : ¬ finiteNaturalD := by
  intro h
  obtain ⟨w,_,e⟩ := h (1/2) (by norm_num [good]) 2 (by decide)
  have hf : oneFall (1/2) (2+1) = 0 := by
    rw [oneFall, Finset.prod_range_succ]
    norm_num
  rw [hf,zero_mul] at e
  exact (Gamma_ne_zero_of_re_pos (by norm_num : 0 < ((2:ℕ):ℂ).re)) e.symm

lemma ordinary_nat_iff {l : ℝ} (hl : good l) {k : ℕ} (hk : 0 < k) :
    (∃ w : ℂ, Tendsto (dgamma l) (𝓝[≠] (k:ℂ)) (𝓝 w) ∧
      oneFall l (k+1) * w = Gamma k) ↔
    regD l k ∧ dgamma l k = Gamma k / oneFall l (k+1) := by
  constructor
  · rintro ⟨w,hw,e⟩
    have ne : oneFall l (k+1) ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at e
      exact Gamma_ne_zero_of_re_pos (by rw [natCast_re]; exact_mod_cast hk) e.symm
    have hr := (fall_ne_iff hl.1 hk).mp ne
    have hv : Tendsto (dgamma l) (𝓝[≠] (k:ℂ)) (𝓝 (dgamma l k)) :=
      (ana_d hl.1 hr).continuousAt.continuousWithinAt
    refine ⟨hr,(eq_div_iff ne).mpr ?_⟩
    rw [tendsto_nhds_unique hv hw, mul_comm, e]
  · rintro ⟨hr,e⟩
    exact ⟨dgamma l k,(ana_d hl.1 hr).continuousAt.continuousWithinAt,
      (mul_comm _ _).trans ((eq_div_iff ((fall_ne_iff hl.1 hk).mpr hr)).mp e)⟩

def naturalPoleCases : Prop :=
  ∀ l : ℝ, good l → ∀ k : ℕ, 0 < k →
    (oneFall l (k+1) ≠ 0 ↔ regD l k) ∧
    (regD l k → dgamma l k = Gamma k / oneFall l (k+1)) ∧
    (¬ regD l k → oneFall l (k+1) = 0 ∧ ∃ j : ℕ, (k:ℂ) = param l+j ∧
      simpleAt (dgamma l) k (rightRes l j))

theorem prove_naturalPoleCases : naturalPoleCases := by
  intro l hl k hk
  refine ⟨fall_ne_iff hl.1 hk,d_nat hl hk,fun hr => ⟨?_,?_⟩⟩
  · exact not_not.mp (fun h => hr ((fall_ne_iff hl.1 hk).mp h))
  have h0 : regG k := re_reg (by rw [natCast_re]; exact_mod_cast hk)
  unfold regG at h0
  rw [regD_iff, and_iff_right h0] at hr
  push Not at hr
  obtain ⟨j,hj⟩ := hr
  exact ⟨j,hj, hj.symm ▸ right_pole hl.1 j⟩

noncomputable def descent (s : ℂ) (j : ℕ) := ∏ i ∈ Finset.range j, (s - (i:ℂ))

theorem gamma_descent {s : ℂ} {j : ℕ} (hs : (j:ℝ) < s.re + 1) :
    Gamma (s+1) = descent s j * Gamma (s-j+1) := by
  induction j with
  | zero => simp [descent]
  | succ j ih =>
    have hp : 0 < (s-j).re := by
      rw [sub_re, natCast_re]
      push_cast at hs
      linarith
    have hne := reg_ne (re_reg hp)
    rw [ih (by rw [sub_re, natCast_re] at hp; linarith), Gamma_add_one _ hne,
      descent, descent, Finset.prod_range_succ, Nat.cast_succ, show s-((j:ℂ)+1)+1 = s-j by ring,
      mul_assoc]

theorem pos_int_diff {l : ℝ} (hl : good l) {k : ℕ} (hr : regD l ((k:ℂ)+1))
    (j : ℕ) (hj : j ≤ k) :
    regD l (((k-j:ℕ):ℂ)+1) ∧
    (∏ i ∈ Finset.range j, (1-(((k-j:ℕ):ℂ)+2+i)*l)) ≠ 0 ∧
    dgamma l ((k:ℂ)+1) = descent k j /
      (∏ i ∈ Finset.range j, (1-(((k-j:ℕ):ℂ)+2+i)*l)) * dgamma l (((k-j:ℕ):ℂ)+1) := by
  have he : oneFall l (k+1+1) = oneFall l (k-j+1+1) *
      ∏ i ∈ Finset.range j, (1-(((k-j:ℕ):ℂ)+2+i)*l) := by
    rw [oneFall,oneFall,show k+1+1 = (k-j+1+1)+j by omega, Finset.prod_range_add]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    push_cast
    ring
  have hn := (fall_ne_iff hl.1 (k := k+1) (by omega)).mpr (by simpa using hr)
  rw [he] at hn
  obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hn
  have hprev := (fall_ne_iff hl.1 (k := k-j+1) (by omega)).mp h1
  refine ⟨by simpa using hprev,h2,?_⟩
  have hΓ := gamma_descent (s := (k:ℂ)) (j := j) (by rw [natCast_re]; linarith [(Nat.cast_le (α := ℝ)).mpr hj])
  rw [← Nat.cast_succ, ← Nat.cast_succ (k-j), d_nat hl (Nat.succ_pos _) (by simpa using hr),
    d_nat hl (Nat.succ_pos _) hprev, he, Nat.cast_succ, hΓ, Nat.cast_succ, Nat.cast_sub hj]
  simp only [div_eq_mul_inv, mul_inv]
  ring

def meromorphicQuotientD (F : ℂ → ℂ) (z a b : ℂ) : Prop :=
  if b = 0 then a ≠ 0 ∧ ∃ r : ℂ, simpleAt F z r
  else AnalyticAt ℂ F z ∧ F z = a / b

def proofStep3917_9 : Prop :=
  ∀ l : ℝ, good l → ∀ k : ℕ, 0 < k →
    meromorphicQuotientD (dgamma l) (k:ℂ) (Gamma k) (oneFall l (k+1))

theorem prove_proofStep3917_9 : proofStep3917_9 := by
  intro l hl k hk
  obtain ⟨hreg,hv,hp⟩ := prove_naturalPoleCases l hl k hk
  unfold meromorphicQuotientD
  split
  · rename_i h
    have bad : ¬ regD l k := fun hr => hreg.mpr hr h
    obtain ⟨_,j,_,hj⟩ := hp bad
    exact ⟨Gamma_ne_zero_of_re_pos (by rw [natCast_re]; exact_mod_cast hk),_,hj⟩
  · rename_i h
    exact ⟨ana_d hl.1 (hreg.mp h),hv (hreg.mp h)⟩

def claim_10 : Prop :=
  ∀ l : ℝ, good l → ∀ k : ℕ, 0 < k → diffDomain l (k:ℂ) →
    (∀ j : ℕ, j ≤ k →
      regD l (((k-j:ℕ):ℂ)+1) ∧
      (∏ i ∈ Finset.range j, (1-(((k-j:ℕ):ℂ)+2+i)*l)) ≠ 0 ∧
      dgamma l ((k:ℂ)+1) = descent k j /
        (∏ i ∈ Finset.range j, (1-(((k-j:ℕ):ℂ)+2+i)*l)) * dgamma l (((k-j:ℕ):ℂ)+1)) ∧
    dgamma l ((k:ℂ)+1) = (k.factorial:ℂ) /
      (∏ i ∈ Finset.range k, (1-((i:ℂ)+2)*l)) * dgamma l 1

theorem prove_claim_10 : claim_10 := by
  intro l hl k hk hd
  have hr := d_shift_reg hd
  refine ⟨pos_int_diff hl hr,?_⟩
  have hΓ := gamma_descent (s := (k:ℂ)) (j := k) (by simp)
  simp only [sub_self, zero_add, Gamma_one, mul_one, Gamma_nat_eq_factorial] at hΓ
  simpa only [Nat.sub_self, Nat.cast_zero, zero_add, add_comm (2:ℂ), ← hΓ] using
    (pos_int_diff hl hr k le_rfl).2.2

theorem base_descent {l : ℝ} (hl : 0 < l) {m : ℕ} (hm : (m:ℝ) < l⁻¹) :
    Gamma (param l) = oneFall l (m+1) / (l:ℂ)^m * Gamma (param l-m) := by
  have hp := ofReal_ne_zero.mpr hl.ne'
  induction m with
  | zero => simp [oneFall]
  | succ m ih =>
    have hpos : 0 < (param l-↑(m+1:ℕ)).re := by rw [sub_re, p_re, natCast_re]; linarith
    have hh := Gamma_add_one _ (reg_ne (re_reg hpos))
    rw [show param l - ↑(m+1:ℕ) + 1 = param l-m by push_cast;ring] at hh
    rw [ih (by push_cast at hm; linarith), hh, oneFall, oneFall, Finset.prod_range_succ _ (m+1),
       pow_succ]
    have hF : 1 - (↑(m+1:ℕ):ℂ)*l = (l:ℂ)*(param l - ↑(m+1:ℕ)) := by
      rw [mul_sub, param, mul_inv_cancel₀ hp, mul_comm]
    rw [hF]
    generalize (∏ i ∈ Finset.range (m+1), (1-(i:ℂ)*l)) = C
    field_simp

noncomputable def gRem (l : ℝ) (m : ℕ) := 1 - (m:ℝ)*l

theorem gRem_pos {l : ℝ} {m : ℕ} (hl : 0 < l) (hm : (m:ℝ) < l⁻¹) :
    0 < gRem l m := by
  rw [gRem, sub_pos]
  simpa using (lt_div_iff₀ hl).mp (show (m:ℝ) < 1/l by simpa using hm)

theorem param_change {l : ℝ} (hl : 0 < l) (m : ℕ) :
    param (l / gRem l m) = param l-m := by
  rw [param, param, ofReal_div, inv_div, gRem, ofReal_sub, ofReal_one, ofReal_mul, ofReal_natCast]
  have hx := ofReal_ne_zero.mpr hl.ne'
  field_simp

theorem scaled_shift {l : ℝ} {m : ℕ} {z : ℂ} (hl : 0 < l) (hm : (m:ℝ) < l⁻¹)
    (hz : 0 < z.re) :
    dgamma l (z+m) =
      descent (z+m-1) m / (oneFall l (m+1) * (gRem l m:ℂ)^z) *
        dgamma (l/gRem l m) z := by
  have hr := gRem_pos hl hm
  have hlc := ofReal_ne_zero.mpr hl.ne'
  have hrc := ofReal_ne_zero.mpr hr.ne'
  have hpc : (gRem l m:ℂ)^z ≠ 0 := cpow_ne_zero_iff.mpr (.inl hrc)
  have hf : oneFall l (m+1) ≠ 0 := by
    by_cases h : m = 0
    · simp [oneFall,h]
    exact (fall_ne_iff hl (Nat.pos_of_ne_zero h)).mpr
      (strip_reg ⟨by rw [natCast_re]; positivity, by rw [natCast_re]; exact hm⟩)
  have hG : Gamma (param l - m) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by rw [sub_re,p_re,natCast_re]; exact sub_pos.mpr hm)
  have hc : Gamma (z+m) = descent (z+m-1) m * Gamma z := by
    have hh := gamma_descent (s := z+↑m-1) (j := m) (by
      simp only [sub_re, add_re, natCast_re, one_re]; linarith)
    rw [sub_add_cancel, show z+↑m-1-↑m+1=z by ring] at hh
    exact hh
  have hsin : (l:ℂ)^z ≠ 0 := cpow_ne_zero_iff.mpr (.inl hlc)
  rw [dgamma,dgamma,param_change hl, ← sub_sub, sub_right_comm (param l) z,
    base_descent hl hm, hc, ofReal_div, cpow_neg, cpow_add _ _ hlc, cpow_natCast,
    cpow_neg, div_cpow_ofReal_nonneg hl.le hr.le]
  field_simp

theorem param_iteration {l : ℝ} {s : ℂ} {k : ℕ} (hl : 0 < l)
    (h1 : (k:ℝ) < s.re) (h2 : s.re < (1-l)/l) :
    stripG l (s+1) ∧ stripG (l/gRem l (k+1)) (s-k) ∧
    oneFall l (k+1) ≠ 0 ∧ 0 < gRem l (k+1) ∧
    dint l (s+1) = descent s (k+1) / (oneFall l (k+1) * (gRem l (k+1):ℂ)^(s-k+1)) *
      dint (l/gRem l (k+1)) (s-k) := by
  rw [sub_div, one_div, div_self hl.ne'] at h2
  have hm : ((k+1:ℕ):ℝ) < l⁻¹ := by push_cast; linarith
  have hr := gRem_pos hl hm
  have hq := div_pos hl hr
  have hs : stripG l (s+1) := by
    rw [stripG, add_re, one_re]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
  have ht : stripG (l/gRem l (k+1)) (s-k) := by
    have hb := congrArg re (param_change hl (k+1))
    rw [p_re, sub_re, p_re, natCast_re] at hb
    rw [stripG, sub_re, natCast_re, hb]
    push_cast
    constructor <;> linarith
  refine ⟨hs,ht,?_,hr,?_⟩
  · by_cases hk : k = 0
    · simp [oneFall,hk]
    apply (fall_ne_iff hl (Nat.pos_of_ne_zero hk)).mpr
    exact strip_reg ⟨by rw [natCast_re]; positivity, by rw [natCast_re];linarith⟩
  have e := scaled_shift (z := s-k) hl hm ht.1
  rw [show s-↑k+↑(k+1:ℕ) = s+1 by push_cast;ring, add_sub_cancel_right, oneFall,
    Finset.prod_range_succ _ (k+1),
    show 1-(↑(k+1:ℕ):ℂ)*l = (gRem l (k+1):ℂ) by simp [gRem]] at e
  rw [dint_dgamma hl hs, dint_dgamma hq ht, e, oneFall,
    cpow_add _ _ (ofReal_ne_zero.mpr hr.ne'), cpow_one]
  simp only [div_eq_mul_inv, mul_inv]
  ring

def claim_11 : Prop :=
  ∀ l : ℝ, good l → ∀ s : ℂ, 0 < s.re → s.re < (1-l)/l →
    IntegrableOn (dkernel l (s+1)) (Ioi 0) volume ∧
    IntegrableOn (dkernel (l/(1-l)) s) (Ioi 0) volume ∧
    dint l (s+1) = s / (1-(l:ℂ))^(s+1) * dint (l/(1-l)) s

theorem prove_claim_11 : claim_11 := by
  intro l hl s hs ht
  obtain ⟨h1,h2,_,hr,he⟩ := param_iteration (k := 0) hl.1 (by simpa) ht
  simpa [gRem,oneFall,descent] using
    And.intro (dint_beta hl.1 h1).1 (And.intro (dint_beta (div_pos hl.1 hr) h2).1 he)

def claim_12 : Prop :=
  ∀ k : ℕ, ∀ l : ℝ, 0 < l → l < 1/((k:ℝ)+1) → ∀ s : ℂ, (k:ℝ) < s.re →
    s.re < (1-l)/l →
    IntegrableOn (dkernel l (s+1)) (Ioi 0) volume ∧
    IntegrableOn (dkernel (l/gRem l (k+1)) (s-k)) (Ioi 0) volume ∧
    oneFall l (k+1) ≠ 0 ∧ 0 < gRem l (k+1) ∧
    dint l (s+1) = descent s (k+1) / (oneFall l (k+1) * (gRem l (k+1):ℂ)^(s-k+1)) *
      dint (l/gRem l (k+1)) (s-k)

theorem prove_claim_12 : claim_12 := by
  intro k l hl hu s hs ht
  obtain ⟨h1,h2,h3,hr,he⟩ := param_iteration hl hs ht
  exact ⟨(dint_beta hl h1).1,(dint_beta (div_pos hl hr) h2).1,h3,hr,he⟩

noncomputable def prodOne (f : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∏ i ∈ Finset.range m, f (i+1)

noncomputable def linG (z : ℂ) (n : ℕ) : ℂ := 1+z/n
noncomputable def euTerm (z : ℂ) (n : ℕ) : ℂ :=
  (1+1/(n:ℂ))^z * (linG z n)⁻¹

noncomputable def facSeq (z : ℂ) (n : ℕ) : ℂ :=
  (n:ℂ)^z * ((n-1).factorial:ℂ) / ∏ j ∈ Finset.range n, (z+(j:ℂ))

theorem linG_ne {z : ℂ} (hz : regG z) {n : ℕ} (hn : 0 < n) : linG z n ≠ 0 := by
  intro h
  have h0 : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [linG, ← div_self h0, ← add_div, div_eq_zero_iff] at h
  exact hz n (eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h.resolve_right h0))

theorem gamma_fac_limit {z : ℂ} (hz : regG z) :
    Tendsto (facSeq z) atTop (𝓝 (Gamma z)) := by
  have ht : Tendsto (fun n : ℕ => 1+z/n) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℂ)).const_mul z |>.const_add 1
  apply Tendsto.congr' _ (show Tendsto (fun n => GammaSeq z n * (1+z/n)) atTop
    (𝓝 (Gamma z)) by simpa using (GammaSeq_tendsto_Gamma z).mul ht)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hv : z+↑n ≠ 0 := fun h => hz n (eq_neg_of_add_eq_zero_left h)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [GammaSeq, facSeq, Finset.prod_range_succ, Nat.factorial_succ, Nat.succ_sub_one,
    Nat.cast_mul, ← div_self (show (↑(k+1:ℕ):ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)), ← add_div,
    add_comm (↑(k+1:ℕ):ℂ) z]
  generalize (∏ j ∈ Finset.range (k+1), (z+(j:ℂ))) = C
  field_simp

theorem telescope_cpow (z : ℂ) (m : ℕ) :
    prodOne (fun n => (1+1/(n:ℂ))^z) m = (↑(m+1:ℕ):ℂ)^z := by
  induction m with
  | zero => simp [prodOne]
  | succ m ih =>
    unfold prodOne at ih ⊢
    rw [Finset.prod_range_succ, ih]
    have hx : (↑(m+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hh := div_cpow_ofReal_nonneg (Nat.cast_nonneg (α := ℝ) (m+1+1))
      (Nat.cast_nonneg (m+1)) z
    simp only [ofReal_natCast] at hh
    dsimp only
    rw [show (1:ℂ)+1/↑(m+1:ℕ) = (↑(m+1+1:ℕ):ℂ)/↑(m+1:ℕ) by
      rw [Nat.cast_succ (m+1), add_div, div_self hx],
      hh, mul_div_cancel₀ _ (cpow_ne_zero_iff.mpr (.inl hx))]

theorem prod_linG (z : ℂ) (m : ℕ) :
    prodOne (linG z) m = prodOne (fun n => z+(n:ℂ)) m / (m.factorial:ℂ) := by
  rw [prodOne,prodOne,← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod,
    ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [linG, add_div, div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)), add_comm]

theorem prod_euTerm {z : ℂ} (hz : regG z) (m : ℕ) :
    prodOne (euTerm z) m = z * facSeq z (m+1) := by
  have h : prodOne (euTerm z) m =
      prodOne (fun n => (1+1/(n:ℂ))^z) m * (prodOne (linG z) m)⁻¹ := by
    simp only [prodOne, euTerm, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  rw [h,telescope_cpow,prod_linG,facSeq, Finset.prod_range_succ', Nat.cast_zero, add_zero,
    Nat.add_sub_cancel, prodOne]
  generalize (∏ j ∈ Finset.range m, (z+↑(j+1:ℕ))) = A
  have hn := reg_ne hz
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  field_simp

theorem eu_limit {z : ℂ} (hz : regG z) :
    Tendsto (prodOne (euTerm z)) atTop (𝓝 (z * Gamma z)) := by
  simp_rw [funext (prod_euTerm hz)]
  exact ((tendsto_add_atTop_iff_nat 1).mpr (gamma_fac_limit hz)).const_mul z

noncomputable def γC : ℂ := (Real.eulerMascheroniConstant:ℂ)
noncomputable def euInv (z : ℂ) (n : ℕ) : ℂ := (1+1/(n:ℂ))^(-z) * linG z n
noncomputable def wTerm (z : ℂ) (n : ℕ) : ℂ := linG z n * cexp (-z/n)

theorem euInv_zero {z : ℂ} (hz : ¬ regG z) (hn : z ≠ 0) :
    (prodOne (euInv z)) =ᶠ[atTop] (fun _ => 0) ∧ Gamma (z+1) = 0 := by
  unfold regG at hz
  push Not at hz
  obtain ⟨k,rfl⟩ := hz
  cases k with
  | zero => simp at hn
  | succ k =>
    constructor
    · filter_upwards [eventually_gt_atTop k] with m hm
      unfold prodOne
      apply Finset.prod_eq_zero (Finset.mem_range.mpr hm)
      rw [euInv,linG,neg_div,div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)),
        add_neg_cancel, mul_zero]
    · rw [Nat.cast_succ, show -((k:ℂ)+1)+1 = -(k:ℂ) by ring, Gamma_neg_nat_eq_zero]

theorem euInv_limit (z : ℂ) :
    Tendsto (prodOne (euInv z)) atTop (𝓝 (Gamma (z+1))⁻¹) := by
  by_cases hz : regG z
  · rw [Gamma_add_one z (reg_ne hz)]
    have hi := (eu_limit hz).inv₀ (mul_ne_zero (reg_ne hz) (reg_gamma hz))
    apply hi.congr'
    filter_upwards with n
    simp only [prodOne, euTerm, euInv, cpow_neg, ← Finset.prod_inv_distrib, mul_inv, inv_inv]
  by_cases h : z = 0
  · subst z
    have he : prodOne (euInv 0) = fun _ => 1 := by funext m; simp [prodOne,euInv,linG]
    simp only [he,zero_add,Gamma_one, inv_one]
    exact tendsto_const_nhds
  obtain ⟨he,he'⟩ := euInv_zero hz h
  rw [he', inv_zero]
  exact tendsto_const_nhds.congr' he.symm

theorem prod_euInv (z : ℂ) (m : ℕ) :
    prodOne (euInv z) m =
      (↑(m+1:ℕ):ℂ)^(-z) * prodOne (linG z) m := by
  rw [← telescope_cpow]
  simp only [prodOne, euInv, Finset.prod_mul_distrib]

theorem w_harmonic (z : ℂ) (m : ℕ) :
    prodOne (wTerm z) m = prodOne (linG z) m * cexp (-z*(harmonic m:ℂ)) := by
  simp only [prodOne,wTerm,Finset.prod_mul_distrib,← Complex.exp_sum]
  congr 2
  rw [harmonic, Rat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp [div_eq_mul_inv]

theorem w_euInv (z : ℂ) (m : ℕ) :
    prodOne (wTerm z) m =
      cexp (-z*((↑(harmonic m):ℂ) - (Real.log ((m:ℝ)+1):ℂ))) * prodOne (euInv z) m := by
  rw [w_harmonic,prod_euInv,cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)),
    ofReal_log (by positivity),ofReal_add,ofReal_natCast, ofReal_one, Nat.cast_succ,
    ← mul_assoc, ← Complex.exp_add, mul_comm (prodOne _ _)]
  congr 2
  ring

theorem w_limit (z : ℂ) :
    Tendsto (prodOne (wTerm z)) atTop (𝓝 (cexp (-z*γC) * (Gamma (z+1))⁻¹)) := by
  have ht := ((Complex.continuous_ofReal.tendsto _).comp Real.tendsto_harmonic_sub_log_add_one)
  apply Tendsto.congr' _ (((ht.const_mul (-z)).cexp).mul (euInv_limit z))
  filter_upwards with m
  simp only [Function.comp_apply, ofReal_sub, ofReal_ratCast, w_euInv]

theorem invG_succ (z : ℂ) : z * (Gamma (z+1))⁻¹ = (Gamma z)⁻¹ := by
  by_cases h : z = 0
  · simp [h]
  rw [Gamma_add_one z h, mul_inv, ← mul_assoc, mul_inv_cancel₀ h, one_mul]

theorem weierstrass (z : ℂ) :
    Tendsto (fun m => z * cexp (γC*z) * prodOne (wTerm z) m) atTop (𝓝 (Gamma z)⁻¹) := by
  have h := (w_limit z).const_mul (z * cexp (γC*z))
  rwa [← mul_assoc, mul_assoc z, ← Complex.exp_add, show γC*z+-z*γC = 0 by ring,
    Complex.exp_zero, mul_one, invG_succ] at h

def claim_13 : Prop :=
  ∀ z : ℂ, regG z →
    Tendsto (fun m => (1/z) * prodOne (euTerm z) m) atTop (𝓝 (Gamma z)) ∧
    Tendsto (facSeq z) atTop (𝓝 (Gamma z))

theorem prove_claim_13 : claim_13 := by
  intro z hz
  refine ⟨?_,gamma_fac_limit hz⟩
  simpa only [one_div,inv_mul_cancel_left₀ (reg_ne hz)] using (eu_limit hz).const_mul (1/z)

def claim_14 : Prop :=
  Tendsto (fun n : ℕ => (harmonic n:ℝ) - Real.log n) atTop (𝓝 Real.eulerMascheroniConstant) ∧
  ∀ z : ℂ, Tendsto (prodOne (wTerm z)) atTop (𝓝 (cexp (-z*γC) * (Gamma (z+1))⁻¹)) ∧
    Tendsto (fun m => z * cexp (γC*z) * prodOne (wTerm z) m) atTop (𝓝 (Gamma z)⁻¹)

theorem prove_claim_14 : claim_14 :=
  ⟨Real.tendsto_harmonic_sub_log, fun z => ⟨w_limit z, weierstrass z⟩⟩

theorem betaC_analytic {a b : ℂ} (ha : regG a) (hb : regG b) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => betaC p.1 p.2) (a,b) := by
  have hs : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1 + p.2) (a,b) :=
    analyticAt_fst.add analyticAt_snd
  exact (((gamma_analytic ha).comp analyticAt_fst).mul
    ((gamma_analytic hb).comp analyticAt_snd)).mul
    (AnalyticAt.comp (g := fun z => (Gamma z)⁻¹) (f := fun p : ℂ × ℂ => p.1+p.2)
      (x := (a,b)) (differentiable_one_div_Gamma.analyticAt _) hs)

theorem nat_arg_ne (i : ℕ) : 1 + 1/(↑(i+1:ℕ):ℂ) ≠ 0 := by
  exact linG_ne (z := 1) (re_reg (by simp)) (Nat.succ_pos _)

theorem buTerm (a b : ℂ) (i : ℕ) :
    euInv (a+b) (i+1)/(euInv a (i+1)*euInv b (i+1)) =
      linG (a+b) (i+1)/(linG a (i+1)*linG b (i+1)) := by
  rw [euInv, euInv, euInv, neg_add, cpow_add _ _ (nat_arg_ne i)]
  have ha : (1+1/(↑(i+1:ℕ):ℂ))^(-a) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (nat_arg_ne i))
  have hb : (1+1/(↑(i+1:ℕ):ℂ))^(-b) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (nat_arg_ne i))
  rw [mul_mul_mul_comm _ (linG a _) _ (linG b _), mul_div_mul_left _ _ (mul_ne_zero ha hb)]

theorem recip_gamma_eu (z : ℂ) :
    Tendsto (fun m => z * prodOne (euInv z) m) atTop (𝓝 (Gamma z)⁻¹) :=
  (invG_succ z) ▸ (euInv_limit z).const_mul z

theorem betaC_product {a b : ℂ} (ha : regG a) (hb : regG b) :
    Tendsto (fun m => (a+b)/(a*b) *
      prodOne (fun n => linG (a+b) n/(linG a n * linG b n)) m)
        atTop (𝓝 (betaC a b)) := by
  have h := (recip_gamma_eu (a+b)).div ((recip_gamma_eu a).mul (recip_gamma_eu b))
    (mul_ne_zero (inv_ne_zero (reg_gamma ha)) (inv_ne_zero (reg_gamma hb)))
  rw [show (Gamma (a+b))⁻¹ / ((Gamma a)⁻¹*(Gamma b)⁻¹) = betaC a b by
    simp only [betaC,div_eq_mul_inv,mul_inv,inv_inv];ring] at h
  apply h.congr'
  filter_upwards with m
  simp only [Pi.div_apply]
  rw [mul_mul_mul_comm a _ b _,mul_div_mul_comm]
  simp only [prodOne, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib, buTerm]

def claim_15 : Prop :=
  ∀ a b : ℂ, regG a → regG b →
    AnalyticAt ℂ (fun p : ℂ × ℂ => betaC p.1 p.2) (a,b) ∧
    Tendsto (fun m => (a+b)/(a*b) *
      prodOne (fun n => linG (a+b) n/(linG a n * linG b n)) m)
        atTop (𝓝 (betaC a b))

theorem prove_claim_15 : claim_15 :=
  fun _ _ ha hb => ⟨betaC_analytic ha hb, betaC_product ha hb⟩

def nonIntG (z : ℂ) : Prop := ∀ j : ℤ, z ≠ (j:ℂ)

theorem nonIntG_reg {z : ℂ} (hz : nonIntG z) : regG z ∧ regG (-z) ∧ regG (1-z) := by
  refine ⟨?_,?_,?_⟩
  · intro n
    simpa only [Int.cast_neg, Int.cast_natCast] using hz (-↑n)
  · intro n he
    apply hz n
    simpa using he
  · intro n he
    apply hz (1+↑n)
    push_cast
    linear_combination -he

theorem sin_ne_G {z : ℂ} (hz : nonIntG z) : sin ((π:ℂ)*z) ≠ 0 := by
  intro h
  obtain ⟨n,hn⟩ := Complex.sin_eq_zero_iff.mp h
  apply hz n
  rw [mul_comm (n:ℂ)] at hn
  exact mul_left_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) hn

noncomputable def sinePart (z : ℂ) (n : ℕ) := 1 - z^2/(n:ℂ)^2

theorem w_pair (z : ℂ) (n : ℕ) : wTerm z n * wTerm (-z) n = sinePart z n := by
  rw [wTerm,wTerm, mul_mul_mul_comm, ← Complex.exp_add, ← add_div, add_neg_cancel,
    zero_div, Complex.exp_zero, mul_one, linG,linG, neg_div, sinePart, ← div_pow]
  ring

theorem gamma_minus_limit {z : ℂ} (hz : nonIntG z) :
    Tendsto (fun m => (-1/z^2) * prodOne (fun n => (wTerm z n)⁻¹) m *
      prodOne (fun n => (wTerm (-z) n)⁻¹) m) atTop (𝓝 (Gamma z * Gamma (-z))) := by
  obtain ⟨ha,hb,_⟩ := nonIntG_reg hz
  have h := ((weierstrass z).mul (weierstrass (-z))).inv₀
    (mul_ne_zero (inv_ne_zero (reg_gamma ha)) (inv_ne_zero (reg_gamma hb)))
  rw [mul_inv, inv_inv, inv_inv] at h
  apply h.congr'
  filter_upwards with m
  simp only [mul_inv, prodOne, Finset.prod_inv_distrib]
  rw [mul_neg, Complex.exp_neg, inv_inv]
  generalize (∏ i ∈ Finset.range m, wTerm z (i+1)) = A
  generalize (∏ i ∈ Finset.range m, wTerm (-z) (i+1)) = B
  have hn := Complex.exp_ne_zero (γC*z)
  have ht := reg_ne ha
  field_simp

theorem sine_ratio_limit {z : ℂ} (hz : nonIntG z) :
    Tendsto (prodOne (fun n => (sinePart z n)⁻¹)) atTop (𝓝 ((π:ℂ)*z/sin ((π:ℂ)*z))) := by
  have ht := (tendsto_euler_sin_prod z).inv₀ (sin_ne_G hz)
  apply (show Tendsto (fun n => (π:ℂ)*z *
    ((π:ℂ)*z * ∏ j ∈ Finset.range n, (1 - z^2/((j:ℂ)+1)^2))⁻¹)
    atTop (𝓝 ((π:ℂ)*z/sin ((π:ℂ)*z))) from ht.const_mul ((π:ℂ)*z)).congr'
  filter_upwards with m
  have hne := mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (reg_ne (nonIntG_reg hz).1)
  simp only [prodOne,sinePart,Nat.cast_add,Nat.cast_one,Finset.prod_inv_distrib]
  rw [mul_inv, mul_inv_cancel_left₀ hne]

theorem gamma_minus {z : ℂ} (hz : nonIntG z) :
    Gamma z * Gamma (-z) = -(π:ℂ)/(z*sin ((π:ℂ)*z)) := by
  have h := (sine_ratio_limit hz).const_mul (-1/z^2)
  have ha := reg_ne (nonIntG_reg hz).1
  rw [show -1/z^2*((π:ℂ)*z/sin ((π:ℂ)*z)) = -(π:ℂ)/(z*sin ((π:ℂ)*z)) by
    field_simp] at h
  apply tendsto_nhds_unique (gamma_minus_limit hz)
  apply h.congr'
  filter_upwards with m
  simp only [prodOne, ← w_pair, mul_inv, Finset.prod_mul_distrib, mul_assoc]

def claim_16 : Prop :=
  ∀ z : ℂ, nonIntG z → sin ((π:ℂ)*z) ≠ 0 ∧
    Tendsto (fun m => (-1/z^2) * prodOne (fun n => (wTerm z n)⁻¹) m *
      prodOne (fun n => (wTerm (-z) n)⁻¹) m) atTop (𝓝 (Gamma z * Gamma (-z))) ∧
    Gamma z * Gamma (-z) = -(π:ℂ)/(z*sin ((π:ℂ)*z)) ∧
    Gamma z * Gamma (1-z) = Gamma z * (-z * Gamma (-z)) ∧
    Gamma z * Gamma (1-z) = (π:ℂ)/sin ((π:ℂ)*z)

theorem prove_claim_16 : claim_16 := by
  intro z hz
  refine ⟨sin_ne_G hz, gamma_minus_limit hz, gamma_minus hz, ?_, ?_⟩
  · rw [sub_eq_neg_add, Gamma_add_one _ (reg_ne (nonIntG_reg hz).2.1)]
  rw [sub_eq_neg_add, Gamma_add_one _ (reg_ne (nonIntG_reg hz).2.1), mul_left_comm,
    gamma_minus hz]
  have hn := reg_ne (nonIntG_reg hz).1
  field_simp

noncomputable def expDeg (l t : ℝ) := (1+l*t)^l⁻¹
noncomputable def logDeg (l t : ℝ) := (t^l-1)/l

theorem exp_limit_complex (x t : ℂ) :
    Tendsto (fun l : ℂ => (1+l*t)^(x/l)) (𝓝[≠] 0) (𝓝 (cexp (x*t))) := by
  have hd : HasDerivAt (fun l => 1+l*t) t 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).mul_const t).const_add 1
  have hs := (hd.clog (by simp)).tendsto_slope_zero
  simp only [zero_add,zero_mul, add_zero, log_one, sub_zero,div_one,smul_eq_mul] at hs
  have hu : ∀ᶠ l : ℂ in 𝓝[≠] 0, 1+l*t ≠ 0 :=
    (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (eventually_ne_nhds (by simp))
  apply ((hs.const_mul x).cexp).congr'
  filter_upwards [hu] with l hl
  rw [cpow_def_of_ne_zero hl]
  congr 1
  ring

def claim_17 : Prop :=
  (∀ x t : ℂ, Tendsto (fun l : ℝ => (1+(l:ℂ)*t)^(x/(l:ℂ))) (𝓝[≠] 0) (𝓝 (cexp (x*t)))) ∧
  ∀ l : ℝ, l ≠ 0 →
    (∀ t : ℝ, 0 < 1+l*t →
      0 < expDeg l t ∧ (expDeg l t:ℂ) = (1+(l:ℂ)*t)^(1/(l:ℂ)) ∧
      logDeg l (expDeg l t) = t) ∧
    (∀ t : ℝ, 0 < t → 0 < 1+l*logDeg l t ∧ expDeg l (logDeg l t) = t)

theorem prove_claim_17 : claim_17 := by
  constructor
  · intro x t
    have ho : Tendsto ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa using (continuous_ofReal.tendsto (0:ℝ)).mono_left
          (nhdsWithin_le_nhds (s := {0}ᶜ))
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact ofReal_ne_zero.mpr hy
    exact (exp_limit_complex x t).comp ho
  intro l hl
  constructor
  · intro t ht
    refine ⟨Real.rpow_pos_of_pos ht _,?_,?_⟩
    · rw [expDeg,ofReal_cpow ht.le,ofReal_add, ofReal_mul,ofReal_one,ofReal_inv,one_div]
    rw [logDeg, expDeg, Real.rpow_inv_rpow ht.le hl]
    field_simp
    ring
  intro t ht
  have h : 1+l*logDeg l t = t^l := by rw [logDeg,mul_div_cancel₀ _ hl,add_sub_cancel]
  rw [expDeg,h,Real.rpow_rpow_inv ht.le hl]
  exact ⟨Real.rpow_pos_of_pos ht _,rfl⟩

noncomputable def dInv (l : ℝ) (z : ℂ) :=
  (l:ℂ)^z * Gamma (param l) * (Gamma z)⁻¹ * (Gamma (param l-z))⁻¹

theorem dInv_eq (l : ℝ) (z : ℂ) : dInv l z = (dgamma l z)⁻¹ := by
  simp only [dInv,dgamma,div_eq_mul_inv,cpow_neg,mul_inv,inv_inv]
  ring

theorem dInv_analytic {l : ℝ} (hl : 0 < l) (z : ℂ) : AnalyticAt ℂ (dInv l) z := by
  have hu : AnalyticAt ℂ (fun v : ℂ => (l:ℂ)^v) z :=
    analyticAt_const.cpow analyticAt_id (ofReal_mem_slitPlane.mpr hl)
  have hi := differentiable_one_div_Gamma.analyticAt
  have hv : AnalyticAt ℂ (fun v => (Gamma (param l-v))⁻¹) z :=
    AnalyticAt.comp (g := fun v => (Gamma v)⁻¹) (hi _) (refl_analytic _ _)
  exact ((hu.mul analyticAt_const).mul (hi z)).mul hv

theorem dInv_zero {l : ℝ} {z : ℂ} (hz : ¬ regD l z) : dInv l z = 0 := by
  unfold regD regG at hz
  rw [not_and_or] at hz
  rcases hz with h|h
  · push Not at h
    obtain ⟨k,hk⟩ := h
    rw [dInv,hk,Gamma_neg_nat_eq_zero,inv_zero,mul_zero,zero_mul]
  · push Not at h
    obtain ⟨k,hk⟩ := h
    rw [dInv,hk,Gamma_neg_nat_eq_zero,inv_zero,mul_zero]

noncomputable def dCoef (l : ℝ) (z : ℂ) :=
  (l:ℂ)^z * Gamma (param l) * z * (param l-z)
noncomputable def twoLin (l : ℝ) (z : ℂ) (n : ℕ) :=
  linG z n * linG (param l-z) n
noncomputable def dW (l : ℝ) (z : ℂ) (n : ℕ) :=
  cexp (-param l/n) * twoLin l z n
noncomputable def dE (l : ℝ) (z : ℂ) (n : ℕ) :=
  (1+1/(n:ℂ))^(-param l) * twoLin l z n

theorem dw_split (l : ℝ) (z : ℂ) (m : ℕ) :
    prodOne (dW l z) m = prodOne (wTerm z) m * prodOne (wTerm (param l-z)) m := by
  simp only [prodOne, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [dW, wTerm, wTerm, mul_mul_mul_comm (linG z _), ← Complex.exp_add, ← add_div,
    show -z + -(param l-z) = -param l by ring, twoLin, mul_comm]

theorem de_split (l : ℝ) (z : ℂ) (m : ℕ) :
    prodOne (dE l z) m = prodOne (euInv z) m * prodOne (euInv (param l-z)) m := by
  simp only [prodOne, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [dE,euInv,euInv,mul_mul_mul_comm _ (linG z _), ← cpow_add _ _ (nat_arg_ne i),
    show -z + -(param l-z) = -param l by ring, twoLin]

theorem dw_limit (l : ℝ) (z : ℂ) :
    Tendsto (fun m => dCoef l z * cexp (γC*param l) * prodOne (dW l z) m)
      atTop (𝓝 (dInv l z)) := by
  have h := ((weierstrass z).mul (weierstrass (param l-z))).const_mul
    ((l:ℂ)^z * Gamma (param l))
  rw [← mul_assoc _ (Gamma z)⁻¹, ← dInv] at h
  apply h.congr'
  filter_upwards with m
  rw [dCoef,dw_split,show γC*param l = γC*z + γC*(param l-z) by ring, Complex.exp_add]
  ring

theorem de_limit (l : ℝ) (z : ℂ) :
    Tendsto (fun m => dCoef l z * prodOne (dE l z) m) atTop (𝓝 (dInv l z)) := by
  have h := ((recip_gamma_eu z).mul (recip_gamma_eu (param l-z))).const_mul
    ((l:ℂ)^z * Gamma (param l))
  rw [← mul_assoc _ (Gamma z)⁻¹, ← dInv] at h
  apply h.congr'
  filter_upwards with m
  rw [dCoef,de_split]
  ring

def globalReciprocalProductD : Prop :=
  ∀ l : ℝ, good l → ∀ z : ℂ,
    AnalyticAt ℂ (dInv l) z ∧ (regD l z → dInv l z = (dgamma l z)⁻¹) ∧
    (dInv l z = 0 ↔ ¬ regD l z) ∧
    Tendsto (fun m => (l:ℂ)^z * Gamma (param l) *
      (z * cexp (γC*z) * prodOne (wTerm z) m) *
      ((param l-z) * cexp (γC*(param l-z)) * prodOne (wTerm (param l-z)) m))
        atTop (𝓝 (dInv l z)) ∧
    Tendsto (fun m => dCoef l z * cexp (γC*param l) * prodOne (dW l z) m)
      atTop (𝓝 (dInv l z))

theorem prove_globalReciprocalProductD : globalReciprocalProductD := by
  intro l hl z
  refine ⟨dInv_analytic hl.1 z,fun _ => dInv_eq _ _,⟨?_,fun h => dInv_zero h⟩,?_,dw_limit l z⟩
  · intro hz hr
    rw [dInv_eq] at hz
    exact inv_ne_zero (dgamma_ne hl.1 hr) hz
  exact ((weierstrass z).const_mul ((l:ℂ)^z * Gamma (param l))).mul
    (weierstrass (param l-z))

theorem dw_harmonic (l : ℝ) (z : ℂ) (m : ℕ) :
    prodOne (dW l z) m = cexp (-param l * (harmonic m:ℂ)) * prodOne (twoLin l z) m := by
  rw [dw_split, w_harmonic, w_harmonic, mul_mul_mul_comm, ← Complex.exp_add,
    ← add_mul, show -z+-(param l-z) = -param l by ring, mul_comm]
  simp only [twoLin, prodOne, Finset.prod_mul_distrib]

theorem dh_limit (l : ℝ) :
    Tendsto (fun m : ℕ => cexp (param l * ((harmonic m:ℂ)-(Real.log m:ℂ))))
      atTop (𝓝 (cexp (γC*param l))) := by
  rw [mul_comm γC]
  have h := (continuous_ofReal.tendsto _).comp Real.tendsto_harmonic_sub_log
  apply ((h.const_mul (param l)).cexp).congr'
  filter_upwards with m
  simp only [Function.comp_apply, ofReal_sub, ofReal_ratCast]

theorem dh_change (l : ℝ) (z : ℂ) :
    Tendsto (fun m : ℕ => dCoef l z * cexp (param l*((harmonic m:ℂ)-(Real.log m:ℂ))) *
      prodOne (dW l z) m) atTop (𝓝 (dInv l z)) := by
  have hi := (dh_limit l).mul_const (cexp (γC*param l))⁻¹
  rw [mul_inv_cancel₀ (Complex.exp_ne_zero _)] at hi
  have h := hi.mul (dw_limit l z)
  rw [one_mul] at h
  apply h.congr'
  filter_upwards with m
  generalize prodOne (dW l z) m = A
  have hc := Complex.exp_ne_zero (γC*param l)
  field_simp

theorem de_shift (l : ℝ) (z : ℂ) :
    Tendsto (fun m : ℕ => dCoef l z * ((m:ℂ)^(-param l) * prodOne (twoLin l z) m))
      atTop (𝓝 (dInv l z)) := by
  apply (dh_change l z).congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [dw_harmonic, mul_assoc (dCoef l z), ← mul_assoc (cexp _) (cexp _) _,
    ← Complex.exp_add, cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hm.ne'),
    ofReal_log (Nat.cast_nonneg _), ofReal_natCast]
  congr 3
  ring

theorem small_power {l : ℝ} (hl : 0 < l) :
    Tendsto (fun m : ℕ => ((m:ℂ)^(-param l))^(m-1)) atTop (𝓝 0) := by
  have ht : Tendsto (fun m : ℕ => (m:ℂ)^(-param l)) atTop (𝓝 0) := by
    have h := (continuous_ofReal.tendsto _).comp
      ((tendsto_rpow_neg_atTop (inv_pos.mpr hl)).comp tendsto_natCast_atTop_atTop)
    rw [ofReal_zero] at h
    apply h.congr'
    filter_upwards with m
    simp only [Function.comp_apply, ofReal_cpow (Nat.cast_nonneg m), ofReal_neg, ofReal_inv,
      ofReal_natCast,param]
  rw [tendsto_zero_iff_norm_tendsto_zero] at ht ⊢
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards with m
    exact norm_nonneg _
  filter_upwards [ht.eventually_lt_const zero_lt_one,eventually_gt_atTop 1] with m hm hm'
  rw [norm_pow]
  exact pow_le_of_le_one (norm_nonneg _) hm.le (by omega)

theorem wrong_power_limit {l : ℝ} (hl : 0 < l) (z : ℂ) :
    Tendsto (fun m : ℕ => dCoef l z *
        prodOne (fun n => (m:ℂ)^(-param l) * twoLin l z n) m) atTop (𝓝 0) := by
  have h := (de_shift l z).mul (small_power hl)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  simp only [prodOne, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  generalize (m:ℂ)^(-param l) = a
  generalize (∏ i ∈ Finset.range m, twoLin l z (i+1)) = b
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Nat.succ_sub_one,pow_succ]
  ring

def claim_19 : Prop :=
  ∀ l : ℝ, good l → ∀ z : ℂ, regD l z →
    Tendsto (fun m : ℕ => dCoef l z *
      prodOne (fun n => (m:ℂ)^(-param l) * twoLin l z n) m)
        atTop (𝓝 ((dgamma l z)⁻¹))

theorem refute_claim_19 : ¬ claim_19 := by
  intro h
  have hl : good (1/2) := by norm_num [good]
  have hz : regD (1/2) 1 := strip_reg (by norm_num [stripG])
  exact inv_ne_zero (dgamma_ne hl.1 hz)
    (tendsto_nhds_unique (h _ hl 1 hz) (wrong_power_limit hl.1 1))

def outerFactorProduct : Prop :=
  ∀ l : ℝ, good l → ∀ z : ℂ,
    Tendsto (fun m : ℕ => dCoef l z * ((m:ℂ)^(-param l) * prodOne (twoLin l z) m))
      atTop (𝓝 (dInv l z)) ∧
    Tendsto (fun m : ℕ => dCoef l z *
      prodOne (fun n => (m:ℂ)^(-param l) * twoLin l z n) m) atTop (𝓝 0)

theorem prove_outerFactorProduct : outerFactorProduct :=
  fun l hl z => ⟨de_shift l z, wrong_power_limit hl.1 z⟩

def entireProductD : Prop :=
  ∀ l : ℝ, good l → ∀ z : ℂ,
    (∃ W : ℂ,
      Tendsto (fun m : ℕ => cexp (param l * ((harmonic m:ℂ)-(Real.log m:ℂ))))
        atTop (𝓝 (cexp (γC*param l))) ∧
      Tendsto (prodOne (dW l z)) atTop (𝓝 W) ∧
      dInv l z = dCoef l z * cexp (γC*param l) * W) ∧
    Tendsto (fun m => dCoef l z * (prodOne (fun n => (1+1/(n:ℂ))^(-param l)) (m-1) *
      prodOne (twoLin l z) m)) atTop (𝓝 (dInv l z)) ∧
    Tendsto (fun m => dCoef l z * prodOne (dE l z) m) atTop (𝓝 (dInv l z))

theorem prove_entireProductD : entireProductD := by
  intro l hl z
  refine ⟨?_,?_,de_limit l z⟩
  · have h := (w_limit z).mul (w_limit (param l-z))
    have w := h.congr' (Eventually.of_forall (fun m => (dw_split l z m).symm))
    exact ⟨_,dh_limit l, w,
      tendsto_nhds_unique (dw_limit l z) (w.const_mul _)⟩
  apply (de_shift l z).congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [telescope_cpow, Nat.sub_add_cancel hm]

noncomputable def dWpos (l : ℝ) (z : ℂ) (n : ℕ) :=
  cexp (param l/n) * (linG z n)⁻¹ * (linG (param l-z) n)⁻¹
noncomputable def dEpos (l : ℝ) (z : ℂ) (n : ℕ) :=
  (1+1/(n:ℂ))^(param l) * (linG z n)⁻¹ * (linG (param l-z) n)⁻¹
noncomputable def posCoef (l : ℝ) (z : ℂ) :=
  (l:ℂ)^(-z)/(z*(param l-z)) * (Gamma (param l))⁻¹

theorem dCoef_ne {l : ℝ} {z : ℂ} (hl : 0 < l) (hz : regD l z) : dCoef l z ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero
    (cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hl.ne'))) (par_gamma_ne hl))
    (reg_ne hz.1)) (reg_ne hz.2)

theorem posCoef_eq (l : ℝ) (z : ℂ) : posCoef l z = (dCoef l z)⁻¹ := by
  simp only [posCoef,dCoef,div_eq_mul_inv,cpow_neg,mul_inv]
  ring

def claim_20 : Prop :=
  ∀ l : ℝ, good l → ∀ z : ℂ, regD l z →
    (∃ W : ℂ,
      Tendsto (fun m : ℕ => cexp (param l * ((harmonic m:ℂ)-(Real.log m:ℂ))))
        atTop (𝓝 (cexp (γC*param l))) ∧
      Tendsto (prodOne (dW l z)) atTop (𝓝 W) ∧
      dInv l z = dCoef l z * cexp (γC*param l) * W) ∧
    Tendsto (fun m => dCoef l z * (prodOne (fun n => (1+1/(n:ℂ))^(-param l)) (m-1) *
      prodOne (twoLin l z) m)) atTop (𝓝 (dInv l z)) ∧
    Tendsto (fun m => dCoef l z * prodOne (dE l z) m) atTop (𝓝 (dInv l z))

theorem prove_claim_20 : claim_20 := by
  intro l hl z _
  exact prove_entireProductD l hl z

def claim_21 : Prop :=
  ∀ l : ℝ, good l → ∀ z : ℂ, regD l z →
    (∀ n : ℕ, 0 < n → linG z n ≠ 0 ∧ linG (param l-z) n ≠ 0) ∧
    Tendsto (fun m => posCoef l z * cexp (-γC*param l) * prodOne (dWpos l z) m)
      atTop (𝓝 (dgamma l z)) ∧
    Tendsto (fun m => posCoef l z * prodOne (dEpos l z) m)
      atTop (𝓝 (dgamma l z))

theorem prove_claim_21 : claim_21 := by
  intro l hl z hz
  have hi : dInv l z ≠ 0 := by rw [dInv_eq];exact inv_ne_zero (dgamma_ne hl.1 hz)
  have hw := (dw_limit l z).inv₀ hi
  have he := (de_limit l z).inv₀ hi
  rw [dInv_eq,inv_inv] at hw he
  refine ⟨fun _ hn => ⟨linG_ne hz.1 hn,linG_ne hz.2 hn⟩, hw.congr' ?_,he.congr' ?_⟩
  · filter_upwards with m
    simp only [posCoef_eq,prodOne, ← Finset.prod_inv_distrib,dW,dWpos,twoLin,
      mul_inv,neg_div,neg_mul,Complex.exp_neg,inv_inv,mul_assoc]
  filter_upwards with m
  simp only [posCoef_eq,prodOne, ← Finset.prod_inv_distrib,dE,dEpos,twoLin,
    mul_inv,cpow_neg,inv_inv,mul_assoc]

noncomputable def facPair (l : ℝ) (z : ℂ) (m : ℕ) :=
  (m:ℂ)^(param l) * ((m-1).factorial:ℂ)^2 /
    ((∏ j ∈ Finset.range m, (z+(j:ℂ))) * ∏ j ∈ Finset.range m, (param l-z+(j:ℂ)))

noncomputable def facPairTail (l : ℝ) (z : ℂ) (m : ℕ) :=
  (m:ℂ)^(param l) *
    (((m-1).factorial:ℂ) / prodOne (fun n => z+(n:ℂ)) (m-1)) *
    (((m-1).factorial:ℂ) / prodOne (fun n => param l-z+(n:ℂ)) (m-1))

noncomputable def factoredE (l : ℝ) (z : ℂ) (n : ℕ) :=
  (((n:ℂ)+1)/n)^(param l) * ((n:ℂ)/(n+z)) * ((n:ℂ)/(n+param l-z))

theorem f_pair_limit {l : ℝ} {z : ℂ} (hz : regD l z) :
    Tendsto (facPair l z) atTop (𝓝 (Gamma z * Gamma (param l-z))) := by
  apply ((gamma_fac_limit hz.1).mul (gamma_fac_limit hz.2)).congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [facSeq,facSeq,facPair, ← mul_div_mul_comm, mul_mul_mul_comm,
    ← cpow_add _ _ (Nat.cast_ne_zero.mpr hm.ne'), add_sub_cancel, sq]

theorem tail_seq {z : ℂ} (hz : regG z) (m : ℕ) (hm : 0 < m) :
    z * facSeq z m =
      (m:ℂ)^z * (((m-1).factorial:ℂ) / prodOne (fun n => z+(n:ℂ)) (m-1)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [facSeq,Finset.prod_range_succ', Nat.cast_zero, add_zero, Nat.succ_sub_one,prodOne]
  generalize (∏ i ∈ Finset.range k, (z+↑(i+1:ℕ))) = C
  have hv := reg_ne hz
  simp only [div_eq_mul_inv, mul_inv]
  field_simp

theorem f_tail_eq {l : ℝ} {z : ℂ} (hz : regD l z) (m : ℕ) :
    facPairTail l z (m+1) = prodOne (dEpos l z) m := by
  have h : prodOne (dEpos l z) m =
      prodOne (euTerm z) m * prodOne (euTerm (param l-z)) m := by
    simp only [prodOne, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [dEpos,euTerm,euTerm,mul_mul_mul_comm _ (linG z _)⁻¹,
      ← cpow_add _ _ (nat_arg_ne i),add_sub_cancel,mul_assoc]
  rw [h,prod_euTerm hz.1,prod_euTerm hz.2,tail_seq hz.1 _ (Nat.succ_pos _),
    tail_seq hz.2 _ (Nat.succ_pos _),mul_mul_mul_comm,
    ← cpow_add _ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)),add_sub_cancel,
    facPairTail,mul_assoc]

theorem f_to_e (l : ℝ) (z : ℂ) (m : ℕ) :
    prodOne (factoredE l z) m = prodOne (dEpos l z) m := by
  apply Finset.prod_congr rfl
  intro i _
  have hn : (↑(i+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [factoredE,dEpos,linG,linG,add_div,div_self hn, add_sub_assoc,
    show 1+z/↑(i+1:ℕ) = (↑(i+1:ℕ)+z)/↑(i+1:ℕ) by rw [add_div,div_self hn],
    show 1+(param l-z)/↑(i+1:ℕ) = (↑(i+1:ℕ)+(param l-z))/↑(i+1:ℕ) by
      rw [add_div,div_self hn], inv_div,inv_div]

def claim_22 : Prop :=
  ∀ l : ℝ, good l → ∀ z : ℂ, regD l z →
    Tendsto (fun m => posCoef l z * prodOne (factoredE l z) m) atTop (𝓝 (dgamma l z)) ∧
    Tendsto (fun m => posCoef l z * facPairTail l z m) atTop (𝓝 (dgamma l z)) ∧
    Tendsto (facPair l z) atTop (𝓝 (Gamma z * Gamma (param l-z))) ∧
    Tendsto (fun m => (l:ℂ)^(-z)/Gamma (param l) * facPair l z m)
      atTop (𝓝 (dgamma l z))

theorem prove_claim_22 : claim_22 := by
  intro l hl z hz
  have h := (prove_claim_21 l hl z hz).2.2
  refine ⟨?_,?_,f_pair_limit hz,?_⟩
  · simpa only [f_to_e] using (show Tendsto (fun m => posCoef l z * prodOne (dEpos l z) m)
      atTop (𝓝 (dgamma l z)) from h)
  · apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [f_tail_eq hz]
  have he := (f_pair_limit hz).const_mul ((l:ℂ)^(-z)/Gamma (param l))
  rwa [div_mul_eq_mul_div] at he

theorem param_one : param 1 = 1 := by simp [param]

theorem dgamma_at_one (z : ℂ) : dgamma 1 z = Gamma z * Gamma (1-z) := by
  simp [dgamma,param_one]

theorem param_limit_one {z : ℂ} (hz : nonIntG z) :
    Tendsto (fun l : ℝ => dgamma l z) (𝓝[<] 1) (𝓝 (dgamma 1 z)) := by
  have hp : ContinuousAt param 1 := continuous_ofReal.continuousAt.inv₀ (by simp)
  have hn : Gamma (param 1) ≠ 0 := par_gamma_ne (by norm_num)
  have hr : regG (param 1-z) := by rw [param_one]; exact (nonIntG_reg hz).2.2
  have ha : ContinuousAt (fun l => Gamma (param l-z)) 1 :=
    (gamma_analytic hr).continuousAt.comp (f := fun l => param l-z) (hp.sub continuousAt_const)
  have hb : ContinuousAt (fun l : ℝ => (l:ℂ)^(-z)) 1 :=
    continuous_ofReal.continuousAt.cpow continuousAt_const (by simp)
  have hc : ContinuousAt (fun l : ℝ => Gamma (param l)) 1 :=
    (gamma_analytic (re_reg (par_pos (by norm_num : (0:ℝ)<1)))).continuousAt.comp hp
  have hd : ContinuousAt (fun l : ℝ => dgamma l z) 1 :=
    (hb.mul (continuousAt_const.mul ha)).div hc hn
  exact hd.continuousWithinAt.tendsto

noncomputable def sqSeq (z : ℂ) (n : ℕ) :=
  ((n-1).factorial:ℂ)^2 / (z * prodOne (fun j => (j:ℂ)^2-z^2) (n-1))

theorem sq_of_fac {z : ℂ} (hz : nonIntG z) (m : ℕ) :
    sqSeq z (m+1) = facPair 1 z (m+1) * (1-z/(↑(m+1:ℕ):ℂ)) := by
  have hn : (↑(m+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hv : (↑(m+1:ℕ):ℂ)-z ≠ 0 := by
    apply sub_ne_zero.mpr
    simpa using (hz (↑(m+1:ℕ))).symm
  have he : prodOne (fun j => (j:ℂ)^2-z^2) m =
      prodOne (fun j => z+(j:ℂ)) m * ∏ i ∈ Finset.range m, (1-z+(i:ℂ)) := by
    rw [prodOne,prodOne, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    push_cast
    ring
  rw [sqSeq,facPair,param_one,cpow_one,Nat.add_sub_cancel,he,prodOne,
    Finset.prod_range_succ' (fun j => z+(j:ℂ)), Nat.cast_zero, add_zero,
    Finset.prod_range_succ (fun j => 1-z+(j:ℂ)), show 1-z+(m:ℂ) = (↑(m+1:ℕ):ℂ)-z by
      push_cast;ring, show 1-z/(↑(m+1:ℕ):ℂ) = ((↑(m+1:ℕ):ℂ)-z)/↑(m+1:ℕ) by
      rw [sub_div,div_self hn]]
  generalize (∏ j ∈ Finset.range m, (z+↑(j+1:ℕ))) = A
  generalize (∏ j ∈ Finset.range m, (1-z+(j:ℂ))) = B
  simp only [div_eq_mul_inv,mul_inv]
  field_simp

theorem sq_limit {z : ℂ} (hz : nonIntG z) :
    Tendsto (sqSeq z) atTop (𝓝 (dgamma 1 z)) := by
  have hr : regD 1 z := ⟨(nonIntG_reg hz).1, by rw [param_one];exact (nonIntG_reg hz).2.2⟩
  have h := f_pair_limit hr
  rw [param_one, ← dgamma_at_one] at h
  have hr' : Tendsto (fun m : ℕ => 1-z/m) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℂ)).const_mul z |>.const_sub 1
  have u := h.mul hr'
  rw [mul_one] at u
  apply u.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact (sq_of_fac hz k).symm

theorem sq_to_prod (z : ℂ) (m : ℕ) :
    sqSeq z (m+1) = 1/z * prodOne (fun n => (sinePart z n)⁻¹) m := by
  have he : (∏ i ∈ Finset.range m, ((↑(i+1:ℕ):ℂ)^2-z^2)) =
      (m.factorial:ℂ)^2 * prodOne (sinePart z) m := by
    rw [← Finset.prod_range_add_one_eq_factorial,Nat.cast_prod, ← Finset.prod_pow,
      prodOne, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hn : (↑(i+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    rw [sinePart,mul_sub,mul_one,mul_div_cancel₀ _ (pow_ne_zero 2 hn)]
  have hn : (m.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [sqSeq,Nat.add_sub_cancel,prodOne,he]
  simp only [div_eq_mul_inv,mul_inv,prodOne,Finset.prod_inv_distrib]
  generalize (∏ i ∈ Finset.range m, sinePart z (i+1)) = A
  field_simp

def claim_23 : Prop :=
  ∀ z : ℂ, nonIntG z →
    Tendsto (fun l : ℝ => dgamma l z) (𝓝[<] 1) (𝓝 (dgamma 1 z)) ∧
    Tendsto (facPair 1 z) atTop (𝓝 (dgamma 1 z)) ∧
    Tendsto (sqSeq z) atTop (𝓝 (dgamma 1 z)) ∧
    Tendsto (fun m : ℕ => 1/z * prodOne (fun n => (1-(z/(n:ℂ))^2)⁻¹) (m-1))
      atTop (𝓝 (dgamma 1 z)) ∧
    Tendsto (fun m => 1/z * prodOne (fun n => (sinePart z n)⁻¹) m)
      atTop (𝓝 (dgamma 1 z)) ∧
    dgamma 1 z = Gamma z * Gamma (1-z) / Gamma 1 ∧
    dgamma 1 z = (π:ℂ)/sin ((π:ℂ)*z)

theorem prove_claim_23 : claim_23 := by
  intro z hz
  have h1 : regD 1 z := ⟨(nonIntG_reg hz).1, by rw [param_one]; exact (nonIntG_reg hz).2.2⟩
  have h2 := f_pair_limit h1
  rw [param_one,← dgamma_at_one] at h2
  have h3 := (tendsto_add_atTop_iff_nat 1).mpr (sq_limit hz)
  simp only [sq_to_prod] at h3
  refine ⟨param_limit_one hz,h2,sq_limit hz,?_,h3,?_,?_⟩
  · apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [Nat.add_sub_cancel,div_pow,sinePart] using h3
  · rw [Gamma_one,div_one,dgamma_at_one]
  rw [dgamma_at_one, (prove_claim_16 z hz).2.2.2.2]

def claim_24 : Prop :=
  ∀ z : ℂ, nonIntG z → sin ((π:ℂ)*z) ≠ 0 ∧
    (∀ n : ℕ, 0 < n → 1-z^2/(n:ℂ)^2 ≠ 0) ∧
    Tendsto (prodOne (fun n => (1-z^2/(n:ℂ)^2)⁻¹)) atTop (𝓝 ((π:ℂ)*z/sin ((π:ℂ)*z)))

theorem prove_claim_24 : claim_24 := by
  intro z hz
  obtain ⟨ha,hb,_⟩ := nonIntG_reg hz
  refine ⟨sin_ne_G hz, ?_,?_⟩
  · intro n hn
    change sinePart z n ≠ 0
    rw [← w_pair,wTerm,wTerm]
    exact mul_ne_zero (mul_ne_zero (linG_ne ha hn) (Complex.exp_ne_zero _))
      (mul_ne_zero (linG_ne hb hn) (Complex.exp_ne_zero _))
  obtain ⟨_,_,_,_,h,_,he⟩ := prove_claim_23 z hz
  have ht := h.const_mul z
  rw [he,← mul_div_assoc,mul_comm z] at ht
  apply ht.congr'
  filter_upwards with m
  rw [← mul_assoc, mul_one_div_cancel (reg_ne ha),one_mul]
  rfl

noncomputable def dBeta (l : ℝ) (a b : ℂ) :=
  dgamma l a * dgamma l b * dInv l (a+b)

theorem dBeta_analytic {l : ℝ} {a b : ℂ} (hl : 0 < l) (ha : regD l a) (hb : regD l b) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => dBeta l p.1 p.2) (a,b) := by
  have hs : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1+p.2) (a,b) :=
    analyticAt_fst.add analyticAt_snd
  have h1 : AnalyticAt ℂ (fun p : ℂ × ℂ => dgamma l p.1) (a,b) :=
    AnalyticAt.comp (f := fun p : ℂ × ℂ => p.1) (x := (a,b)) (g := dgamma l)
      (ana_d hl ha) analyticAt_fst
  have h2 : AnalyticAt ℂ (fun p : ℂ × ℂ => dgamma l p.2) (a,b) :=
    AnalyticAt.comp (f := fun p : ℂ × ℂ => p.2) (x := (a,b)) (g := dgamma l)
      (ana_d hl hb) analyticAt_snd
  have h3 : AnalyticAt ℂ (fun p : ℂ × ℂ => dInv l (p.1+p.2)) (a,b) :=
    AnalyticAt.comp (g := dInv l) (f := fun p : ℂ × ℂ => p.1+p.2)
      (x := (a,b)) (dInv_analytic hl _) hs
  unfold dBeta
  exact (h1.mul h2).mul h3

theorem dBeta_eq {l : ℝ} (hl : 0 < l) (a b : ℂ) :
    dBeta l a b =
      1 / Gamma (param l) * betaC a b *
        (Gamma (param l-a)*Gamma (param l-b)*(Gamma (param l-a-b))⁻¹) := by
  have hl' := ofReal_ne_zero.mpr hl.ne'
  have h1 : (l:ℂ)^a ≠ 0 := cpow_ne_zero_iff.mpr (.inl hl')
  have h2 : (l:ℂ)^b ≠ 0 := cpow_ne_zero_iff.mpr (.inl hl')
  have h3 := par_gamma_ne hl
  rw [dBeta,dInv,dgamma,dgamma,betaC,cpow_add _ _ hl', cpow_neg,cpow_neg, ← sub_sub]
  field_simp

def proofStep3917_25 : Prop :=
  ∀ l : ℝ, good l → ∀ a b : ℂ, regD l a → regD l b →
    AnalyticAt ℂ (fun p : ℂ × ℂ => dBeta l p.1 p.2) (a,b) ∧
    (regD l (a+b) → dgamma l (a+b) ≠ 0 ∧
      dBeta l a b = dgamma l a * dgamma l b / dgamma l (a+b)) ∧
    (dBeta l a b = 0 ↔ ¬ regD l (a+b)) ∧
    dBeta l a b =
      1 / Gamma (param l) * betaC a b *
        (Gamma (param l-a)*Gamma (param l-b)*(Gamma (param l-a-b))⁻¹)

theorem prove_proofStep3917_25 : proofStep3917_25 := by
  intro l hl a b ha hb
  refine ⟨dBeta_analytic hl.1 ha hb,fun h => ⟨dgamma_ne hl.1 h,?_⟩,?_,dBeta_eq hl.1 a b⟩
  · rw [dBeta,dInv_eq,div_eq_mul_inv]
  rw [dBeta,mul_eq_zero,or_iff_right (mul_ne_zero (dgamma_ne hl.1 ha) (dgamma_ne hl.1 hb))]
  exact (prove_globalReciprocalProductD l hl (a+b)).2.2.1

noncomputable def bWcoef (l : ℝ) (a b : ℂ) :=
  cexp (-γC*param l)*(a+b)*(param l-a-b) /
    (Gamma (param l)*a*b*(param l-a)*(param l-b))

noncomputable def bW (l : ℝ) (a b : ℂ) (n : ℕ) :=
  cexp (param l/n)*linG (a+b) n*linG (param l-a-b) n /
    (linG a n*linG (param l-a) n*linG b n*linG (param l-b) n)

theorem bWcoef_eq {l : ℝ} (hl : 0 < l) (a b : ℂ) :
    (dCoef l (a+b)*cexp (γC*param l)) /
      ((dCoef l a*cexp (γC*param l))*(dCoef l b*cexp (γC*param l))) = bWcoef l a b := by
  have hl' := ofReal_ne_zero.mpr hl.ne'
  have h1 : (l:ℂ)^a ≠ 0 := cpow_ne_zero_iff.mpr (.inl hl')
  have h2 : (l:ℂ)^b ≠ 0 := cpow_ne_zero_iff.mpr (.inl hl')
  have h3 := par_gamma_ne hl
  have he := Complex.exp_ne_zero (γC*param l)
  rw [dCoef,dCoef,dCoef,bWcoef, neg_mul,Complex.exp_neg,cpow_add _ _ hl', ← sub_sub]
  simp only [div_eq_mul_inv,mul_inv]
  field_simp

theorem bW_eq (l : ℝ) (a b : ℂ) (n : ℕ) :
    dW l (a+b) n / (dW l a n*dW l b n) = bW l a b n := by
  have he := Complex.exp_ne_zero (param l/n)
  rw [dW,dW,dW,bW,twoLin,twoLin,twoLin,neg_div,Complex.exp_neg, ← sub_sub]
  simp only [div_eq_mul_inv, mul_inv,inv_inv]
  field_simp

theorem dBeta_prod {l : ℝ} {a b : ℂ} (hl : 0 < l) (ha : regD l a) (hb : regD l b) :
    Tendsto (fun m => bWcoef l a b * prodOne (bW l a b) m) atTop (𝓝 (dBeta l a b)) := by
  have hn : dInv l a*dInv l b ≠ 0 := by
    rw [dInv_eq,dInv_eq]
    exact mul_ne_zero (inv_ne_zero (dgamma_ne hl ha)) (inv_ne_zero (dgamma_ne hl hb))
  have h := (dw_limit l (a+b)).div ((dw_limit l a).mul (dw_limit l b)) hn
  rw [show dInv l (a+b) / (dInv l a*dInv l b) = dBeta l a b by
    rw [dInv_eq l a,dInv_eq l b,dBeta,div_eq_mul_inv,mul_inv,inv_inv,inv_inv,mul_comm]] at h
  apply h.congr'
  filter_upwards with m
  simp only [Pi.div_apply]
  rw [mul_mul_mul_comm (dCoef l a*_) _ (dCoef l b*_),mul_div_mul_comm,bWcoef_eq hl]
  simp only [prodOne, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib,bW_eq]

def claim_26 : Prop :=
  ∀ l : ℝ, good l → ∀ a b : ℂ, regD l a → regD l b →
    Gamma (param l)*a*b*(param l-a)*(param l-b) ≠ 0 ∧
    (∀ n : ℕ, 0 < n → linG a n*linG (param l-a) n*linG b n*linG (param l-b) n ≠ 0) ∧
    Tendsto (fun m => bWcoef l a b * prodOne (bW l a b) m) atTop (𝓝 (dBeta l a b))

theorem prove_claim_26 : claim_26 := by
  intro l hl a b ha hb
  refine ⟨?_,?_,dBeta_prod hl.1 ha hb⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (par_gamma_ne hl.1)
      (reg_ne ha.1)) (reg_ne hb.1)) (reg_ne ha.2)) (reg_ne hb.2)
  intro n hn
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (linG_ne ha.1 hn) (linG_ne ha.2 hn))
    (linG_ne hb.1 hn)) (linG_ne hb.2 hn)

theorem dInv_nat {l : ℝ} (hl : good l) {k : ℕ} (hk : 0 < k) :
    dInv l k = oneFall l (k+1) / Gamma k := by
  by_cases hr : regD l k
  · rw [dInv_eq,d_nat hl hk hr,inv_div]
  rw [dInv_zero hr,(prove_naturalPoleCases l hl k hk).2.2 hr |>.1,zero_div]

def claim_27 : Prop :=
  ∀ l : ℝ, good l → ∀ m n : ℕ, 0 < m → 0 < n → regD l m → regD l n →
    oneFall l (m+1) * oneFall l (n+1) ≠ 0 ∧
    dBeta l m n = oneFall l (m+n+1) / (oneFall l (m+1) * oneFall l (n+1)) * betaC m n

theorem prove_claim_27 : claim_27 := by
  intro l hl m n hm hn hr hs
  refine ⟨mul_ne_zero ((fall_ne_iff hl.1 hm).mpr hr) ((fall_ne_iff hl.1 hn).mpr hs),?_⟩
  rw [dBeta,d_nat hl hm hr,d_nat hl hn hs,← Nat.cast_add,dInv_nat hl (by omega),
    betaC, Nat.cast_add]
  simp only [div_eq_mul_inv,mul_inv]
  ring

noncomputable def negRay (u : ℝ) : ℂ := -(u:ℂ)
noncomputable def circleZ (r θ : ℝ) : ℂ := (r:ℂ) * cexp ((θ:ℂ)*I)
noncomputable def sheet (r θ : ℝ) : ℂ := log (r:ℂ)+(θ:ℂ)*I

noncomputable def pathForm (l : ℝ) (s : ℂ) (z L : ℝ → ℂ) (u : ℝ) : ℂ :=
  cexp (L u * (s-1)) / (1-z u)^(param l) * deriv z u

noncomputable def rotatedForm (l : ℝ) (s : ℂ) (z L : ℝ → ℂ) (u : ℝ) : ℂ :=
  cexp (L u * (s-1)) / (1+(-z u))^(param l) * deriv (fun t => -z t) u

noncomputable def contourSum (F : (ℝ → ℂ) → (ℝ → ℂ) → ℝ → ℂ) (r R : ℝ) :=
  (∫ u in R..r, F negRay (fun t => sheet t (-π)) u) +
  (∫ θ in -π..π, F (circleZ r) (sheet r) θ) +
  (∫ u in r..R, F negRay (fun t => sheet t π) u)

noncomputable def contourH (l : ℝ) (s : ℂ) := contourSum (pathForm l s)
noncomputable def contourP (l : ℝ) (s : ℂ) := contourSum (rotatedForm l s)

noncomputable def arcIntegrand (l : ℝ) (s : ℂ) (r θ : ℝ) : ℂ :=
  I * (r:ℂ)^s * cexp (I*s*θ) / (1-circleZ r θ)^(param l)
noncomputable def smallArc (l : ℝ) (s : ℂ) (r : ℝ) :=
  ∫ θ in -π..π, arcIntegrand l s r θ
noncomputable def sheetRay (l : ℝ) (s : ℂ) (θ u : ℝ) : ℂ :=
  (u:ℂ)^(s-1) * cexp (I*θ*s) / (1+(u:ℂ))^(param l)

noncomputable def threePieces (l : ℝ) (s : ℂ) (r R ρ : ℝ) :=
  (∫ u in R..r, sheetRay l s (-π) u) + smallArc l s ρ +
  (∫ u in r..R, sheetRay l s π u)

theorem ray_deriv (u : ℝ) : HasDerivAt negRay (-1) u := by
  have h := (hasDerivAt_id' u).ofReal_comp.neg
  rw [ofReal_one] at h
  exact h

theorem arc_deriv (r θ : ℝ) : HasDerivAt (circleZ r) (circleZ r θ * I) θ := by
  have h := (((hasDerivAt_id' θ).ofReal_comp.mul_const I).cexp.const_mul (r:ℂ))
  rw [ofReal_one,one_mul,← mul_assoc] at h
  exact h

theorem exp_sheet {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    cexp (sheet r θ) = circleZ r θ := by
  rw [sheet,Complex.exp_add,Complex.exp_log (ofReal_ne_zero.mpr hr.ne'),circleZ]

theorem sheet_ends {θ : ℝ} (hθ : θ = -π ∨ θ = π) : cexp ((θ:ℂ)*I) = -1 := by
  rcases hθ with rfl | rfl
  · rw [ofReal_neg,neg_mul,Complex.exp_neg_pi_mul_I]
  exact Complex.exp_pi_mul_I

theorem sheet_neg_axis {u θ : ℝ} (hu : 0 < u) (hθ : θ = -π ∨ θ = π) :
    cexp (sheet u θ) = negRay u := by
  rw [exp_sheet hu,circleZ,sheet_ends hθ,mul_neg_one,negRay]

theorem ray_pull (l : ℝ) (s : ℂ) {u θ : ℝ} (hu : 0 < u) (hθ : θ = -π ∨ θ = π) :
    pathForm l s negRay (fun t => sheet t θ) u = sheetRay l s θ u := by
  rw [pathForm,(ray_deriv u).deriv,sheetRay,negRay,sub_neg_eq_add,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hu.ne'), sheet,add_mul, Complex.exp_add,
    show (θ:ℂ)*I*(s-1) = I*θ*s - θ*I by ring, Complex.exp_sub, sheet_ends hθ]
  ring

theorem arc_pull (l : ℝ) (s : ℂ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    pathForm l s (circleZ r) (sheet r) θ = arcIntegrand l s r θ := by
  rw [pathForm,(arc_deriv r θ).deriv,arcIntegrand, ← exp_sheet hr,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr.ne')]
  rw [← mul_assoc, div_mul_eq_mul_div, ← Complex.exp_add,
    show sheet r θ*(s-1)+sheet r θ = log (r:ℂ)*s + I*s*θ by unfold sheet;ring,
    Complex.exp_add]
  ring

theorem contour_rotation (l : ℝ) (s : ℂ) (r R : ℝ) :
    contourP l s r R = -contourH l s r R := by
  unfold contourP contourH contourSum rotatedForm pathForm
  simp only [deriv.fun_neg,mul_neg,intervalIntegral.integral_neg,sub_eq_add_neg]
  ring

theorem contour_formula (l : ℝ) (s : ℂ) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    contourH l s r R = threePieces l s r R r := by
  have hu : ∀ u ∈ uIcc r R, 0 < u := by
    rw [uIcc_of_le hrR.le]
    exact fun u h => hr.trans_le h.1
  unfold contourH contourSum threePieces smallArc
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · apply intervalIntegral.integral_congr
    rw [uIcc_comm]
    exact fun u h => ray_pull l s (hu u h) (Or.inl rfl)
  · exact intervalIntegral.integral_congr fun θ _ => arc_pull l s hr θ
  exact intervalIntegral.integral_congr fun u h => ray_pull l s (hu u h) (Or.inr rfl)

noncomputable def arcUnit (l : ℝ) (s : ℂ) (r θ : ℝ) :=
  I * cexp (I*s*θ) / (1-circleZ r θ)^(param l)

noncomputable def arcMoment (l : ℝ) (s : ℂ) (r : ℝ) :=
  ∫ θ in -π..π, arcUnit l s r θ

theorem norm_circleZ (r θ : ℝ) : ‖circleZ r θ‖ = |r| := by
  rw [circleZ,norm_mul,norm_exp_ofReal_mul_I, mul_one, norm_real,Real.norm_eq_abs]

theorem disk_slit {r : ℝ} (hr : |r| < 1) (θ : ℝ) : 1-circleZ r θ ∈ slitPlane := by
  apply mem_slitPlane_iff.mpr
  left
  rw [sub_re,one_re,sub_pos]
  exact (re_le_norm _).trans_lt (by rwa [norm_circleZ])

theorem unit_cont {X : Type} [TopologicalSpace X] (l : ℝ) (s : ℂ) {r t : X → ℝ}
    (hr : Continuous r) (ht : Continuous t) (h : ∀ x, |r x| < 1) :
    Continuous (fun x => arcUnit l s (r x) (t x)) := by
  have hz : Continuous (fun x => 1-circleZ (r x) (t x)) := by unfold circleZ;fun_prop
  have hw : Continuous (fun x => (1-circleZ (r x) (t x))^(param l)) :=
    hz.cpow continuous_const (fun x => disk_slit (h x) _)
  have hn : ∀ x, (1-circleZ (r x) (t x))^(param l) ≠ 0 :=
    fun x => cpow_ne_zero_iff.mpr (.inl (slitPlane_ne_zero (disk_slit (h x) _)))
  exact Continuous.div (f := fun x => I*cexp (I*s*t x)) (by fun_prop) hw hn

theorem arc_eq (l : ℝ) (s : ℂ) (r θ : ℝ) :
    arcIntegrand l s r θ = (r:ℂ)^s * arcUnit l s r θ := by
  unfold arcIntegrand arcUnit
  ring

theorem arc_int (l : ℝ) (s : ℂ) {r : ℝ} (hr : |r| < 1) :
    IntervalIntegrable (arcIntegrand l s r) volume (-π) π := by
  have hu : Continuous (arcUnit l s r) :=
    unit_cont l s (r := fun _ => r) (t := id) continuous_const continuous_id (fun _ => hr)
  rw [funext (arc_eq l s r)]
  exact (continuous_const.mul hu).intervalIntegrable _ _

theorem arc_split (l : ℝ) (s : ℂ) (r : ℝ) :
    smallArc l s r = (r:ℂ)^s * arcMoment l s r := by
  unfold smallArc arcMoment
  simp_rw [arc_eq]
  rw [intervalIntegral.integral_const_mul]

theorem arc_moment_cont (l : ℝ) (s : ℂ) : ContinuousAt (arcMoment l s) 0 := by
  let c : ℝ → ℝ := fun r => min (1/2) (max (-1/2) r)
  have hc : Continuous c := by unfold c;fun_prop
  have hb : ∀ r, |c r| < 1 := by
    intro r
    rw [abs_lt]
    unfold c
    constructor
    · exact lt_min (by norm_num) (lt_max_of_lt_left (by norm_num))
    exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h : Continuous (Function.uncurry (fun r => arcUnit l s (c r))) :=
    unit_cont l s (r := fun p : ℝ × ℝ => c p.1) (t := Prod.snd)
      (hc.comp continuous_fst) continuous_snd (fun p => hb p.1)
  have hh := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) h (-π) π
  apply hh.continuousAt.congr
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1/2:ℝ)<0) (by norm_num : (0:ℝ)<1/2)] with r hr
  simp only [c, max_eq_right hr.1.le, min_eq_right hr.2.le,arcMoment]

theorem small_arc_zero (l : ℝ) {s : ℂ} (hs : 0 < s.re) :
    Tendsto (smallArc l s) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto ofReal (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ)) := by
    simpa using (continuous_ofReal.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have hx : Tendsto (fun r : ℝ => (r:ℂ)^s) (𝓝[>] 0) (𝓝 ((0:ℂ)^s)) :=
    (continuousAt_cpow_zero_of_re_pos hs).tendsto.comp (ht.prodMk_nhds tendsto_const_nhds)
  have hu := hx.mul ((arc_moment_cont l s).tendsto.mono_left nhdsWithin_le_nhds)
  rw [Complex.zero_cpow (reg_ne (re_reg hs)),zero_mul] at hu
  exact hu.congr' (Eventually.of_forall (fun r => (arc_split l s r).symm))

noncomputable def farBound (l : ℝ) (s : ℂ) (R : ℝ) :=
  (2:ℝ)^l⁻¹ * Real.exp (|s.im| * π) * R^(-(l⁻¹-s.re))

theorem far_bound {l : ℝ} (hl : 0 < l) (s : ℂ) {R : ℝ} (hR : 2 ≤ R)
    (θ : ℝ) (hθ : θ ∈ uIoc (-π) π) :
    ‖arcIntegrand l s R θ‖ ≤ farBound l s R := by
  have hp : 0 < R := by linarith
  rw [uIoc_of_le (by linarith [Real.pi_pos] : -π ≤ π)] at hθ
  have ht : |θ| ≤ π := abs_le.mpr ⟨hθ.1.le,hθ.2⟩
  have hn : ‖cexp (I*s*θ)‖ ≤ Real.exp (|s.im| * π) := by
    rw [Complex.norm_exp,Real.exp_le_exp,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,
      mul_re,I_re,I_im,zero_mul,one_mul,zero_sub]
    exact (le_abs_self _).trans (by rw [abs_mul,abs_neg];exact mul_le_mul_of_nonneg_left ht (abs_nonneg _))
  have hd : R/2 ≤ ‖1-circleZ R θ‖ := by
    rw [norm_sub_rev]
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [norm_circleZ,abs_of_pos hp,norm_one]
    linarith
  rw [arcIntegrand,norm_div,norm_mul,norm_mul,norm_I,one_mul,norm_cpow_eq_rpow_re_of_pos hp,
    param, ← ofReal_inv, norm_cpow_real]
  calc
    _ ≤ (R^s.re*Real.exp (|s.im| * π)) / (R/2)^l⁻¹ := by
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hn (by positivity)) (by positivity)
        (Real.rpow_le_rpow (by positivity) hd (by positivity))
    _ = _ := by
      rw [farBound,neg_sub,Real.rpow_sub hp,Real.div_rpow hp.le (by norm_num)]
      simp only [div_eq_mul_inv,mul_inv,inv_inv]
      ring

theorem far_integrable {l : ℝ} (hl : 0 < l) (s : ℂ) {R : ℝ} (hR : 2 ≤ R) :
    IntervalIntegrable (arcIntegrand l s R) volume (-π) π := by
  have hm : Measurable (arcIntegrand l s R) := by
    unfold arcIntegrand circleZ
    fun_prop
  refine (intervalIntegrable_const (c := farBound l s R)).mono_fun' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
  exact far_bound hl s hR θ hθ

theorem large_arc_zero {l : ℝ} (hl : 0 < l) {s : ℂ} (hs : s.re < l⁻¹) :
    Tendsto (smallArc l s) atTop (𝓝 0) := by
  have ht := ((tendsto_rpow_neg_atTop (sub_pos.mpr hs)).const_mul
    ((2:ℝ)^l⁻¹ * Real.exp (|s.im| * π))).mul_const |π - -π|
  rw [mul_zero,zero_mul] at ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards with R
    exact norm_nonneg _
  filter_upwards [eventually_ge_atTop 2] with R hR
  exact intervalIntegral.norm_integral_le_of_norm_le_const (far_bound hl s hR)

theorem arc_half_moment (l : ℝ) : arcMoment l (1/2) 0 = 4*I := by
  let F : ℝ → ℂ := fun t => 2 * cexp (I*(1/2)*(t:ℂ))
  have h : ∀ θ ∈ uIcc (-π) π, HasDerivAt F (arcUnit l (1/2) 0 θ) θ := by
    intro θ _
    have h' := (((hasDerivAt_id' θ).ofReal_comp.const_mul (I*(1/2))).cexp.const_mul 2)
    apply h'.congr_deriv
    simp only [arcUnit, circleZ, ofReal_zero,zero_mul,sub_zero,one_cpow,div_one,ofReal_one]
    ring
  have hu : Continuous (arcUnit l (1/2) 0) :=
    unit_cont l _ (r := fun _ => 0) (t := id) continuous_const continuous_id (by simp)
  rw [arcMoment,intervalIntegral.integral_eq_sub_of_hasDerivAt h (hu.intervalIntegrable _ _)]
  unfold F
  rw [ofReal_neg, show I*(1/2)*(π:ℂ) = (π:ℂ)/2*I by ring,
    show I*(1/2)* -(π:ℂ) = -(π:ℂ)/2*I by ring,
    Complex.exp_pi_div_two_mul_I,Complex.exp_neg_pi_div_two_mul_I]
  ring

theorem ray_form (l : ℝ) (s : ℂ) (θ : ℝ) :
    sheetRay l s θ = fun u => cexp (I*θ*s) * hankelKernel l s u := by
  funext u
  rw [sheetRay,hankelKernel,mul_comm,mul_div_assoc]

theorem pos_interval {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi 0) volume)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (hf.mono_set (fun _ hu => lt_of_le_of_lt ha hu.1))

theorem arc_discrepancy (l R : ℝ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), smallArc l (1/2) r ≠ smallArc l (1/2) R := by
  by_cases h : smallArc l (1/2) R = 0
  · have hm : Tendsto (arcMoment l (1/2)) (𝓝[>] 0) (𝓝 (4*I)) := by
      rw [← arc_half_moment l]
      exact (arc_moment_cont _ _).tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hm.eventually_ne (mul_ne_zero (by norm_num) I_ne_zero),
      self_mem_nhdsWithin] with r hr hp
    rw [h,arc_split]
    exact mul_ne_zero (cpow_ne_zero_iff.mpr (.inl
      (ofReal_ne_zero.mpr (ne_of_gt (show 0 < r from hp))))) hr
  exact (small_arc_zero l (s := 1/2) (by norm_num)).eventually_ne (Ne.symm h)

def proofStep3917_28 : Prop :=
  ∀ l : ℝ, good l → ∀ s : ℂ, stripG l s → ∀ r R : ℝ, 0 < r → r < 1 → r < R →
    IntervalIntegrable (arcIntegrand l s R) volume (-π) π ∧
    contourH l s r R = threePieces l s r R R

theorem refute_proofStep3917_28 : ¬ proofStep3917_28 := by
  intro h
  have hl : good (1/2) := by norm_num [good]
  have hs : stripG (1/2) (1/2) := by norm_num [stripG]
  obtain ⟨r,hr,hd⟩ := (Eventually.and
    (show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo (0:ℝ) 1 from Ioo_mem_nhdsGT zero_lt_one)
    (arc_discrepancy (1/2) 2)).exists
  have hrR : r < 2 := lt_trans hr.2 (by norm_num)
  have he := (h _ hl _ hs r 2 hr.1 hr.2 hrR).2
  rw [contour_formula _ _ hr.1 hrR,threePieces,threePieces,add_left_inj,add_right_inj] at he
  exact hd he

def smallRadiusContour : Prop :=
  ∀ l : ℝ, good l → ∀ s : ℂ, stripG l s → ∀ r R : ℝ, 0 < r → r < 1 → r < R →
    IntervalIntegrable (sheetRay l s (-π)) volume R r ∧
    IntervalIntegrable (arcIntegrand l s r) volume (-π) π ∧
    IntervalIntegrable (sheetRay l s π) volume r R ∧
    contourH l s r R = threePieces l s r R r ∧ contourP l s r R = -contourH l s r R

theorem prove_smallRadiusContour : smallRadiusContour := by
  intro l hl s hs r R hr h1 hrR
  have hi := pos_interval (scaled_integral hl.1 hs).1 hr.le hrR.le
  rw [ray_form, ray_form]
  exact ⟨hi.symm.const_mul _,arc_int l s (by rwa [abs_of_pos hr]),hi.const_mul _,
    contour_formula l s hr hrR,contour_rotation _ _ _ _⟩

def bothArcLimitsD : Prop :=
  ∀ l : ℝ, good l → ∀ s : ℂ, stripG l s →
    Tendsto (smallArc l s) (𝓝[>] 0) (𝓝 0) ∧
    (∀ R : ℝ, 2 ≤ R → IntervalIntegrable (arcIntegrand l s R) volume (-π) π) ∧
    Tendsto (smallArc l s) atTop (𝓝 0)

theorem prove_bothArcLimitsD : bothArcLimitsD :=
  fun l hl s hs => ⟨small_arc_zero l hs.1,fun _ => far_integrable hl.1 s,
    large_arc_zero hl.1 hs.2⟩

def hCuts : Filter (ℝ × ℝ) := (𝓝[>] (0:ℝ)) ×ˢ atTop

def isHankel (l : ℝ) (s H : ℂ) : Prop :=
  Tendsto (fun p : ℝ × ℝ => contourH l s p.1 p.2) hCuts (𝓝 H)

def isRotated (l : ℝ) (s H : ℂ) : Prop :=
  Tendsto (fun p : ℝ × ℝ => contourP l s p.1 p.2) hCuts (𝓝 H)

noncomputable def jumpSin (s : ℂ) := 2*I*sin ((π:ℂ)*s)
noncomputable def scaledD (l : ℝ) (s : ℂ) := (l:ℂ)^s * dgamma l s

theorem h_cuts_small : Tendsto Prod.fst hCuts (𝓝[>] (0:ℝ)) := tendsto_fst
theorem h_cuts_large : Tendsto Prod.snd hCuts atTop := tendsto_snd
theorem valid_cuts : ∀ᶠ p in hCuts, 0 < p.1 ∧ p.1 < 1 ∧ p.1 < p.2 := by
  filter_upwards [h_cuts_small.eventually (Ioo_mem_nhdsGT zero_lt_one),
    h_cuts_large.eventually (eventually_gt_atTop 1)] with p hr hR
  exact ⟨hr.1,hr.2,lt_trans hr.2 hR⟩

theorem jump_formula (s : ℂ) :
    cexp (I*(π:ℂ)*s)-cexp (I*((-π:ℝ):ℂ)*s) = jumpSin s := by
  rw [jumpSin,Complex.sin,ofReal_neg,
    show I*(π:ℂ)*s = (π:ℂ)*s*I by ring,show I* -(π:ℂ)*s = -((π:ℂ)*s)*I by ring]
  generalize cexp (-((π:ℂ)*s)*I) = a
  generalize cexp ((π:ℂ)*s*I) = b
  linear_combination (b-a)*I_mul_I

theorem contour_expand (l : ℝ) (s : ℂ) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    contourH l s r R =
      jumpSin s * (∫ u in r..R, hankelKernel l s u) + smallArc l s r := by
  rw [contour_formula _ _ hr hrR,threePieces,ray_form,ray_form,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_symm r R,← jump_formula]
  ring

theorem ray_small {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi 0) volume) :
    Tendsto (fun r => ∫ u in (0:ℝ)..r, f u) (𝓝[>] 0) (𝓝 0) := by
  have hi : IntervalIntegrable f volume (min 0 0) (max 0 1) := by
    simpa using pos_interval hf le_rfl zero_le_one
  have hc := intervalIntegral.continuousWithinAt_primitive
    (b₁ := 0) (b₂ := 1) (b₀ := 0) (measure_singleton _) hi
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝[Icc 0 1] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx
    exact ⟨hx.1.le,hx.2⟩
  have h := hc.tendsto.comp ht
  simpa only [intervalIntegral.integral_same,Function.comp_id] using h

theorem ray_cut {l : ℝ} {s : ℂ} (hl : 0 < l) (hs : stripG l s) :
    Tendsto (fun p : ℝ × ℝ => ∫ u in p.1..p.2, hankelKernel l s u)
      hCuts (𝓝 (scaledD l s)) := by
  obtain ⟨hi,he⟩ := scaled_integral hl hs
  let _ : hCuts.IsCountablyGenerated := by unfold hCuts; infer_instance
  have h := (intervalIntegral_tendsto_integral_Ioi 0 hi h_cuts_large).sub
    ((ray_small hi).comp h_cuts_small)
  rw [sub_zero,← he] at h
  apply h.congr'
  filter_upwards [valid_cuts] with p hp
  exact intervalIntegral.integral_interval_sub_left
    (pos_interval hi le_rfl (hp.1.trans hp.2.2).le) (pos_interval hi le_rfl hp.1.le)

theorem hankel_limit {l : ℝ} {s : ℂ} (hl : 0 < l) (hs : stripG l s) :
    isHankel l s (jumpSin s * scaledD l s) := by
  have h := ((ray_cut hl hs).const_mul (jumpSin s)).add
    ((small_arc_zero l hs.1).comp h_cuts_small)
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [valid_cuts] with p hp
  exact (contour_expand l s hp.1 hp.2.2).symm

theorem rotated_limit {l : ℝ} {s : ℂ} (hl : 0 < l) (hs : stripG l s) :
    isRotated l s (-(jumpSin s * scaledD l s)) := by
  have h := hankel_limit hl hs
  unfold isHankel at h
  exact h.neg.congr' (Eventually.of_forall fun p => (contour_rotation _ _ _ _).symm)

noncomputable def arcPrimitive (l : ℝ) (s : ℂ) (r θ : ℝ) :=
  ((r:ℂ)^s * cexp (I*s*θ)) * (1-circleZ r θ)^(1-param l)

theorem arc_step (l : ℝ) (s : ℂ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    arcIntegrand l (s+1) r θ = circleZ r θ * arcIntegrand l s r θ := by
  rw [arcIntegrand,arcIntegrand,cpow_add _ _ (ofReal_ne_zero.mpr hr.ne'),cpow_one,
    show I*(s+1)*(θ:ℂ) = I*s*θ + θ*I by ring,Complex.exp_add,circleZ]
  ring

theorem arc_primitive_deriv (l : ℝ) (s : ℂ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (θ : ℝ) : HasDerivAt (arcPrimitive l s r)
      (s*arcIntegrand l s r θ + (param l-s-1)*arcIntegrand l (s+1) r θ) θ := by
  have hp := disk_slit (by rwa [abs_of_pos hr] : |r| < 1) θ
  have he := (((hasDerivAt_id' θ).ofReal_comp.const_mul (I*s)).cexp.const_mul ((r:ℂ)^s))
  rw [ofReal_one,mul_one] at he
  have hz := (arc_deriv r θ).const_sub (1:ℂ)
  have ht := ((hasDerivAt_id' (1-circleZ r θ)).cpow_const (c := 1-param l) hp)
  have hd := HasDerivAt.comp (h := fun t => 1-circleZ r t) (h₂ := fun z => z^(1-param l)) θ ht hz
  rw [show 1-param l-1 = -param l by ring, mul_one] at hd
  have H := he.mul hd
  unfold arcPrimitive
  refine H.congr_deriv ?_
  simp only [Function.comp_apply]
  rw [arc_step _ _ hr,arcIntegrand,cpow_sub _ _ (slitPlane_ne_zero hp),
    cpow_one,cpow_neg]
  generalize circleZ r θ = Z
  generalize (1-Z)^(param l) = D
  generalize cexp (I*s*θ) = E
  generalize (r:ℂ)^s = A
  simp only [div_eq_mul_inv]
  ring

theorem arc_boundary (l : ℝ) (s : ℂ) (r : ℝ) :
    arcPrimitive l s r π - arcPrimitive l s r (-π) =
      (r:ℂ)^s * jumpSin s * (1+(r:ℂ))^(1-param l) := by
  rw [arcPrimitive,arcPrimitive,circleZ,circleZ,sheet_ends (Or.inr rfl),
    sheet_ends (Or.inl rfl),mul_neg_one,sub_neg_eq_add,← jump_formula,
    show I*s*(π:ℂ) = I*π*s by ring,
    show I*s*((-π:ℝ):ℂ) = I*((-π:ℝ):ℂ)*s by ring]
  ring

theorem arc_rec (l : ℝ) (s : ℂ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    s * smallArc l s r + (param l-s-1)*smallArc l (s+1) r =
      (r:ℂ)^s * jumpSin s * (1+(r:ℂ))^(1-param l) := by
  have h := (arc_int l s (by rwa [abs_of_pos hr] : |r| < 1)).const_mul s
  have h' := (arc_int l (s+1) (by rwa [abs_of_pos hr] : |r| < 1)).const_mul (param l-s-1)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ => arc_primitive_deriv l s hr hr1 θ) (h.add h')
  rw [intervalIntegral.integral_add h h',intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,arc_boundary] at he
  exact he

theorem jump_int (k : ℤ) : jumpSin k = 0 := by
  rw [jumpSin,mul_comm (π:ℂ),Complex.sin_int_mul_pi,mul_zero]

theorem arc_at_zero (l : ℝ) : Tendsto (smallArc l 0) (𝓝[>] 0) (𝓝 (2*(π:ℂ)*I)) := by
  have he : arcMoment l 0 0 = 2*(π:ℂ)*I := by
    unfold arcMoment
    simp only [arcUnit,mul_zero,zero_mul,Complex.exp_zero,mul_one,circleZ,ofReal_zero,
      sub_zero,one_cpow,div_one,intervalIntegral.integral_const, real_smul,ofReal_sub,ofReal_neg]
    ring
  rw [← he]
  apply ((arc_moment_cont l 0).tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards with r
  rw [arc_split,cpow_zero,one_mul]

theorem arc_negative_step (l : ℝ) (n : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    smallArc l (-↑(n+1:ℕ)) r = ((param l+n)/↑(n+1:ℕ)) * smallArc l (-↑n) r := by
  have he := arc_rec l (-↑(n+1:ℕ)) hr hr1
  have hi : jumpSin (-↑(n+1:ℕ)) = 0 := by
    simpa only [Int.cast_neg,Int.cast_natCast] using jump_int (-↑(n+1:ℕ))
  rw [hi,mul_zero,zero_mul,show -((↑(n+1:ℕ)):ℂ)+1 = -↑n by push_cast;ring,
    show param l- -↑(n+1:ℕ)-1 = param l+n by push_cast;ring] at he
  have hn : (↑(n+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [div_mul_eq_mul_div,eq_div_iff hn]
  linear_combination -he

theorem nonpositive_arc {l : ℝ} (hl : 0 < l) (n : ℕ) :
    ∃ v : ℂ, v ≠ 0 ∧ Tendsto (smallArc l (-↑n)) (𝓝[>] 0) (𝓝 v) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,neg_zero]
    exact ⟨_,mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero))
      I_ne_zero, arc_at_zero l⟩
  | succ n ih =>
    obtain ⟨v,hv,ht⟩ := ih
    have hn : param l+n ≠ 0 := reg_ne (re_reg (by
      rw [add_re,natCast_re]
      exact add_pos_of_pos_of_nonneg (par_pos hl) (Nat.cast_nonneg _)))
    have hd : (↑(n+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    refine ⟨(param l+n)/↑(n+1:ℕ)*v,mul_ne_zero (div_ne_zero hn hd) hv,?_⟩
    apply (ht.const_mul ((param l+n)/↑(n+1:ℕ))).congr'
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    exact (arc_negative_step l n hr.1 hr.2).symm

theorem arc_to_hankel {l : ℝ} {s v : ℂ} (hj : jumpSin s = 0)
    (ht : Tendsto (smallArc l s) (𝓝[>] 0) (𝓝 v)) : isHankel l s v := by
  apply (ht.comp h_cuts_small).congr'
  filter_upwards [valid_cuts] with p hp
  rw [contour_expand l s hp.1 hp.2.2,hj,zero_mul,zero_add]
  rfl

def claim_29 : Prop :=
  ∀ l : ℝ, good l → ∀ s : ℂ, stripG l s →
    Tendsto (fun p : ℝ × ℝ => smallArc l s p.2) hCuts (𝓝 0)

theorem prove_claim_29 : claim_29 := by
  intro l hl s hs
  exact (large_arc_zero hl.1 hs.2).comp h_cuts_large

def claim_30 : Prop :=
  ∀ l : ℝ, good l →
    (∀ n : ℕ, 0 < n → isHankel l n 0) ∧
    ∀ n : ℕ, ∃ v : ℂ, v ≠ 0 ∧ isHankel l (-↑n) v

theorem prove_claim_30 : claim_30 := by
  intro l hl
  constructor
  · intro n hn
    have h0 : 0 < (n:ℂ).re := by rw [natCast_re]; exact_mod_cast hn
    exact arc_to_hankel (by simpa only [Int.cast_natCast] using jump_int n) (small_arc_zero l h0)
  intro n
  obtain ⟨v,hv,hu⟩ := nonpositive_arc hl.1 n
  exact ⟨v,hv,arc_to_hankel (by
    simpa only [Int.cast_neg,Int.cast_natCast] using jump_int (-↑n)) hu⟩

noncomputable def hValue (l : ℝ) (s : ℂ) :=
  limUnder hCuts (fun p : ℝ × ℝ => contourH l s p.1 p.2)
noncomputable def pValue (l : ℝ) (s : ℂ) :=
  limUnder hCuts (fun p : ℝ × ℝ => contourP l s p.1 p.2)

theorem values_on_strip {l : ℝ} {s : ℂ} (hl : 0 < l) (hs : stripG l s) :
    isHankel l s (hValue l s) ∧ isRotated l s (pValue l s) ∧
    hValue l s = jumpSin s * scaledD l s ∧ pValue l s = -hValue l s := by
  let _ : hCuts.NeBot := by unfold hCuts;infer_instance
  have h := hankel_limit hl hs
  have h' := rotated_limit hl hs
  have ha : hValue l s = jumpSin s * scaledD l s :=
    (show Tendsto _ _ _ from h).limUnder_eq
  have hb : pValue l s = -(jumpSin s * scaledD l s) :=
    (show Tendsto _ _ _ from h').limUnder_eq
  rw [ha,hb]
  exact ⟨h,h',rfl,rfl⟩

theorem sin_isolated (s : ℂ) : ∀ᶠ z in 𝓝[≠] s, sin ((π:ℂ)*z) ≠ 0 := by
  have hd := ((hasDerivAt_id' s).const_mul (π:ℂ)).csin
  rw [mul_one] at hd
  by_cases h : sin ((π:ℂ)*s) = 0
  · have hn : cos ((π:ℂ)*s) ≠ 0 := by
      intro hc
      have he := Complex.sin_sq_add_cos_sq ((π:ℂ)*s)
      simp [hc,h] at he
    exact hd.eventually_ne (mul_ne_zero hn (ofReal_ne_zero.mpr Real.pi_ne_zero))
  exact (hd.continuousAt.tendsto.eventually_ne h).filter_mono nhdsWithin_le_nhds

theorem in_strip_near {l : ℝ} {s : ℂ} (hs : stripG l s) :
    ∀ᶠ z in 𝓝[≠] s, stripG l z := by
  have ho : IsOpen {z : ℂ | stripG l z} :=
    (isOpen_lt (continuous_const (y := (0:ℝ))) continuous_re).inter
      (isOpen_lt continuous_re (continuous_const (y := l⁻¹)))
  exact (show ∀ᶠ z in 𝓝 s, stripG l z from ho.mem_nhds hs).filter_mono nhdsWithin_le_nhds

theorem scaled_analytic {l : ℝ} {s : ℂ} (hl : 0 < l) (hs : stripG l s) :
    AnalyticAt ℂ (scaledD l) s := by
  have hf : AnalyticAt ℂ (fun v : ℂ => (l:ℂ)^v) s :=
    analyticAt_const.cpow analyticAt_id (ofReal_mem_slitPlane.mpr hl)
  exact hf.mul (ana_d hl (strip_reg hs))

theorem hankel_fractions {l : ℝ} {s : ℂ} (hl : 0 < l) (hs : stripG l s)
    (hn : sin ((π:ℂ)*s) ≠ 0) :
    scaledD l s = 1/jumpSin s * hValue l s ∧
    scaledD l s = I/(2*sin ((π:ℂ)*s)) * pValue l s := by
  have h := (values_on_strip hl hs).2.2
  rw [h.2,h.1,jumpSin]
  constructor
  · rw [one_div,inv_mul_cancel_left₀ (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hn)]
  generalize scaledD l s = a
  generalize he : sin ((π:ℂ)*s) = S
  rw [he] at hn
  field_simp
  linear_combination a * I_mul_I

def ordinaryHankelD : Prop :=
  ∀ l : ℝ, good l → ∀ s : ℂ, stripG l s →
    isHankel l s (hValue l s) ∧ jumpSin s ≠ 0 ∧
    scaledD l s = (∫ u in Ioi (0:ℝ), hankelKernel l s u) ∧
    scaledD l s = 1/jumpSin s * hValue l s

theorem refute_ordinaryHankelD : ¬ ordinaryHankelD := by
  intro h
  have hn := (h (1/2) (by norm_num [good]) 1 (by norm_num [stripG])).2.1
  exact hn (by simp [jumpSin,Complex.sin_pi])

def hankelRemovable : Prop :=
  ∀ l : ℝ, good l → ∀ s : ℂ, stripG l s →
    isHankel l s (hValue l s) ∧
    scaledD l s = (∫ u in Ioi (0:ℝ), hankelKernel l s u) ∧
    hValue l s = 2*I*sin ((π:ℂ)*s) * scaledD l s ∧
    (sin ((π:ℂ)*s) ≠ 0 → scaledD l s = 1/jumpSin s * hValue l s) ∧
    AnalyticAt ℂ (scaledD l) s ∧
    Tendsto (fun z => 1/jumpSin z * hValue l z) (𝓝[≠] s) (𝓝 (scaledD l s))

theorem prove_hankelRemovable : hankelRemovable := by
  intro l hl s hs
  have hv := values_on_strip hl.1 hs
  have ha := scaled_analytic hl.1 hs
  refine ⟨hv.1,(scaled_integral hl.1 hs).2,hv.2.2.1,
    fun h => (hankel_fractions hl.1 hs h).1,ha,?_⟩
  apply (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [in_strip_near hs,sin_isolated s] with z hz hn
  exact (hankel_fractions hl.1 hz hn).1

def ordinaryRotatedD : Prop :=
  ∀ l : ℝ, good l → ∀ s : ℂ, stripG l s →
    isRotated l s (pValue l s) ∧ 2*sin ((π:ℂ)*s) ≠ 0 ∧
    scaledD l s = I/(2*sin ((π:ℂ)*s)) * pValue l s

theorem refute_ordinaryRotatedD : ¬ ordinaryRotatedD := by
  intro h
  have hn := (h (1/2) (by norm_num [good]) 1 (by norm_num [stripG])).2.1
  exact hn (by simp [Complex.sin_pi])

def rotatedRemovable : Prop :=
  ∀ l : ℝ, good l → ∀ s : ℂ, stripG l s →
    isRotated l s (pValue l s) ∧ pValue l s = -(jumpSin s * scaledD l s) ∧
    (sin ((π:ℂ)*s) ≠ 0 → scaledD l s = I/(2*sin ((π:ℂ)*s)) * pValue l s) ∧
    AnalyticAt ℂ (scaledD l) s ∧
    Tendsto (fun z => I/(2*sin ((π:ℂ)*z)) * pValue l z) (𝓝[≠] s) (𝓝 (scaledD l s))

theorem prove_rotatedRemovable : rotatedRemovable := by
  intro l hl s hs
  have hv := values_on_strip hl.1 hs
  have ha := scaled_analytic hl.1 hs
  refine ⟨hv.2.1,hv.2.2.2.trans (congrArg Neg.neg hv.2.2.1),
    fun h => (hankel_fractions hl.1 hs h).2,ha,?_⟩
  apply (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [in_strip_near hs,sin_isolated s] with z hz hn
  exact (hankel_fractions hl.1 hz hn).2

def claim_31 : Prop :=
  ∀ l : ℝ, good l → ∀ s : ℂ, stripG l s →
    isHankel l s (hValue l s) ∧
    scaledD l s = (∫ u in Ioi (0:ℝ), hankelKernel l s u) ∧
    (if sin ((π:ℂ)*s) = 0 then
       hValue l s = 0 ∧
       Tendsto (fun z => 1/jumpSin z * hValue l z) (𝓝[≠] s) (𝓝 (scaledD l s))
     else scaledD l s = 1/jumpSin s * hValue l s)

theorem prove_claim_31 : claim_31 := by
  intro l hl s hs
  obtain ⟨h0,h1,h2,h3,_,h4⟩ := prove_hankelRemovable l hl s hs
  refine ⟨h0,h1,?_⟩
  split
  · rename_i hz
    exact ⟨by rw [h2,hz,mul_zero,zero_mul],h4⟩
  · exact h3 (by assumption)

def claim_32 : Prop :=
  ∀ l : ℝ, good l → ∀ s : ℂ, stripG l s →
    isRotated l s (pValue l s) ∧
    (if sin ((π:ℂ)*s) = 0 then
       pValue l s = 0 ∧
       Tendsto (fun z => I/(2*sin ((π:ℂ)*z)) * pValue l z) (𝓝[≠] s) (𝓝 (scaledD l s))
     else scaledD l s = I/(2*sin ((π:ℂ)*s)) * pValue l s)

theorem prove_claim_32 : claim_32 := by
  intro l hl s hs
  obtain ⟨h0,h1,h2,_,h3⟩ := prove_rotatedRemovable l hl s hs
  refine ⟨h0,?_⟩
  split
  · rename_i hz
    exact ⟨by rw [h1,jumpSin,hz,mul_zero,zero_mul,neg_zero],h3⟩
  · exact h2 (by assumption)

def claim_33 : Prop :=
  ∀ l : ℝ, good l → ∀ s : ℂ, regD l s →
    (l:ℂ)^(-s) * dgamma l s = (l:ℂ)^(-(param l-s)) * dgamma l (param l-s)

theorem refute_claim_33 : ¬ claim_33 := by
  intro h
  have hl : good (1/3) := by norm_num [good]
  have hs : stripG (1/3) 1 := by norm_num [stripG]
  have he := h _ hl _ (strip_reg hs)
  have hd := (prove_claim_4 _ hl _ (strip_reg hs)).2.2.2.2
  have hp : param (1/3) - 1 = 2 := by norm_num [param]
  rw [hp,cpow_neg,cpow_neg,cpow_one,cpow_two,d_one hl] at he
  rw [hp,cpow_one,cpow_two,d_one hl] at hd
  norm_num at hd he
  have hx : (-36:ℂ) = 0 := by linear_combination he - 81 * hd
  norm_num at hx

def unrestrictedIteration : Prop :=
  ∀ l : ℝ, good l → ∀ k : ℕ, 0 < k → regD l ((k:ℂ)+1) ∧
    (∀ j : ℕ, j ≤ k →
      regD l (((k-j:ℕ):ℂ)+1) ∧
      (∏ i ∈ Finset.range j, (1-(((k-j:ℕ):ℂ)+2+i)*l)) ≠ 0 ∧
      dgamma l ((k:ℂ)+1) = descent k j /
        (∏ i ∈ Finset.range j, (1-(((k-j:ℕ):ℂ)+2+i)*l)) * dgamma l (((k-j:ℕ):ℂ)+1)) ∧
    dgamma l ((k:ℂ)+1) = (k.factorial:ℂ) /
      (∏ i ∈ Finset.range k, (1-((i:ℂ)+2)*l)) * dgamma l 1

theorem refute_unrestrictedIteration : ¬ unrestrictedIteration := by
  intro h
  have hr := (h (1/2) (by norm_num [good]) 1 (by decide)).1
  apply hr.2 0
  norm_num [param]

def claim_34 : Prop :=
  ∀ l : ℝ, good l → ∀ s : ℂ, stripG l s →
    (∀ t : ℝ, 0 < t → (expDeg l t:ℂ)⁻¹ = (1+(l:ℂ)*t)^(-param l)) ∧
    IntegrableOn (fun t : ℝ => (expDeg l t:ℂ)⁻¹ * (t:ℂ)^(s-1)) (Ioi 0) volume ∧
    dint l s = (∫ t in Ioi (0:ℝ), (expDeg l t:ℂ)⁻¹ * (t:ℂ)^(s-1))

theorem prove_claim_34 : claim_34 := by
  intro l hl s hs
  have hx : ∀ t : ℝ, 0 < t → (expDeg l t:ℂ)⁻¹ = (1+(l:ℂ)*t)^(-param l) := by
    intro t ht
    have he := (prove_claim_17.2 l hl.1.ne').1 t (add_pos zero_lt_one (mul_pos hl.1 ht))
    rw [he.2.1,cpow_neg,one_div,param]
  have heq : EqOn (dkernel l s) (fun t : ℝ => (expDeg l t:ℂ)⁻¹ * (t:ℂ)^(s-1)) (Ioi 0) :=
    fun t ht => by simp only [hx t ht,dkernel]
  exact ⟨hx,(dint_beta hl.1 hs).1.congr_fun heq measurableSet_Ioi,
    setIntegral_congr_fun measurableSet_Ioi heq⟩


def claim_18 : Prop :=
  ∀ l : ℝ, good l → ∀ z : ℂ, regD l z →
    (dgamma l z)⁻¹ = (l:ℂ)^z * Gamma (param l) * (Gamma z)⁻¹ * (Gamma (param l-z))⁻¹ ∧
    Tendsto (fun m => (l:ℂ)^z * Gamma (param l) *
      (z * cexp (γC*z) * prodOne (wTerm z) m) *
      ((param l-z) * cexp (γC*(param l-z)) * prodOne (wTerm (param l-z)) m))
        atTop (𝓝 ((dgamma l z)⁻¹)) ∧
    Tendsto (fun m => dCoef l z * cexp (γC*param l) * prodOne (dW l z) m)
      atTop (𝓝 ((dgamma l z)⁻¹))

theorem prove_claim_18 : claim_18 := by
  intro l hl z hz
  obtain ⟨_,he,_,h₁,h₂⟩ := prove_globalReciprocalProductD l hl z
  rw [← he hz]
  exact ⟨rfl,h₁,h₂⟩

def claim_3 : Prop :=
  ∀ l : ℝ, good l → ∀ s : ℂ, stripG l s →
    IntegrableOn (dkernel l s) (Ioi 0) volume ∧
    IntegrableOn (hankelKernel l s) (Ioi 0) volume ∧
    dint l s = (l:ℂ)^(-s) * (∫ u in Ioi (0:ℝ), hankelKernel l s u) ∧
    dint l s = (l:ℂ)^(-s) * betaIntegral s (param l-s) ∧
    dint l s = (l:ℂ)^(-s) * (Gamma s * Gamma (param l - s)) / Gamma (param l) ∧
    (l:ℂ)^s * dgamma l s = (∫ u in Ioi (0:ℝ), hankelKernel l s u)

theorem prove_claim_3 : claim_3 := prove_proofStep3917_3

def claim_9 : Prop :=
  ∀ l : ℝ, good l → ∀ k : ℕ, 0 < k →
    oneFall l (k+1) ≠ 0 ∧ regD l k ∧
    dgamma l k = Gamma k / oneFall l (k+1)

theorem refute_claim_9 : ¬ claim_9 := by
  intro h
  apply (h (1/2) (by norm_num [good]) 2 (by decide)).1
  rw [oneFall, Finset.prod_range_succ]
  norm_num

theorem natural_regular_quotient {l : ℝ} (hl : good l) (k : ℕ) (hk : 0 < k)
    (h : oneFall l (k+1) ≠ 0) : dgamma l k = Gamma k / oneFall l (k+1) := by
  have t := prove_proofStep3917_9 l hl k hk
  rw [meromorphicQuotientD, if_neg h] at t
  exact t.2

def claim_25 : Prop :=
  ∀ l : ℝ, good l → ∀ a b : ℂ, regD l a → regD l b →
    dBeta l a b = 1 / Gamma (param l) * betaC a b *
      ((Gamma (param l-a)*Gamma (param l-b))/Gamma (param l-a-b))

theorem prove_claim_25 : claim_25 := by
  intro l hl a b ha hb
  simpa only [div_eq_mul_inv] using (prove_proofStep3917_25 l hl a b ha hb).2.2.2

def claim_28 : Prop :=
  ∀ l : ℝ, good l → ∀ s : ℂ, stripG l s → ∀ r R : ℝ,
    0 < r → r < 1 → r < R → R ≠ 1 →
    contourH l s r R = threePieces l s r R R

theorem refute_claim_28 : ¬ claim_28 := by
  intro h
  have hl : good (1/2) := by norm_num [good]
  have hs : stripG (1/2) (1/2) := by norm_num [stripG]
  obtain ⟨r,hr,hd⟩ := (Eventually.and
    (show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo (0:ℝ) 1 from Ioo_mem_nhdsGT zero_lt_one)
    (arc_discrepancy (1/2) 2)).exists
  have hrR : r < 2 := lt_trans hr.2 (by norm_num)
  have he := h _ hl _ hs r 2 hr.1 hr.2 hrR (by norm_num)
  rw [contour_formula _ _ hr.1 hrR,threePieces,threePieces,add_left_inj,add_right_inj] at he
  exact hd he

end Audit.A4021
