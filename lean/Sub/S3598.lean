import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Audit.A3573

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3598

/- The frozen claim places one c > 0 before all m, p and S. Given c, choose
   an integer q > 5/c and let m = p*q and S = 1. As p grows, rho tends to 0.
   A single entry in [2,3] prevents the required isometry bound and has
   probability at least exp(-5p), exceeding exp(-c*m).
   The argument leaves open a rate whose exponent depends on p/m.
   本反例只针对 A3573.claim_9 中跨长宽比统一的指数常数。
   若原文允许指数常数依赖 p/m，本反例不适用。 -/
open Audit.A3573
open Filter Topology ProbabilityTheory MeasureTheory

theorem entry_lower {p : ℕ} (hp : 8 ≤ p) :
    Real.exp (-5 * (p : ℝ)) ≤
    (gaussianReal 0 (Real.toNNReal (1 / (p : ℝ)))).real (Set.Icc 2 3) := by
  have hp8 : (8 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  let v := Real.toNNReal (1 / (p : ℝ))
  have hv : v ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr (by positivity))
  have hv' : (v : ℝ) = 1 / (p : ℝ) := Real.coe_toNNReal _ (by positivity)
  have hpdf (x : ℝ) (hx : x ∈ Set.Icc (2:ℝ) 3) :
      Real.exp (-5 * (p : ℝ)) ≤ gaussianPDFReal 0 v x := by
    rw [gaussianPDFReal_def, hv']
    have hs : Real.sqrt (2 * Real.pi * (1 / (p : ℝ))) ≤ 1 := by
      apply (Real.sqrt_le_left zero_le_one).mpr
      rw [← mul_div_assoc, mul_one, one_pow, div_le_iff₀ hp0]
      linarith [Real.pi_le_four]
    have is : 1 ≤ (Real.sqrt (2 * Real.pi * (1 / (p : ℝ))))⁻¹ := by
      rw [← one_div, le_div_iff₀ (by positivity), one_mul]
      exact hs
    have he : -5 * (p : ℝ) ≤ -(x - 0)^2 / (2 * (1 / (p : ℝ))) := by
      rw [sub_zero]
      field_simp
      nlinarith [hx.1, hx.2]
    exact (Real.exp_le_exp.mpr he).trans (le_mul_of_one_le_left (Real.exp_pos _).le is)
  change _ ≤ (gaussianReal 0 v).real _
  rw [Measure.real,gaussianReal_apply_eq_integral _ hv,ENNReal.toReal_ofReal
    (setIntegral_nonneg measurableSet_Icc (fun x _ => gaussianPDFReal_nonneg 0 v x))]
  have h := setIntegral_mono_on (μ := (volume : Measure ℝ))
    (f := fun _ => Real.exp (-5 * (p : ℝ))) (integrableOn_const (measure_Icc_lt_top.ne))
    (integrable_gaussianPDFReal 0 v).integrableOn measurableSet_Icc hpdf
  rw [setIntegral_const, Real.volume_real_Icc] at h
  norm_num at h
  simpa only [neg_mul] using h

theorem entry_map {p m : ℕ} (i : Fin p) (j : Fin m) (a : Fin p × Fin m → ℝ) :
    gaussMap a (EuclideanSpace.single j 1) i = a (i,j) := by
  change (∑ k, a (i,k) * (EuclideanSpace.single j (1:ℝ) : Vec m) k) = _
  simp

theorem matrix_lower {p m : ℕ} (hp : 8 ≤ p) (hm : 1 ≤ m) :
    Real.exp (-5 * (p : ℝ)) ≤
    (gaussEntries p m).real {a | ¬ ∃ d b t : ℝ,
      Delta (gaussMap a) 1 d ∧ Theta (gaussMap a) 1 1 b ∧
      Theta (gaussMap a) 1 (2*1) t ∧ d+b+t < 1} := by
  let i : Fin p := ⟨0,by omega⟩
  let j : Fin m := ⟨0,by omega⟩
  let μ := fun _ : Fin p × Fin m => gaussianReal 0 (Real.toNNReal (1 / (p : ℝ)))
  have h := (measurePreserving_eval μ (i,j)).measureReal_preimage
    (measurableSet_Icc (a := (2:ℝ)) (b := 3)).nullMeasurableSet
  refine (entry_lower hp).trans (h.symm.le.trans ?_)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro a ha
  change a (i,j) ∈ Set.Icc (2:ℝ) 3 at ha
  rintro ⟨d,b,t,hd,hb,ht,hs⟩
  let e : Vec m := EuclideanSpace.single j 1
  have he : Sparse 1 e := by
    refine ⟨{j},by simp, fun k hk => ?_⟩
    simp [e,mt Finset.mem_singleton.mpr hk]
  have hu := (hd.1.2 e he).2
  rw [show ‖e‖ = 1 by simp [e], one_pow, mul_one] at hu
  have hl := PiLp.norm_apply_le (gaussMap a e) i
  rw [Real.norm_eq_abs, show gaussMap a e i = a (i,j) from entry_map i j a] at hl
  have h2 : 2 ≤ ‖gaussMap a e‖ := (ha.1.trans (le_abs_self _)).trans hl
  nlinarith [hb.1.1,ht.1.1]

theorem entropy_continuous : Continuous gaussEntropy := by
  have hc : Continuous (fun x : ℝ => 1 - x) := by fun_prop
  have h := Real.continuous_negMulLog.add (Real.continuous_negMulLog.comp hc)
  convert h using 1
  ext x
  simp [gaussEntropy,Real.negMulLog_def, sub_eq_add_neg, neg_mul]

theorem deviation_zero (q : ℕ) (hq : 1 ≤ q) (t : ℝ) :
    Tendsto (fun n : ℕ => gaussDeviation n (n*q) (t * (1 / ((n*q : ℕ) : ℝ))))
      atTop (𝓝 0) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hn : Tendsto (fun n : ℕ => ((n*q : ℕ) : ℝ)) atTop atTop := by
    simp only [Nat.cast_mul]
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hq'
  have hr : Tendsto (fun n : ℕ => t * (1 / ((n*q : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := t)).mul ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hn)
  have he := (entropy_continuous.tendsto 0).comp hr
  have hu := (tendsto_const_nhds (x := Real.sqrt (q:ℝ))).mul
    (hr.sqrt.add ((tendsto_const_nhds (x := (2:ℝ))).mul he).sqrt)
  have h0 : gaussEntropy 0 = 0 := by simp [gaussEntropy]
  simp only [h0, Real.sqrt_zero, mul_zero, add_zero, Function.comp_def] at hu
  apply hu.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn'
  have hp : (n:ℝ) ≠ 0 := by positivity
  simp [gaussDeviation, mul_div_cancel_left₀ _ hp]

theorem rho_zero (q : ℕ) (hq : 1 ≤ q) :
    Tendsto (fun n : ℕ => gaussRho n (n*q) (1 / ((n*q : ℕ) : ℝ))) atTop (𝓝 0) := by
  have h (t : ℝ) := (tendsto_const_nhds (x := (-1:ℝ))).add
    (((tendsto_const_nhds (x := (1:ℝ))).add (deviation_zero q hq t)).pow 2)
  simpa [gaussRho] using ((h 1).add (h 2)).add (h 3)

theorem solution : ¬ Audit.A3573.claim_9 := by
  rintro ⟨c,hc,h⟩
  obtain ⟨q,hq⟩ := exists_nat_gt (5 / c)
  have hqr : 5 < c * (q:ℝ) := by rwa [div_lt_iff₀ hc, mul_comm] at hq
  have hq1 : 1 ≤ q := Nat.succ_le_of_lt (by_contra fun hn => by
    rw [show q = 0 by omega] at hqr
    norm_num at hqr)
  obtain ⟨p,hp,hr⟩ := ((eventually_ge_atTop 8).and
    ((rho_zero q hq1).eventually_lt_const zero_lt_one)).exists
  have hm : p ≤ p*q := Nat.le_mul_of_pos_right _ hq1
  have hu := h (p*q) p 1 (by omega) hm le_rfl (by omega) (by simpa using hr)
  have hl := matrix_lower (m := p*q) hp (by omega)
  have he := Real.exp_le_exp.mp (hl.trans hu)
  rw [Nat.cast_mul] at he
  nlinarith [mul_lt_mul_of_pos_right hqr (show (0:ℝ) < p by positivity)]

end Sub.S3598
