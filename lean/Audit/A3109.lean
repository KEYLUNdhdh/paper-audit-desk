import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false

namespace Audit.A3109

/-! 一、由导数符号推出单调性的通用引理 -/

theorem yMonoIoc {f g : ℝ → ℝ} (hc : ContinuousOn f (Set.Ioc 0 1))
    (hd : ∀ x, 0 < x → x < 1 → HasDerivAt f (g x) x)
    (hp : ∀ x, 0 < x → x < 1 → 0 ≤ g x) : MonotoneOn f (Set.Ioc 0 1) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Ioc 0 1) hc ?_ ?_
  · intro x hx
    rw [interior_Ioc] at hx
    exact (hd x hx.1 hx.2).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    exact hp x hx.1 hx.2

theorem yAntiIoc {f g : ℝ → ℝ} (hc : ContinuousOn f (Set.Ioc 0 1))
    (hd : ∀ x, 0 < x → x < 1 → HasDerivAt f (g x) x)
    (hp : ∀ x, 0 < x → x < 1 → g x ≤ 0) : AntitoneOn f (Set.Ioc 0 1) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Ioc 0 1) hc ?_ ?_
  · intro x hx
    rw [interior_Ioc] at hx
    exact (hd x hx.1 hx.2).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    exact hp x hx.1 hx.2

theorem yMonoIci {f g : ℝ → ℝ} (hc : ContinuousOn f (Set.Ici 1))
    (hd : ∀ x, 1 < x → HasDerivAt f (g x) x)
    (hp : ∀ x, 1 < x → 0 ≤ g x) : MonotoneOn f (Set.Ici 1) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Ici 1) hc ?_ ?_
  · intro x hx
    rw [interior_Ici] at hx
    exact (hd x hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact hp x hx

theorem yAntiIci {f g : ℝ → ℝ} (hc : ContinuousOn f (Set.Ici 1))
    (hd : ∀ x, 1 < x → HasDerivAt f (g x) x)
    (hp : ∀ x, 1 < x → g x ≤ 0) : AntitoneOn f (Set.Ici 1) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Ici 1) hc ?_ ?_
  · intro x hx
    rw [interior_Ici] at hx
    exact (hd x hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact hp x hx

/-- 在 (0,1] 上导数非负，则函数值不超过右端点处的值 -/
theorem yMaxIoc {f g : ℝ → ℝ} (hd : ∀ x, 0 < x → HasDerivAt f (g x) x)
    (hp : ∀ x, 0 < x → x < 1 → 0 ≤ g x) : ∀ t, 0 < t → t ≤ 1 → f t ≤ f 1 := by
  intro t ht ht1
  rcases eq_or_lt_of_le ht1 with rfl | ht1
  · exact le_rfl
  · exact yMonoIoc (fun x hx => (hd x (Set.mem_Ioc.1 hx).1).continuousAt.continuousWithinAt)
      (fun x hx _ => hd x hx) hp
      (Set.mem_Ioc.2 ⟨ht, ht1.le⟩) (Set.mem_Ioc.2 ⟨zero_lt_one, le_refl 1⟩) ht1.le

/-- 在 (0,1] 上导数非正，则函数值不小于右端点处的值 -/
theorem yMinIoc {f g : ℝ → ℝ} (hd : ∀ x, 0 < x → HasDerivAt f (g x) x)
    (hp : ∀ x, 0 < x → x < 1 → g x ≤ 0) : ∀ t, 0 < t → t ≤ 1 → f 1 ≤ f t := by
  intro t ht ht1
  rcases eq_or_lt_of_le ht1 with rfl | ht1
  · exact le_rfl
  · exact yAntiIoc (fun x hx => (hd x (Set.mem_Ioc.1 hx).1).continuousAt.continuousWithinAt)
      (fun x hx _ => hd x hx) hp
      (Set.mem_Ioc.2 ⟨ht, ht1.le⟩) (Set.mem_Ioc.2 ⟨zero_lt_one, le_refl 1⟩) ht1.le

theorem yMinIci {f g : ℝ → ℝ} (hd : ∀ x, 0 < x → HasDerivAt f (g x) x)
    (hp : ∀ x, 1 < x → 0 ≤ g x) : ∀ t, 1 ≤ t → f 1 ≤ f t := fun t ht =>
  yMonoIci (fun x hx => (hd x (by
    have := Set.mem_Ici.1 hx
    linarith)).continuousAt.continuousWithinAt) (fun x hx => hd x (by linarith)) hp
    (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht

theorem yMaxIci {f g : ℝ → ℝ} (hd : ∀ x, 0 < x → HasDerivAt f (g x) x)
    (hp : ∀ x, 1 < x → g x ≤ 0) : ∀ t, 1 ≤ t → f t ≤ f 1 := fun t ht =>
  yAntiIci (fun x hx => (hd x (by
    have := Set.mem_Ici.1 hx
    linarith)).continuousAt.continuousWithinAt) (fun x hx => hd x (by linarith)) hp
    (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht

theorem yMinOne {f g : ℝ → ℝ} (hd : ∀ x, 0 < x → HasDerivAt f (g x) x)
    (h1 : ∀ x, 0 < x → x < 1 → g x ≤ 0) (h2 : ∀ x, 1 < x → 0 ≤ g x) :
    ∀ t, 0 < t → f 1 ≤ f t := by
  intro t ht
  by_cases ht1 : t ≤ 1
  · exact yMinIoc hd h1 t ht ht1
  · exact yMinIci hd h2 t (by linarith)

theorem yMaxOne {f g : ℝ → ℝ} (hd : ∀ x, 0 < x → HasDerivAt f (g x) x)
    (h1 : ∀ x, 0 < x → x < 1 → 0 ≤ g x) (h2 : ∀ x, 1 < x → g x ≤ 0) :
    ∀ t, 0 < t → f t ≤ f 1 := by
  intro t ht
  by_cases ht1 : t ≤ 1
  · exact yMaxIoc hd h1 t ht ht1
  · exact yMaxIci hd h2 t (by linarith)

/-! 二、基本函数的导数 -/

theorem ypowSplit (x v : ℝ) (hx : 0 < x) : x ^ (v + 1) = x ^ (v - 1) * x ^ 2 := by
  rw [show (v + 1 : ℝ) = (v - 1) + 2 by ring, Real.rpow_add hx, Real.rpow_two]

theorem yInvPow (v x : ℝ) (hx : 0 < x) : x ^ (-v - 1) = (x ^ (v + 1))⁻¹ := by
  rw [show (-v - 1 : ℝ) = -(v + 1) by ring, Real.rpow_neg hx.le]

theorem yHasDerivId (x : ℝ) : HasDerivAt (fun y : ℝ => y) 1 x := by
  exact hasDerivAt_id x

theorem yHasDerivRatio (v x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y => ((1 - v) + v * y) / y ^ v)
      (v * (1 - v) * (x - 1) / x ^ (v + 1)) x := by
  have hEq : (fun y : ℝ => ((1 - v) + v * y) / y ^ v)
      =ᶠ[nhds x] fun y => (1 - v) * y ^ (-v) + v * y ^ (1 - v) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [div_eq_mul_inv, Real.rpow_neg hy.le, Real.rpow_sub hy, Real.rpow_one, div_eq_mul_inv]
    ring
  rw [hEq.hasDerivAt_iff]
  have h1 : HasDerivAt (fun y => y ^ (-v)) ((-v) * x ^ (-v - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have h2 : HasDerivAt (fun y => y ^ (1 - v)) ((1 - v) * x ^ (1 - v - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  refine (h1.const_mul (1 - v)).add (h2.const_mul v) |>.congr_deriv ?_
  have e1 : x ^ (1 - v - 1) = (x ^ v)⁻¹ := by
    rw [show (1 - v - 1 : ℝ) = -v by ring, Real.rpow_neg hx.le]
  have e2 : x ^ (-v - 1) = (x ^ v * x)⁻¹ := by
    rw [show (-v - 1 : ℝ) = -(v + 1) by ring, Real.rpow_neg hx.le, Real.rpow_add hx, Real.rpow_one]
  have e3 : x ^ (v + 1) = x ^ v * x := by rw [Real.rpow_add hx, Real.rpow_one]
  rw [e1, e2, e3]
  have hvv : x ^ v ≠ 0 := by positivity
  have hvx : x ^ v * x ≠ 0 := by positivity
  field_simp
  ring

theorem yHasDerivRatio' (v x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y => ((1 - v) + v * y) / y ^ v)
      (v * (1 - v) * ((x - 1) * x ^ (-v - 1))) x := by
  refine (yHasDerivRatio v x hx).congr_deriv ?_
  rw [yInvPow v x hx]
  have hxv : x ^ (v + 1) ≠ 0 := by positivity
  field_simp

theorem yHasDerivSq (x : ℝ) : HasDerivAt (fun y : ℝ => (y - 1) ^ 2) (2 * (x - 1)) x := by
  have h0 : HasDerivAt (fun y : ℝ => y - 1) 1 x := (yHasDerivId x).sub_const 1
  have h1 := h0.pow 2
  refine h1.congr_deriv ?_
  ring

theorem yHasDerivU (v x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => v * (1 - v) * (y - 1) ^ 2 / y)
      (v * (1 - v) * (x - 1) * (x + 1) / x ^ 2) x := by
  have h1 := ((yHasDerivSq x).const_mul (v * (1 - v))).div (yHasDerivId x) hx.ne'
  refine h1.congr_deriv ?_
  field_simp
  ring

theorem yHasDerivExpU (v x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => Real.exp (v * (1 - v) * (y - 1) ^ 2 / y))
      (Real.exp (v * (1 - v) * (x - 1) ^ 2 / x) *
        (v * (1 - v) * (x - 1) * (x + 1) / x ^ 2)) x :=
  (Real.hasDerivAt_exp _).comp x (yHasDerivU v x hx)

theorem yHasDerivA (v x : ℝ) :
    HasDerivAt (fun y : ℝ => v * (1 - v) * (y - 1) ^ 2 / 2) (v * (1 - v) * (x - 1)) x := by
  refine ((yHasDerivSq x).const_mul (v * (1 - v))).div_const 2 |>.congr_deriv ?_
  ring

theorem yHasDerivExpA (v x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (v * (1 - v) * (y - 1) ^ 2 / 2))
      (Real.exp (v * (1 - v) * (x - 1) ^ 2 / 2) * (v * (1 - v) * (x - 1))) x :=
  (Real.hasDerivAt_exp _).comp x (yHasDerivA v x)

theorem yHasDerivB (v x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => v * (1 - v) * (1 / y - 1) ^ 2 / 2) (v * (1 - v) * (x - 1) / x ^ 3) x := by
  simp only [one_div, pow_two]
  have h0 : HasDerivAt (fun y : ℝ => y⁻¹ - 1) (-(x ^ 2)⁻¹ - 0) x :=
    (hasDerivAt_inv hx.ne').sub (hasDerivAt_const x 1)
  have h1 : HasDerivAt (fun y : ℝ => (y⁻¹ - 1) * (y⁻¹ - 1))
      ((-(x ^ 2)⁻¹ - 0) * (x⁻¹ - 1) + (x⁻¹ - 1) * (-(x ^ 2)⁻¹ - 0)) x := h0.mul h0
  have h2 : HasDerivAt (fun y : ℝ => v * (1 - v) * ((y⁻¹ - 1) * (y⁻¹ - 1)))
      (v * (1 - v) * ((-(x ^ 2)⁻¹ - 0) * (x⁻¹ - 1) + (x⁻¹ - 1) * (-(x ^ 2)⁻¹ - 0))) x :=
    h1.const_mul (v * (1 - v))
  have h3 : HasDerivAt (fun y : ℝ => v * (1 - v) * ((y⁻¹ - 1) * (y⁻¹ - 1)) / 2)
      (v * (1 - v) * ((-(x ^ 2)⁻¹ - 0) * (x⁻¹ - 1) + (x⁻¹ - 1) * (-(x ^ 2)⁻¹ - 0)) / 2) x :=
    h2.div_const 2
  refine h3.congr_deriv ?_
  field_simp
  ring

theorem yHasDerivExpB (v x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => Real.exp (v * (1 - v) * (1 / y - 1) ^ 2 / 2))
      (Real.exp (v * (1 - v) * (1 / x - 1) ^ 2 / 2) * (v * (1 - v) * (x - 1) / x ^ 3)) x :=
  (Real.hasDerivAt_exp _).comp x (yHasDerivB v x hx)

theorem yHasDerivBig (v x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => v * (1 - v) * (y - 1) ^ 2 / 2 * y ^ (-v - 1))
      (v * (1 - v) / 2 * (2 * (x - 1) * x ^ (-v - 1) + (x - 1) ^ 2 * (-(v + 1)) * x ^ (-v - 2))) x := by
  have h2 : HasDerivAt (fun y : ℝ => y ^ (-v - 1)) ((-v - 1) * x ^ (-v - 1 - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  refine (((yHasDerivSq x).const_mul (v * (1 - v))).div_const 2).mul h2 |>.congr_deriv ?_
  rw [show (-v - 1 - 1 : ℝ) = -v - 2 by ring]
  ring

theorem yHasDerivSmall (v x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => v * (1 - v) * (y - 1) ^ 2 / 2 * ((y + 1) / 2) ^ (-v - 1))
      (v * (1 - v) * (x - 1) * ((x + 1) / 2) ^ (-v - 2) * ((1 - v) * x + v + 3) / 4) x := by
  have hm : (0:ℝ) < (x + 1) / 2 := by linarith
  have h3 : HasDerivAt (fun y : ℝ => (y + 1) / 2) (1 / 2) x := by
    refine ((yHasDerivId x).add_const 1).div_const 2 |>.congr_deriv ?_
    ring
  have hp : HasDerivAt (fun z : ℝ => z ^ (-v - 1)) ((-v - 1) * ((x + 1) / 2) ^ (-v - 1 - 1))
      ((x + 1) / 2) := Real.hasDerivAt_rpow_const (Or.inl hm.ne')
  have h5 := hp.comp x h3
  have h4 : HasDerivAt (fun y : ℝ => ((y + 1) / 2) ^ (-v - 1))
      ((-v - 1) * ((x + 1) / 2) ^ (-v - 1 - 1) * (1 / 2)) x := by
    refine h5.congr_of_eventuallyEq ?_
    filter_upwards [] with y
    rfl
  refine (((yHasDerivSq x).const_mul (v * (1 - v))).div_const 2).mul h4 |>.congr_deriv ?_
  rw [show (-v - 1 - 1 : ℝ) = -v - 2 by ring]
  have hs : ((x + 1) / 2 : ℝ) ^ (-v - 1) = ((x + 1) / 2) ^ (-v - 2) * ((x + 1) / 2) := by
    rw [show (-v - 1 : ℝ) = (-v - 2) + 1 by ring, Real.rpow_add hm, Real.rpow_one]
  rw [hs]
  field_simp
  ring

/-! 三、指数与对数的不等式工具 -/

theorem yLogGe (y : ℝ) (hy : -1 < y) : y / (1 + y) ≤ Real.log (1 + y) := by
  have hpos : (0:ℝ) < 1 + y := by linarith
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < (1 + y)⁻¹ by positivity)
  rw [Real.log_inv] at h
  have h2 : (1 + y)⁻¹ - 1 = -y / (1 + y) := by
    field_simp
    ring
  rw [h2] at h
  have h4 := mul_le_mul_of_nonneg_right h hpos.le
  have h3 : -y / (1 + y) * (1 + y) = -y := by field_simp
  rw [h3] at h4
  rw [div_le_iff₀ hpos]
  linarith

theorem yExpGe2 (x : ℝ) (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => Real.exp y - 1 - y - y ^ 2 / 2)
      (Real.exp y - 1 - y) y := by
    intro y
    refine (((Real.hasDerivAt_exp y).sub (hasDerivAt_const y 1)).sub (yHasDerivId y)).sub
      (((yHasDerivId y).pow 2).div_const 2) |>.congr_deriv ?_
    ring
  have hmono : MonotoneOn (fun y : ℝ => Real.exp y - 1 - y - y ^ 2 / 2) (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y => Real.exp y - 1 - y)
      (convex_Ici 0) ?_ ?_ ?_
    · exact (show Continuous (fun z : ℝ => Real.exp z - 1 - z - z ^ 2 / 2) from by fun_prop).continuousOn
    · intro y hy
      rw [interior_Ici] at hy
      exact (hd y).hasDerivWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      linarith [Real.add_one_le_exp y]
  have h := hmono (Set.mem_Ici.2 (le_refl 0)) (Set.mem_Ici.2 hx) hx
  norm_num at h
  linarith

theorem yExpLeInv (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => Real.exp y * (1 - y)) (-Real.exp y * y) y := by
    intro y
    have h0 : HasDerivAt (fun y : ℝ => 1 - y) (0 - 1) y :=
      (hasDerivAt_const y 1).sub (yHasDerivId y)
    have h1 : HasDerivAt (fun y : ℝ => Real.exp y * (1 - y))
        (Real.exp y * (1 - y) + Real.exp y * (0 - 1)) y :=
      (Real.hasDerivAt_exp y).mul h0
    refine h1.congr_deriv ?_
    ring
  have hanti : AntitoneOn (fun y : ℝ => Real.exp y * (1 - y)) (Set.Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun y => -Real.exp y * y)
      (convex_Icc 0 1) ?_ ?_ ?_
    · exact (show Continuous (fun z : ℝ => Real.exp z * (1 - z)) from by fun_prop).continuousOn
    · intro y hy
      rw [interior_Icc] at hy
      exact (hd y).hasDerivWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Real.exp_pos y).le) hy.1.le
  have h := hanti (Set.mem_Icc.2 ⟨le_refl (0:ℝ), by norm_num⟩)
    (Set.mem_Icc.2 ⟨hx0, hx1.le⟩) hx0
  rw [le_div_iff₀ (by linarith : (0:ℝ) < 1 - x)]
  norm_num at h
  nlinarith

theorem yCBound (v w : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hw : w ^ 2 ≤ 1) :
    v * (1 - v) * w ^ 2 / 2 ≤ 1 / 8 := by
  have hc : v * (1 - v) ≤ 1 / 4 := by nlinarith [sq_nonneg (v - 1 / 2)]
  have hc0 : 0 ≤ v * (1 - v) := mul_nonneg hv0 (sub_nonneg.2 hv1)
  have h := mul_le_mul_of_nonneg_left hw hc0
  nlinarith

theorem yGnonneg (v s : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hs0 : 1 / 2 ≤ s) (hs1 : s ≤ 1) :
    2 * (v * (1 - v)) * (s - 1) ^ 2 ≤ 1 - s ^ (v + 1) := by
  have h1 : s ^ (v + 1) ≤ s := by
    calc s ^ (v + 1) ≤ s ^ 1 := Real.rpow_le_rpow_of_exponent_ge (by linarith) hs1 (by linarith)
      _ = s := Real.rpow_one s
  have hc : v * (1 - v) ≤ 1 / 4 := by nlinarith [sq_nonneg (v - 1 / 2)]
  have hc0 : 0 ≤ v * (1 - v) := mul_nonneg hv0 (sub_nonneg.2 hv1)
  have hw : 0 ≤ 1 - s := by linarith
  have hhalf : 1 - s ≤ 1 / 2 := by linarith
  have hprod : v * (1 - v) * (1 - s) ≤ (1 / 4) * (1 / 2) :=
    mul_le_mul hc hhalf hw (by norm_num)
  have hsq : (1 - s) ^ 2 ≤ 1 - s := by nlinarith [mul_nonneg hw (show 0 ≤ 1 - (1 - s) by linarith)]
  have hstep : v * (1 - v) * (s - 1) ^ 2 ≤ 1 - s := by
    calc v * (1 - v) * (s - 1) ^ 2 = (v * (1 - v) * (1 - s)) * (1 - s) := by ring
      _ ≤ ((1 / 4) * (1 / 2)) * (1 - s) := mul_le_mul_of_nonneg_right hprod hw
      _ ≤ 1 - s := by nlinarith
  nlinarith

theorem yLogDivAnti (x r₁ r₂ : ℝ) (hx : 0 ≤ x) (hr : r₁ < r₂) (h1 : 0 < 1 + r₁ * x)
    (h0 : r₂ < 0 ∨ 0 < r₁) :
    Real.log (1 + r₂ * x) / r₂ ≤ Real.log (1 + r₁ * x) / r₁ := by
  have hpos : ∀ r, r₁ ≤ r → r ≤ r₂ → 0 < 1 + r * x := by
    intro r hr1 hr2
    have hm : r₁ * x ≤ r * x := mul_le_mul_of_nonneg_right hr1 hx
    linarith
  have hne : ∀ r, r₁ ≤ r → r ≤ r₂ → r ≠ 0 := by
    intro r hr1 hr2 hr0
    rcases h0 with h0 | h0
    · linarith
    · linarith
  have hanti : AntitoneOn (fun r : ℝ => Real.log (1 + r * x) / r) (Set.Icc r₁ r₂) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun r => (x * r / (1 + r * x) - Real.log (1 + r * x)) / r ^ 2) (convex_Icc r₁ r₂) ?_ ?_ ?_
    · have hc1 : ContinuousOn (fun r : ℝ => Real.log (1 + r * x)) (Set.Icc r₁ r₂) :=
        ContinuousOn.log (continuousOn_const.add (continuousOn_id.mul_const x))
          (fun r hr => (hpos r hr.1 hr.2).ne')
      exact hc1.div continuousOn_id (fun r hr => hne r hr.1 hr.2)
    · intro r hr
      rw [interior_Icc] at hr
      have hp : 1 + r * x ≠ 0 := (hpos r hr.1.le hr.2.le).ne'
      have hn : r ≠ 0 := hne r hr.1.le hr.2.le
      have hl : HasDerivAt (fun z : ℝ => Real.log z) ((1 + r * x)⁻¹) (1 + r * x) :=
        Real.hasDerivAt_log hp
      have hd0 : HasDerivAt (fun s : ℝ => 1 + s * x) x r := by
        refine ((yHasDerivId r).mul_const x).const_add 1 |>.congr_deriv ?_
        ring
      have h5 := hl.comp r hd0
      have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 + s * x)) ((1 + r * x)⁻¹ * x) r := by
        refine h5.congr_of_eventuallyEq ?_
        filter_upwards [] with s
        rfl
      have hd2 := hd1.div (yHasDerivId r) hn
      refine hd2.hasDerivWithinAt.congr_deriv ?_
      field_simp
    · intro r hr
      rw [interior_Icc] at hr
      have hg := yLogGe (r * x) (by have := hpos r hr.1.le hr.2.le; linarith)
      have hn : x * r / (1 + r * x) - Real.log (1 + r * x) ≤ 0 := by
        rw [show x * r / (1 + r * x) = r * x / (1 + r * x) by ring]
        linarith
      exact div_nonpos_of_nonpos_of_nonneg hn (sq_nonneg r)
  exact hanti (Set.mem_Icc.2 ⟨le_refl r₁, hr.le⟩) (Set.mem_Icc.2 ⟨hr.le, le_refl r₂⟩) hr.le

theorem yExpRAnti (x r₁ r₂ : ℝ) (hx : 0 ≤ x) (hr : r₁ < r₂) (h1 : 0 < 1 + r₁ * x)
    (h0 : r₂ < 0 ∨ 0 < r₁) :
    (1 + r₂ * x) ^ (1 / r₂) ≤ (1 + r₁ * x) ^ (1 / r₁) := by
  have h2 : 0 < 1 + r₂ * x := by
    have hm : r₁ * x ≤ r₂ * x := mul_le_mul_of_nonneg_right hr.le hx
    linarith
  have e1 : (1 + r₁ * x) ^ (1 / r₁) = Real.exp (Real.log (1 + r₁ * x) / r₁) := by
    rw [one_div, Real.rpow_def_of_pos h1, div_eq_mul_inv]
  have e2 : (1 + r₂ * x) ^ (1 / r₂) = Real.exp (Real.log (1 + r₂ * x) / r₂) := by
    rw [one_div, Real.rpow_def_of_pos h2, div_eq_mul_inv]
  rw [e1, e2]
  exact Real.exp_le_exp.2 (yLogDivAnti x r₁ r₂ hx hr h1 h0)

theorem yExpRNegLe (y r₁ : ℝ) (hy0 : 0 ≤ y) (hy1 : y < 1) (hr₁0 : -1 ≤ r₁) (hr₁ : r₁ < 0) :
    (1 + r₁ * y) ^ (1 / r₁) ≤ 1 / (1 - y) := by
  have hE : (1 + (-1 : ℝ) * y) ^ (1 / (-1 : ℝ)) = 1 / (1 - y) := by
    rw [show (1 + (-1 : ℝ) * y : ℝ) = 1 - y by ring, show (1 / (-1 : ℝ) : ℝ) = -1 by norm_num,
      Real.rpow_neg (by linarith : (0:ℝ) ≤ 1 - y), Real.rpow_one, one_div]
  rcases hr₁0.eq_or_lt with rfl | hr₁0
  · exact hE.le
  · have h := yExpRAnti y (-1 : ℝ) r₁ hy0 hr₁0 (by linarith) (Or.inl hr₁)
    rw [hE] at h
    exact h

theorem yExpRPosGe (y r₂ : ℝ) (hy0 : 0 ≤ y) (hr₂0 : 0 < r₂) (hr₂1 : r₂ ≤ 1) :
    1 + y ≤ (1 + r₂ * y) ^ (1 / r₂) := by
  have hE : (1 + (1 : ℝ) * y) ^ (1 / (1 : ℝ)) = 1 + y := by
    rw [one_mul, div_one, Real.rpow_one]
  rcases hr₂1.eq_or_lt with rfl | hr₂1
  · exact hE.ge
  · have h := yExpRAnti y r₂ 1 hy0 hr₂1 (by positivity) (Or.inr hr₂0)
    rw [hE] at h
    exact h

/-- t ≥ 1 时 (1/t - 1)² ≤ 1 -/
theorem yInvSqLe (t : ℝ) (ht : 0 < t) (hin : 1 / t ≤ 1) : (1 / t - 1) ^ 2 ≤ 1 := by
  have hq : (0:ℝ) ≤ 1 / t := by positivity
  have hn : 0 ≤ 1 - 1 / t := by linarith
  have hw1 : 1 - 1 / t ≤ 1 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hw1 hn]

/-! 四、论文各条结论的证明 -/

theorem yLem22core (v x : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hx : 0 < x) :
    1 ≤ x ^ (v - 1) * (x + 1) := by
  by_cases hx1 : x ≤ 1
  · calc 1 ≤ x ^ (v - 1) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx hx1 (by linarith)
      _ ≤ x ^ (v - 1) * (x + 1) := le_mul_of_one_le_right (by positivity) (by linarith)
  · have hxb : 1 ≤ x := by linarith
    have hsplit : x ^ (v - 1) * x = x ^ v := by
      rw [Real.rpow_sub hx v 1, Real.rpow_one, div_mul_cancel₀ _ hx.ne']
    calc 1 ≤ x ^ v := Real.one_le_rpow hxb hv0
      _ = x ^ (v - 1) * x := hsplit.symm
      _ ≤ x ^ (v - 1) * (x + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem yThm21 (v t : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (ht : 0 < t) :
    ((1 - v) + v * t) / t ^ v ≤ Real.exp (v * (1 - v) * (t - 1) ^ 2 / t) := by
  have hc : 0 ≤ v * (1 - v) := mul_nonneg hv0 (sub_nonneg.2 hv1)
  have hE : ∀ x, 0 < x → 1 ≤ Real.exp (v * (1 - v) * (x - 1) ^ 2 / x) := fun x hx =>
    Real.one_le_exp (div_nonneg (mul_nonneg hc (sq_nonneg (x - 1))) hx.le)
  have hC : ∀ x, 0 < x → 1 ≤ (x + 1) * Real.exp (v * (1 - v) * (x - 1) ^ 2 / x) * x ^ (v - 1) := by
    intro x hx
    calc 1 ≤ Real.exp (v * (1 - v) * (x - 1) ^ 2 / x) * (x ^ (v - 1) * (x + 1)) :=
          one_le_mul_of_one_le_of_one_le (hE x hx) (yLem22core v x hv0 hv1 hx)
      _ = (x + 1) * Real.exp (v * (1 - v) * (x - 1) ^ 2 / x) * x ^ (v - 1) := by ring
  have hd : ∀ x, 0 < x → HasDerivAt
      (fun y : ℝ => ((1 - v) + v * y) / y ^ v - Real.exp (v * (1 - v) * (y - 1) ^ 2 / y))
      (v * (1 - v) * ((x - 1) *
        (1 - (x + 1) * Real.exp (v * (1 - v) * (x - 1) ^ 2 / x) * x ^ (v - 1))) / x ^ (v + 1)) x := by
    intro x hx
    rw [ypowSplit x v hx]
    refine ((yHasDerivRatio v x hx).sub (yHasDerivExpU v x hx)).congr_deriv ?_
    rw [ypowSplit x v hx]
    have h1 : x ^ (v - 1) ≠ 0 := by positivity
    have h2 : x ^ 2 ≠ 0 := by positivity
    have h3 : x ^ (v - 1) * x ^ 2 ≠ 0 := by positivity
    field_simp
  have h1 : ∀ x, 0 < x → x < 1 → 0 ≤ v * (1 - v) * ((x - 1) *
        (1 - (x + 1) * Real.exp (v * (1 - v) * (x - 1) ^ 2 / x) * x ^ (v - 1))) / x ^ (v + 1) := by
    intro x hx hx1
    exact div_nonneg (mul_nonneg hc (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hx1.le)
      (sub_nonpos.2 (hC x hx)))) (by positivity)
  have h2 : ∀ x, 1 < x → v * (1 - v) * ((x - 1) *
        (1 - (x + 1) * Real.exp (v * (1 - v) * (x - 1) ^ 2 / x) * x ^ (v - 1))) / x ^ (v + 1) ≤ 0 := by
    intro x hx
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hx.le) (sub_nonpos.2 (hC x (by linarith)))))
      (by positivity)
  have hres : ((1 - v) + v * t) / t ^ v - Real.exp (v * (1 - v) * (t - 1) ^ 2 / t)
      ≤ ((1 - v) + v * 1) / 1 ^ v - Real.exp (v * (1 - v) * (1 - 1) ^ 2 / 1) :=
    yMaxOne hd h1 h2 t ht
  have h0 : ((1 - v) + v * 1) / 1 ^ v - Real.exp (v * (1 - v) * (1 - 1) ^ 2 / 1) = 0 := by simp
  rw [h0] at hres
  linarith

theorem yLem22 (v t : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (ht : 0 < t) :
    1 ≤ t ^ (v - 1) * (t + 1) * Real.exp (v * (1 - v) * (t - 1) ^ 2 / t) := by
  have hA : 1 ≤ t ^ (v - 1) * (t + 1) := yLem22core v t hv0 hv1 ht
  have hE : 1 ≤ Real.exp (v * (1 - v) * (t - 1) ^ 2 / t) :=
    Real.one_le_exp (div_nonneg (mul_nonneg (mul_nonneg hv0 (sub_nonneg.2 hv1)) (sq_nonneg _)) ht.le)
  calc 1 ≤ (t ^ (v - 1) * (t + 1)) * Real.exp (v * (1 - v) * (t - 1) ^ 2 / t) :=
        one_le_mul_of_one_le_of_one_le hA hE
    _ = t ^ (v - 1) * (t + 1) * Real.exp (v * (1 - v) * (t - 1) ^ 2 / t) := by ring

theorem yLem25 (v x : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hx : 0 < x) (hx1 : x ≤ 1) :
    x ^ (v + 1) * Real.exp (v * (1 - v) * (x - 1) ^ 2 / 2) ≤ 1 := by
  have hlog : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx
  have hv1p : 0 ≤ v + 1 := by linarith
  have hc0 : 0 ≤ v * (1 - v) := mul_nonneg hv0 (sub_nonneg.2 hv1)
  have h1 : (v + 1) * Real.log x ≤ (v + 1) * (x - 1) := mul_le_mul_of_nonneg_left hlog hv1p
  have hc : v * (1 - v) ≤ 1 / 4 := by nlinarith [sq_nonneg (v - 1 / 2)]
  have hw0 : 0 ≤ 1 - x := by linarith
  have hb0 : 0 ≤ v * (1 - v) * (1 - x) := mul_nonneg hc0 hw0
  have hbound : v * (1 - v) * (1 - x) / 2 ≤ 1 / 8 := by
    have h1' : v * (1 - v) * (1 - x) ≤ 1 / 4 := by
      have := mul_le_mul_of_nonneg_right hc hw0
      linarith
    linarith
  have hkey : v * (1 - v) * (x - 1) ^ 2 / 2 ≤ 1 * (1 - x) := by
    rw [show (x - 1) ^ 2 = (1 - x) ^ 2 by ring]
    calc v * (1 - v) * (1 - x) ^ 2 / 2 = (v * (1 - v) * (1 - x) / 2) * (1 - x) := by ring
      _ ≤ (1 / 8) * (1 - x) := mul_le_mul_of_nonneg_right hbound hw0
      _ ≤ 1 * (1 - x) := by nlinarith
  have hvx : v * (x - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv0 (sub_nonpos.2 hx1)
  rw [Real.rpow_def_of_pos hx, mul_comm (Real.log x) (v + 1), ← Real.exp_add, Real.exp_le_one_iff]
  linarith

theorem yHasDerivF1 (v x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => ((1 - v) + v * y) / y ^ v - Real.exp (v * (1 - v) * (y - 1) ^ 2 / 2))
      (v * (1 - v) * ((1 - x) * (Real.exp (v * (1 - v) * (x - 1) ^ 2 / 2) - x ^ (-v - 1)))) x := by
  refine ((yHasDerivRatio v x hx).sub (yHasDerivExpA v x)).congr_deriv ?_
  rw [yInvPow v x hx]
  have hxv : x ^ (v + 1) ≠ 0 := by positivity
  field_simp
  ring

theorem yHasDerivF2 (v x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => ((1 - v) + v * y) / y ^ v - Real.exp (v * (1 - v) * (1 / y - 1) ^ 2 / 2))
      (v * (1 - v) * ((1 - x) * (Real.exp (v * (1 - v) * (1 / x - 1) ^ 2 / 2) - x ^ (2 - v))) / x ^ 3) x := by
  refine ((yHasDerivRatio v x hx).sub (yHasDerivExpB v x hx)).congr_deriv ?_
  have e : x ^ (v + 1) = x ^ 3 / x ^ (2 - v) := by
    conv_rhs => rw [← Real.rpow_natCast x 3, ← Real.rpow_sub hx]
    congr 1
    ring
  rw [e]
  have hx3 : x ^ 3 ≠ 0 := by positivity
  have hx2v : x ^ (2 - v) ≠ 0 := by positivity
  have hxden : x ^ 3 / x ^ (2 - v) ≠ 0 := by positivity
  field_simp
  ring

theorem yThm24a (v t : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1) :
    Real.exp (v * (1 - v) * (t - 1) ^ 2 / 2) ≤ ((1 - v) + v * t) / t ^ v := by
  have hc : 0 ≤ v * (1 - v) := mul_nonneg hv0 (sub_nonneg.2 hv1)
  have hsign : ∀ x, 0 < x → x < 1 →
      v * (1 - v) * ((1 - x) * (Real.exp (v * (1 - v) * (x - 1) ^ 2 / 2) - x ^ (-v - 1))) ≤ 0 := by
    intro x hx hx1
    have hL : Real.exp (v * (1 - v) * (x - 1) ^ 2 / 2) ≤ x ^ (-v - 1) := by
      have h := yLem25 v x hv0 hv1 hx hx1.le
      have hxp : 0 < x ^ (v + 1) := by positivity
      rw [yInvPow v x hx, ← one_div, le_div_iff₀ hxp]
      rw [mul_comm]
      exact h
    exact mul_nonpos_of_nonneg_of_nonpos hc
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hx1.le) (sub_nonpos.2 hL))
  have hres : ((1 - v) + v * 1) / 1 ^ v - Real.exp (v * (1 - v) * (1 - 1) ^ 2 / 2)
      ≤ ((1 - v) + v * t) / t ^ v - Real.exp (v * (1 - v) * (t - 1) ^ 2 / 2) :=
    yMinIoc (fun x hx => yHasDerivF1 v x hx) hsign t ht ht1
  have h0 : ((1 - v) + v * 1) / 1 ^ v - Real.exp (v * (1 - v) * (1 - 1) ^ 2 / 2) = 0 := by simp
  rw [h0] at hres
  linarith

theorem yThm24d (v t : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (ht1 : 1 ≤ t) :
    ((1 - v) + v * t) / t ^ v ≤ Real.exp (v * (1 - v) * (t - 1) ^ 2 / 2) := by
  have ht : 0 < t := by linarith
  have hc : 0 ≤ v * (1 - v) := mul_nonneg hv0 (sub_nonneg.2 hv1)
  have hsign : ∀ x, 1 < x →
      v * (1 - v) * ((1 - x) * (Real.exp (v * (1 - v) * (x - 1) ^ 2 / 2) - x ^ (-v - 1))) ≤ 0 := by
    intro x hx
    have hR : x ^ (-v - 1) ≤ Real.exp (v * (1 - v) * (x - 1) ^ 2 / 2) := by
      calc x ^ (-v - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx.le (by linarith)
        _ ≤ Real.exp (v * (1 - v) * (x - 1) ^ 2 / 2) :=
          Real.one_le_exp (div_nonneg (mul_nonneg hc (sq_nonneg _)) (by norm_num))
    exact mul_nonpos_of_nonneg_of_nonpos hc
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx.le) (sub_nonneg.2 hR))
  have hres : ((1 - v) + v * t) / t ^ v - Real.exp (v * (1 - v) * (t - 1) ^ 2 / 2)
      ≤ ((1 - v) + v * 1) / 1 ^ v - Real.exp (v * (1 - v) * (1 - 1) ^ 2 / 2) :=
    yMaxIci (fun x hx => yHasDerivF1 v x hx) hsign t ht1
  have h0 : ((1 - v) + v * 1) / 1 ^ v - Real.exp (v * (1 - v) * (1 - 1) ^ 2 / 2) = 0 := by simp
  rw [h0] at hres
  linarith

theorem yThm24b (v t : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1) :
    ((1 - v) + v * t) / t ^ v ≤ Real.exp (v * (1 - v) * (1 / t - 1) ^ 2 / 2) := by
  have hc : 0 ≤ v * (1 - v) := mul_nonneg hv0 (sub_nonneg.2 hv1)
  have hsign : ∀ x, 0 < x → x < 1 →
      0 ≤ v * (1 - v) * ((1 - x) * (Real.exp (v * (1 - v) * (1 / x - 1) ^ 2 / 2) - x ^ (2 - v))) / x ^ 3 := by
    intro x hx hx1
    have hR : x ^ (2 - v) ≤ Real.exp (v * (1 - v) * (1 / x - 1) ^ 2 / 2) := by
      calc x ^ (2 - v) ≤ 1 := Real.rpow_le_one hx.le hx1.le (by linarith)
        _ ≤ Real.exp (v * (1 - v) * (1 / x - 1) ^ 2 / 2) :=
          Real.one_le_exp (div_nonneg (mul_nonneg hc (sq_nonneg _)) (by norm_num))
    exact div_nonneg (mul_nonneg hc (mul_nonneg (sub_nonneg.2 hx1.le) (sub_nonneg.2 hR)))
      (by positivity)
  have hres : ((1 - v) + v * t) / t ^ v - Real.exp (v * (1 - v) * (1 / t - 1) ^ 2 / 2)
      ≤ ((1 - v) + v * 1) / 1 ^ v - Real.exp (v * (1 - v) * (1 / 1 - 1) ^ 2 / 2) :=
    yMaxIoc (fun x hx => yHasDerivF2 v x hx) hsign t ht ht1
  have h0 : ((1 - v) + v * 1) / 1 ^ v - Real.exp (v * (1 - v) * (1 / 1 - 1) ^ 2 / 2) = 0 := by simp
  rw [h0] at hres
  linarith

/-- 定理 2.4(ii) 第一个不等式所需的估计：x ≥ 1 时 exp(b) ≤ x^(2-v) -/
theorem yExpBLe (v x : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hx1 : 1 ≤ x) :
    Real.exp (v * (1 - v) * (1 / x - 1) ^ 2 / 2) ≤ x ^ (2 - v) := by
  have hx : 0 < x := by linarith
  have hlogn : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlog : 1 - 1 / x ≤ Real.log x := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < x⁻¹ by positivity)
    rw [Real.log_inv] at h
    have h2 : x⁻¹ - 1 = -(1 - 1 / x) := by
      rw [one_div]
      ring
    rw [h2] at h
    linarith
  have hc0 : (0:ℝ) ≤ v * (1 - v) := mul_nonneg hv0 (sub_nonneg.2 hv1)
  have hc : v * (1 - v) ≤ 1 / 4 := by nlinarith [sq_nonneg (v - 1 / 2)]
  have hin : 1 / x ≤ 1 := (div_le_iff₀ hx).2 (by linarith)
  have hw : 0 ≤ 1 - 1 / x := by linarith
  have hmul := mul_le_mul_of_nonneg_right hc (sq_nonneg (1 / x - 1))
  have hinv0 : (0:ℝ) ≤ 1 / x := by positivity
  have hsq : (1 - 1 / x) * (1 - 1 / x) ≤ (1 - 1 / x) * 1 :=
    mul_le_mul_of_nonneg_left (show 1 - 1 / x ≤ 1 by linarith) hw
  have hb : v * (1 - v) * (1 / x - 1) ^ 2 / 2 ≤ 1 - 1 / x := by nlinarith [hc0]
  have e : x ^ (2 - v) = Real.exp ((2 - v) * Real.log x) := by
    rw [Real.rpow_def_of_pos hx]
    ring
  rw [e]
  have hlog2 : 1 - 1 / x ≤ (2 - v) * Real.log x := by
    have h3 : (1:ℝ) * Real.log x ≤ (2 - v) * Real.log x :=
      mul_le_mul_of_nonneg_right (by linarith) hlogn
    linarith
  exact Real.exp_le_exp.2 (by linarith)

theorem yThm24c (v t : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (ht1 : 1 ≤ t) :
    Real.exp (v * (1 - v) * (1 / t - 1) ^ 2 / 2) ≤ ((1 - v) + v * t) / t ^ v := by
  have ht : 0 < t := by linarith
  have hc : 0 ≤ v * (1 - v) := mul_nonneg hv0 (sub_nonneg.2 hv1)
  have hsign : ∀ x, 1 < x →
      0 ≤ v * (1 - v) * ((1 - x) * (Real.exp (v * (1 - v) * (1 / x - 1) ^ 2 / 2) - x ^ (2 - v))) / x ^ 3 := by
    intro x hx
    have hR : Real.exp (v * (1 - v) * (1 / x - 1) ^ 2 / 2) ≤ x ^ (2 - v) := yExpBLe v x hv0 hv1 hx.le
    exact div_nonneg (mul_nonneg hc
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hx.le) (sub_nonpos.2 hR))) (by positivity)
  have hres : ((1 - v) + v * 1) / 1 ^ v - Real.exp (v * (1 - v) * (1 / 1 - 1) ^ 2 / 2)
      ≤ ((1 - v) + v * t) / t ^ v - Real.exp (v * (1 - v) * (1 / t - 1) ^ 2 / 2) :=
    yMinIci (fun x hx => yHasDerivF2 v x hx) hsign t ht1
  have h0 : ((1 - v) + v * 1) / 1 ^ v - Real.exp (v * (1 - v) * (1 / 1 - 1) ^ 2 / 2) = 0 := by simp
  rw [h0] at hres
  linarith

theorem yThm24 (v t : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (ht : 0 < t) :
    (t ≤ 1 → Real.exp (v * (1 - v) * (t - 1) ^ 2 / 2) ≤ ((1 - v) + v * t) / t ^ v
        ∧ ((1 - v) + v * t) / t ^ v ≤ Real.exp (v * (1 - v) * (1 / t - 1) ^ 2 / 2))
    ∧ (1 ≤ t → Real.exp (v * (1 - v) * (1 / t - 1) ^ 2 / 2) ≤ ((1 - v) + v * t) / t ^ v
        ∧ ((1 - v) + v * t) / t ^ v ≤ Real.exp (v * (1 - v) * (t - 1) ^ 2 / 2)) :=
  ⟨fun ht1 => ⟨yThm24a v t hv0 hv1 ht ht1, yThm24b v t hv0 hv1 ht ht1⟩,
    fun ht1 => ⟨yThm24c v t hv0 hv1 ht1, yThm24d v t hv0 hv1 ht1⟩⟩

/-- 命题 2.7 的核心：x^(-v-1) ≥ ((x+1)/2)^(-v-2) ((1-v)x + v + 3)/4 -/
theorem yBnonneg (v x : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hx : 0 < x) (hx1 : x < 1) :
    0 ≤ x ^ (-v - 1) - ((x + 1) / 2) ^ (-v - 2) * ((1 - v) * x + v + 3) / 4 := by
  have hm : (0:ℝ) < (x + 1) / 2 := by linarith
  have hxm : x ≤ (x + 1) / 2 := by linarith
  have h1 : x ^ v ≤ ((x + 1) / 2) ^ v := Real.rpow_le_rpow hx.le hxm hv0
  have hvx : v * x ≤ 1 * 1 := mul_le_mul hv1 hx1.le hx.le (by norm_num)
  have hprod : (0:ℝ) ≤ (1 - x) * (1 - v * x) :=
    mul_nonneg (sub_nonneg.2 hx1.le) (sub_nonneg.2 (by linarith))
  have hF2 : x * ((1 - v) * x + v + 3) / 4 ≤ ((x + 1) / 2 : ℝ) * ((x + 1) / 2) := by nlinarith
  have hxv0 : 0 ≤ x ^ v := by positivity
  have hS : ((x + 1) / 2 : ℝ) ^ v * (((x + 1) / 2) * ((x + 1) / 2)) = ((x + 1) / 2) ^ (v + 2) := by
    conv_rhs => rw [show (v + 2 : ℝ) = v + ((2 : ℕ) : ℝ) by norm_num, Real.rpow_add hm]
    rw [Real.rpow_natCast, pow_two]
  have hX : x ^ (v + 1) = x ^ v * x := by
    rw [Real.rpow_add hx, Real.rpow_one]
  have hA : x ^ (v + 1) * (((1 - v) * x + v + 3) / 4) ≤ ((x + 1) / 2) ^ (v + 2) := by
    rw [hX, ← hS]
    calc x ^ v * x * (((1 - v) * x + v + 3) / 4) = x ^ v * (x * ((1 - v) * x + v + 3) / 4) := by ring
      _ ≤ x ^ v * (((x + 1) / 2) * ((x + 1) / 2)) := mul_le_mul_of_nonneg_left hF2 hxv0
      _ ≤ ((x + 1) / 2) ^ v * (((x + 1) / 2) * ((x + 1) / 2)) :=
        mul_le_mul_of_nonneg_right h1 (mul_self_nonneg ((x + 1) / 2 : ℝ))
  rw [yInvPow v x hx, show (-v - 2 : ℝ) = -(v + 2) from by ring, Real.rpow_neg hm.le]
  have hxne : x ^ (v + 1) ≠ 0 := by positivity
  have hsne : ((x + 1) / 2 : ℝ) ^ (v + 2) ≠ 0 := by positivity
  have hmne : x ^ (v + 1) * ((x + 1) / 2) ^ (v + 2) ≠ 0 := mul_ne_zero hxne hsne
  have hmul2 : (((x + 1) / 2) ^ (v + 2) - x ^ (v + 1) * (((1 - v) * x + v + 3) / 4)) /
      (x ^ (v + 1) * ((x + 1) / 2) ^ (v + 2)) =
      (x ^ (v + 1))⁻¹ - (((x + 1) / 2) ^ (v + 2))⁻¹ * ((1 - v) * x + v + 3) / 4 := by
    field_simp
  rw [← hmul2]
  exact div_nonneg (by linarith) (by positivity)

theorem yHasDerivK (v x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => ((1 - v) + v * y) / y ^ v -
        (1 + v * (1 - v) * (y - 1) ^ 2 / 2 * ((y + 1) / 2) ^ (-v - 1)))
      (v * (1 - v) * ((x - 1) * (x ^ (-v - 1) - ((x + 1) / 2) ^ (-v - 2) * ((1 - v) * x + v + 3) / 4))) x := by
  refine ((yHasDerivRatio' v x hx).sub ((hasDerivAt_const x 1).add (yHasDerivSmall v x hx))).congr_deriv ?_
  ring

theorem yHasDerivG (v x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => 1 + v * (1 - v) * (y - 1) ^ 2 / 2 * y ^ (-v - 1) -
        ((1 - v) + v * y) / y ^ v)
      (-(v * (1 - v) / 2) * ((v + 1) * (x - 1) ^ 2 * x ^ (-v - 2))) x := by
  refine ((hasDerivAt_const x 1).add (yHasDerivBig v x hx) |>.sub (yHasDerivRatio' v x hx)).congr_deriv ?_
  have e : x ^ (-v - 1 : ℝ) = x ^ (-v - 2) * x := by
    rw [show (-v - 1 : ℝ) = (-v - 2) + 1 by ring, Real.rpow_add hx, Real.rpow_one]
  rw [e]
  ring

theorem ySignG (v x : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hx : 0 < x) :
    -(v * (1 - v) / 2) * ((v + 1) * (x - 1) ^ 2 * x ^ (-v - 2)) ≤ 0 := by
  have h0 : (0:ℝ) ≤ v * (1 - v) / 2 :=
    div_nonneg (mul_nonneg hv0 (sub_nonneg.2 hv1)) (by norm_num)
  have hb : (0:ℝ) ≤ (v + 1) * (x - 1) ^ 2 * x ^ (-v - 2) :=
    mul_nonneg (mul_nonneg (show 0 ≤ v + 1 by linarith) (sq_nonneg _)) (by positivity)
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 h0) hb

theorem yProp27 (v t : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1) :
    1 + v * (1 - v) * (t - 1) ^ 2 / 2 * ((t + 1) / 2) ^ (-v - 1) ≤ ((1 - v) + v * t) / t ^ v
      ∧ ((1 - v) + v * t) / t ^ v ≤ 1 + v * (1 - v) * (t - 1) ^ 2 / 2 * t ^ (-v - 1) := by
  have hc : 0 ≤ v * (1 - v) := mul_nonneg hv0 (sub_nonneg.2 hv1)
  refine ⟨?_, ?_⟩
  · have hsign : ∀ x, 0 < x → x < 1 →
        v * (1 - v) * ((x - 1) * (x ^ (-v - 1) - ((x + 1) / 2) ^ (-v - 2) * ((1 - v) * x + v + 3) / 4)) ≤ 0 := by
      intro x hx hx1
      exact mul_nonpos_of_nonneg_of_nonpos hc
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx1.le) (yBnonneg v x hv0 hv1 hx hx1))
    have hres : ((1 - v) + v * 1) / 1 ^ v - (1 + v * (1 - v) * (1 - 1) ^ 2 / 2 * ((1 + 1) / 2) ^ (-v - 1))
        ≤ ((1 - v) + v * t) / t ^ v - (1 + v * (1 - v) * (t - 1) ^ 2 / 2 * ((t + 1) / 2) ^ (-v - 1)) :=
      yMinIoc (fun x hx => yHasDerivK v x hx) hsign t ht ht1
    have h0 : ((1 - v) + v * 1) / 1 ^ v - (1 + v * (1 - v) * (1 - 1) ^ 2 / 2 * ((1 + 1) / 2) ^ (-v - 1)) = 0 := by
      simp
    rw [h0] at hres
    linarith
  · have hres : (1 + v * (1 - v) * (1 - 1) ^ 2 / 2 * 1 ^ (-v - 1)) - ((1 - v) + v * 1) / 1 ^ v
        ≤ (1 + v * (1 - v) * (t - 1) ^ 2 / 2 * t ^ (-v - 1)) - ((1 - v) + v * t) / t ^ v :=
      yMinIoc (fun x hx => yHasDerivG v x hx) (fun x hx _ => ySignG v x hv0 hv1 hx) t ht ht1
    have h0 : (1 + v * (1 - v) * (1 - 1) ^ 2 / 2 * 1 ^ (-v - 1)) - ((1 - v) + v * 1) / 1 ^ v = 0 := by
      simp
    rw [h0] at hres
    linarith

theorem yRatioSplit (v x : ℝ) (hx : 0 < x) :
    ((1 - v) + v * x) / x ^ v = (1 - v) * x ^ (-v) + v * x ^ (1 - v) := by
  have e1 : x ^ (-v) = (x ^ v)⁻¹ := Real.rpow_neg hx.le v
  have e2 : x ^ (1 - v) = x / x ^ v := by rw [Real.rpow_sub hx, Real.rpow_one]
  rw [e1, e2]
  have hxv : x ^ v ≠ 0 := by positivity
  field_simp

theorem yInvLeSmall (v t : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1) :
    1 / (1 - v * (1 - v) * (t - 1) ^ 2 / 2)
      ≤ 1 + v * (1 - v) * (t - 1) ^ 2 / 2 * ((t + 1) / 2) ^ (-v - 1) := by
  have hs : (0:ℝ) < (t + 1) / 2 := by linarith
  have hs1 : (t + 1) / 2 ≤ 1 := by linarith
  have hs2 : 1 / 2 ≤ (t + 1) / 2 := by linarith
  have ha : 0 ≤ v * (1 - v) * (t - 1) ^ 2 / 2 :=
    div_nonneg (mul_nonneg (mul_nonneg hv0 (sub_nonneg.2 hv1)) (sq_nonneg _)) (by norm_num)
  have htsq : (t - 1) ^ 2 ≤ 1 := by
    have hm : t * (t - 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.le (by linarith)
    nlinarith
  have hlt : v * (1 - v) * (t - 1) ^ 2 / 2 < 1 :=
    lt_of_le_of_lt (yCBound v (t - 1) hv0 hv1 htsq) (by norm_num)
  have hg : 2 * (v * (1 - v)) * ((t + 1) / 2 - 1) ^ 2 ≤ 1 - ((t + 1) / 2) ^ (v + 1) :=
    yGnonneg v ((t + 1) / 2) hv0 hv1 hs2 hs1
  have heq : v * (1 - v) * (t - 1) ^ 2 / 2 = 2 * (v * (1 - v)) * ((t + 1) / 2 - 1) ^ 2 := by ring
  rw [← heq] at hg
  rw [div_le_iff₀ (by linarith : (0:ℝ) < 1 - v * (1 - v) * (t - 1) ^ 2 / 2)]
  have hS : (0:ℝ) < ((t + 1) / 2) ^ (v + 1) := by positivity
  have hsin : ((t + 1) / 2 : ℝ) ^ (-v - 1) = (((t + 1) / 2) ^ (v + 1))⁻¹ := by
    rw [show (-v - 1 : ℝ) = -(v + 1) by ring, Real.rpow_neg hs.le]
  rw [hsin]
  have hA : 1 ≤ (((t + 1) / 2) ^ (v + 1))⁻¹ * (1 - v * (1 - v) * (t - 1) ^ 2 / 2) := by
    rw [inv_mul_eq_div, one_le_div hS]
    linarith
  nlinarith [mul_nonneg ha (sub_nonneg.2 hA)]

theorem yProp29 (v t : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1) :
    1 + v * (1 - v) * (t - 1) ^ 2 / 2 * t ^ (-v - 1) ≤ Real.exp (v * (1 - v) * (1 / t - 1) ^ 2 / 2)
      ∧ Real.exp (v * (1 - v) * (t - 1) ^ 2 / 2)
        ≤ 1 + v * (1 - v) * (t - 1) ^ 2 / 2 * ((t + 1) / 2) ^ (-v - 1) := by
  have hc : 0 ≤ v * (1 - v) := mul_nonneg hv0 (sub_nonneg.2 hv1)
  have ha : 0 ≤ v * (1 - v) * (t - 1) ^ 2 / 2 := div_nonneg (mul_nonneg hc (sq_nonneg _)) (by norm_num)
  have hb : 0 ≤ v * (1 - v) * (1 / t - 1) ^ 2 / 2 :=
    div_nonneg (mul_nonneg hc (sq_nonneg _)) (by norm_num)
  refine ⟨?_, ?_⟩
  · have hexp := yExpGe2 (v * (1 - v) * (1 / t - 1) ^ 2 / 2) hb
    have e1 : (1 / t - 1 : ℝ) ^ 2 = (t - 1) ^ 2 / t ^ 2 := by
      rw [show (1 / t - 1 : ℝ) = (1 - t) / t by field_simp, div_pow]
      congr 1
      ring
    have e2 : t ^ (1 - v) = t ^ (-v - 1) * t ^ 2 := by
      rw [show (1 - v : ℝ) = (-v - 1) + 2 by ring, Real.rpow_add ht, Real.rpow_two]
    have hid : v * (1 - v) * (1 / t - 1) ^ 2 / 2 * t ^ (1 - v)
        = v * (1 - v) * (t - 1) ^ 2 / 2 * t ^ (-v - 1) := by
      rw [e1, e2]
      have ht2 : t ^ 2 ≠ 0 := by positivity
      field_simp
    have hle : t ^ (1 - v) ≤ 1 := Real.rpow_le_one ht.le ht1 (by linarith)
    have hM : v * (1 - v) * (t - 1) ^ 2 / 2 * t ^ (-v - 1) ≤ v * (1 - v) * (1 / t - 1) ^ 2 / 2 := by
      rw [← hid]
      exact mul_le_of_le_one_right hb hle
    nlinarith
  · have htsq : (t - 1) ^ 2 ≤ 1 := by
      have hm : t * (t - 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.le (by linarith)
      nlinarith
    have hlt : v * (1 - v) * (t - 1) ^ 2 / 2 < 1 :=
      lt_of_le_of_lt (yCBound v (t - 1) hv0 hv1 htsq) (by norm_num)
    have h1 : Real.exp (v * (1 - v) * (t - 1) ^ 2 / 2) ≤ 1 / (1 - v * (1 - v) * (t - 1) ^ 2 / 2) :=
      yExpLeInv _ ha hlt
    have h2 : 1 / (1 - v * (1 - v) * (t - 1) ^ 2 / 2)
        ≤ 1 + v * (1 - v) * (t - 1) ^ 2 / 2 * ((t + 1) / 2) ^ (-v - 1) :=
      yInvLeSmall v t hv0 hv1 ht ht1
    linarith

theorem yLem210 (v : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    v * (1 - v) ≤ (v + 1) / 2 ^ (v + 1) := by
  have hp : (2:ℝ) ^ (v + 1) ≤ (2:ℝ) ^ ((2 : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (show (v:ℝ) + 1 ≤ 2 by linarith)
  rw [Real.rpow_natCast] at hp
  norm_num at hp
  have hpowpos : (0:ℝ) < 2 ^ (v + 1) := by positivity
  have h1 : (v + 1) / 4 ≤ (v + 1) / 2 ^ (v + 1) := by
    rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 4) hpowpos]
    nlinarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ v + 1 by linarith)]
  have h2 : v * (1 - v) ≤ 1 / 4 := by nlinarith [sq_nonneg (v - 1 / 2)]
  have h3 : 1 / 4 ≤ (v + 1) / 4 := by linarith
  linarith

theorem yCore31 (v x : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hx : 0 < x) : 0 ≤ x ^ v + x ^ (v - 1) - 1 := by
  by_cases hx1 : x ≤ 1
  · have h1 : 1 ≤ x ^ (v - 1) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx hx1 (by linarith)
    have h2 : 0 ≤ x ^ v := by positivity
    linarith
  · have h1 : 1 ≤ x ^ v := Real.one_le_rpow (by linarith) hv0
    have h2 : 0 ≤ x ^ (v - 1) := by positivity
    linarith

theorem yThm31 (v t : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (ht : 0 < t) :
    ((1 - v) + v * t) / t ^ v ≤ 1 + v * (1 - v) * (t - 1) ^ 2 / t := by
  have hc : 0 ≤ v * (1 - v) := mul_nonneg hv0 (sub_nonneg.2 hv1)
  have hd : ∀ x, 0 < x → HasDerivAt
      (fun y : ℝ => 1 + v * (1 - v) * (y - 1) ^ 2 / y - ((1 - v) + v * y) / y ^ v)
      (v * (1 - v) * ((x - 1) * (x ^ v + x ^ (v - 1) - 1)) / x ^ (v + 1)) x := by
    intro x hx
    refine ((hasDerivAt_const x 1).add (yHasDerivU v x hx)).sub (yHasDerivRatio v x hx) |>.congr_deriv ?_
    have e1 : x ^ (v - 1) = x ^ v / x := by rw [Real.rpow_sub hx v 1, Real.rpow_one]
    have e2 : x ^ (v + 1) = x ^ v * x := by rw [Real.rpow_add hx, Real.rpow_one]
    rw [e1, e2]
    have hxv : x ^ v ≠ 0 := by positivity
    have hx2 : x ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have h1 : ∀ x, 0 < x → x < 1 →
      v * (1 - v) * ((x - 1) * (x ^ v + x ^ (v - 1) - 1)) / x ^ (v + 1) ≤ 0 := by
    intro x hx hx1
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx1.le) (yCore31 v x hv0 hv1 hx))) (by positivity)
  have h2 : ∀ x, 1 < x → 0 ≤ v * (1 - v) * ((x - 1) * (x ^ v + x ^ (v - 1) - 1)) / x ^ (v + 1) := by
    intro x hx
    exact div_nonneg (mul_nonneg hc
      (mul_nonneg (sub_nonneg.2 hx.le) (yCore31 v x hv0 hv1 (by linarith)))) (by positivity)
  have hres : 1 + v * (1 - v) * (1 - 1) ^ 2 / 1 - ((1 - v) + v * 1) / 1 ^ v
      ≤ 1 + v * (1 - v) * (t - 1) ^ 2 / t - ((1 - v) + v * t) / t ^ v :=
    yMinOne hd h1 h2 t ht
  have h0 : 1 + v * (1 - v) * (1 - 1) ^ 2 / 1 - ((1 - v) + v * 1) / 1 ^ v = 0 := by simp
  rw [h0] at hres
  linarith

theorem yLem32 (x r₁ r₂ : ℝ) (hx : 0 < x) (hr0 : 0 < r₁) (hr : r₁ ≤ r₂) (hr1 : r₂ ≤ 1) :
    (1 + r₂ * x) ^ (1 / r₂) ≤ (1 + r₁ * x) ^ (1 / r₁) := by
  rcases eq_or_lt_of_le hr with rfl | hr'
  · exact le_rfl
  · exact yExpRAnti x r₁ r₂ hx.le hr' (by positivity) (Or.inr hr0)

theorem yLem39 (x r₁ r₂ : ℝ) (hx0 : 0 ≤ x) (_hx1 : x ≤ 1) (_hr₁0 : -1 ≤ r₁) (hr : r₁ ≤ r₂)
    (hr₂ : r₂ < 0) (hp : 0 < 1 + r₁ * x) :
    (1 + r₂ * x) ^ (1 / r₂) ≤ (1 + r₁ * x) ^ (1 / r₁) := by
  rcases eq_or_lt_of_le hr with rfl | hr'
  · exact le_rfl
  · exact yExpRAnti x r₁ r₂ hx0 hr' hp (Or.inl hr₂)

theorem yCor33 (v t r : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (ht : 0 < t) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ((1 - v) + v * t) / t ^ v ≤ (1 + r * (v * (1 - v) * (t - 1) ^ 2 / t)) ^ (1 / r) := by
  have hu : 0 ≤ v * (1 - v) * (t - 1) ^ 2 / t :=
    div_nonneg (mul_nonneg (mul_nonneg hv0 (sub_nonneg.2 hv1)) (sq_nonneg _)) ht.le
  have h1 : ((1 - v) + v * t) / t ^ v ≤ 1 + v * (1 - v) * (t - 1) ^ 2 / t := yThm31 v t hv0 hv1 ht
  exact h1.trans (yExpRPosGe (v * (1 - v) * (t - 1) ^ 2 / t) r hu hr0 hr1)

theorem yHasDerivH2 (v x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => 1 + v * (1 - v) * (1 / y - 1) ^ 2 / 2 - ((1 - v) + v * y) / y ^ v)
      (v * (1 - v) * ((1 - x) * (x ^ (2 - v) - 1)) / x ^ 3) x := by
  refine ((hasDerivAt_const x 1).add (yHasDerivB v x hx) |>.sub (yHasDerivRatio v x hx)).congr_deriv ?_
  have e : x ^ (v + 1) = x ^ 3 / x ^ (2 - v) := by
    conv_rhs => rw [← Real.rpow_natCast x 3, ← Real.rpow_sub hx]
    congr 1
    ring
  rw [e]
  have hx3 : x ^ 3 ≠ 0 := by positivity
  have hx2v : x ^ (2 - v) ≠ 0 := by positivity
  have hxden : x ^ 3 / x ^ (2 - v) ≠ 0 := by positivity
  field_simp
  ring

theorem yHasDerivH1 (v x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => 1 + v * (1 - v) * (y - 1) ^ 2 / 2 - ((1 - v) + v * y) / y ^ v)
      (v * (1 - v) * ((x - 1) * (1 - x ^ (-v - 1)))) x := by
  refine ((hasDerivAt_const x 1).add (yHasDerivA v x) |>.sub (yHasDerivRatio v x hx)).congr_deriv ?_
  rw [yInvPow v x hx]
  have hxv : x ^ (v + 1) ≠ 0 := by positivity
  field_simp
  ring

theorem yThm38a (v t : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1) :
    1 / (1 - v * (1 - v) * (t - 1) ^ 2 / 2) ≤ ((1 - v) + v * t) / t ^ v := by
  have h1 := yInvLeSmall v t hv0 hv1 ht ht1
  have h2 := (yProp27 v t hv0 hv1 ht ht1).1
  linarith

theorem yThm38b (v t : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1) :
    ((1 - v) + v * t) / t ^ v ≤ 1 + v * (1 - v) * (1 / t - 1) ^ 2 / 2 := by
  have hc : 0 ≤ v * (1 - v) := mul_nonneg hv0 (sub_nonneg.2 hv1)
  have hsign : ∀ x, 0 < x → x < 1 →
      v * (1 - v) * ((1 - x) * (x ^ (2 - v) - 1)) / x ^ 3 ≤ 0 := by
    intro x hx hx1
    have hR : x ^ (2 - v) ≤ 1 := Real.rpow_le_one hx.le hx1.le (by linarith)
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hx1.le) (sub_nonpos.2 hR))) (by positivity)
  have hres : (1 + v * (1 - v) * (1 / 1 - 1) ^ 2 / 2) - ((1 - v) + v * 1) / 1 ^ v
      ≤ (1 + v * (1 - v) * (1 / t - 1) ^ 2 / 2) - ((1 - v) + v * t) / t ^ v :=
    yMinIoc (fun x hx => yHasDerivH2 v x hx) hsign t ht ht1
  have h0 : (1 + v * (1 - v) * (1 / 1 - 1) ^ 2 / 2) - ((1 - v) + v * 1) / 1 ^ v = 0 := by simp
  rw [h0] at hres
  linarith

theorem yThm38d (v t : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (ht1 : 1 ≤ t) :
    ((1 - v) + v * t) / t ^ v ≤ 1 + v * (1 - v) * (t - 1) ^ 2 / 2 := by
  have ht : 0 < t := by linarith
  have hc : 0 ≤ v * (1 - v) := mul_nonneg hv0 (sub_nonneg.2 hv1)
  have hsign : ∀ x, 1 < x → 0 ≤ v * (1 - v) * ((x - 1) * (1 - x ^ (-v - 1))) := by
    intro x hx
    have hR : x ^ (-v - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx.le (by linarith)
    exact mul_nonneg hc (mul_nonneg (sub_nonneg.2 hx.le) (sub_nonneg.2 (by linarith)))
  have hres : (1 + v * (1 - v) * (1 - 1) ^ 2 / 2) - ((1 - v) + v * 1) / 1 ^ v
      ≤ (1 + v * (1 - v) * (t - 1) ^ 2 / 2) - ((1 - v) + v * t) / t ^ v :=
    yMinIci (fun x hx => yHasDerivH1 v x hx) hsign t ht1
  have h0 : (1 + v * (1 - v) * (1 - 1) ^ 2 / 2) - ((1 - v) + v * 1) / 1 ^ v = 0 := by simp
  rw [h0] at hres
  linarith

theorem yThm38c (v t : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (ht1 : 1 ≤ t) :
    1 / (1 - v * (1 - v) * (1 / t - 1) ^ 2 / 2) ≤ ((1 - v) + v * t) / t ^ v := by
  have ht : 0 < t := by linarith
  have hc : 0 ≤ v * (1 - v) := mul_nonneg hv0 (sub_nonneg.2 hv1)
  have hres : (1 + v * (1 - v) * (t - 1) ^ 2 / 2 * t ^ (-v - 1)) - ((1 - v) + v * t) / t ^ v
      ≤ (1 + v * (1 - v) * (1 - 1) ^ 2 / 2 * 1 ^ (-v - 1)) - ((1 - v) + v * 1) / 1 ^ v :=
    yMaxIci (fun x hx => yHasDerivG v x hx) (fun x hx => ySignG v x hv0 hv1 (by linarith)) t ht1
  have h0 : (1 + v * (1 - v) * (1 - 1) ^ 2 / 2 * 1 ^ (-v - 1)) - ((1 - v) + v * 1) / 1 ^ v = 0 := by
    simp
  rw [h0] at hres
  have hRsplit : ((1 - v) + v * t) / t ^ v = (1 - v) * t ^ (-v) + v * t ^ (1 - v) := yRatioSplit v t ht
  have hmul : t ^ (1 - v) = t ^ (-v) * t := by
    rw [show (1 - v : ℝ) = -v + 1 by ring, Real.rpow_add ht, Real.rpow_one]
  have hle : t ^ (-v) ≤ t ^ (1 - v) := by
    rw [hmul]
    exact le_mul_of_one_le_right (by positivity) ht1
  have hRle : (1 - v) * t ^ (-v) + v * t ^ (1 - v) ≤ t ^ (1 - v) := by
    calc (1 - v) * t ^ (-v) + v * t ^ (1 - v) ≤ (1 - v) * t ^ (1 - v) + v * t ^ (1 - v) :=
          add_le_add (mul_le_mul_of_nonneg_left hle (sub_nonneg.2 hv1)) le_rfl
      _ = t ^ (1 - v) := by rw [← add_mul]; ring
  have hpow' : t ^ (1 - v) / t ^ 2 = t ^ (-v - 1) := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_sub ht]
    congr 1
    ring
  have hprod : ((1 - v) + v * t) / t ^ v / t ^ 2 ≤ t ^ (-v - 1) := by
    rw [← hpow', div_le_div_iff₀ (sq_pos_of_pos ht) (sq_pos_of_pos ht), hRsplit]
    exact mul_le_mul_of_nonneg_right hRle (sq_nonneg t)
  have hprod0 : 0 ≤ v * (1 - v) * (t - 1) ^ 2 / 2 := div_nonneg (mul_nonneg hc (sq_nonneg _)) (by norm_num)
  have hmul2 : v * (1 - v) * (t - 1) ^ 2 / 2 * (((1 - v) + v * t) / t ^ v / t ^ 2)
      ≤ v * (1 - v) * (t - 1) ^ 2 / 2 * t ^ (-v - 1) :=
    mul_le_mul_of_nonneg_left hprod hprod0
  have hid : v * (1 - v) * (t - 1) ^ 2 / 2 * (((1 - v) + v * t) / t ^ v / t ^ 2)
      = v * (1 - v) * (1 / t - 1) ^ 2 / 2 * (((1 - v) + v * t) / t ^ v) := by
    have e1 : (1 / t - 1 : ℝ) ^ 2 = (t - 1) ^ 2 / t ^ 2 := by
      rw [show (1 / t - 1 : ℝ) = (1 - t) / t by field_simp, div_pow]
      congr 1
      ring
    have ht2 : t ^ 2 ≠ 0 := by positivity
    rw [e1]
    field_simp
  rw [hid] at hmul2
  have hin : 1 / t ≤ 1 := (div_le_iff₀ ht).2 (by linarith)
  have hsq : (1 / t - 1) ^ 2 ≤ 1 := yInvSqLe t ht hin
  have hb1 : v * (1 - v) * (1 / t - 1) ^ 2 / 2 < 1 :=
    lt_of_le_of_lt (yCBound v (1 / t - 1) hv0 hv1 hsq) (by norm_num)
  rw [div_le_iff₀ (by linarith : (0:ℝ) < 1 - v * (1 - v) * (1 / t - 1) ^ 2 / 2)]
  nlinarith

theorem yThm38 (v t : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (ht : 0 < t) :
    (t ≤ 1 → 1 / (1 - v * (1 - v) * (t - 1) ^ 2 / 2) ≤ ((1 - v) + v * t) / t ^ v
        ∧ ((1 - v) + v * t) / t ^ v ≤ 1 + v * (1 - v) * (1 / t - 1) ^ 2 / 2)
    ∧ (1 ≤ t → 1 / (1 - v * (1 - v) * (1 / t - 1) ^ 2 / 2) ≤ ((1 - v) + v * t) / t ^ v
        ∧ ((1 - v) + v * t) / t ^ v ≤ 1 + v * (1 - v) * (t - 1) ^ 2 / 2) :=
  ⟨fun ht1 => ⟨yThm38a v t hv0 hv1 ht ht1, yThm38b v t hv0 hv1 ht ht1⟩,
    fun ht1 => ⟨yThm38c v t hv0 hv1 ht1, yThm38d v t hv0 hv1 ht1⟩⟩

theorem yCor310 (v t r₁ r₂ : ℝ) (ht : 0 < t) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hr₁0 : -1 ≤ r₁)
    (hr₁ : r₁ < 0) (hr₂0 : 0 < r₂) (hr₂1 : r₂ ≤ 1) :
    (t ≤ 1 →
        (1 + r₁ * (v * (1 - v) * (t - 1) ^ 2 / 2)) ^ (1 / r₁) ≤ ((1 - v) + v * t) / t ^ v ∧
        ((1 - v) + v * t) / t ^ v ≤ (1 + r₂ * (v * (1 - v) * (1 / t - 1) ^ 2 / 2)) ^ (1 / r₂)) ∧
    (1 ≤ t →
        (1 + r₁ * (v * (1 - v) * (1 / t - 1) ^ 2 / 2)) ^ (1 / r₁) ≤ ((1 - v) + v * t) / t ^ v ∧
        ((1 - v) + v * t) / t ^ v ≤ (1 + r₂ * (v * (1 - v) * (t - 1) ^ 2 / 2)) ^ (1 / r₂)) := by
  have hc : 0 ≤ v * (1 - v) := mul_nonneg hv0 (sub_nonneg.2 hv1)
  have ha : 0 ≤ v * (1 - v) * (t - 1) ^ 2 / 2 := div_nonneg (mul_nonneg hc (sq_nonneg _)) (by norm_num)
  have hb : 0 ≤ v * (1 - v) * (1 / t - 1) ^ 2 / 2 :=
    div_nonneg (mul_nonneg hc (sq_nonneg _)) (by norm_num)
  refine ⟨fun ht1 => ⟨?_, ?_⟩, fun ht1 => ⟨?_, ?_⟩⟩
  · have hm : t * (t - 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.le (by linarith)
    have hsq : (t - 1) ^ 2 ≤ 1 := by nlinarith
    have ha1 : v * (1 - v) * (t - 1) ^ 2 / 2 < 1 :=
      lt_of_le_of_lt (yCBound v (t - 1) hv0 hv1 hsq) (by norm_num)
    exact (yExpRNegLe (v * (1 - v) * (t - 1) ^ 2 / 2) r₁ ha ha1 hr₁0 hr₁).trans
      (yThm38a v t hv0 hv1 ht ht1)
  · exact (yThm38b v t hv0 hv1 ht ht1).trans
      (yExpRPosGe (v * (1 - v) * (1 / t - 1) ^ 2 / 2) r₂ hb hr₂0 hr₂1)
  · have hin : 1 / t ≤ 1 := (div_le_iff₀ ht).2 (by linarith)
    have hsq : (1 / t - 1) ^ 2 ≤ 1 := yInvSqLe t ht hin
    have hb1 : v * (1 - v) * (1 / t - 1) ^ 2 / 2 < 1 :=
      lt_of_le_of_lt (yCBound v (1 / t - 1) hv0 hv1 hsq) (by norm_num)
    exact (yExpRNegLe (v * (1 - v) * (1 / t - 1) ^ 2 / 2) r₁ hb hb1 hr₁0 hr₁).trans
      (yThm38c v t hv0 hv1 ht1)
  · exact (yThm38d v t hv0 hv1 ht1).trans
      (yExpRPosGe (v * (1 - v) * (t - 1) ^ 2 / 2) r₂ ha hr₂0 hr₂1)

/-! 五、论文的十三条标量结论（原样写成命题） -/

/-- 定理 2.1 -/
def claim_1 : Prop := ∀ t v : ℝ, 0 < t → 0 ≤ v → v ≤ 1 →
  ((1 - v) + v * t) / t ^ v ≤ Real.exp (v * (1 - v) * (t - 1) ^ 2 / t)

/-- 引理 2.2 -/
def claim_2 : Prop := ∀ t v : ℝ, 0 < t → 0 ≤ v → v ≤ 1 →
  1 ≤ t ^ (v - 1) * (t + 1) * Real.exp (v * (1 - v) * (t - 1) ^ 2 / t)

/-- 定理 2.4 -/
def claim_3 : Prop := ∀ t v : ℝ, 0 < t → 0 ≤ v → v ≤ 1 →
  (t ≤ 1 → Real.exp (v * (1 - v) * (t - 1) ^ 2 / 2) ≤ ((1 - v) + v * t) / t ^ v
    ∧ ((1 - v) + v * t) / t ^ v ≤ Real.exp (v * (1 - v) * (1 / t - 1) ^ 2 / 2))
  ∧ (1 ≤ t → Real.exp (v * (1 - v) * (1 / t - 1) ^ 2 / 2) ≤ ((1 - v) + v * t) / t ^ v
    ∧ ((1 - v) + v * t) / t ^ v ≤ Real.exp (v * (1 - v) * (t - 1) ^ 2 / 2))

/-- 引理 2.5 -/
def claim_4 : Prop := ∀ t v : ℝ, 0 < t → t ≤ 1 → 0 ≤ v → v ≤ 1 →
  t ^ (v + 1) * Real.exp (v * (1 - v) * (t - 1) ^ 2 / 2) ≤ 1

/-- 命题 2.7 -/
def claim_5 : Prop := ∀ t v : ℝ, 0 < t → t ≤ 1 → 0 ≤ v → v ≤ 1 →
  (1 + v * (1 - v) * (t - 1) ^ 2 / 2 * ((t + 1) / 2) ^ (-v - 1) ≤ ((1 - v) + v * t) / t ^ v
    ∧ ((1 - v) + v * t) / t ^ v ≤ 1 + v * (1 - v) * (t - 1) ^ 2 / 2 * t ^ (-v - 1))

/-- 命题 2.9 -/
def claim_6 : Prop := ∀ t v : ℝ, 0 < t → t ≤ 1 → 0 ≤ v → v ≤ 1 →
  (1 + v * (1 - v) * (t - 1) ^ 2 / 2 * t ^ (-v - 1) ≤ Real.exp (v * (1 - v) * (1 / t - 1) ^ 2 / 2)
    ∧ Real.exp (v * (1 - v) * (t - 1) ^ 2 / 2)
      ≤ 1 + v * (1 - v) * (t - 1) ^ 2 / 2 * ((t + 1) / 2) ^ (-v - 1))

/-- 引理 2.10 -/
def claim_7 : Prop := ∀ v : ℝ, 0 ≤ v → v ≤ 1 → v * (1 - v) ≤ (v + 1) / 2 ^ (v + 1)

/-- 定理 3.1 -/
def claim_8 : Prop := ∀ t v : ℝ, 0 < t → 0 ≤ v → v ≤ 1 →
  ((1 - v) + v * t) / t ^ v ≤ 1 + v * (1 - v) * (t - 1) ^ 2 / t

/-- 引理 3.2 -/
def claim_9 : Prop := ∀ x r₁ r₂ : ℝ, 0 < x → 0 < r₁ → r₁ ≤ r₂ → r₂ ≤ 1 →
  (1 + r₂ * x) ^ (1 / r₂) ≤ (1 + r₁ * x) ^ (1 / r₁)

/-- 推论 3.3 -/
def claim_10 : Prop := ∀ t v r : ℝ, 0 < t → 0 ≤ v → v ≤ 1 → 0 < r → r ≤ 1 →
  ((1 - v) + v * t) / t ^ v ≤ (1 + r * (v * (1 - v) * (t - 1) ^ 2 / t)) ^ (1 / r)

/-- 定理 3.8 -/
def claim_11 : Prop := ∀ t v : ℝ, 0 < t → 0 ≤ v → v ≤ 1 →
  (t ≤ 1 → 1 / (1 - v * (1 - v) * (t - 1) ^ 2 / 2) ≤ ((1 - v) + v * t) / t ^ v
    ∧ ((1 - v) + v * t) / t ^ v ≤ 1 + v * (1 - v) * (1 / t - 1) ^ 2 / 2)
  ∧ (1 ≤ t → 1 / (1 - v * (1 - v) * (1 / t - 1) ^ 2 / 2) ≤ ((1 - v) + v * t) / t ^ v
    ∧ ((1 - v) + v * t) / t ^ v ≤ 1 + v * (1 - v) * (t - 1) ^ 2 / 2)

/-- 引理 3.9 -/
def claim_12 : Prop := ∀ x r₁ r₂ : ℝ, 0 ≤ x → x ≤ 1 → -1 ≤ r₁ → r₁ ≤ r₂ → r₂ < 0 →
  0 < 1 + r₁ * x → (1 + r₂ * x) ^ (1 / r₂) ≤ (1 + r₁ * x) ^ (1 / r₁)

/-- 推论 3.10 -/
def claim_13 : Prop := ∀ t v r₁ r₂ : ℝ, 0 < t → 0 ≤ v → v ≤ 1 → -1 ≤ r₁ → r₁ < 0 →
  0 < r₂ → r₂ ≤ 1 →
  (t ≤ 1 →
      (1 + r₁ * (v * (1 - v) * (t - 1) ^ 2 / 2)) ^ (1 / r₁) ≤ ((1 - v) + v * t) / t ^ v ∧
      ((1 - v) + v * t) / t ^ v ≤ (1 + r₂ * (v * (1 - v) * (1 / t - 1) ^ 2 / 2)) ^ (1 / r₂))
  ∧ (1 ≤ t →
      (1 + r₁ * (v * (1 - v) * (1 / t - 1) ^ 2 / 2)) ^ (1 / r₁) ≤ ((1 - v) + v * t) / t ^ v ∧
      ((1 - v) + v * t) / t ^ v ≤ (1 + r₂ * (v * (1 - v) * (t - 1) ^ 2 / 2)) ^ (1 / r₂))

theorem prove_claim_1 : claim_1 := fun t v ht hv0 hv1 => yThm21 v t hv0 hv1 ht

theorem prove_claim_2 : claim_2 := fun t v ht hv0 hv1 => yLem22 v t hv0 hv1 ht

theorem prove_claim_3 : claim_3 := fun t v ht hv0 hv1 => yThm24 v t hv0 hv1 ht

theorem prove_claim_4 : claim_4 := fun t v ht ht1 hv0 hv1 => yLem25 v t hv0 hv1 ht ht1

theorem prove_claim_5 : claim_5 := fun t v ht ht1 hv0 hv1 => yProp27 v t hv0 hv1 ht ht1

theorem prove_claim_6 : claim_6 := fun t v ht ht1 hv0 hv1 => yProp29 v t hv0 hv1 ht ht1

theorem prove_claim_7 : claim_7 := fun v hv0 hv1 => yLem210 v hv0 hv1

theorem prove_claim_8 : claim_8 := fun t v ht hv0 hv1 => yThm31 v t hv0 hv1 ht

theorem prove_claim_9 : claim_9 := fun x r₁ r₂ hx hr0 hr hr1 => yLem32 x r₁ r₂ hx hr0 hr hr1

theorem prove_claim_10 : claim_10 := fun t v r ht hv0 hv1 hr0 hr1 => yCor33 v t r hv0 hv1 ht hr0 hr1

theorem prove_claim_11 : claim_11 := fun t v ht hv0 hv1 => yThm38 v t hv0 hv1 ht

theorem prove_claim_12 : claim_12 := fun x r₁ r₂ hx0 hx1 hr₁0 hr hr₂ hp =>
  yLem39 x r₁ r₂ hx0 hx1 hr₁0 hr hr₂ hp

theorem prove_claim_13 : claim_13 := fun t v r₁ r₂ ht hv0 hv1 hr₁0 hr₁ hr₂0 hr₂1 =>
  yCor310 v t r₁ r₂ ht hv0 hv1 hr₁0 hr₁ hr₂0 hr₂1

noncomputable def youngGeom {D : Type} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    (A B : D) (v : ℝ) : D :=
  A ^ (1/2 : ℝ) * ((A ^ (-(1/2) : ℝ) * B * A ^ (-(1/2) : ℝ)) ^ v) * A ^ (1/2 : ℝ)

def claim_14 : Prop := ∀ (D : Type) [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    (A B : D) (m l u M v : ℝ), IsStrictlyPositive A → IsStrictlyPositive B →
    0 < m → l < u → 0 ≤ v → v ≤ 1 →
    ((m • (1 : D) ≤ A ∧ A ≤ l • (1 : D) ∧ u • (1 : D) ≤ B ∧ B ≤ M • (1 : D)) ∨
     (m • (1 : D) ≤ B ∧ B ≤ l • (1 : D) ∧ u • (1 : D) ≤ A ∧ A ≤ M • (1 : D))) →
    ∀ r : ℝ, 0 < r → r ≤ 1 →
    (1-v) • A + v • B ≤
      ((1 + r * (4*v*(1-v)*(((M/m+1)^2)/(4*(M/m))-1))) ^ (1/r)) • youngGeom A B v

def claim_15 : Prop := ∀ (D : Type) [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    (A B : D) (m l u M v : ℝ), IsStrictlyPositive A → IsStrictlyPositive B →
    0 < m → l < u → 0 ≤ v → v ≤ 1 →
    ((m • (1 : D) ≤ A ∧ A ≤ l • (1 : D) ∧ u • (1 : D) ≤ B ∧ B ≤ M • (1 : D)) ∨
     (m • (1 : D) ≤ B ∧ B ≤ l • (1 : D) ∧ u • (1 : D) ≤ A ∧ A ≤ M • (1 : D))) →
    ∀ s r : ℝ, -1 ≤ s → s < 0 → 0 < r → r ≤ 1 →
    ((1 + s*(v*(1-v)/2*((M/m-1)/(M/m))^2)) ^ (1/s)) • youngGeom A B v ≤ (1-v) • A + v • B ∧
    (1-v) • A + v • B ≤ ((1 + r*(v*(1-v)/2*(u/l-1)^2)) ^ (1/r)) • youngGeom A B v

open scoped ComplexOrder NNReal

theorem refute_claim_15 : ¬ claim_15 := by
  intro h
  have hp : IsStrictlyPositive (1 : ℂ) := by cfc_tac
  have h4 : IsStrictlyPositive ((4 : ℝ) • (1 : ℂ)) := hp.smul (by norm_num)
  have hle : (2 : ℝ) • (1 : ℂ) ≤ (4 : ℝ) • (1 : ℂ) :=
    smul_le_smul_of_nonneg_right (by norm_num) zero_le_one
  have hh := (h ℂ 1 ((4 : ℝ) • (1 : ℂ)) 1 1 2 4 (1/2) hp h4 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (Or.inl ⟨by simp, by simp, hle, le_rfl⟩)
    (-1) 1 (by norm_num) (by norm_num) (by norm_num) le_rfl).2
  have hs : ((4 : ℝ) • (1 : ℂ)) ^ (1/2 : ℝ) = (2 : ℝ) • (1 : ℂ) := by
    have he : (4 : ℝ≥0) ^ (1/2 : ℝ) = 2 := by
      apply NNReal.eq
      simp only [NNReal.coe_rpow]
      norm_num [← Real.sqrt_eq_rpow] <;> exact (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).2 (by norm_num)
    have he' := CFC.rpow_algebraMap (A := ℂ) (x := (4 : ℝ≥0)) (y := (1/2 : ℝ))
    rw [he] at he'
    norm_num [Algebra.algebraMap_eq_smul_one, NNReal.smul_def] at he' ⊢
    exact he'
  simp only [youngGeom, CFC.one_rpow, one_mul, mul_one, hs, smul_smul, ← add_smul] at hh
  have hr := hh.1
  norm_num [Complex.real_smul] at hr

end Audit.A3109
