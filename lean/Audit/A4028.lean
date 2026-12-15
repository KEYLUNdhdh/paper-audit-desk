import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4028

open Filter MeasureTheory Set Real
open scoped Topology Real BigOperators

def positiveGrid {m n : ℕ} (L : Fin m → Fin n → ℝ) : Prop := ∀ i j, 0 < L i j
noncomputable def rowMass {m n : ℕ} (L : Fin m → Fin n → ℝ) (i : Fin m) := ∑ j, L i j
noncomputable def colMass {m n : ℕ} (L : Fin m → Fin n → ℝ) (j : Fin n) := ∑ i, L i j
noncomputable def totalMass {m n : ℕ} (L : Fin m → Fin n → ℝ) := ∑ i, ∑ j, L i j

noncomputable def balance {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ : ℝ) (f : ℝ → ℝ) :=
  (∑ i, f (rowMass L i)) + (∑ j, f (colMass L j)) - ρ * ∑ i, ∑ j, f (L i j)

theorem row_pos {m n : ℕ} [NeZero n] {L : Fin m → Fin n → ℝ} (h : positiveGrid L)
    (i : Fin m) : 0 < rowMass L i := Finset.sum_pos (fun j _ => h i j) Finset.univ_nonempty

theorem col_pos {m n : ℕ} [NeZero m] {L : Fin m → Fin n → ℝ} (h : positiveGrid L)
    (j : Fin n) : 0 < colMass L j := Finset.sum_pos (fun i _ => h i j) Finset.univ_nonempty

theorem total_pos {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) : 0 < totalMass L :=
  Finset.sum_pos (fun i _ => row_pos h i) Finset.univ_nonempty

noncomputable def bh (x : ℝ) := 1 / (exp x - 1)
noncomputable def ih (x : ℝ) := if x = 0 then 0 else bh (1 / x)
noncomputable def br (x : ℝ) := exp (1 / x) * (1 - 2*x) + 2*x + 1
noncomputable def br1 (x : ℝ) := 2 - exp (1 / x) * (1 / x^2 - 2 / x + 2)
noncomputable def ih1 (x : ℝ) := exp (1 / x) / ((exp (1 / x) - 1)^2 * x^2)
noncomputable def ih2 (x : ℝ) := exp (1 / x) * br x / ((exp (1 / x) - 1)^3 * x^4)
noncomputable def kern {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ u : ℝ) :=
  balance L ρ (fun a => bh (u/a))

theorem exp_minus_pos {x : ℝ} (hx : 0 < x) : 0 < exp x - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hx)
theorem bh_pos {x : ℝ} (hx : 0 < x) : 0 < bh x := one_div_pos.mpr (exp_minus_pos hx)
theorem bh_at_zero : bh 0 = 0 := by simp [bh]
theorem ih_at_zero : ih 0 = 0 := by simp [ih]
theorem ih_pos_eq {x : ℝ} (hx : 0 < x) : ih x = bh (1 / x) := by simp [ih,hx.ne']

theorem exp_recip_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u : ℝ => exp (1/u)) (-(exp (1/x) / x^2)) x := by
  convert (((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id' x) hx.ne').exp) using 1
  simp only [Pi.div_apply]
  ring

theorem hasDbr {x : ℝ} (hx : 0 < x) : HasDerivAt br (br1 x) x := by
  have h2 := (hasDerivAt_id' x).const_mul (2 : ℝ)
  convert (((exp_recip_deriv hx).mul (h2.const_sub 1)).add h2).add_const 1 using 1 <;> try rfl
  unfold br1
  field_simp
  ring

theorem hasDbr1 {x : ℝ} (hx : 0 < x) : HasDerivAt br1 (exp (1/x) / x^4) x := by
  have h := hasDerivAt_id' x
  have h2 := (((hasDerivAt_const x (1 : ℝ)).div (h.pow 2) (pow_ne_zero _ hx.ne')).sub
    ((hasDerivAt_const x (2 : ℝ)).div h hx.ne')).add_const 2
  convert ((exp_recip_deriv hx).mul h2).const_sub 2 using 1 <;> try rfl
  simp only [Pi.div_apply,Pi.pow_apply,Pi.sub_apply]
  field_simp
  ring

theorem hasDih {x : ℝ} (hx : 0 < x) : HasDerivAt ih (ih1 x) x := by
  have he := exp_minus_pos (one_div_pos.mpr hx)
  have hd : HasDerivAt (fun t : ℝ => bh (1/t)) (ih1 x) x := by
    convert ((hasDerivAt_const x (1 : ℝ)).div ((exp_recip_deriv hx).sub_const 1) he.ne') using 1 <;> try rfl
    unfold ih1
    field_simp
    ring
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hx] with t ht using ih_pos_eq ht

theorem hasDih1 {x : ℝ} (hx : 0 < x) : HasDerivAt ih1 (ih2 x) x := by
  have h := exp_recip_deriv hx
  have he := exp_minus_pos (one_div_pos.mpr hx)
  convert h.div (((h.sub_const 1).pow 2).mul ((hasDerivAt_id' x).pow 2)) (mul_ne_zero (pow_ne_zero 2 he.ne') (pow_ne_zero 2 hx.ne')) using 1 <;> try rfl
  unfold ih2 br
  simp only [Pi.mul_apply,Pi.pow_apply]
  field_simp
  ring

theorem ih_zero_limit : Tendsto ih (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => exp x⁻¹) (𝓝[>] 0) atTop :=
    Real.tendsto_exp_atTop.comp tendsto_inv_nhdsGT_zero
  have hl : Tendsto (fun t : ℝ => bh (1/t)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [bh,one_div,sub_eq_add_neg,Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-1) h)
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht using (ih_pos_eq ht).symm

theorem br_limit : Tendsto br atTop (𝓝 0) := by
  have hs := ((Real.hasDerivAt_exp 0).tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)).comp
    tendsto_inv_atTop_nhdsGT_zero
  have he : Tendsto (fun x : ℝ => exp x⁻¹) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (Real.continuous_exp.tendsto 0).comp tendsto_inv_atTop_zero
  simp only [Function.comp_def,zero_add,exp_zero,inv_inv,smul_eq_mul] at hs
  have hh := (he.add_const 1).sub (hs.const_mul 2)
  rw [show (1 : ℝ)+1-2*1 = 0 by norm_num] at hh
  refine hh.congr' (Eventually.of_forall fun x => ?_)
  simp only [br,one_div]
  ring

theorem br1_limit : Tendsto br1 atTop (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have he := hi.rexp
  have hh := (he.mul (((hi.pow 2).sub (hi.const_mul 2)).add_const 2)).const_sub 2
  unfold br1
  simpa only [div_eq_mul_inv,one_mul,← inv_pow,exp_zero,zero_pow (by decide : 2 ≠ 0),
    mul_zero,sub_zero,zero_add,sub_self] using hh

theorem mono_limit_lt {f : ℝ → ℝ} {c : ℝ} (hm : StrictMonoOn f (Ioi 0))
    (hl : Tendsto f atTop (𝓝 c)) {x : ℝ} (hx : 0 < x) : f x < c := by
  have h : f (x+1) ≤ c := by
    apply ge_of_tendsto hl
    filter_upwards [eventually_gt_atTop (x+1)] with t ht
    exact (hm (show x+1 ∈ Ioi (0 : ℝ) from by simp;linarith)
      (show t ∈ Ioi (0 : ℝ) from by simp;linarith) ht).le
  exact lt_of_lt_of_le (hm hx (show 0 < x+1 by linarith) (lt_add_one x)) h

theorem anti_limit_gt {f : ℝ → ℝ} {c : ℝ} (hm : StrictAntiOn f (Ioi 0))
    (hl : Tendsto f atTop (𝓝 c)) {x : ℝ} (hx : 0 < x) : c < f x := by
  have h : c ≤ f (x+1) := by
    apply le_of_tendsto hl
    filter_upwards [eventually_gt_atTop (x+1)] with t ht
    exact (hm (show 0 < x+1 by linarith) (show 0 < t by linarith) ht).le
  exact lt_of_le_of_lt h (hm hx (show 0 < x+1 by linarith) (lt_add_one x))

theorem br_pos {x : ℝ} (hx : 0 < x) : 0 < br x := by
  have hm : StrictMonoOn br1 (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _)
      (fun t ht => (hasDbr1 ht).continuousAt.continuousWithinAt)
    rw [isOpen_Ioi.interior_eq]
    intro t ht
    rw [(hasDbr1 ht).deriv]
    exact div_pos (exp_pos _) (pow_pos ht _)
  have ha : StrictAntiOn br (Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi _)
      (fun t ht => (hasDbr ht).continuousAt.continuousWithinAt)
    rw [isOpen_Ioi.interior_eq]
    intro t ht
    rw [(hasDbr ht).deriv]
    exact mono_limit_lt hm br1_limit ht
  exact anti_limit_gt ha br_limit hx

theorem ih_cont : ContinuousOn ih (Ici 0) := by
  intro x hx
  rcases (mem_Ici.mp hx).eq_or_lt with he|h
  · subst x
    rw [← continuousWithinAt_Ioi_iff_Ici,ContinuousWithinAt,ih_at_zero]
    exact ih_zero_limit
  exact (hasDih h).continuousAt.continuousWithinAt

theorem ih_second {x : ℝ} (hx : 0 < x) : deriv (deriv ih) x = ih2 x := by
  have he : deriv ih =ᶠ[𝓝 x] ih1 := by
    filter_upwards [eventually_gt_nhds hx] with t ht using (hasDih ht).deriv
  exact he.deriv_eq.trans (hasDih1 hx).deriv

theorem ih_convex : StrictConvexOn ℝ (Ici 0) ih := by
  apply strictConvexOn_of_deriv2_pos (convex_Ici _) ih_cont
  rw [interior_Ici]
  intro x hx
  change 0 < deriv (deriv ih) x
  rw [ih_second hx,ih2]
  exact div_pos (mul_pos (exp_pos _) (br_pos hx))
    (mul_pos (pow_pos (exp_minus_pos (one_div_pos.mpr hx)) _) (pow_pos hx _))

def starShapedRight (g : ℝ → ℝ) :=
  ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃v : ℝ⦄, v ∈ Icc 0 1 → g (v*x) ≤ v * g x
def superAddRight (g : ℝ → ℝ) :=
  ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → g x + g y ≤ g (x+y)

theorem convex_star {g : ℝ → ℝ} (hg : ConvexOn ℝ (Ici 0) g) (h0 : g 0 ≤ 0) :
    starShapedRight g := by
  intro x hx v hv
  have hh := hg.2 (mem_Ici.mpr hx) (mem_Ici.mpr le_rfl) hv.1 (sub_nonneg.mpr hv.2)
    (show v + (1-v) = 1 by ring)
  simp only [smul_eq_mul,mul_zero,add_zero] at hh
  exact hh.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hv.2) h0))

theorem star_super {g : ℝ → ℝ} (hg : starShapedRight g) : superAddRight g := by
  intro x y hx hy
  by_cases h : x+y = 0
  · have h' := hg (x := 0) le_rfl (v := 0) (by simp)
    simp only [zero_mul] at h'
    rw [h,show x = 0 by linarith,show y = 0 by linarith]
    exact add_le_of_nonpos_left h'
  have hp : 0 < x+y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm h)
  have h1 := hg hp.le (show x/(x+y) ∈ Icc (0:ℝ) 1 from
    ⟨div_nonneg hx hp.le,(div_le_one hp).mpr (by linarith)⟩)
  have h2 := hg hp.le (show y/(x+y) ∈ Icc (0:ℝ) 1 from
    ⟨div_nonneg hy hp.le,(div_le_one hp).mpr (by linarith)⟩)
  rw [div_mul_cancel₀ _ h] at h1 h2
  exact (add_le_add h1 h2).trans_eq (by rw [← add_mul,← add_div,div_self h,one_mul])

def claim_1 : Prop :=
  ∀ g : ℝ → ℝ, (ConvexOn ℝ (Ici 0) g → g 0 ≤ 0 → starShapedRight g) ∧
    (starShapedRight g → superAddRight g)

theorem prove_claim_1 : claim_1 := fun _ => ⟨convex_star,star_super⟩

def claim_2 : Prop :=
  (∀ x : ℝ, 0 < x → HasDerivAt ih (ih1 x) x ∧ deriv (deriv ih) x = ih2 x ∧
     HasDerivAt br (br1 x) x ∧ HasDerivAt br1 (exp (1/x) / x^4) x ∧
      0 < exp (1/x) / x^4) ∧
  Tendsto br1 atTop (𝓝 0) ∧ Tendsto br atTop (𝓝 0) ∧ Tendsto ih (𝓝[>] 0) (𝓝 0) ∧
  ConvexOn ℝ (Ici 0) ih ∧ starShapedRight ih ∧ superAddRight ih

theorem prove_claim_2 : claim_2 :=
  ⟨fun _ hx => ⟨hasDih hx,ih_second hx,hasDbr hx,hasDbr1 hx,div_pos (exp_pos _) (pow_pos hx _)⟩,
    br1_limit,br_limit,ih_zero_limit,ih_convex.convexOn,
    convex_star ih_convex.convexOn ih_at_zero.le,
    star_super (convex_star ih_convex.convexOn ih_at_zero.le)⟩

theorem bh_avg_lt {x a b : ℝ} (hx : 0 < x) (ha : 0 < a) (hab : a < b) :
    bh (x/a) < a * (bh (x/b) / b) := by
  have hb := ha.trans hab
  have hap := div_pos ha hx
  have hbp := div_pos hb hx
  have h := ih_convex.secant_strict_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hap.le)
    (mem_Ici.mpr hbp.le) hap.ne' hbp.ne' (div_lt_div_of_pos_right hab hx)
  rw [ih_at_zero,sub_zero,sub_zero,sub_zero,sub_zero,ih_pos_eq hap,ih_pos_eq hbp,one_div,one_div,inv_div,inv_div] at h
  field_simp at h ⊢
  linarith

theorem bh_avg_le {x a b : ℝ} (hx : 0 < x) (ha : 0 < a) (hab : a ≤ b) :
    bh (x/a) ≤ a * (bh (x/b) / b) := by
  rcases hab.eq_or_lt with rfl|h
  · rw [mul_div_cancel₀ _ ha.ne']
  exact (bh_avg_lt hx ha h).le

theorem bh_sum {n : ℕ} [NeZero n] {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {x : ℝ} (hx : 0 < x) :
    (∑ i, bh (x/a i)) ≤ bh (x / (∑ i, a i)) := by
  have hp := Finset.sum_pos (s := Finset.univ) (f := a) (fun i _ => ha i) Finset.univ_nonempty
  refine (Finset.sum_le_sum (fun i _ => bh_avg_le hx (ha i)
    (Finset.single_le_sum (s := Finset.univ) (f := a) (fun i _ => (ha i).le)
      (Finset.mem_univ i)))).trans_eq ?_
  rw [← Finset.sum_mul,mul_div_cancel₀ _ hp.ne']

theorem bh_sum_lt {n : ℕ} (hn : 1 < n) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    {x : ℝ} (hx : 0 < x) : (∑ i, bh (x/a i)) < bh (x / (∑ i, a i)) := by
  have : NeZero n := ⟨by omega⟩
  have hp := Finset.sum_pos (s := Finset.univ) (f := a) (fun i _ => ha i) Finset.univ_nonempty
  have hlt (i : Fin n) : a i < ∑ j, a j := by
    have he : (Finset.univ.erase i).Nonempty := Finset.card_pos.mp (by simp;omega)
    have h := Finset.sum_pos (s := Finset.univ.erase i) (f := a) (fun j _ => ha j) he
    have h' := Finset.sum_erase_add Finset.univ a (Finset.mem_univ i)
    linarith
  refine (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun i _ => bh_avg_lt hx (ha i) (hlt i))).trans_eq ?_
  rw [← Finset.sum_mul,mul_div_cancel₀ _ hp.ne']

noncomputable def allTerms {m n : ℕ} (L : Fin m → Fin n → ℝ) (u : ℝ) :=
  ∑ i, ∑ j, bh (u / L i j)

theorem terms_pos {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) {u : ℝ} (hu : 0 < u) : 0 < allTerms L u :=
  Finset.sum_pos (fun i _ => Finset.sum_pos
    (fun j _ => bh_pos (div_pos hu (h i j))) Finset.univ_nonempty) Finset.univ_nonempty

theorem rows_ge {m n : ℕ} [NeZero n] {L : Fin m → Fin n → ℝ} (h : positiveGrid L)
    {u : ℝ} (hu : 0 < u) : allTerms L u ≤ ∑ i, bh (u / rowMass L i) :=
  Finset.sum_le_sum fun i _ => bh_sum (h i) hu

theorem cols_ge {m n : ℕ} [NeZero m] {L : Fin m → Fin n → ℝ} (h : positiveGrid L)
    {u : ℝ} (hu : 0 < u) : allTerms L u ≤ ∑ j, bh (u / colMass L j) := by
  rw [allTerms,Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ => bh_sum (fun i => h i j) hu

theorem kern_ge {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) {ρ u : ℝ} (hr : ρ ≤ 2) (hu : 0 < u) : 0 ≤ kern L ρ u := by
  change 0 ≤ (∑ i, bh (u / rowMass L i)) + (∑ j, bh (u / colMass L j)) - ρ * allTerms L u
  linarith [rows_ge h hu,cols_ge h hu,mul_le_mul_of_nonneg_right hr (terms_pos h hu).le]

theorem kern_gt {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) {ρ u : ℝ} (hr : ρ ≤ 2) (hu : 0 < u)
    (hd : ρ < 2 ∨ 1 < m ∨ 1 < n) : 0 < kern L ρ u := by
  change 0 < (∑ i, bh (u / rowMass L i)) + (∑ j, bh (u / colMass L j)) - ρ * allTerms L u
  have hp := terms_pos h hu
  have hl := mul_le_mul_of_nonneg_right hr hp.le
  have hrow := rows_ge h hu
  have hcol := cols_ge h hu
  rcases hd with h'|hm|hn
  · linarith [mul_lt_mul_of_pos_right h' hp]
  · have he : allTerms L u < ∑ j, bh (u / colMass L j) := by
      rw [allTerms,Finset.sum_comm]
      exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ =>
        bh_sum_lt hm (fun i => h i j) hu
    linarith
  have he : allTerms L u < ∑ i, bh (u / rowMass L i) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => bh_sum_lt hn (h i) hu
  linarith

def claim_3 : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ x : ℝ, 0 < x →
    (∑ i, bh (x / rowMass L i)) + (∑ j, bh (x / colMass L j)) ≥ 2 * allTerms L x

theorem prove_claim_3 : claim_3 := by
  intro m n _ _ L h x hx
  linarith [rows_ge h hx,cols_ge h hx]

def proofStep3919_4 : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ x : ℝ, 0 < x →
    (∑ i, bh (x / rowMass L i)) + (∑ j, bh (x / colMass L j)) > 2 * allTerms L x

theorem refute_proofStep3919_4 : ¬ proofStep3919_4 := by
  intro h
  have he := h 1 1 (fun _ _ => 1) (fun _ _ => one_pos) 1 one_pos
  simp [rowMass,colMass,allTerms] at he
  linarith

theorem kern_eq_zero :
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ x : ℝ, 0 < x → (kern L 2 x = 0 ↔ m = 1 ∧ n = 1) := by
  intro m n hm hn L h x hx
  constructor
  · intro e
    by_contra hd
    have hm' := hm.out
    have hn' := hn.out
    exact (kern_gt h le_rfl hx (by omega)).ne' e
  rintro ⟨rfl,rfl⟩
  simp [kern,balance,rowMass,colMass]
  ring

def optimalConstantsR : Prop :=
  ∀ c : ℝ, (∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ x : ℝ, 0 < x → (∑ i, bh (x / rowMass L i)) + (∑ j, bh (x / colMass L j))
      ≥ c * allTerms L x) ↔ c ≤ 2

theorem prove_optimalConstantsR : optimalConstantsR := by
  intro c
  constructor
  · intro h
    have he := h 1 1 (fun _ _ => 1) (fun _ _ => one_pos) 1 one_pos
    simp [rowMass,colMass,allTerms] at he
    exact le_of_mul_le_mul_right (by linarith : c * bh 1 ≤ 2 * bh 1) (bh_pos one_pos)
  intro hc m n _ _ L h x hx
  exact (mul_le_mul_of_nonneg_right hc (terms_pos h hx).le).trans (prove_claim_3 m n L h x hx)

def canRaiseConstantR : Prop :=
  ∃ c : ℝ, 2 < c ∧ ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ),
    positiveGrid L → ∀ x : ℝ, 0 < x →
    (∑ i, bh (x / rowMass L i)) + (∑ j, bh (x / colMass L j)) ≥ c * allTerms L x

theorem refute_canRaiseConstantR : ¬ canRaiseConstantR := by
  rintro ⟨c,hc,h⟩
  exact (not_le.mpr hc) ((prove_optimalConstantsR c).mp h)

noncomputable def oldTerm (x a : ℝ) := 1 / (x ^ (1/a) - 1)

def claim_5 : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    (∀ i j, L i j ≤ 1) → (∑ i, rowMass L i) = 1 → (∑ j, colMass L j) = 1 →
    ∀ x : ℝ, 1 < x →
    (∑ i, oldTerm x (rowMass L i)) + (∑ j, oldTerm x (colMass L j)) >
      ∑ i, ∑ j, oldTerm x (L i j)

theorem prove_claim_5 : claim_5 := by
  intro m n _ _ L h _ _ _ x hx
  have he : ∀ a, oldTerm x a = bh (log x / a) := by
    intro a
    rw [oldTerm,bh,Real.rpow_def_of_pos (by linarith : 0 < x),← mul_div_assoc,mul_one]
  simp_rw [he]
  exact lt_of_lt_of_le (by linarith [terms_pos h (log_pos hx)] :
    allTerms L (log x) < 2 * allTerms L (log x)) (prove_claim_3 m n L h _ (log_pos hx))

def proofStep3919_6 : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ x y : ℝ, 0 < x → 0 < y →
    (∀ i, (∑ k, bh (x / rowMass L k)) = bh (y / rowMass L i) ∧
      bh (y / rowMass L i) ≥ ∑ j, bh (y / L i j)) ∧
    (∀ j, (∑ k, bh (x / colMass L k)) = bh (y / colMass L j) ∧
      bh (y / colMass L j) ≥ ∑ i, bh (y / L i j))

theorem refute_proofStep3919_6 : ¬ proofStep3919_6 := by
  intro h
  have he := ((h 2 1 (fun _ _ => 1) (fun _ _ => one_pos) 1 1 one_pos one_pos).1 0).1
  simp [rowMass] at he
  linarith [bh_pos (one_pos : (0:ℝ) < 1)]

def separateBoundsR : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ x : ℝ, 0 < x →
    (∀ i, bh (x / rowMass L i) ≥ ∑ j, bh (x / L i j)) ∧
    (∀ j, bh (x / colMass L j) ≥ ∑ i, bh (x / L i j)) ∧
    (1 < m ∨ 1 < n → (∑ i, bh (x / rowMass L i)) + (∑ j, bh (x / colMass L j)) >
      2 * allTerms L x)

theorem prove_separateBoundsR : separateBoundsR := by
  intro m n _ _ L h x hx
  exact ⟨fun i => bh_sum (h i) hx,fun j => bh_sum (fun i => h i j) hx,
    fun hd => sub_pos.mp (kern_gt h (ρ := 2) le_rfl hx (.inr hd))⟩

noncomputable def lg (x : ℝ) := log (Gamma x)
noncomputable def psiR := deriv lg

theorem lg_succ {x : ℝ} (hx : 0 < x) : lg (x+1) = lg x + log x := by
  rw [lg,lg,Gamma_add_one hx.ne',log_mul hx.ne' (Gamma_pos_of_pos hx).ne',add_comm]

theorem hasD_lg {x : ℝ} (hx : 0 < x) : HasDerivAt lg (psiR x) x :=
  (((Real.differentiableAt_Gamma (s := x) fun _ => ne_of_gt (by linarith)).log
    (Gamma_pos_of_pos hx).ne')).hasDerivAt

theorem psiR_succ {x : ℝ} (hx : 0 < x) : psiR (x+1) = psiR x + 1/x := by
  have he : (fun t => lg (t+1)) =ᶠ[𝓝 x] lg + log := by
    filter_upwards [eventually_gt_nhds hx] with t ht using lg_succ ht
  have h := (hasD_lg hx).add (Real.hasDerivAt_log hx.ne')
  rw [psiR,← deriv_comp_add_const,he.deriv_eq,h.deriv,one_div]
  rfl

theorem psiR_one : psiR 1 = -eulerMascheroniConstant := by
  have hg := Real.differentiableAt_Gamma (s := 1) (fun m => ne_of_gt (by linarith))
  rw [psiR,show lg = (fun t => log (Gamma t)) from rfl,deriv.log hg (by simp),Gamma_one,
    div_one,eulerMascheroniConstant_eq_neg_deriv,neg_neg]

theorem psiR_sandwich {x : ℝ} (hx : 0 < x) :
    log x ≤ psiR (x+1) ∧ psiR (x+1) ≤ log (x+1) := by
  have hc : ConvexOn ℝ (Ioi 0) lg := Real.convexOn_log_Gamma
  have hd := (hasD_lg (by positivity : 0 < x+1)).differentiableAt
  have hlo := hc.slope_le_deriv (mem_Ioi.mpr hx) (mem_Ioi.mpr (by positivity : 0 < x+1))
    (by linarith) hd
  have hhi := hc.deriv_le_slope (mem_Ioi.mpr (by positivity : 0 < x+1))
    (mem_Ioi.mpr (by positivity : 0 < x+1+1)) (by linarith) hd
  rw [slope_def_field,lg_succ hx,add_sub_cancel_left,add_sub_cancel_left,div_one] at hlo
  rw [slope_def_field,lg_succ (by positivity : 0 < x+1),add_sub_cancel_left,
    add_sub_cancel_left,div_one] at hhi
  exact ⟨hlo,hhi⟩

theorem log_shift_limit (a : ℝ) :
    Tendsto (fun t : ℝ => log (t+a) - log t) atTop (𝓝 0) := by
  have he : Tendsto (fun t : ℝ => 1+a*t⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_inv_atTop_zero.const_mul a).const_add 1
  have hl := he.log one_ne_zero
  rw [log_one] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),eventually_gt_atTop (-a)] with t ht hta
  rw [← log_div (by linarith) ht.ne',add_div,div_self ht.ne',div_eq_mul_inv]

theorem psi_asymp : Tendsto (fun t : ℝ => psiR (t+1) - log t) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (log_shift_limit 1)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact sub_nonneg.mpr (psiR_sandwich ht).1
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact sub_le_sub (psiR_sandwich ht).2 le_rfl

theorem psi_shift_limit (a : ℝ) :
    Tendsto (fun t : ℝ => psiR ((t+a)+1) - log t) atTop (𝓝 0) := by
  have hh := (psi_asymp.comp (tendsto_atTop_add_const_right atTop a tendsto_id)).add
    (log_shift_limit a)
  simpa only [Function.comp_def,id_eq,sub_add_sub_cancel,zero_add] using hh

theorem psi_scaled_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => psiR (1+a*t) - log t) atTop (𝓝 (log a)) := by
  have hh := (psi_asymp.comp (tendsto_id.const_mul_atTop ha)).add_const (log a)
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [Function.comp_def,id_eq,Real.log_mul ha.ne' ht.ne',add_comm (1 : ℝ) (a*t)]
  ring

theorem psi_sum_eq {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    ∑ k ∈ Finset.range N, ((1 : ℝ) / (k+1:ℝ) - 1 / ((k:ℝ)+1+x)) =
    psiR (1+x) - psiR 1 + (psiR ((N:ℝ)+1) - psiR (((N:ℝ)+x)+1)) := by
  induction N with
  | zero => simp;rw [add_comm x 1];ring
  | succ n ih =>
    have h1 := psiR_succ (show 0 < (n:ℝ)+1 by positivity)
    have h2 := psiR_succ (show 0 < (n:ℝ)+x+1 by positivity)
    rw [Finset.sum_range_succ,ih,Nat.cast_succ,show (n:ℝ)+1+x = n+x+1 by ring,h1,h2]
    ring

theorem psi_hasSum {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun k : ℕ => (1 : ℝ) / (k+1:ℝ) - 1 / ((k:ℝ)+1+x)) (psiR (1+x) - psiR 1) := by
  have hn : ∀ k : ℕ, 0 ≤ (1 : ℝ) / (k+1:ℝ) - 1 / ((k:ℝ)+1+x) :=
    fun k => sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_right hx))
  rw [hasSum_iff_tendsto_nat_of_nonneg hn]
  have h := ((psi_asymp.sub (psi_shift_limit x)).comp tendsto_natCast_atTop_atTop).const_add
    (psiR (1+x) - psiR 1)
  simp only [sub_zero,add_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_def,psi_sum_eq hx]
  ring

noncomputable def rate (a : ℝ) (k : ℕ) := ((k:ℝ)+1)/a
noncomputable def bellTerm (a : ℝ) (k : ℕ) (u : ℝ) := exp (-rate a k * u)
noncomputable def jump (t u : ℝ) := 1 - exp (-t * u)

theorem rate_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < rate a k := by
  unfold rate;positivity

theorem bell_sum {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    HasSum (fun k : ℕ => bellTerm a k u) (bh (u/a)) := by
  have h := div_pos hu ha
  have he := (hasSum_geometric_of_lt_one (exp_pos (-(u/a))).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h))).mul_right (exp (-(u/a)))
  have hh : (1 - exp (-(u/a)))⁻¹ * exp (-(u/a)) = bh (u/a) := by
    rw [bh,exp_neg]
    have hp := exp_pos (u/a)
    have hp' := exp_minus_pos h
    have hx : 1 - (exp (u/a))⁻¹ = (exp (u/a) - 1) / exp (u/a) := by field_simp
    rw [hx,inv_div]
    field_simp
  rw [hh] at he
  apply he.congr_fun
  intro k
  rw [bellTerm,rate,← Real.exp_nat_mul,← exp_add]
  congr 1
  ring

theorem integral_of_pos_series {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {v : ℝ}
    (hi : ∀ k, IntegrableOn (F k) (Ioi 0)) (hp : ∀ k u, 0 < u → 0 ≤ F k u)
    (hs : ∀ u, 0 < u → HasSum (fun k => F k u) (g u))
    (hv : HasSum (fun k => ∫ u in Ioi (0:ℝ), F k u) v) : (∫ u in Ioi (0:ℝ), g u) = v := by
  have hnorm : Summable (fun k => ∫ u in Ioi (0:ℝ), ‖F k u‖) := by
    apply hv.summable.congr
    intro k
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    exact (Real.norm_of_nonneg (hp k u hu)).symm
  refine Eq.trans ?_ ((integral_tsum_of_summable_integral_norm hi hnorm).symm.trans hv.tsum_eq)
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  exact (hs u hu).tsum_eq.symm

theorem jump_nonneg {t u : ℝ} (ht : 0 ≤ t) (hu : 0 < u) : 0 ≤ jump t u := by
  rw [jump,sub_nonneg,exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hu.le

theorem jump_bound {t u : ℝ} (_ht : 0 ≤ t) (_hu : 0 < u) : jump t u ≤ t*u := by
  have h := Real.add_one_le_exp (-t*u)
  unfold jump
  linarith

theorem bell_jump {a t : ℝ} {k : ℕ} (ha : 0 < a) (ht : 0 ≤ t) :
    IntegrableOn (fun u => jump t u * bellTerm a k u) (Ioi (0:ℝ)) ∧
    (∫ u in Ioi (0:ℝ), jump t u * bellTerm a k u) =
      a * (1 / ((k:ℝ)+1) - 1 / ((k:ℝ)+1+a*t)) := by
  have h := rate_pos ha k
  have h' : 0 < rate a k + t := by linarith
  have he : (fun u => jump t u * bellTerm a k u) =
      (fun u => exp (-rate a k * u)) - (fun u => exp (-(rate a k+t)*u)) := by
    ext u
    simp only [Pi.sub_apply,jump,bellTerm,sub_mul,one_mul,← exp_add]
    congr 2
    ring
  have hi := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr h) 0
  have hi' := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr h') 0
  rw [he]
  refine ⟨hi.sub hi',?_⟩
  change (∫ u in Ioi (0:ℝ), exp (-rate a k * u) - exp (-(rate a k+t)*u)) = _
  rw [integral_sub hi hi']
  simp only [integral_exp_mul_Ioi (neg_lt_zero.mpr h),
    integral_exp_mul_Ioi (neg_lt_zero.mpr h'),mul_zero,exp_zero,neg_div_neg_eq]
  rw [rate]
  have hk : 0 < (k:ℝ)+1 := by positivity
  have hk' : 0 < (k:ℝ)+1+a*t := by positivity
  field_simp

theorem psi_integral {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    (∫ u in Ioi (0:ℝ), jump t u * bh (u/a)) = a * (psiR (1+a*t) - psiR 1) := by
  apply integral_of_pos_series (F := fun k u => jump t u * bellTerm a k u)
  · exact fun _ => (bell_jump ha ht).1
  · exact fun _ _ hu => mul_nonneg (jump_nonneg ht hu) (exp_pos _).le
  · exact fun u hu => (bell_sum ha hu).mul_left (jump t u)
  apply ((psi_hasSum (mul_nonneg ha.le ht)).mul_left a).congr_fun
  exact fun _ => (bell_jump ha ht).2

theorem int_u_exp {b : ℝ} (hb : 0 < b) :
    (∫ u in Ioi (0:ℝ), u * exp (-b * u)) = (b^2)⁻¹ := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 1) (by norm_num) (by norm_num) hb
  rw [div_one,div_one,show (1:ℝ)+1 = 2 by norm_num,Real.rpow_neg hb.le,rpow_two,div_one,Gamma_two] at h
  simpa only [rpow_one,mul_one] using h

theorem int_moment_one {a : ℝ} (ha : 0 < a) :
    (∫ u in Ioi (0:ℝ), u * bh (u/a)) = a^2 * (π^2/6) := by
  apply integral_of_pos_series (F := fun k u => u * bellTerm a k u)
  · intro k
    apply Integrable.of_integral_ne_zero
    unfold bellTerm
    rw [int_u_exp (rate_pos ha k)]
    exact inv_ne_zero (pow_ne_zero _ (rate_pos ha k).ne')
  · exact fun _ _ hu => mul_nonneg hu.le (exp_pos _).le
  · exact fun u hu => (bell_sum ha hu).mul_left u
  have hs : HasSum (fun k : ℕ => (1:ℝ) / ((k:ℝ)+1)^2) (π^2/6) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  apply (hs.mul_left (a^2)).congr_fun
  intro k
  unfold bellTerm
  rw [int_u_exp (rate_pos ha k),rate,div_pow,inv_div,mul_one_div]

theorem intable_moment_one {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u => u * bh (u/a)) (Ioi (0:ℝ)) :=
  Integrable.of_integral_ne_zero (by rw [int_moment_one ha];positivity)

theorem intable_jump {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    IntegrableOn (fun u => jump t u * bh (u/a)) (Ioi (0:ℝ)) := by
  have hi := (intable_moment_one ha).const_mul t
  refine hi.mono_nonneg ?_ ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold jump bh
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact mul_nonneg (jump_nonneg ht hu) (bh_pos (div_pos hu ha)).le
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [← mul_assoc t]
  exact mul_le_mul_of_nonneg_right (jump_bound ht hu) (bh_pos (div_pos hu ha)).le

theorem bal_mul {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ c : ℝ) (f : ℝ → ℝ) :
    balance L ρ (fun a => c * f a) = c * balance L ρ f := by
  simp only [balance,← Finset.mul_sum]
  ring

theorem bal_sub {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ : ℝ) (f g : ℝ → ℝ) :
    balance L ρ (fun a => f a - g a) = balance L ρ f - balance L ρ g := by
  simp only [balance,Finset.sum_sub_distrib]
  ring

theorem bal_linear {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ c : ℝ) :
    balance L ρ (fun a => a * c) = (2-ρ) * totalMass L * c := by
  simp only [balance,rowMass,colMass,totalMass,← Finset.sum_mul]
  rw [Finset.sum_comm (f := fun j i => L i j)]
  ring

theorem bal_congr {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) {f g : ℝ → ℝ} (he : ∀ a, 0 < a → f a = g a) :
    balance L ρ f = balance L ρ g := by
  unfold balance
  congr 2
  · exact Finset.sum_congr rfl fun i _ => he _ (row_pos h i)
  · exact Finset.sum_congr rfl fun j _ => he _ (col_pos h j)
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => he _ (h i j)

theorem bal_deriv {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) {f : ℝ → ℝ → ℝ} {f' : ℝ → ℝ} {t : ℝ}
    (hf : ∀ a, 0 < a → HasDerivAt (f a) (f' a) t) :
    HasDerivAt (fun s => balance L ρ (fun a => f a s)) (balance L ρ f') t := by
  unfold balance
  exact ((HasDerivAt.fun_sum fun i _ => hf _ (row_pos h i)).add
    (HasDerivAt.fun_sum fun j _ => hf _ (col_pos h j))).sub
      ((HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => hf _ (h i j)).const_mul ρ)

theorem bal_integral {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) {f : ℝ → ℝ → ℝ} 
    (hf : ∀ a, 0 < a → IntegrableOn (f a) (Ioi 0)) :
    IntegrableOn (fun u => balance L ρ (fun a => f a u)) (Ioi 0) ∧
    (∫ u in Ioi 0, balance L ρ (fun a => f a u)) =
      balance L ρ (fun a => ∫ u in Ioi 0, f a u) := by
  have hi := integrable_finsetSum Finset.univ fun i _ => hf _ (row_pos h i)
  have hj := integrable_finsetSum Finset.univ fun j _ => hf _ (col_pos h j)
  have hk (i) := integrable_finsetSum Finset.univ fun j _ => hf _ (h i j)
  have hl := integrable_finsetSum Finset.univ fun i _ => hk i
  refine ⟨(hi.add hj).sub (hl.const_mul ρ),?_⟩
  have hij := hi.add hj
  simp only [Pi.add_def] at hij
  simp only [balance]
  rw [integral_sub hij (hl.const_mul ρ),integral_add hi hj,integral_const_mul,
    integral_finsetSum _ (fun i _ => hf _ (row_pos h i)),
    integral_finsetSum _ (fun j _ => hf _ (col_pos h j)),
    integral_finsetSum _ (fun i _ => hk i)]
  congr 2
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hf _ (h i j)

theorem kern_weighted {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) {g F : ℝ → ℝ}
    (hf : ∀ a : ℝ, 0 < a → IntegrableOn (fun u => g u * bh (u/a)) (Ioi 0))
    (he : ∀ a : ℝ, 0 < a → (∫ u in Ioi 0, g u * bh (u/a)) = F a) :
    IntegrableOn (fun u => g u * kern L ρ u) (Ioi 0) ∧
    (∫ u in Ioi 0, g u * kern L ρ u) = balance L ρ F := by
  obtain ⟨hi,hv⟩ := bal_integral h ρ hf
  simp only [bal_mul] at hi hv
  exact ⟨hi,hv.trans (bal_congr h ρ he)⟩

noncomputable def capR {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ : ℝ) :=
  π^2/6 * balance L ρ (fun a => a^2)

noncomputable def dR {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ t : ℝ) :=
  balance L ρ (fun a => a * psiR (1+a*t))

noncomputable def startR {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ : ℝ) :=
  -eulerMascheroniConstant * (2-ρ) * totalMass L

theorem kern_int {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) :
    IntegrableOn (fun u => u * kern L ρ u) (Ioi 0) ∧
    (∫ u in Ioi 0, u * kern L ρ u) = capR L ρ := by
  unfold capR
  rw [← bal_mul]
  exact kern_weighted (g := fun u => u) h ρ (fun _ => intable_moment_one)
    fun a ha => (int_moment_one ha).trans (mul_comm _ _)

theorem jump_int {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun u => jump t u * kern L ρ u) (Ioi 0) ∧
    (∫ u in Ioi 0, jump t u * kern L ρ u) = dR L ρ t - startR L ρ := by
  obtain ⟨hi,hv⟩ := kern_weighted h ρ (g := jump t)
    (F := fun a => a * (psiR (1+a*t) - psiR 1)) (fun _ ha => intable_jump ha ht)
    fun _ ha => psi_integral ha ht
  refine ⟨hi,hv.trans ?_⟩
  simp only [mul_sub,bal_sub,bal_linear,psiR_one,dR,startR]
  ring

theorem kern_meas {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ : ℝ) : Measurable (kern L ρ) := by
  unfold kern balance bh
  fun_prop

noncomputable def mTerm (W : ℝ → ℝ) (k : ℕ) (t u : ℝ) :=
  u^k * exp (-t*u) * W u
noncomputable def moment (W : ℝ → ℝ) (k : ℕ) (t : ℝ) :=
  ∫ u in Ioi 0, mTerm W k t u

theorem pow_exp_bound {a t u : ℝ} (k : ℕ) (ha : 0 < a) (ht : a ≤ t) (hu : 0 < u) :
    u^k * exp (-t*u) ≤ (k.factorial : ℝ) / a^k := by
  have hh := (pow_div_factorial_le_exp (a*u) (mul_pos ha hu).le k).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht hu.le))
  rw [mul_pow] at hh
  rw [neg_mul,exp_neg,← div_eq_mul_inv]
  have hh' := (div_le_iff₀ (by positivity : (0:ℝ) < k.factorial)).mp hh
  rw [div_le_div_iff₀ (exp_pos _) (by positivity),mul_comm,mul_comm (k.factorial:ℝ)]
  exact hh'

theorem term_bound {W : ℝ → ℝ} {a t u : ℝ} (k : ℕ) (ha : 0 < a) (ht : a ≤ t) (hu : 0 < u) :
    ‖mTerm W k t u‖ ≤ (k.factorial : ℝ) / a^k * ‖W u‖ := by
  rw [mTerm,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ u^k * exp (-t*u))]
  exact mul_le_mul_of_nonneg_right (pow_exp_bound k ha ht hu) (norm_nonneg _)

theorem term_meas {W : ℝ → ℝ} (hm : Measurable W) (k : ℕ) (t : ℝ) :
    Measurable (mTerm W k t) := by
  unfold mTerm
  fun_prop

theorem term_int {W : ℝ → ℝ} (hm : Measurable W) (hi : IntegrableOn W (Ioi 0))
    (k : ℕ) {t : ℝ} (ht : 0 < t) : IntegrableOn (mTerm W k t) (Ioi 0) := by
  refine (hi.norm.const_mul ((k.factorial:ℝ)/t^k)).mono'
    (term_meas hm k t).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact term_bound k ht le_rfl hu

theorem moment_deriv {W : ℝ → ℝ} (hm : Measurable W) (hi : IntegrableOn W (Ioi 0))
    (k : ℕ) {t : ℝ} (ht : 0 < t) : HasDerivAt (moment W k) (-moment W (k+1) t) t := by
  have ht' := half_pos ht
  unfold moment
  rw [← integral_neg]
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := mTerm W k)
    (F' := fun s u => -mTerm W (k+1) s u) (Ioi_mem_nhds (half_lt_self ht))
    (Eventually.of_forall fun s => (term_meas hm _ s).aestronglyMeasurable)
    (term_int hm hi k ht) (term_meas hm (k+1) t).neg.aestronglyMeasurable _
    (hi.norm.const_mul (((k+1).factorial:ℝ)/(t/2)^(k+1))) _).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    intro s hs
    rw [norm_neg]
    exact term_bound _ ht' (le_of_lt hs) hu
  filter_upwards with u
  intro s _
  convert (((((hasDerivAt_id' s).neg.mul_const u).exp).const_mul (u^k)).mul_const (W u)) using 1 <;> try rfl
  simp only [mTerm,pow_succ,Pi.neg_apply]
  ring

theorem jump_deriv {K : ℝ → ℝ} (hm : Measurable K)
    (hi : IntegrableOn (fun u => u*K u) (Ioi 0))
    {t : ℝ} (ht : 0 < t) (hj : IntegrableOn (fun u => jump t u * K u) (Ioi 0)) :
    HasDerivAt (fun s => ∫ u in Ioi 0, jump s u * K u)
      (moment (fun u => u*K u) 0 t) t := by
  unfold moment
  have hm' : Measurable (fun u => u*K u) := by fun_prop
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s u => jump s u * K u) (F' := mTerm (fun u => u*K u) 0)
    (Ioi_mem_nhds ht) _ hj (term_meas hm' 0 t).aestronglyMeasurable _ hi.norm _).2
  · apply Eventually.of_forall
    intro s
    apply Measurable.aestronglyMeasurable
    unfold jump
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    intro s hs
    simpa using term_bound (W := fun v => v*K v) 0 (show 0 < s from hs) le_rfl hu
  filter_upwards with u
  intro s _
  convert (((((hasDerivAt_id' s).neg.mul_const u).exp).const_sub 1).mul_const (K u)) using 1 <;> try rfl
  simp only [mTerm,pow_zero,Pi.neg_apply]
  ring

theorem jump_zero_limit {K : ℝ → ℝ} (hm : Measurable K)
    (hi : IntegrableOn (fun u => u*K u) (Ioi 0)) :
    Tendsto (fun t => ∫ u in Ioi 0, jump t u * K u) (𝓝[>] 0) (𝓝 0) := by
  have lim := tendsto_integral_filter_of_dominated_convergence
    (F := fun (t u : ℝ) => jump t u * K u) (l := 𝓝[>] (0:ℝ))
    (f := fun _ => (0:ℝ)) (fun u => ‖u*K u‖) (by
      apply Eventually.of_forall
      intro s
      apply Measurable.aestronglyMeasurable
      unfold jump
      fun_prop) (by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 from one_pos))] with t ht ht'
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [norm_mul,norm_mul,Real.norm_of_nonneg (jump_nonneg (le_of_lt ht) hu),
        Real.norm_of_nonneg (le_of_lt hu)]
      exact mul_le_mul_of_nonneg_right ((jump_bound (le_of_lt ht) hu).trans
        (mul_le_of_le_one_left (le_of_lt hu) (le_of_lt ht'))) (norm_nonneg _)) hi.norm (by
      filter_upwards with u
      have hc : Continuous (fun t => jump t u * K u) := by unfold jump; fun_prop
      simpa [jump] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  simpa using lim

theorem mTerm_zero_bound {W : ℝ → ℝ} {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    ‖mTerm W 0 t u‖ ≤ ‖W u‖ := by
  simpa using term_bound (W := W) 0 ht le_rfl hu

theorem moment_zero_limit {W : ℝ → ℝ} (hm : Measurable W) (hi : IntegrableOn W (Ioi 0)) :
    Tendsto (moment W 0) (𝓝[>] 0) (𝓝 (∫ u in Ioi 0, W u)) := by
  refine tendsto_integral_filter_of_dominated_convergence (F := mTerm W 0) (fun u => ‖W u‖)
    (Eventually.of_forall fun s => (term_meas hm 0 s).aestronglyMeasurable) ?_ hi.norm ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact mTerm_zero_bound ht hu
  filter_upwards with u
  have hc : Continuous (fun t => mTerm W 0 t u) := by unfold mTerm; fun_prop
  simpa [mTerm] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

theorem moment_inf_limit {W : ℝ → ℝ} (hm : Measurable W) (hi : IntegrableOn W (Ioi 0)) :
    Tendsto (moment W 0) atTop (𝓝 0) := by
  have lim := tendsto_integral_filter_of_dominated_convergence (F := mTerm W 0)
    (l := atTop) (f := fun _ => (0:ℝ)) (fun u => ‖W u‖)
    (Eventually.of_forall fun s => (term_meas hm 0 s).aestronglyMeasurable) (by
      filter_upwards [eventually_gt_atTop 0] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact mTerm_zero_bound ht hu) hi.norm (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu' : 0 < u := hu
      have hl := tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hu'))
      simpa [mTerm,Function.comp_def,neg_mul] using hl.mul_const (W u))
  rw [integral_zero] at lim
  exact lim

def completelyR (g : ℝ → ℝ) :=
  ∀ (k : ℕ) (t : ℝ), 0 < t → DifferentiableAt ℝ (iteratedDeriv k g) t ∧
    0 ≤ (-1:ℝ)^k * iteratedDeriv k g t

def bernsteinR (g : ℝ → ℝ) :=
  (∀ t, 0 < t → 0 ≤ g t ∧ DifferentiableAt ℝ g t) ∧ completelyR (deriv g)

def logCompletelyR (f : ℝ → ℝ) :=
  (∀ t : ℝ, 0 < t → 0 < f t ∧ DifferentiableAt ℝ (fun x => log (f x)) t) ∧
    ∀ (k : ℕ) (t : ℝ), 0 < t →
      DifferentiableAt ℝ (iteratedDeriv (k+1) (fun x => log (f x))) t ∧
      0 ≤ (-1:ℝ)^(k+1) * iteratedDeriv (k+1) (fun x => log (f x)) t

theorem moment_nonneg {W : ℝ → ℝ} (hw : ∀ u, 0 < u → 0 ≤ W u)
    (k : ℕ) (t : ℝ) : 0 ≤ moment W k t := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hu) _) (exp_pos _).le) (hw u hu)

theorem moment_pos {W : ℝ → ℝ} (hm : Measurable W) (hi : IntegrableOn W (Ioi 0))
    (hw : ∀ u, 0 < u → 0 < W u) (k : ℕ) {t : ℝ} (ht : 0 < t) : 0 < moment W k t := by
  have hp (u : ℝ) (hu : 0 < u) : 0 < mTerm W k t u :=
    mul_pos (mul_pos (pow_pos hu _) (exp_pos _)) (hw u hu)
  have ha : 0 ≤ᵐ[volume.restrict (Ioi 0)] mTerm W k t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using (hp u hu).le
  apply (integral_pos_iff_support_of_nonneg_ae ha (term_int hm hi k ht)).mpr
  refine lt_of_lt_of_le ?_ (measure_mono (show Ioi 0 ⊆ Function.support (mTerm W k t)
    from fun u hu => (hp u hu).ne'))
  rw [Measure.restrict_apply_self,Real.volume_Ioi]
  exact ENNReal.zero_lt_top

theorem moment_eq_deriv {W g : ℝ → ℝ} (hm : Measurable W) (hi : IntegrableOn W (Ioi 0))
    (he : ∀ t, 0 < t → g t = moment W 0 t) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv k g t = (-1:ℝ)^k * moment W k t ∧
    HasDerivAt (iteratedDeriv k g) ((-1:ℝ)^(k+1) * moment W (k+1) t) t := by
  induction k generalizing t with
  | zero =>
    refine ⟨by simp [he t ht],?_⟩
    simp only [iteratedDeriv_zero,Nat.zero_add,pow_one,neg_one_mul]
    apply (moment_deriv hm hi 0 ht).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds ht] with s hs using he s hs
  | succ k ih =>
    rw [iteratedDeriv_succ]
    refine ⟨(ih ht).2.deriv,?_⟩
    rw [pow_succ (-1:ℝ) (k+1),mul_assoc,neg_one_mul]
    apply ((moment_deriv hm hi (k+1) ht).const_mul ((-1:ℝ)^(k+1))).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds ht] with s hs using (ih hs).2.deriv

theorem moment_cm {W g : ℝ → ℝ} (hm : Measurable W) (hi : IntegrableOn W (Ioi 0))
    (hw : ∀ u, 0 < u → 0 ≤ W u) (he : ∀ t, 0 < t → g t = moment W 0 t) :
    completelyR g := by
  intro k t ht
  obtain ⟨eq,hd⟩ := moment_eq_deriv hm hi he k ht
  refine ⟨hd.differentiableAt,?_⟩
  rw [eq,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]
  exact moment_nonneg hw k t

noncomputable def productR {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ : ℝ) (g : ℝ → ℝ) :=
  (∏ i, g (rowMass L i)) * (∏ j, g (colMass L j)) / (∏ i, ∏ j, g (L i j)) ^ ρ

noncomputable def fR {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ t : ℝ) :=
  productR L ρ (fun a => Gamma (1+a*t))
noncomputable def lnR {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ t : ℝ) := log (fR L ρ t)
noncomputable def entropyR {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ : ℝ) :=
  log (productR L ρ (fun a => a ^ a))
noncomputable def weightR {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ u : ℝ) :=
  u * kern L ρ u

theorem prodR_log {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) {g : ℝ → ℝ} (hg : ∀ a, 0 < a → 0 < g a) :
    0 < productR L ρ g ∧ log (productR L ρ g) = balance L ρ (fun a => log (g a)) := by
  have hr := Finset.prod_pos (s := Finset.univ) fun i _ => hg _ (row_pos h i)
  have hc := Finset.prod_pos (s := Finset.univ) fun j _ => hg _ (col_pos h j)
  have hm (i) := Finset.prod_pos (s := Finset.univ) fun j _ => hg _ (h i j)
  have he := Finset.prod_pos (s := Finset.univ) fun i _ => hm i
  have hd := rpow_pos_of_pos he ρ
  refine ⟨div_pos (mul_pos hr hc) hd,?_⟩
  simp only [productR,balance]
  rw [log_div (mul_pos hr hc).ne' hd.ne',log_mul hr.ne' hc.ne',log_rpow he,
    log_prod (fun i _ => (hg _ (row_pos h i)).ne'),
    log_prod (fun j _ => (hg _ (col_pos h j)).ne'),log_prod (fun i _ => (hm i).ne')]
  congr 2
  exact Finset.sum_congr rfl fun i _ => log_prod (fun j _ => (hg _ (h i j)).ne')

theorem entropy_eq {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) :
    entropyR L ρ = balance L ρ (fun a => a * log a) :=
  (prodR_log h ρ (g := fun a => a^a) (fun a ha => rpow_pos_of_pos ha a)).2.trans
    (bal_congr h ρ fun a ha => log_rpow ha a)

theorem fR_log {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 < fR L ρ t ∧ lnR L ρ t = balance L ρ (fun a => lg (1+a*t)) :=
  prodR_log h ρ (g := fun a => Gamma (1+a*t))
    (fun _ ha => Gamma_pos_of_pos (by positivity))

theorem fR_zero {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ : ℝ) : fR L ρ 0 = 1 := by
  simp [fR,productR,Gamma_one]

theorem lnR_D {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (lnR L ρ) (dR L ρ t) t := by
  have hd (a : ℝ) (ha : 0 < a) :
      HasDerivAt (fun s => lg (1+a*s)) (a * psiR (1+a*t)) t := by
    simpa [Function.comp_def,mul_comm] using (hasD_lg (by positivity : 0 < 1+a*t)).comp t
      (((hasDerivAt_id' t).const_mul a).const_add 1)
  apply (bal_deriv (f := fun a s => lg (1+a*s)) (f' := fun a => a * psiR (1+a*t))
    h ρ hd).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with s hs using (fR_log h ρ hs.le).2

theorem fR_D {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fR L ρ) (fR L ρ t * dR L ρ t) t := by
  have hd := (lnR_D h ρ ht).exp
  rw [lnR,exp_log (fR_log h ρ ht.le).1] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with s hs using (exp_log (fR_log h ρ hs.le).1).symm

theorem weight_meas {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ : ℝ) : Measurable (weightR L ρ) :=
  measurable_id.mul (kern_meas L ρ)

theorem dR_D {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (dR L ρ) (moment (weightR L ρ) 0 t) t := by
  have hd := jump_deriv (kern_meas L ρ) (kern_int h ρ).1 ht (jump_int h ρ ht.le).1
  apply (hd.add_const (startR L ρ)).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with s hs
  simp [(jump_int h ρ hs.le).2]

theorem lnR_DD {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv (lnR L ρ)) (moment (weightR L ρ) 0 t) t := by
  apply (dR_D h ρ ht).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with s hs using (lnR_D h ρ hs).deriv

theorem scaled_psi_D {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (fun s => a * psiR (1+a*s)) (a^2 * deriv psiR (1+a*t)) t := by
  let L : Fin 1 → Fin 1 → ℝ := fun _ _ => a
  have he : dR L 1 = fun s => a * psiR (1+a*s) := by
    ext s
    simp [L,dR,balance,rowMass,colMass]
  have hd := dR_D (L := L) (fun _ _ => ha) 1 ht
  rw [he] at hd
  have h := hd.differentiableAt.hasDerivAt
  have e : deriv (fun s => a * psiR (1+a*s)) t = a^2 * deriv psiR (1+a*t) := by
    rw [deriv_const_mul_field,deriv_comp_mul_left a (fun u => psiR (1+u)),
      deriv_comp_const_add,smul_eq_mul,sq,mul_assoc]
  rwa [e] at h

theorem trigamma_integral {x : ℝ} (hx : 0 < x) :
    deriv psiR (1+x) = ∫ u in Ioi 0, u * bh u * exp (-x*u) := by
  have hi : IntegrableOn (fun u => u*bh u) (Ioi 0) := by simpa using intable_moment_one one_pos
  have hj : IntegrableOn (fun u => jump x u * bh u) (Ioi 0) := by
    simpa using intable_jump one_pos hx.le
  have hd := jump_deriv (K := bh) (by unfold bh; fun_prop) hi hx hj
  have he : (fun s => psiR (1+s) - psiR 1) =ᶠ[𝓝 x]
      fun s => ∫ u in Ioi 0, jump s u * bh u := by
    filter_upwards [eventually_gt_nhds hx] with s hs
    simpa using (psi_integral one_pos hs.le).symm
  have hd' := (hd.congr_of_eventuallyEq he).deriv
  rw [deriv_sub_const,deriv_comp_const_add] at hd'
  rw [hd',moment]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  rw [mTerm,pow_zero,one_mul,mul_comm]

noncomputable def ouimetRatioR {m n : ℕ} (α : Fin m → ℝ) (β : Fin n → ℝ)
    (L : Fin m → Fin n → ℝ) (t : ℝ) :=
  (∏ i, Gamma (α i * t + 1)) * (∏ j, Gamma (β j * t + 1)) /
    (∏ i, ∏ j, Gamma (L i j * t + 1))

def ouimetReportedR : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (α : Fin m → ℝ) (β : Fin n → ℝ)
    (L : Fin m → Fin n → ℝ),
    (∀ i, 0 < α i ∧ α i ≤ 1) → (∀ j, 0 < β j ∧ β j ≤ 1) →
    (∀ i j, 0 < L i j ∧ L i j ≤ 1) →
    (∀ i, ∑ j, L i j = α i) → (∀ j, ∑ i, L i j = β j) →
    (∑ i, α i) = (∑ j, β j) → (∑ j, β j) = ∑ i, ∑ j, L i j →
    (∑ i, ∑ j, L i j) = (∑ j, ∑ i, L i j) → (∑ j, ∑ i, L i j) ≤ 1 →
    logCompletelyR (ouimetRatioR α β L)

def claim_7 : Prop := ouimetReportedR

theorem refute_claim_7 : ¬ claim_7 := by
  intro h
  let L : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
  let a : Fin 1 → ℝ := fun _ => 1
  have hg := h 1 1 a a L (fun _ => ⟨one_pos,le_rfl⟩) (fun _ => ⟨one_pos,le_rfl⟩)
    (fun _ _ => ⟨one_pos,le_rfl⟩) (by simp [a,L]) (by simp [a,L]) rfl
    (by simp [a,L]) rfl (by simp [L])
  have hr : ouimetRatioR a a L = fR L 1 := by
    funext t
    simp [ouimetRatioR,fR,productR,a,L,rowMass,colMass,add_comm t]
  rw [hr] at hg
  have he := (hg.2 0 1 one_pos).2
  change 0 ≤ (-1:ℝ)^(0+1:ℕ) * iteratedDeriv (0+1) (lnR L 1) 1 at he
  rw [iteratedDeriv_succ,iteratedDeriv_zero,(lnR_D (L := L) (fun _ _ => one_pos) 1 one_pos).deriv] at he
  simp only [L,dR,balance,rowMass,colMass,Fin.sum_univ_one,one_mul,psiR_succ one_pos,
    psiR_one,div_one,zero_add,pow_one,neg_one_mul] at he
  linarith [eulerMascheroniConstant_lt_two_thirds]

def proofStep3919_8 : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ ρ t : ℝ, 0 < t → 0 < fR L ρ t ∧ lnR L ρ t = balance L ρ (fun a => lg (1+a*t)) ∧
    deriv (lnR L ρ) t = dR L ρ t ∧ deriv (lnR L ρ) t = deriv (fR L ρ) t / fR L ρ t ∧
    deriv (deriv (lnR L ρ)) t = balance L ρ (fun a => a^2 * deriv psiR (1+a*t)) ∧
    deriv (deriv (lnR L ρ)) t = ∫ u in Ioi 0, u * kern L ρ u * exp (-t*u)

theorem prove_proofStep3919_8 : proofStep3919_8 := by
  intro m n _ _ L h ρ t ht
  obtain ⟨hp,hl⟩ := fR_log h ρ ht.le
  have hd := (lnR_D h ρ ht).deriv
  have h2 := (lnR_DD h ρ ht).deriv
  refine ⟨hp,hl,hd,?_,?_,?_⟩
  · rw [hd,(fR_D h ρ ht).deriv,mul_comm, mul_div_cancel_right₀ _ hp.ne']
  · rw [h2,← (dR_D h ρ ht).deriv]
    exact (bal_deriv h ρ (f := fun a s => a * psiR (1+a*s))
      (f' := fun a => a^2 * deriv psiR (1+a*t)) fun _ ha => scaled_psi_D ha ht).deriv
  rw [h2,moment]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  rw [mTerm,pow_zero,one_mul,weightR,mul_comm]

theorem bal_limit {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) {l : Filter ℝ} {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ a, 0 < a → Tendsto (f a) l (𝓝 (g a))) :
    Tendsto (fun s => balance L ρ (fun a => f a s)) l (𝓝 (balance L ρ g)) :=
  ((tendsto_finsetSum _ fun i _ => hf _ (row_pos h i)).add
    (tendsto_finsetSum _ fun j _ => hf _ (col_pos h j))).sub
      ((tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => hf _ (h i j)).const_mul ρ)

theorem lnR_zero {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) : Tendsto (lnR L ρ) (𝓝[>] 0) (𝓝 0) := by
  have hh (a : ℝ) : Tendsto (fun t => lg (1+a*t)) (𝓝[>] 0) (𝓝 0) := by
    have he : Tendsto (fun t : ℝ => 1+a*t) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Ioi 0) (((tendsto_id (α := ℝ) (x := 𝓝 0)).const_mul a).const_add 1))
    have hg := (hasD_lg one_pos).continuousAt.tendsto.comp he
    rwa [show lg 1 = 0 by simp [lg,Gamma_one]] at hg
  have hl := bal_limit h ρ (f := fun a t => lg (1+a*t)) (g := fun _ => 0) (l := 𝓝[>] 0)
    (fun a _ => hh a)
  rw [show balance L ρ (fun _ => 0) = 0 by simp [balance]] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht using (fR_log h ρ (le_of_lt ht)).2.symm

theorem fR_zero_lim {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) : Tendsto (fR L ρ) (𝓝[>] 0) (𝓝 1) := by
  have he := (lnR_zero h ρ).rexp
  rw [exp_zero] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht using exp_log (fR_log h ρ (le_of_lt ht)).1

theorem first_zero_lim {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) : Tendsto (deriv (lnR L ρ)) (𝓝[>] 0) (𝓝 (startR L ρ)) := by
  have he := (jump_zero_limit (kern_meas L ρ) (kern_int h ρ).1).add_const (startR L ρ)
  rw [zero_add] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [(jump_int h ρ (le_of_lt ht)).2,sub_add_cancel,(lnR_D h ρ ht).deriv]

theorem dd_event {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) {l : Filter ℝ} (hl : ∀ᶠ t in l, 0 < t) :
    moment (weightR L ρ) 0 =ᶠ[l] deriv (deriv (lnR L ρ)) := by
  filter_upwards [hl] with t ht using (lnR_DD h ρ ht).deriv.symm

theorem second_zero_lim {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) :
    Tendsto (deriv (deriv (lnR L ρ))) (𝓝[>] 0) (𝓝 (capR L ρ)) := by
  rw [← (kern_int h ρ).2]
  exact (moment_zero_limit (weight_meas L ρ) (kern_int h ρ).1).congr'
    (dd_event h ρ self_mem_nhdsWithin)

theorem second_inf_lim {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) :
    Tendsto (deriv (deriv (lnR L ρ))) atTop (𝓝 0) :=
  (moment_inf_limit (weight_meas L ρ) (kern_int h ρ).1).congr'
    (dd_event h ρ (eventually_gt_atTop _))

theorem first_asymp {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) :
    Tendsto (fun t => deriv (lnR L ρ) t - (2-ρ) * totalMass L * log t) atTop
      (𝓝 (entropyR L ρ)) := by
  rw [entropy_eq h]
  have hb := bal_limit h ρ (f := fun a t => a * (psiR (1+a*t) - log t))
    (g := fun a => a * log a) (l := atTop) fun a ha => (psi_scaled_limit ha).const_mul a
  refine hb.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [mul_sub,bal_sub,bal_linear,(lnR_D h ρ ht).deriv,dR]

theorem first_inf_two {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) :
    Tendsto (deriv (lnR L 2)) atTop (𝓝 (entropyR L 2)) := by
  simpa using first_asymp h 2

theorem first_inf_lt {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) {ρ : ℝ} (hr : ρ < 2) : Tendsto (deriv (lnR L ρ)) atTop atTop := by
  have hh := (first_asymp h ρ).add_atTop
    (tendsto_log_atTop.const_mul_atTop (mul_pos (sub_pos.mpr hr) (total_pos h)))
  simpa only [sub_add_cancel] using hh

theorem right_start_lt {g : ℝ → ℝ} {a : ℝ} (hm : StrictMonoOn g (Ioi 0))
    (ha : Tendsto g (𝓝[>] 0) (𝓝 a)) {t : ℝ} (ht : 0 < t) : a < g t := by
  have h : a ≤ g (t/2) := by
    apply le_of_tendsto ha
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos ht))] with x hx hx'
    exact (hm hx (half_pos ht) hx').le
  exact lt_of_le_of_lt h (hm (half_pos ht) ht (half_lt_self ht))

theorem right_image_finite {g : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn g (Ioi 0))
    (hm : StrictMonoOn g (Ioi 0)) (ha : Tendsto g (𝓝[>] 0) (𝓝 a))
    (hb : Tendsto g atTop (𝓝 b)) : g '' Ioi 0 = Ioo a b := by
  ext y
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨right_start_lt hm ha ht,mono_limit_lt hm hb ht⟩
  rintro ⟨h1,h2⟩
  obtain ⟨x,hx,hx'⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    (ha.eventually_lt_const h1)).exists
  obtain ⟨z,hz,hz'⟩ := ((eventually_gt_atTop 0).and (hb.eventually_const_lt h2)).exists
  exact isPreconnected_Ioi.intermediate_value hx hz hc ⟨hx'.le,hz'.le⟩

theorem right_image_infinite {g : ℝ → ℝ} {a : ℝ} (hc : ContinuousOn g (Ioi 0))
    (hm : StrictMonoOn g (Ioi 0)) (ha : Tendsto g (𝓝[>] 0) (𝓝 a))
    (hb : Tendsto g atTop atTop) : g '' Ioi 0 = Ioi a := by
  ext y
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact right_start_lt hm ha ht
  intro hy
  obtain ⟨x,hx,hx'⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    (ha.eventually_lt_const (mem_Ioi.mp hy))).exists
  obtain ⟨z,hz,hz'⟩ := ((eventually_gt_atTop 0).and (hb.eventually (eventually_gt_atTop y))).exists
  exact isPreconnected_Ioi.intermediate_value hx hz hc ⟨hx'.le,hz'.le⟩

theorem right_image_anti {g : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn g (Ioi 0))
    (hm : StrictAntiOn g (Ioi 0)) (ha : Tendsto g (𝓝[>] 0) (𝓝 b))
    (hb : Tendsto g atTop (𝓝 a)) : g '' Ioi 0 = Ioo a b := by
  ext y
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨anti_limit_gt hm hb ht,neg_lt_neg_iff.mp (right_start_lt hm.neg ha.neg ht)⟩
  rintro ⟨h1,h2⟩
  obtain ⟨x,hx,hx'⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    (ha.eventually_const_lt h2)).exists
  obtain ⟨z,hz,hz'⟩ := ((eventually_gt_atTop 0).and (hb.eventually_lt_const h1)).exists
  exact isPreconnected_Ioi.intermediate_value hz hx hc ⟨hz'.le,hx'.le⟩

theorem lnR_DDD {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv (deriv (lnR L ρ))) (-moment (weightR L ρ) 1 t) t := by
  apply (moment_deriv (weight_meas L ρ) (kern_int h ρ).1 0 ht).congr_of_eventuallyEq
  exact (dd_event h ρ (eventually_gt_nhds ht)).symm

theorem weight_nonneg {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) {ρ : ℝ} (hr : ρ ≤ 2) (u : ℝ) (hu : 0 < u) : 0 ≤ weightR L ρ u :=
  mul_nonneg hu.le (kern_ge h hr hu)

theorem strict_moment {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) {ρ : ℝ} (hr : ρ ≤ 2) (hd : ρ < 2 ∨ 1 < m ∨ 1 < n)
    (k : ℕ) {t : ℝ} (ht : 0 < t) : 0 < moment (weightR L ρ) k t :=
  moment_pos (weight_meas L ρ) (kern_int h ρ).1
    (fun _ hu => mul_pos hu (kern_gt h hr hu hd)) k ht

theorem cm_second {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) {ρ : ℝ} (hr : ρ ≤ 2) : completelyR (deriv (deriv (lnR L ρ))) :=
  moment_cm (weight_meas L ρ) (kern_int h ρ).1 (weight_nonneg h hr)
    fun _ ht => (lnR_DD h ρ ht).deriv

theorem first_mono {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) {ρ : ℝ} (hr : ρ ≤ 2) : MonotoneOn (deriv (lnR L ρ)) (Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    (fun _ ht => (lnR_DD h ρ ht).continuousAt.continuousWithinAt)
  · rw [isOpen_Ioi.interior_eq]
    exact fun _ ht => (lnR_DD h ρ ht).differentiableAt.differentiableWithinAt
  rw [isOpen_Ioi.interior_eq]
  intro t ht
  rw [(lnR_DD h ρ ht).deriv]
  exact moment_nonneg (weight_nonneg h hr) 0 t

theorem first_strict {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) {ρ : ℝ} (hr : ρ ≤ 2) (hd : ρ < 2 ∨ 1 < m ∨ 1 < n) :
    StrictMonoOn (deriv (lnR L ρ)) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun _ ht => (lnR_DD h ρ ht).continuousAt.continuousWithinAt)
  rw [isOpen_Ioi.interior_eq]
  intro t ht
  rw [(lnR_DD h ρ ht).deriv]
  exact strict_moment h hr hd 0 ht

theorem second_strict {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) {ρ : ℝ} (hr : ρ ≤ 2) (hd : ρ < 2 ∨ 1 < m ∨ 1 < n) :
    StrictAntiOn (deriv (deriv (lnR L ρ))) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
    (fun _ ht => (lnR_DDD h ρ ht).continuousAt.continuousWithinAt)
  rw [isOpen_Ioi.interior_eq]
  intro t ht
  rw [(lnR_DDD h ρ ht).deriv]
  exact neg_lt_zero.mpr (strict_moment h hr hd 1 ht)

theorem lnR_convex {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) {ρ : ℝ} (hr : ρ ≤ 2) : ConvexOn ℝ (Ioi 0) (lnR L ρ) := by
  apply MonotoneOn.convexOn_of_deriv (convex_Ioi _)
    (fun _ ht => (lnR_D h ρ ht).continuousAt.continuousWithinAt)
  · rw [isOpen_Ioi.interior_eq]
    exact fun _ ht => (lnR_D h ρ ht).differentiableAt.differentiableWithinAt
  rw [isOpen_Ioi.interior_eq]
  exact first_mono h hr

theorem first_concave {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) {ρ : ℝ} (hr : ρ ≤ 2) : ConcaveOn ℝ (Ioi 0) (deriv (lnR L ρ)) := by
  apply concaveOn_of_deriv2_nonpos' (convex_Ioi _)
    (fun _ ht => (lnR_DD h ρ ht).differentiableAt.differentiableWithinAt)
    (fun _ ht => (lnR_DDD h ρ ht).differentiableAt.differentiableWithinAt)
  intro t ht
  change deriv (deriv (deriv (lnR L ρ))) t ≤ 0
  rw [(lnR_DDD h ρ ht).deriv]
  exact neg_nonpos.mpr (moment_nonneg (weight_nonneg h hr) 1 t)

theorem first_lower {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) {ρ : ℝ} (hr : ρ ≤ 2) {t : ℝ} (ht : 0 < t) :
    startR L ρ ≤ deriv (lnR L ρ) t := by
  apply le_of_tendsto (first_zero_lim h ρ)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with u hu hu'
  exact first_mono h hr hu ht (le_of_lt hu')

theorem initial_two {m n : ℕ} (L : Fin m → Fin n → ℝ) : startR L 2 = 0 := by
  simp [startR]

theorem first_nn_two {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) {t : ℝ} (ht : 0 < t) : 0 ≤ deriv (lnR L 2) t := by
  simpa [initial_two] using first_lower h le_rfl ht

theorem first_pos_two {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (hd : 1 < m ∨ 1 < n) {t : ℝ} (ht : 0 < t) :
    0 < deriv (lnR L 2) t := by
  rw [← initial_two L]
  exact right_start_lt (first_strict h le_rfl (.inr hd)) (first_zero_lim h 2) ht

theorem bernstein_two {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) : bernsteinR (deriv (lnR L 2)) :=
  ⟨fun _ ht => ⟨first_nn_two h ht,(lnR_DD h 2 ht).differentiableAt⟩,cm_second h le_rfl⟩

noncomputable def betaB (u : ℝ) := (1/u) * (bh u - 1/u + 1/2)

theorem binet_lo {u : ℝ} (hu : 0 < u) : (2-u)*exp u ≤ 2+u := by
  let g : ℝ → ℝ := fun x => 2+x - (2-x)*exp x
  have hd (x : ℝ) : HasDerivAt g (1 + (x-1)*exp x) x := by
    convert ((hasDerivAt_id' x).const_add 2).sub
      (((hasDerivAt_id' x).const_sub 2).mul (Real.hasDerivAt_exp x)) using 1
    ring
  have hm : Monotone g := by
    apply monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
    intro x
    rw [(hd x).deriv]
    have hb := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
    rw [← exp_add,neg_add_cancel,exp_zero] at hb
    linarith
  have hz : g 0 = 0 := by simp [g]
  exact sub_nonneg.mp (hz ▸ hm hu.le : 0 ≤ g u)

theorem binet_bounds {u : ℝ} (hu : 0 < u) : 0 ≤ betaB u ∧ betaB u ≤ 1 := by
  have he := exp_minus_pos hu
  unfold betaB bh
  constructor
  · apply mul_nonneg (one_div_pos.mpr hu).le
    field_simp
    linarith [binet_lo hu]
  have hp : 0 ≤ 2-u+2*u^2 := by nlinarith [sq_nonneg (u-1)]
  have hh := mul_le_mul_of_nonneg_right (quadratic_le_exp_of_nonneg hu.le) hp
  field_simp
  nlinarith [show 0 ≤ u^3 by positivity,show 0 ≤ u^4 by positivity]

theorem betaB_meas : Measurable betaB := by unfold betaB bh; fun_prop

theorem betaB_exp_int {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun u => exp (-t*u) * betaB u) (Ioi 0) := by
  have hi := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) 0
  refine hi.mono_nonneg ?_ ?_ ?_
  · apply Measurable.aestronglyMeasurable
    exact (by fun_prop : Measurable (fun u => exp (-t*u))).mul betaB_meas
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact mul_nonneg (exp_pos _).le (binet_bounds hu).1
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact mul_le_of_le_one_right (exp_pos _).le (binet_bounds hu).2

theorem shift_moment (W : ℝ → ℝ) (k : ℕ) (a t : ℝ) :
    moment W k t = moment (fun u => exp (-a*u)*W u) k (t-a) := by
  unfold moment
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  simp only [mTerm,mul_assoc,← mul_assoc (exp _) (exp _) (W u),← exp_add]
  rw [show -(t-a)*u + -a*u = -t*u by ring]

theorem shifted_moment_D {W : ℝ → ℝ} (hm : Measurable W)
    (hi : ∀ t : ℝ, 0 < t → IntegrableOn (fun u => exp (-t*u)*W u) (Ioi 0))
    (k : ℕ) {t : ℝ} (ht : 0 < t) : HasDerivAt (moment W k) (-moment W (k+1) t) t := by
  have ha := half_pos ht
  have hb := sub_pos.mpr (half_lt_self ht)
  have hd := moment_deriv (W := fun u => exp (-(t/2)*u)*W u)
    (by fun_prop) (hi _ ha) k hb
  have he := hd.comp t ((hasDerivAt_id' t).sub_const (t/2))
  rw [mul_one,← shift_moment W (k+1) (t/2) t] at he
  exact he.congr_of_eventuallyEq (Eventually.of_forall fun s => shift_moment W k (t/2) s)

theorem betaB_inf : Tendsto (moment betaB 0) atTop (𝓝 0) := by
  have hi := betaB_exp_int one_pos
  have hh := moment_inf_limit (W := fun u => exp (-1*u)*betaB u)
    (Measurable.mul (by fun_prop) betaB_meas) hi
  have ht : Tendsto (fun t : ℝ => t - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1) tendsto_id
  exact (hh.comp ht).congr' (Eventually.of_forall fun t => (shift_moment betaB 0 1 t).symm)

theorem betaB_second {t : ℝ} (ht : 0 < t) :
    moment betaB 2 t = deriv psiR (1+t) - 1/t + 1/2 * (t^2)⁻¹ := by
  have hi : IntegrableOn (fun u => u*bh u) (Ioi 0) := by simpa using intable_moment_one one_pos
  have hg : IntegrableOn (fun u => u*bh u*exp (-t*u)) (Ioi 0) := by
    have hh := term_int (W := fun u => u*bh u) (by unfold bh; fun_prop) hi 0 ht
    convert hh using 1
    ext u
    simp only [mTerm,pow_zero,one_mul,mul_comm (exp _)]
  have he := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) 0
  have hu : IntegrableOn (fun u => u*exp (-t*u)) (Ioi 0) :=
    Integrable.of_integral_ne_zero (by rw [int_u_exp ht];positivity)
  have eq : moment betaB 2 t = ∫ u in Ioi (0:ℝ), u*bh u*exp (-t*u) - exp (-t*u)
      + 1/2*(u*exp (-t*u)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u h
    have h0 : 0 < u := h
    unfold mTerm betaB
    field_simp
  have hh := hg.sub he
  simp only [Pi.sub_def] at hh
  rw [eq,integral_add hh (hu.const_mul _),integral_sub hg he,integral_const_mul,
    int_u_exp ht,integral_exp_mul_Ioi (neg_lt_zero.mpr ht),trigamma_integral ht]
  simp

noncomputable def mainB (t : ℝ) :=
  (t+1/2)*log t - t + 1/2*log (2*π)
noncomputable def diffB (t : ℝ) := lg (1+t) - mainB t - moment betaB 0 t
noncomputable def firstB (t : ℝ) := psiR (1+t) - (log t + (1/2)/t) + moment betaB 1 t

theorem mainB_D {t : ℝ} (ht : 0 < t) : HasDerivAt mainB (log t + (1/2)/t) t := by
  have h := hasDerivAt_id' t
  convert ((((h.add_const (1/2)).mul (hasDerivAt_log ht.ne')).sub h).add_const
    (1/2*log (2*π))) using 1 <;> try rfl
  field_simp
  ring

theorem diffB_D {t : ℝ} (ht : 0 < t) : HasDerivAt diffB (firstB t) t := by
  have hg := (hasD_lg (show 0 < 1+t by positivity)).comp t ((hasDerivAt_id' t).const_add 1)
  convert ((hg.sub (mainB_D ht)).sub (shifted_moment_D betaB_meas
    (fun _ => betaB_exp_int) 0 ht)) using 1 <;> try rfl
  simp [firstB]

theorem firstB_D {t : ℝ} (ht : 0 < t) : HasDerivAt firstB 0 t := by
  have hp : HasDerivAt (fun s => psiR (1+s)) (deriv psiR (1+t)) t := by
    simpa using scaled_psi_D one_pos ht
  have hl := (hasDerivAt_log ht.ne').add
    ((hasDerivAt_const t ((1:ℝ)/2)).div (hasDerivAt_id' t) ht.ne')
  convert ((hp.sub hl).add (shifted_moment_D betaB_meas (fun _ => betaB_exp_int) 1 ht))
    using 1 <;> try rfl
  rw [betaB_second ht]
  field_simp
  ring

theorem const_on_positive {g : ℝ → ℝ} (hg : ∀ x : ℝ, 0 < x → HasDerivAt g 0 x)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : g x = g y := by
  have hc : ContinuousOn g (Ioi 0) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ g (interior (Ioi 0)) := by
    rw [isOpen_Ioi.interior_eq]
    exact fun t ht => (hg t ht).differentiableAt.differentiableWithinAt
  have he : ∀ t ∈ interior (Ioi 0), deriv g t = 0 := by
    rw [isOpen_Ioi.interior_eq]
    exact fun t ht => (hg t ht).deriv
  have hm := monotoneOn_of_deriv_nonneg (convex_Ioi _) hc hd (fun t ht => (he t ht).ge)
  have hn := antitoneOn_of_deriv_nonpos (convex_Ioi _) hc hd (fun t ht => (he t ht).le)
  rcases le_total x y with h|h
  · exact le_antisymm (hm hx hy h) (hn hx hy h)
  exact le_antisymm (hn hy hx h) (hm hy hx h)

theorem diffB_nat_limit : Tendsto (fun n : ℕ => diffB n) atTop (𝓝 0) := by
  have hl := Stirling.tendsto_stirlingSeq_sqrt_pi.log (Real.sqrt_pos.mpr pi_pos).ne'
  have hz := (hl.sub_const (log (√π))).sub
    (betaB_inf.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [sub_self,sub_zero] at hz
  refine hz.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [Function.comp_def,diffB,mainB,lg,add_comm (1:ℝ) (n:ℝ),Gamma_nat_eq_factorial,
    Stirling.log_stirlingSeq_formula,log_sqrt pi_pos.le,
    log_mul (by norm_num : (2:ℝ) ≠ 0) hn'.ne',log_mul (by norm_num : (2:ℝ) ≠ 0) pi_pos.ne',
    log_div hn'.ne' (exp_pos _).ne',log_exp]
  ring

theorem diffB_flat {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    diffB x - x * firstB 1 = diffB y - y * firstB 1 := by
  apply const_on_positive (g := fun s => diffB s - s * firstB 1) _ hx hy
  intro t ht
  have he := const_on_positive (g := firstB) (fun _ => firstB_D) ht one_pos
  have hd := (diffB_D ht).sub ((hasDerivAt_id' t).mul_const (firstB 1))
  rw [one_mul,he,sub_self] at hd
  exact hd

theorem diffB_eq {x : ℝ} (hx : 0 < x) : diffB x = 0 := by
  have hd : firstB 1 = 0 := by
    have hl := (diffB_nat_limit.comp (tendsto_add_atTop_nat 1)).sub diffB_nat_limit
    rw [sub_zero] at hl
    apply tendsto_nhds_unique (tendsto_const_nhds (x := firstB 1) (f := (atTop : Filter ℕ)))
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    simp only [Function.comp_def,Nat.cast_add,Nat.cast_one]
    linarith [diffB_flat (by positivity : 0 < (n:ℝ)+1) hn']
  apply tendsto_nhds_unique (tendsto_const_nhds (x := diffB x) (f := (atTop : Filter ℕ)))
  refine diffB_nat_limit.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simpa [hd] using diffB_flat (by exact_mod_cast hn : 0 < (n:ℝ)) hx

def proofStep3919_9 : Prop :=
  ∀ z : ℝ, 0 < z → IntegrableOn (fun u => betaB u * exp (-z*u)) (Ioi 0) ∧
    lg (z+1) = (z+1/2)*log z - z + 1/2*log (2*π) + ∫ u in Ioi 0, betaB u * exp (-z*u)

theorem prove_proofStep3919_9 : proofStep3919_9 := by
  intro z hz
  refine ⟨?_,?_⟩
  · simpa only [mul_comm (betaB _)] using betaB_exp_int hz
  have hh := diffB_eq hz
  rw [diffB,sub_eq_zero,sub_eq_iff_eq_add',add_comm (1:ℝ) z] at hh
  simpa only [mainB,moment,mTerm,pow_zero,one_mul,mul_comm (betaB _)] using hh

theorem bal_add {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ : ℝ) (f g : ℝ → ℝ) :
    balance L ρ (fun a => f a + g a) = balance L ρ f + balance L ρ g := by
  simp only [balance,Finset.sum_add_distrib]
  ring

theorem bal_const {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ c : ℝ) :
    balance L ρ (fun _ => c) = ((m:ℝ)+n-m*n*ρ)*c := by
  simp [balance]
  ring

noncomputable def stMain {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ t : ℝ) :=
  ((m:ℝ)+n-m*n*ρ)/2 * log (2*π) + 1/2 * log (productR L ρ id) +
  (((m:ℝ)+n-m*n*ρ)/2 * log t + t * entropyR L ρ + t*(log t - 1)*(2-ρ)*totalMass L)

theorem mainB_bal {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) {t : ℝ} (ht : 0 < t) :
    balance L ρ (fun a => mainB (a*t)) = stMain L ρ t := by
  have he : balance L ρ (fun a => mainB (a*t)) =
      balance L ρ (fun a => a * (t*(log t - 1)) + t * (a*log a) + 1/2 * log a +
        (log t+log (2*π))/2) := by
    apply bal_congr h ρ
    intro a ha
    rw [mainB,log_mul ha.ne' ht.ne']
    ring
  rw [he,bal_add,bal_add,bal_add,bal_linear,bal_mul,bal_mul,bal_const,stMain,entropy_eq h,
    (prodR_log h ρ (g := id) (fun _ ha => ha)).2]
  simp only [id_eq]
  ring

theorem st_error {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) :
    Tendsto (fun t => lnR L ρ t - stMain L ρ t) atTop (𝓝 0) := by
  have hlim := bal_limit h ρ (f := fun a t => moment betaB 0 (a*t))
    (g := fun _ => 0) (l := atTop) fun a ha => betaB_inf.comp (tendsto_id.const_mul_atTop ha)
  rw [show balance L ρ (fun _ => 0) = 0 by simp [balance]] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [(fR_log h ρ ht.le).2,← mainB_bal h ρ ht,← bal_sub]
  apply bal_congr h ρ
  intro a ha
  exact (sub_eq_zero.mp (diffB_eq (mul_pos ha ht))).symm

theorem growth_term {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) :
    Tendsto (fun t => lnR L ρ t/t - (2-ρ)*totalMass L*(log t-1)) atTop (𝓝 (entropyR L ρ)) := by
  let c := ((m:ℝ)+n-m*n*ρ)/2
  let b := c * log (2*π) + 1/2 * log (productR L ρ id)
  have hh := (((st_error h ρ).div_atTop tendsto_id).add
    ((tendsto_const_nhds (x := b)).div_atTop tendsto_id)).add
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul c)
  have hg := hh.add_const (entropyR L ρ)
  rw [zero_add,mul_zero,zero_add,zero_add] at hg
  refine hg.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [b,c,stMain,id_eq]
  field_simp
  ring

theorem prodR_split {m n : ℕ} (L : Fin m → Fin n → ℝ) (g : ℝ → ℝ) :
    productR L 2 g =
    (∏ i, g (rowMass L i) / ∏ j, g (L i j)) *
    (∏ j, g (colMass L j) / ∏ i, g (L i j)) := by
  rw [productR,Real.rpow_two,pow_two,Finset.prod_div_distrib,Finset.prod_div_distrib,
    Finset.prod_comm (f := fun j i => g (L i j)),div_mul_div_comm]

theorem entropy_factors {n : ℕ} [NeZero n] {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    (∑ i, a i) ^ (∑ i, a i) / (∏ i, (a i)^(a i)) =
    ∏ i, ((∑ j, a j) / a i)^(a i) := by
  have hp := Finset.sum_pos (s := Finset.univ) (f := a) (fun i _ => ha i) Finset.univ_nonempty
  rw [Real.rpow_sum_of_pos hp,← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => (Real.div_rpow hp.le (ha i).le _).symm

theorem entropy_identity {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) :
    productR L 2 (fun a => a^a) =
    (∏ i, ∏ j, (rowMass L i / L i j) ^ L i j) *
    (∏ j, ∏ i, (colMass L j / L i j) ^ L i j) := by
  rw [prodR_split]
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => entropy_factors (h i))
    (Finset.prod_congr rfl fun j _ => entropy_factors (fun i => h i j))

theorem sum_xlogx {n : ℕ} [NeZero n] {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    (∑ i, a i * log (a i)) ≤ (∑ i, a i) * log (∑ i, a i) ∧
    (1 < n → (∑ i, a i * log (a i)) < (∑ i, a i) * log (∑ i, a i)) := by
  rw [Finset.sum_mul]
  constructor
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (Real.log_le_log (ha i) (Finset.single_le_sum (fun j _ => (ha j).le) (Finset.mem_univ i))) (ha i).le
  intro hn
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro i _
  have he : (Finset.univ.erase i).Nonempty := Finset.card_pos.mp (by simp;omega)
  have hh := Finset.sum_pos (s := Finset.univ.erase i) (f := a) (fun j _ => ha j) he
  have h' := Finset.sum_erase_add Finset.univ a (Finset.mem_univ i)
  exact mul_lt_mul_of_pos_left (Real.log_lt_log (ha i) (by linarith)) (ha i)

theorem entropy_pos {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (hd : 1 < m ∨ 1 < n) : 0 < entropyR L 2 := by
  rw [entropy_eq h,balance]
  have hr := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (sum_xlogx (h i)).1)
  have hc := Finset.sum_le_sum (s := Finset.univ) (fun j _ => (sum_xlogx (fun i => h i j)).1)
  rw [Finset.sum_comm] at hc
  unfold rowMass colMass
  rcases hd with hm|hn
  · have he := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      fun j _ => (sum_xlogx (fun i => h i j)).2 hm
    rw [Finset.sum_comm] at he
    linarith
  have he := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    fun i _ => (sum_xlogx (h i)).2 hn
  linarith

theorem growth_inf {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) {ρ : ℝ} (hr : ρ ≤ 2) (hd : ρ < 2 ∨ 1 < m ∨ 1 < n) :
    Tendsto (lnR L ρ) atTop atTop ∧ Tendsto (fR L ρ) atTop atTop := by
  have hlog : Tendsto (lnR L ρ) atTop atTop := by
    have he : Tendsto (fun t => lnR L ρ t/t * t) atTop atTop := by
      rcases hr.eq_or_lt with rfl|hr'
      · have hl : Tendsto (fun t => lnR L 2 t/t) atTop (𝓝 (entropyR L 2)) := by
          simpa using growth_term h 2
        exact hl.pos_mul_atTop (entropy_pos h (hd.resolve_left (lt_irrefl _))) tendsto_id
      have hp := mul_pos (sub_pos.mpr hr') (total_pos h)
      have ht : Tendsto (fun t => log t - 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-1) tendsto_log_atTop
      have hv := (growth_term h ρ).add_atTop (ht.const_mul_atTop hp)
      simp only [sub_add_cancel] at hv
      exact hv.atTop_mul_atTop₀ tendsto_id
    refine he.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using div_mul_cancel₀ _ ht.ne'
  refine ⟨hlog,(tendsto_exp_atTop.comp hlog).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using exp_log (fR_log h ρ ht.le).1

theorem start_negative {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) {ρ : ℝ} (hr : ρ < 2) : startR L ρ < 0 := by
  have he : 0 < eulerMascheroniConstant := by linarith [one_half_lt_eulerMascheroniConstant]
  rw [startR,neg_mul,neg_mul]
  exact neg_lt_zero.mpr (mul_pos (mul_pos he (sub_pos.mpr hr)) (total_pos h))

theorem first_image_lt {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) {ρ : ℝ} (hr : ρ < 2) :
    deriv (lnR L ρ) '' Ioi 0 = Ioi (startR L ρ) :=
  right_image_infinite (fun _ ht => (lnR_DD h ρ ht).continuousAt.continuousWithinAt)
    (first_strict h hr.le (.inl hr)) (first_zero_lim h ρ) (first_inf_lt h hr)

theorem fR_min {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) {ρ : ℝ} (hr : ρ < 2) :
    ∃! t : ℝ, 0 < t ∧ ∀ x : ℝ, 0 < x → fR L ρ t ≤ fR L ρ x := by
  have hs : StrictConvexOn ℝ (Ioi 0) (lnR L ρ) := by
    apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi _)
      (fun _ ht => (lnR_D h ρ ht).continuousAt.continuousWithinAt)
    rw [isOpen_Ioi.interior_eq]
    exact first_strict h hr.le (.inl hr)
  obtain ⟨t,ht,hz⟩ := (show (0:ℝ) ∈ deriv (lnR L ρ) '' Ioi 0 from
    (first_image_lt h hr).symm ▸ (mem_Ioi.mpr (start_negative h hr)))
  have ht' : 0 < t := ht
  have hn (x : ℝ) (hx : 0 < x) (hne : x ≠ t) : fR L ρ t < fR L ρ x := by
    apply (log_lt_log_iff (fR_log h ρ ht'.le).1 (fR_log h ρ hx.le).1).mp
    change lnR L ρ t < lnR L ρ x
    rcases hne.lt_or_gt with hxt|htx
    · have hlt := hs.slope_lt_deriv hx ht hxt (lnR_D h ρ ht').differentiableAt
      rw [hz,slope_def_field,div_lt_iff₀ (sub_pos.mpr hxt),zero_mul] at hlt
      exact sub_neg.mp hlt
    have hgt := hs.deriv_lt_slope ht hx htx (lnR_D h ρ ht').differentiableAt
    rw [hz,slope_def_field,lt_div_iff₀ (sub_pos.mpr htx),zero_mul] at hgt
    exact sub_pos.mp hgt
  refine ⟨t,⟨ht',?_⟩,?_⟩
  · intro x hx
    by_cases he : x = t
    · exact he ▸ le_rfl
    exact (hn x hx he).le
  rintro x ⟨hx,hm⟩
  exact by_contra fun hne => (hn x hx hne).not_ge (hm t ht')

theorem single_bal (L : Fin 1 → Fin 1 → ℝ) (g : ℝ → ℝ) : balance L 2 g = 0 := by
  simp [balance,rowMass,colMass]
  ring

theorem single_all {L : Fin 1 → Fin 1 → ℝ} (h : positiveGrid L) {t : ℝ} (ht : 0 < t) :
    fR L 2 t = 1 ∧ lnR L 2 t = 0 ∧ deriv (lnR L 2) t = 0 ∧
    deriv (deriv (lnR L 2)) t = 0 ∧ entropyR L 2 = 0 ∧ capR L 2 = 0 := by
  have he := (fR_log h 2 ht.le).2.trans (single_bal _ _)
  have hf := (exp_log (fR_log h 2 ht.le).1).symm
  change fR L 2 t = exp (lnR L 2 t) at hf
  rw [he,exp_zero] at hf
  have hh := prove_proofStep3919_8 1 1 L h 2 t ht
  refine ⟨hf,he,(lnR_D h 2 ht).deriv.trans (single_bal _ _),
    hh.2.2.2.2.1.trans (single_bal _ _),(entropy_eq h 2).trans (single_bal _ _),?_⟩
  rw [capR,single_bal,mul_zero]

def claim_10 : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ ρ : ℝ, Tendsto (deriv (deriv (lnR L ρ))) (𝓝[>] 0) (𝓝 (capR L ρ)) ∧
      Tendsto (deriv (lnR L ρ)) (𝓝[>] 0) (𝓝 (startR L ρ)) ∧
      Tendsto (fR L ρ) (𝓝[>] 0) (𝓝 1)

theorem prove_claim_10 : claim_10 := fun _ _ _ _ _ h ρ =>
  ⟨second_zero_lim h ρ,first_zero_lim h ρ,fR_zero_lim h ρ⟩

def proofStep3919_11 : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ ρ : ℝ, Tendsto (deriv (deriv (lnR L ρ))) (𝓝[>] 0) (𝓝 0)

theorem refute_proofStep3919_11 : ¬ proofStep3919_11 := by
  intro he
  let L : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
  have hp : positiveGrid L := fun _ _ => one_pos
  have hz := tendsto_nhds_unique (second_zero_lim hp 1) (he 1 1 L hp 1)
  norm_num [L,capR,balance,rowMass,colMass,pi_pos.ne'] at hz

def limitVariantsR : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ ρ : ℝ, Tendsto (deriv (deriv (lnR L ρ))) atTop (𝓝 0) ∧
      Tendsto (fun t => deriv (lnR L ρ) t - (2-ρ)*totalMass L*log t) atTop (𝓝 (entropyR L ρ))

theorem prove_limitVariantsR : limitVariantsR := fun _ _ _ _ _ h ρ =>
  ⟨second_inf_lim h ρ,first_asymp h ρ⟩

def claim_12 : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ ρ : ℝ, ρ ≤ 2 → completelyR (deriv (deriv (lnR L ρ))) ∧
    deriv (deriv (lnR L ρ)) '' Ioi 0 = Ioo 0 (capR L ρ)

theorem refute_claim_12 : ¬ claim_12 := by
  intro he
  let L : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
  have h : positiveGrid L := fun _ _ => one_pos
  have hem := (he 1 1 L h 2 le_rfl).2
  have hx := (hem ▸ (mem_image_of_mem (deriv (deriv (lnR L 2))) (mem_Ioi.mpr one_pos)) :
    deriv (deriv (lnR L 2)) 1 ∈ Ioo 0 (capR L 2))
  exact hx.1.ne' (single_all h one_pos).2.2.2.1

def imageSecondR : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ ρ : ℝ, ρ ≤ 2 → completelyR (deriv (deriv (lnR L ρ))) ∧
    MonotoneOn (deriv (lnR L ρ)) (Ioi 0) ∧ ConcaveOn ℝ (Ioi 0) (deriv (lnR L ρ)) ∧
    (∀ t : ℝ, 0 < t → startR L ρ ≤ deriv (lnR L ρ) t) ∧
    ((ρ < 2 ∨ 1 < m ∨ 1 < n) →
      StrictAntiOn (deriv (deriv (lnR L ρ))) (Ioi 0) ∧
      deriv (deriv (lnR L ρ)) '' Ioi 0 = Ioo 0 (capR L ρ)) ∧
    (ρ = 2 ∧ m = 1 ∧ n = 1 → deriv (deriv (lnR L ρ)) '' Ioi 0 = {0})

theorem prove_imageSecondR : imageSecondR := by
  intro m n _ _ L h ρ hr
  refine ⟨cm_second h hr,first_mono h hr,first_concave h hr,fun _ ht => first_lower h hr ht,?_,?_⟩
  · intro hd
    have ha := second_strict h hr hd
    exact ⟨ha,right_image_anti (fun _ ht => (lnR_DDD h ρ ht).continuousAt.continuousWithinAt)
      ha (second_zero_lim h ρ) (second_inf_lim h ρ)⟩
  rintro ⟨rfl,rfl,rfl⟩
  ext y
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact (single_all h ht).2.2.2.1
  rintro rfl
  exact ⟨1,mem_Ioi.mpr one_pos,(single_all h one_pos).2.2.2.1⟩

def claim_13 : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    (∀ t : ℝ, 0 < t → deriv (lnR L 2) t = deriv (fR L 2) t / fR L 2 t) ∧
    bernsteinR (deriv (lnR L 2)) ∧ deriv (lnR L 2) '' Ioi 0 = Ioo 0 (entropyR L 2)

theorem refute_claim_13 : ¬ claim_13 := by
  intro he
  let L : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
  have h : positiveGrid L := fun _ _ => one_pos
  have hem := (he 1 1 L h).2.2
  have hx := (hem ▸ (mem_image_of_mem (deriv (lnR L 2)) (mem_Ioi.mpr one_pos)) :
    deriv (lnR L 2) 1 ∈ Ioo 0 (entropyR L 2))
  exact hx.1.ne' (single_all h one_pos).2.2.1

def imageBernsteinR : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    bernsteinR (deriv (lnR L 2)) ∧ Tendsto (deriv (lnR L 2)) atTop (𝓝 (entropyR L 2)) ∧
    (∀ t : ℝ, 0 < t → deriv (lnR L 2) t ≤ entropyR L 2) ∧
    ((1 < m ∨ 1 < n) → (∀ t : ℝ, 0 < t → 0 < deriv (lnR L 2) t) ∧
      StrictMonoOn (deriv (lnR L 2)) (Ioi 0) ∧ deriv (lnR L 2) '' Ioi 0 = Ioo 0 (entropyR L 2)) ∧
    (m = 1 ∧ n = 1 → deriv (lnR L 2) '' Ioi 0 = {0})

theorem prove_imageBernsteinR : imageBernsteinR := by
  intro m n _ _ L h
  refine ⟨bernstein_two h,first_inf_two h,?_,?_,?_⟩
  · intro t ht
    apply ge_of_tendsto (first_inf_two h)
    filter_upwards [eventually_gt_atTop t] with s hs
    exact first_mono h le_rfl ht (ht.trans hs) hs.le
  · intro hd
    have hm := first_strict h le_rfl (.inr hd)
    refine ⟨fun _ ht => first_pos_two h hd ht,hm,?_⟩
    have hl := first_zero_lim h 2
    rw [initial_two] at hl
    exact right_image_finite (fun _ ht => (lnR_DD h 2 ht).continuousAt.continuousWithinAt)
      hm hl (first_inf_two h)
  rintro ⟨rfl,rfl⟩
  ext y
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact (single_all h ht).2.2.1
  rintro rfl
  exact ⟨1,mem_Ioi.mpr one_pos,(single_all h one_pos).2.2.1⟩

def claim_14 : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ ρ p : ℝ, ρ < 2 → MonotoneOn (deriv (lnR L p)) (Ioi 0) ∧
    ConcaveOn ℝ (Ioi 0) (deriv (lnR L p)) ∧ deriv (lnR L p) '' Ioi 0 = Ioi (startR L ρ)

def parameterVariantR : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ ρ : ℝ, ρ < 2 → StrictMonoOn (deriv (lnR L ρ)) (Ioi 0) ∧
    ConcaveOn ℝ (Ioi 0) (deriv (lnR L ρ)) ∧ deriv (lnR L ρ) '' Ioi 0 = Ioi (startR L ρ) ∧
    (∃ t : ℝ, 0 < t ∧ deriv (lnR L ρ) t < 0) ∧ (∃ t : ℝ, 0 < t ∧ 0 < deriv (lnR L ρ) t) ∧
    Tendsto (deriv (lnR L ρ)) atTop atTop

theorem refute_claim_14 : ¬ claim_14 := by
  intro he
  let L : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
  have h : positiveGrid L := fun _ _ => one_pos
  have hem := (he 1 1 L h 1 2 one_lt_two).2.2
  have hx : (1:ℝ) ∈ deriv (lnR L 2) '' Ioi 0 := by
    rw [hem]
    exact (start_negative h one_lt_two).trans one_pos
  obtain ⟨x,hx,hv⟩ := hx
  exact one_ne_zero (hv.symm.trans (single_all h hx).2.2.1)

theorem prove_parameterVariantR : parameterVariantR := by
  intro m n _ _ L h ρ hr
  refine ⟨first_strict h hr.le (.inl hr),first_concave h hr.le,first_image_lt h hr,?_,?_,first_inf_lt h hr⟩
  · exact ((eventually_mem_set.mpr self_mem_nhdsWithin).and
      ((first_zero_lim h ρ).eventually_lt_const (start_negative h hr))).exists
  exact ((eventually_gt_atTop 0).and ((first_inf_lt h hr).eventually (eventually_gt_atTop 0))).exists

def claim_15 : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    MonotoneOn (fR L 2) (Ioi 0) ∧ ConvexOn ℝ (Ioi 0) (lnR L 2) ∧
      fR L 2 '' Ioi 0 = Ioi 1

theorem refute_claim_15 : ¬ claim_15 := by
  intro he
  let L : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
  have h : positiveGrid L := fun _ _ => one_pos
  have hem := (he 1 1 L h).2.2
  have hx := (hem ▸ (mem_image_of_mem (fR L 2) (mem_Ioi.mpr one_pos)) : fR L 2 1 ∈ Ioi 1)
  exact (mem_Ioi.mp hx).ne' (single_all h one_pos).1

def constantVariantR : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    MonotoneOn (fR L 2) (Ioi 0) ∧ ConvexOn ℝ (Ioi 0) (lnR L 2) ∧
    ((1 < m ∨ 1 < n) → StrictMonoOn (fR L 2) (Ioi 0) ∧ fR L 2 '' Ioi 0 = Ioi 1 ∧
      Tendsto (fR L 2) atTop atTop) ∧
    (m = 1 ∧ n = 1 → (∀ t : ℝ, 0 < t → fR L 2 t = 1) ∧ fR L 2 '' Ioi 0 = {1})

theorem prove_constantVariantR : constantVariantR := by
  intro m n _ _ L h
  have hc : ContinuousOn (fR L 2) (Ioi 0) := fun _ ht =>
    (fR_D h 2 ht).continuousAt.continuousWithinAt
  refine ⟨?_,lnR_convex h le_rfl,?_,?_⟩
  · apply monotoneOn_of_deriv_nonneg (convex_Ioi _) hc
    · rw [isOpen_Ioi.interior_eq]
      exact fun _ ht => (fR_D h 2 ht).differentiableAt.differentiableWithinAt
    rw [isOpen_Ioi.interior_eq]
    intro t ht
    rw [(fR_D h 2 ht).deriv,← (lnR_D h 2 ht).deriv]
    exact mul_nonneg (fR_log h 2 (le_of_lt ht)).1.le (first_nn_two h ht)
  · intro hd
    have hm : StrictMonoOn (fR L 2) (Ioi 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioi _) hc
      rw [isOpen_Ioi.interior_eq]
      intro t ht
      rw [(fR_D h 2 ht).deriv,← (lnR_D h 2 ht).deriv]
      exact mul_pos (fR_log h 2 (le_of_lt ht)).1 (first_pos_two h hd ht)
    have hg := (growth_inf h le_rfl (.inr hd)).2
    exact ⟨hm,right_image_infinite hc hm (fR_zero_lim h 2) hg,hg⟩
  rintro ⟨rfl,rfl⟩
  refine ⟨fun _ ht => (single_all h ht).1,?_⟩
  ext y
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact (single_all h ht).1
  rintro rfl
  exact ⟨1,mem_Ioi.mpr one_pos,(single_all h one_pos).1⟩

def claim_16 : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ ρ : ℝ, ρ < 2 →
    (∃! t : ℝ, 0 < t ∧ ∀ x : ℝ, 0 < x → fR L ρ t ≤ fR L ρ x) ∧
    ConvexOn ℝ (Ioi 0) (lnR L ρ) ∧ Tendsto (fR L ρ) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fR L ρ) atTop atTop

theorem prove_claim_16 : claim_16 := fun _ _ _ _ _ h ρ hr =>
  ⟨fR_min h hr,lnR_convex h hr.le,fR_zero_lim h ρ,(growth_inf h hr.le (.inl hr)).2⟩

def claim_17 : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ ρ : ℝ, ρ ≤ 2 → Tendsto (lnR L ρ) atTop atTop

theorem refute_claim_17 : ¬ claim_17 := by
  intro he
  let L : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
  have h : positiveGrid L := fun _ _ => one_pos
  obtain ⟨t,ht,hp⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((he 1 1 L h 2 le_rfl).eventually (eventually_gt_atTop 0))).exists
  exact hp.ne' (single_all h ht).2.1

def stirlingGrowthR : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ ρ : ℝ, Tendsto (fun t => lnR L ρ t - stMain L ρ t) atTop (𝓝 0) ∧
    (ρ ≤ 2 → (Tendsto (lnR L ρ) atTop atTop ↔ ρ < 2 ∨ 1 < m ∨ 1 < n))

theorem prove_stirlingGrowthR : stirlingGrowthR := by
  intro m n hm hn L h ρ
  refine ⟨st_error h ρ,fun hr => ⟨?_,fun hd => (growth_inf h hr hd).1⟩⟩
  intro hg
  by_contra hne
  have hm' := hm.out
  have hn' := hn.out
  push Not at hne
  have em : m = 1 := by omega
  have en : n = 1 := by omega
  have er := le_antisymm hr hne.1
  subst m n ρ
  obtain ⟨t,ht,hp⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hg.eventually (eventually_gt_atTop 0))).exists
  exact hp.ne' (single_all h ht).2.1

def claim_18 : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    1 < productR L 2 (fun a => a^a)

theorem refute_claim_18 : ¬ claim_18 := by
  intro he
  have hv := he 1 1 (fun _ _ => 1) (fun _ _ => one_pos)
  simp [productR,rowMass,colMass] at hv

def powerRewriteR : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    productR L 2 (fun a => a^a) =
      (∏ i, ∏ j, (rowMass L i / L i j) ^ L i j) *
      (∏ j, ∏ i, (colMass L j / L i j) ^ L i j) ∧
    ((1 < m ∨ 1 < n) → 1 < productR L 2 (fun a => a^a)) ∧
    (m = 1 ∧ n = 1 → productR L 2 (fun a => a^a) = 1)

theorem prove_powerRewriteR : powerRewriteR := by
  intro m n _ _ L h
  have hp := (prodR_log h 2 (g := fun a => a^a) (fun a ha => rpow_pos_of_pos ha a)).1
  refine ⟨entropy_identity h,fun hd => (log_pos_iff hp.le).mp (entropy_pos h hd),?_⟩
  rintro ⟨rfl,rfl⟩
  rw [← exp_log hp,← entropyR,(single_all h one_pos).2.2.2.2.1,exp_zero]

noncomputable def multiR {n : ℕ} (a : Fin n → ℝ) :=
  Gamma (1 + ∑ j, a j) / ∏ j, Gamma (1+a j)
noncomputable def mbetaR {n : ℕ} (a : Fin n → ℝ) :=
  (∏ j, Gamma (a j)) / Gamma (∑ j, a j)
noncomputable def factorR {n : ℕ} (a : Fin n → ℝ) := (∑ j, a j) / ∏ j, a j
noncomputable def scaledR {n : ℕ} (a : Fin n → ℝ) (t : ℝ) := fun j => a j * t
noncomputable def transR {m n : ℕ} (L : Fin m → Fin n → ℝ) := fun j i => L i j
noncomputable def multiRows {m n : ℕ} (L : Fin m → Fin n → ℝ) (t : ℝ) :=
  ∏ i, multiR (scaledR (L i) t)
noncomputable def betaRows {m n : ℕ} (L : Fin m → Fin n → ℝ) (t : ℝ) :=
  ∏ i, mbetaR (scaledR (L i) t)
noncomputable def factorsR {m n : ℕ} (L : Fin m → Fin n → ℝ) := ∏ i, factorR (L i)
noncomputable def doubleR {m n : ℕ} (L : Fin m → Fin n → ℝ) :=
  factorsR L * factorsR (transR L)
def degreeR (m n : ℕ) := 2*m*n-m-n

theorem transpose_grid {m n : ℕ} {L : Fin m → Fin n → ℝ} (h : positiveGrid L) :
    positiveGrid (transR L) := fun j i => h i j

theorem scaled_pos {n : ℕ} {a : Fin n → ℝ} (ha : ∀ j, 0 < a j) {t : ℝ} (ht : 0 < t)
    (j : Fin n) : 0 < scaledR a t j := mul_pos (ha j) ht

theorem mbeta_pos {n : ℕ} [NeZero n] {a : Fin n → ℝ} (ha : ∀ j, 0 < a j) :
    0 < mbetaR a :=
  div_pos (Finset.prod_pos fun j _ => Gamma_pos_of_pos (ha j))
    (Gamma_pos_of_pos (Finset.sum_pos (fun j _ => ha j) Finset.univ_nonempty))

theorem fac_pos {n : ℕ} [NeZero n] {a : Fin n → ℝ} (ha : ∀ j, 0 < a j) :
    0 < factorR a :=
  div_pos (Finset.sum_pos (fun j _ => ha j) Finset.univ_nonempty)
    (Finset.prod_pos fun j _ => ha j)

def claim_19 : Prop :=
  ∀ (m : ℕ) [NeZero m] (a : Fin m → ℝ), (∀ i, 0 < a i) →
    multiR a = factorR a * (1 / mbetaR a)

theorem prove_claim_19 : claim_19 := by
  intro m _ a ha
  have hp := Finset.sum_pos (s := Finset.univ) (f := a) (fun i _ => ha i) Finset.univ_nonempty
  have he (i) : Gamma (1+a i) = a i * Gamma (a i) := by
    rw [add_comm,Gamma_add_one (ha i).ne']
  rw [multiR,factorR,mbetaR,add_comm (1:ℝ),Gamma_add_one hp.ne']
  simp_rw [he]
  rw [Finset.prod_mul_distrib,one_div,inv_div,div_mul_div_comm]

theorem mult_pos {n : ℕ} [NeZero n] {a : Fin n → ℝ} (ha : ∀ j, 0 < a j) :
    0 < multiR a := by
  rw [prove_claim_19 n a ha]
  exact mul_pos (fac_pos ha) (one_div_pos.mpr (mbeta_pos ha))

theorem betaRows_pos {m n : ℕ} [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) {t : ℝ} (ht : 0 < t) :
    0 < betaRows L t := Finset.prod_pos fun i _ => mbeta_pos (scaled_pos (h i) ht)

theorem multiRows_pos {m n : ℕ} [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) {t : ℝ} (ht : 0 < t) :
    0 < multiRows L t := Finset.prod_pos fun i _ => mult_pos (scaled_pos (h i) ht)

theorem factors_pos {m n : ℕ} [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) : 0 < factorsR L := Finset.prod_pos fun i _ => fac_pos (h i)

theorem double_pos {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) : 0 < doubleR L := mul_pos (factors_pos h) (factors_pos (transpose_grid h))

theorem f_multi {m n : ℕ} (L : Fin m → Fin n → ℝ) (t : ℝ) :
    fR L 2 t = multiRows L t * multiRows (transR L) t := by
  simp only [fR,prodR_split,rowMass,colMass,Finset.sum_mul,multiRows,multiR,scaledR,transR]

theorem degree_eq {m n : ℕ} [NeZero m] [NeZero n] :
    degreeR m n = (n-1)*m + (m-1)*n := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  unfold degreeR
  apply Nat.sub_eq_of_eq_add
  apply Nat.sub_eq_of_eq_add
  calc
    2*m*n = n*m + m*n := by ring
    _ = (n-1+1)*m + (m-1+1)*n := by rw [Nat.sub_add_cancel hn,Nat.sub_add_cancel hm]
    _ = _ := by ring

theorem scaled_fac {n : ℕ} [NeZero n] (a : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    factorR (scaledR a t) = factorR a / t^(n-1) := by
  simp only [factorR,scaledR,← Finset.sum_mul,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]
  have he : t^n = t^(n-1)*t := by
    rw [← pow_succ,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne _))]
  rw [he,← mul_assoc, mul_div_mul_right _ _ ht.ne',div_div]

theorem multi_beta_row {m n : ℕ} [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) {t : ℝ} (ht : 0 < t) :
    multiRows L t = factorsR L / t^((n-1)*m) / betaRows L t := by
  have he (i : Fin m) : multiR (scaledR (L i) t) =
      (factorR (L i) / t^(n-1)) / mbetaR (scaledR (L i) t) := by
    rw [prove_claim_19 n _ (scaled_pos (h i) ht),scaled_fac _ ht,mul_one_div]
  unfold multiRows
  simp_rw [he]
  rw [Finset.prod_div_distrib,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,← pow_mul]
  rfl

theorem f_beta {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) {t : ℝ} (ht : 0 < t) :
    fR L 2 t = doubleR L / t^(degreeR m n) / (betaRows L t * betaRows (transR L) t) := by
  rw [f_multi,multi_beta_row h ht,multi_beta_row (transpose_grid h) ht,
    div_mul_div_comm,div_mul_div_comm,degree_eq,pow_add,doubleR]

def fullDecompositionR : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ t : ℝ, 0 < t →
    fR L 2 t = (∏ i, Gamma (1+∑ j, L i j*t) / ∏ j, Gamma (1+L i j*t)) *
      (∏ j, Gamma (1+∑ i, L i j*t) / ∏ i, Gamma (1+L i j*t)) ∧
    fR L 2 t = multiRows L t * multiRows (transR L) t ∧
    fR L 2 t = 1/t^(degreeR m n) * factorsR L * (1/betaRows L t) *
      factorsR (transR L) * (1/betaRows (transR L) t)

theorem prove_fullDecompositionR : fullDecompositionR := by
  intro m n _ _ L h t ht
  refine ⟨f_multi L t,f_multi L t,?_⟩
  rw [f_beta h ht,doubleR]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

def claim_20 : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ t : ℝ, 0 < t →
    fR L 2 t = (∏ i, Gamma (1+∑ j, L i j*t) / ∏ j, Gamma (1+L i j*t)) *
      (∏ j, Gamma (1+∑ i, L i j*t) / ∏ i, Gamma (1+L i j*t))

theorem prove_claim_20 : claim_20 := by
  intro m n _ _ L _ t _
  exact f_multi L t

def okWeight {p : ℕ} (w : Fin p → ℝ) :=
  (∀ k, 0 < w k ∧ w k < 1) ∧ ∑ k, w k = 1
noncomputable def meanR {p : ℕ} (w y : Fin p → ℝ) := ∑ k, w k*y k
noncomputable def gMean {p : ℕ} (w y : Fin p → ℝ) (g : ℝ → ℝ) :=
  ∏ k, (g (y k))^(w k)

theorem mean_pos {p : ℕ} [NeZero p] {w y : Fin p → ℝ}
    (hw : okWeight w) (hy : ∀ k, 0 < y k) : 0 < meanR w y :=
  Finset.sum_pos (fun k _ => mul_pos (hw.1 k).1 (hy k)) Finset.univ_nonempty

theorem gMean_pos {p : ℕ} (w : Fin p → ℝ) {y : Fin p → ℝ}
    (hy : ∀ k, 0 < y k) {g : ℝ → ℝ} (hg : ∀ t, 0 < t → 0 < g t) :
    0 < gMean w y g := Finset.prod_pos fun k _ => rpow_pos_of_pos (hg _ (hy k)) _

theorem gMean_const {p : ℕ} {w : Fin p → ℝ} (hw : okWeight w) (y : Fin p → ℝ)
    {c : ℝ} (hc : 0 < c) : gMean w y (fun _ => c) = c := by
  rw [gMean,← Real.rpow_sum_of_pos hc,hw.2,Real.rpow_one]

theorem gMean_mul {p : ℕ} (w : Fin p → ℝ) {y : Fin p → ℝ}
    (hy : ∀ k, 0 < y k) {f g : ℝ → ℝ} (hf : ∀ t, 0 < t → 0 < f t)
    (hg : ∀ t, 0 < t → 0 < g t) :
    gMean w y (fun t => f t*g t) = gMean w y f * gMean w y g := by
  rw [gMean,gMean,gMean,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ => Real.mul_rpow (hf _ (hy k)).le (hg _ (hy k)).le

theorem gMean_div {p : ℕ} (w : Fin p → ℝ) {y : Fin p → ℝ}
    (hy : ∀ k, 0 < y k) {f g : ℝ → ℝ} (hf : ∀ t, 0 < t → 0 < f t)
    (hg : ∀ t, 0 < t → 0 < g t) :
    gMean w y (fun t => f t/g t) = gMean w y f / gMean w y g := by
  rw [gMean,gMean,gMean,← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun k _ => Real.div_rpow (hf _ (hy k)).le (hg _ (hy k)).le _

theorem gMean_congr {p : ℕ} (w : Fin p → ℝ) {y : Fin p → ℝ}
    (hy : ∀ k, 0 < y k) {f g : ℝ → ℝ} (he : ∀ t, 0 < t → f t = g t) :
    gMean w y f = gMean w y g :=
  Finset.prod_congr rfl fun k _ => congrArg (fun x : ℝ => x^(w k)) (he _ (hy k))

def claim_21 : Prop :=
  ∀ (m n p : ℕ) [NeZero m] [NeZero n] [NeZero p] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ (w y : Fin p → ℝ), okWeight w → (∀ k, 0 < y k) →
      fR L 2 (meanR w y) ≤ gMean w y (fR L 2)

theorem prove_claim_21 : claim_21 := by
  intro m n p _ _ _ L h w y hw hy
  have hp (t : ℝ) (ht : 0 < t) := (fR_log h 2 ht.le).1
  have hh := (lnR_convex h le_rfl).map_sum_le (fun i _ => (hw.1 i).1.le) hw.2
    (fun k _ => mem_Ioi.mpr (hy k))
  simp only [smul_eq_mul,lnR] at hh
  apply (Real.log_le_log_iff (hp _ (mean_pos hw hy)) (gMean_pos w hy hp)).mp
  rw [gMean,Real.log_prod (fun k _ => (rpow_pos_of_pos (hp _ (hy k)) (w k)).ne')]
  refine hh.trans_eq (Finset.sum_congr rfl ?_)
  exact fun k _ => (log_rpow (hp _ (hy k)) (w k)).symm

def fullMultiIneqR : Prop :=
  ∀ (m n p : ℕ) [NeZero m] [NeZero n] [NeZero p] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ (w y : Fin p → ℝ), okWeight w → (∀ k, 0 < y k) →
      multiRows (transR L) (meanR w y) / gMean w y (multiRows (transR L)) ≤
        gMean w y (multiRows L) / multiRows L (meanR w y)

theorem prove_fullMultiIneqR : fullMultiIneqR := by
  intro m n p _ _ _ L h w y hw hy
  have hr : ∀ t, 0 < t → 0 < multiRows L t := fun _ ht => multiRows_pos h ht
  have hc : ∀ t, 0 < t → 0 < multiRows (transR L) t :=
    fun _ ht => multiRows_pos (transpose_grid h) ht
  have he := prove_claim_21 m n p L h w y hw hy
  rw [f_multi,gMean_congr (g := fun t => multiRows L t * multiRows (transR L) t)
    w hy (fun t _ => f_multi L t),gMean_mul w hy hr hc] at he
  rw [div_le_div_iff₀ (gMean_pos w hy hc) (hr _ (mean_pos hw hy)),mul_comm]
  exact he

noncomputable def inverseFactors {m n : ℕ} (L : Fin m → Fin n → ℝ) :=
  ∏ i, (∏ j, L i j) / (∑ j, L i j)
noncomputable def betaConst {m n p : ℕ} (L : Fin m → Fin n → ℝ) (w : Fin p → ℝ) :=
  factorsR L * factorsR (transR L) *
    ∏ k, (inverseFactors L * inverseFactors (transR L)) ^ (w k)
noncomputable def weightedPowers {p : ℕ} (d : ℕ) (w y : Fin p → ℝ) :=
  ∏ k, (y k)^((d:ℝ)*w k)
noncomputable def printedDen {p : ℕ} (d : ℕ) (w y : Fin p → ℝ) :=
  ∑ k, (w k * y k)^d
noncomputable def betaCross {m n q p : ℕ} (A : Fin m → Fin q → ℝ) (L : Fin m → Fin n → ℝ)
    (w y : Fin p → ℝ) :=
  betaRows A (meanR w y) / gMean w y (betaRows A) *
    (betaRows (transR L) (meanR w y) / gMean w y (betaRows (transR L)))

theorem inverseFactors_eq {m n : ℕ} (L : Fin m → Fin n → ℝ) :
    inverseFactors L = (factorsR L)⁻¹ := by
  simp only [inverseFactors,factorsR,factorR,← Finset.prod_inv_distrib,inv_div]

theorem betaConst_eq {m n p : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) {w : Fin p → ℝ} (hw : okWeight w) : betaConst L w = 1 := by
  have hp := double_pos h
  unfold doubleR at hp
  unfold betaConst
  rw [inverseFactors_eq,inverseFactors_eq,← mul_inv,← Real.rpow_sum_of_pos (inv_pos.mpr hp),
    hw.2,Real.rpow_one,mul_inv_cancel₀ hp.ne']

theorem powers_gMean {p : ℕ} (d : ℕ) (w : Fin p → ℝ) {y : Fin p → ℝ}
    (hy : ∀ k, 0 < y k) : weightedPowers d w y = gMean w y (fun t => t^d) :=
  Finset.prod_congr rfl fun k _ => Real.rpow_natCast_mul (hy k).le d (w k)

theorem same_y {p : ℕ} {w : Fin p → ℝ} (hw : okWeight w) {g : ℝ → ℝ} (hg : 0 < g 1) :
    gMean w (fun _ => 1) g = g 1 :=
  gMean_const hw (fun _ => 1) hg

theorem same_beta {m n p : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) {w : Fin p → ℝ} (hw : okWeight w) :
    betaCross L L w (fun _ => 1) = 1 := by
  have he : meanR w (fun _ => 1) = 1 := by simpa [meanR] using hw.2
  have ha := betaRows_pos h one_pos
  have hb := betaRows_pos (transpose_grid h) one_pos
  rw [betaCross,he,same_y hw ha,same_y hw hb,div_self ha.ne',div_self hb.ne',one_mul]

def validBetaIneqR : Prop :=
  ∀ (m n p : ℕ) [NeZero m] [NeZero n] [NeZero p] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ (w y : Fin p → ℝ), okWeight w → (∀ k, 0 < y k) →
    ∀ (ι : Fin m → Fin n), (∀ j, (ι j).val = j.val) →
      betaCross (fun i j => L i (ι j)) L w y ≥
        weightedPowers (degreeR m n) w y / printedDen (degreeR m n) w y * betaConst L w

theorem refute_validBetaIneqR : ¬ validBetaIneqR := by
  intro he
  let L : Fin 2 → Fin 2 → ℝ := fun _ _ => 1
  let w : Fin 2 → ℝ := fun _ => 1/2
  have h : positiveGrid L := fun _ _ => one_pos
  have hw : okWeight w := by norm_num [okWeight,w,Fin.sum_univ_two]
  have hv := he 2 2 2 L h w (fun _ => 1) hw (fun _ => one_pos) id (fun _ => rfl)
  change betaCross L L w (fun _ => 1) ≥ _ at hv
  rw [same_beta h hw,betaConst_eq h hw] at hv
  norm_num [weightedPowers,degreeR,printedDen,w,Fin.sum_univ_two] at hv

theorem gMean_beta {m n p : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) {w y : Fin p → ℝ} (hw : okWeight w) (hy : ∀ k, 0 < y k) :
    gMean w y (fR L 2) = doubleR L / weightedPowers (degreeR m n) w y /
      (gMean w y (betaRows L) * gMean w y (betaRows (transR L))) := by
  have ha (t) (ht : 0 < t) := betaRows_pos h ht
  have hb (t) (ht : 0 < t) := betaRows_pos (transpose_grid h) ht
  have hc (t : ℝ) (ht : 0 < t) := pow_pos ht (degreeR m n)
  have hd (t : ℝ) (_ : 0 < t) := double_pos h
  rw [gMean_congr w hy (g := fun t => doubleR L / t^(degreeR m n) /
    (betaRows L t * betaRows (transR L) t)) (fun _ ht => f_beta h ht)]
  rw [gMean_div w hy (f := fun t => doubleR L / t^(degreeR m n))
    (g := fun t => betaRows L t * betaRows (transR L) t)
    (fun t ht => div_pos (hd t ht) (hc t ht)) (fun t ht => mul_pos (ha t ht) (hb t ht)),
    gMean_mul w hy ha hb,gMean_div w hy hd hc,gMean_const hw y (double_pos h),
    powers_gMean _ w hy]

theorem beta_algebra {c x y a b A B : ℝ} (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) (hB : 0 < B)
    (he : c / x / (a*b) ≤ c / y / (A*B)) : y / x ≤ a/A * (b/B) := by
  rw [div_div,div_div,div_le_div_iff₀ (by positivity) (by positivity)] at he
  have hl := le_of_mul_le_mul_left he hc
  rw [div_mul_div_comm,div_le_div_iff₀ hx (by positivity)]
  linarith

def fullBetaIneqR : Prop :=
  ∀ (m n p : ℕ) [NeZero m] [NeZero n] [NeZero p] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ (w y : Fin p → ℝ), okWeight w → (∀ k, 0 < y k) → betaConst L w = 1 ∧
      betaCross L L w y ≥
        weightedPowers (degreeR m n) w y / (meanR w y)^(degreeR m n) * betaConst L w

theorem prove_fullBetaIneqR : fullBetaIneqR := by
  intro m n p _ _ _ L h w y hw hy
  have ht := mean_pos hw hy
  have hh := prove_claim_21 m n p L h w y hw hy
  rw [f_beta h ht,gMean_beta h hw hy] at hh
  refine ⟨betaConst_eq h hw,?_⟩
  rw [betaConst_eq h hw,mul_one]
  have hp : 0 < weightedPowers (degreeR m n) w y :=
    Finset.prod_pos fun k _ => rpow_pos_of_pos (hy k) _
  exact beta_algebra (double_pos h) (pow_pos ht _) hp (betaRows_pos h ht)
    (betaRows_pos (transpose_grid h) ht) (gMean_pos w hy fun _ hs => betaRows_pos h hs)
    (gMean_pos w hy fun _ hs => betaRows_pos (transpose_grid h) hs) hh

def proofStep3919_22 : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ x y : ℝ, 0 < x → 0 < y →
    (∑ i, bh (x/rowMass L i)) + (∑ j, bh (x/colMass L j)) ≥
      (∑ i, ∑ j, bh (y/L i j)) + (∑ j, ∑ i, bh (y/L i j)) ∧
      (∑ i, ∑ j, bh (y/L i j)) + (∑ j, ∑ i, bh (y/L i j)) ≥ 2 * allTerms L y

theorem refute_proofStep3919_22 : ¬ proofStep3919_22 := by
  intro he
  have hv := (he 1 1 (fun _ _ => 1) (fun _ _ => one_pos) 2 1 (by norm_num) one_pos).1
  simp [rowMass,colMass] at hv
  have hh : bh 2 < bh 1 := one_div_lt_one_div_of_lt (exp_minus_pos one_pos)
    (sub_lt_sub_right (Real.exp_lt_exp.mpr one_lt_two) 1)
  linarith

noncomputable def printedRows {m n : ℕ} (L : Fin m → Fin n → ℝ) (ι : Fin m → Fin n)
    (t : ℝ) := ∏ i, Gamma (1 + ∑ j, L i j*t) / ∏ j, Gamma (1 + L i (ι j)*t)

theorem small_nat_gamma : Gamma 3 = 2 ∧ Gamma 5 = 24 := by
  norm_num [Nat.factorial]

def validMultiR : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ t : ℝ, 0 < t → ∀ (ι : Fin m → Fin n), (∀ j, (ι j).val = j.val) →
      fR L 2 t = printedRows L ι t * multiRows (transR L) t

theorem refute_validMultiR : ¬ validMultiR := by
  intro he
  let L : Fin 1 → Fin 2 → ℝ := fun _ _ => 1
  have hv := he 1 2 L (fun _ _ => one_pos) 2 (by norm_num) (fun _ => 0)
    (fun j => by fin_cases j; rfl)
  rw [f_multi] at hv
  have heq := mul_right_cancel₀ (multiRows_pos (transpose_grid (L := L) (fun _ _ => one_pos))
    (by norm_num : (0:ℝ) < 2)).ne' hv
  norm_num [L,printedRows,multiRows,multiR,scaledR,Fin.sum_univ_two,Fin.prod_univ_two,
    small_nat_gamma.1,small_nat_gamma.2] at heq

def validBetaR : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ t : ℝ, 0 < t → ∀ (ι : Fin m → Fin n), (∀ j, (ι j).val = j.val) →
      fR L 2 t = 1/t^(degreeR m n) * factorsR L * (1/betaRows (fun i j => L i (ι j)) t) *
        factorsR (transR L) * (1/betaRows (transR L) t)

theorem refute_validBetaR : ¬ validBetaR := by
  intro he
  let L : Fin 1 → Fin 2 → ℝ := fun _ _ => 1
  have hv := he 1 2 L (fun _ _ => one_pos) 2 (by norm_num) (fun _ => 0)
    (fun j => by fin_cases j; rfl)
  rw [f_multi] at hv
  norm_num [L,multiRows,multiR,betaRows,mbetaR,factorsR,factorR,scaledR,transR,
    degreeR,Fin.sum_univ_two,Fin.prod_univ_two,Gamma_two,small_nat_gamma.1,small_nat_gamma.2] at hv

def jGood {p : ℕ} (w y : Fin p → ℝ) (g : ℝ → ℝ) :=
  (∀ t, 0 < t → 0 < g t) ∧ g (meanR w y) ≤ gMean w y g

theorem j_mul {p : ℕ} [NeZero p] {w y : Fin p → ℝ} (hw : okWeight w)
    (hy : ∀ k, 0 < y k) {f g : ℝ → ℝ} (hf : jGood w y f) (hg : jGood w y g) :
    jGood w y (fun t => f t * g t) := by
  refine ⟨fun t ht => mul_pos (hf.1 t ht) (hg.1 t ht),?_⟩
  rw [gMean_mul w hy hf.1 hg.1]
  exact mul_le_mul hf.2 hg.2 (hg.1 _ (mean_pos hw hy)).le (gMean_pos w hy hf.1).le

theorem j_prod {p q : ℕ} [NeZero p] {w y : Fin p → ℝ} (hw : okWeight w)
    (hy : ∀ k, 0 < y k) (s : Finset (Fin q)) {f : Fin q → ℝ → ℝ}
    (hf : ∀ i, jGood w y (f i)) : jGood w y (fun t => ∏ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty => simp [jGood,gMean]
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact j_mul hw hy (hf i) ih

theorem j_gamma {p : ℕ} [NeZero p] {w y : Fin p → ℝ} (hw : okWeight w)
    (hy : ∀ k, 0 < y k) {a : ℝ} (ha : 0 < a) :
    jGood w y (fun t => Gamma (1+a*t)) := by
  have hp (t : ℝ) (ht : 0 < t) := Gamma_pos_of_pos (by positivity : 0 < 1+a*t)
  refine ⟨hp,?_⟩
  have hh := Real.convexOn_log_Gamma.map_sum_le
    (p := fun k => 1 + a*y k) (fun i _ => (hw.1 i).1.le) hw.2
    (fun k _ => mem_Ioi.mpr (by have := hy k; positivity))
  have he : (∑ k, w k * (1+a*y k)) = 1+a*meanR w y := by
    simp only [mul_add,mul_one,Finset.sum_add_distrib,hw.2,meanR,Finset.mul_sum]
    simp only [mul_left_comm a]
  simp only [smul_eq_mul,Function.comp_apply,he] at hh
  apply (Real.log_le_log_iff (hp _ (mean_pos hw hy))
    (gMean_pos w hy (g := fun t => Gamma (1+a*t)) hp)).mp
  rw [gMean,Real.log_prod (fun k _ => (rpow_pos_of_pos (hp _ (hy k)) (w k)).ne')]
  exact hh.trans_eq (Finset.sum_congr rfl fun k _ => (log_rpow (hp _ (hy k)) (w k)).symm)

noncomputable def missingGamma {m n : ℕ} (L : Fin m → Fin n → ℝ)
    (ι : Fin m → Fin n) (t : ℝ) :=
  ∏ i, ∏ j ∈ Finset.univ \ Finset.univ.image ι, Gamma (1+L i j*t)

theorem printedRows_eq {m n : ℕ} {L : Fin m → Fin n → ℝ} (h : positiveGrid L)
    {ι : Fin m → Fin n} (he : ∀ j, (ι j).val = j.val) {t : ℝ} (ht : 0 < t) :
    printedRows L ι t = multiRows L t * missingGamma L ι t := by
  have hinj : Function.Injective ι := fun i j hij => Fin.ext (by rw [← he,← he j,hij])
  rw [printedRows,multiRows,missingGamma,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  let p := fun j => Gamma (1+L i j*t)
  have hh := Finset.prod_sdiff (f := p) (Finset.subset_univ (Finset.univ.image ι))
  rw [Finset.prod_image hinj.injOn] at hh
  have hp : 0 < ∏ j ∈ Finset.univ \ Finset.univ.image ι, p j :=
    Finset.prod_pos fun j _ => Gamma_pos_of_pos (by have := h i j; positivity)
  change Gamma (1+∑ j, L i j*t) / (∏ j, p (ι j)) =
    Gamma (1+∑ j, L i j*t) / (∏ j, p j) * (∏ j ∈ Finset.univ \ Finset.univ.image ι, p j)
  rw [← hh,div_mul_eq_div_div,div_right_comm,div_mul_cancel₀ _ hp.ne']

def validMultiIneqR : Prop :=
  ∀ (m n p : ℕ) [NeZero m] [NeZero n] [NeZero p] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ (w y : Fin p → ℝ), okWeight w → (∀ k, 0 < y k) →
    ∀ (ι : Fin m → Fin n), (∀ j, (ι j).val = j.val) →
      multiRows (transR L) (meanR w y) / gMean w y (multiRows (transR L)) ≤
        gMean w y (printedRows L ι) / printedRows L ι (meanR w y)

theorem prove_validMultiIneqR : validMultiIneqR := by
  intro m n p _ _ _ L h w y hw hy ι he
  have hJ : jGood w y (fR L 2) :=
    ⟨fun _ ht => (fR_log h 2 (le_of_lt ht)).1,prove_claim_21 m n p L h w y hw hy⟩
  have hK : jGood w y (missingGamma L ι) :=
    j_prod hw hy Finset.univ (f := fun i t =>
      ∏ j ∈ Finset.univ \ Finset.univ.image ι, Gamma (1+L i j*t)) fun i =>
        j_prod hw hy _ (f := fun j t => Gamma (1+L i j*t)) fun j => j_gamma hw hy (h i j)
  have hr : ∀ t, 0 < t → 0 < printedRows L ι t := by
    intro t ht
    rw [printedRows_eq h he ht]
    exact mul_pos (multiRows_pos h ht) (hK.1 t ht)
  have hc : ∀ t, 0 < t → 0 < multiRows (transR L) t :=
    fun _ ht => multiRows_pos (transpose_grid h) ht
  have hp (t : ℝ) (ht : 0 < t) :
      fR L 2 t * missingGamma L ι t = printedRows L ι t * multiRows (transR L) t := by
    rw [printedRows_eq h he ht,f_multi,mul_right_comm]
  have hh := (j_mul hw hy hJ hK).2
  dsimp only at hh
  rw [hp _ (mean_pos hw hy),gMean_congr w hy
    (f := fun t => fR L 2 t * missingGamma L ι t)
    (g := fun t => printedRows L ι t * multiRows (transR L) t) hp,gMean_mul w hy hr hc] at hh
  rw [div_le_div_iff₀ (gMean_pos w hy hc) (hr _ (mean_pos hw hy)),mul_comm]
  exact hh

noncomputable def rightDensity (W : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun u => ((W u).toNNReal : ENNReal))

theorem density_support (W : ℝ → ℝ) : ∀ᵐ (u : ℝ) ∂rightDensity W, 0 < u := by
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

theorem right_integral {W g : ℝ → ℝ} (hm : Measurable W) (hw : ∀ u, 0 < u → 0 ≤ W u)
    (hi : IntegrableOn (fun u => g u * W u) (Ioi 0)) :
    Integrable g (rightDensity W) ∧
    (∫ u, g u ∂rightDensity W) = ∫ u in Ioi 0, g u * W u := by
  have he : (fun u => ((W u).toNNReal : ℝ) • g u) =ᵐ[volume.restrict (Ioi 0)]
      fun u => g u * W u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.coe_toNNReal _ (hw _ hu),smul_eq_mul,mul_comm]
  unfold rightDensity
  constructor
  · rw [integrable_withDensity_iff_integrable_coe_smul hm.real_toNNReal]
    exact hi.congr he.symm
  rw [integral_withDensity_eq_integral_smul hm.real_toNNReal]
  exact integral_congr_ae he

def hasLaplaceR (g : ℝ → ℝ) (σ : Measure ℝ) :=
  ∀ t : ℝ, 0 < t → Integrable (fun u => exp (-t*u)) σ ∧ g t = ∫ u, exp (-t*u) ∂σ

def levyR (g : ℝ → ℝ) (a b : ℝ) (σ : Measure ℝ) :=
  0 ≤ a ∧ 0 ≤ b ∧ (∀ᵐ u ∂σ, 0 < u) ∧ Integrable (fun u => min 1 u) σ ∧
    ∀ t : ℝ, 0 < t → Integrable (jump t) σ ∧
      g t = a + b*t + ∫ u, jump t u ∂σ

def solutionLaplaceR : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ ρ : ℝ, ρ ≤ 2 → (∀ u, 0 < u → 0 ≤ weightR L ρ u) ∧
      (∀ᵐ u ∂rightDensity (weightR L ρ), 0 < u) ∧
      hasLaplaceR (deriv (deriv (lnR L ρ))) (rightDensity (weightR L ρ))

theorem prove_solutionLaplaceR : solutionLaplaceR := by
  intro m n _ _ L h ρ hr
  refine ⟨weight_nonneg h hr,density_support _,?_⟩
  intro t ht
  have hi : IntegrableOn (fun u => exp (-t*u) * weightR L ρ u) (Ioi 0) := by
    convert term_int (weight_meas L ρ) (kern_int h ρ).1 0 ht using 1
    ext u
    simp [mTerm]
  obtain ⟨hg,he⟩ := right_integral (g := fun u => exp (-t*u)) (weight_meas L ρ)
    (weight_nonneg h hr) hi
  refine ⟨hg,?_⟩
  rw [he,(lnR_DD h ρ ht).deriv]
  simp [moment,mTerm]

def solutionLevyR : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    (∀ u, 0 < u → 0 ≤ kern L 2 u) ∧
      levyR (deriv (lnR L 2)) 0 0 (rightDensity (kern L 2))

theorem prove_solutionLevyR : solutionLevyR := by
  intro m n _ _ L h
  have hk : ∀ u, 0 < u → 0 ≤ kern L 2 u := fun _ hu => kern_ge h le_rfl hu
  have hm := kern_meas L 2
  refine ⟨hk,le_rfl,le_rfl,density_support _,?_,?_⟩
  · apply (right_integral (g := fun u => min 1 u) hm hk _).1
    refine (kern_int h 2).1.mono_nonneg ?_ ?_ ?_
    · exact (Measurable.mul (by fun_prop : Measurable (fun u : ℝ => min 1 u)) hm).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact mul_nonneg (le_min zero_le_one (le_of_lt hu)) (hk u hu)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (hk u hu)
  intro t ht
  have hi := jump_int h 2 ht.le
  obtain ⟨hj,he⟩ := right_integral (g := jump t) hm hk hi.1
  refine ⟨hj,?_⟩
  rw [he,hi.2,initial_two,sub_zero,zero_mul,zero_add,zero_add,(lnR_D h 2 ht).deriv]

theorem smoothR {f : ℝ → ℝ}
    (hf : ∀ (k : ℕ) (x : ℝ), 0 < x → DifferentiableAt ℝ (iteratedDeriv k f) x)
    (n : ℕ) : ContDiffOn ℝ n f (Ioi 0) := by
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    intro x hx
    simpa using (hf 0 x hx).continuousAt.continuousWithinAt (s := Ioi 0)
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨?_,by simp,ih ?_⟩
    · intro t ht
      simpa using (hf 0 t ht).differentiableWithinAt (s := Ioi 0)
    intro k t ht
    rw [← iteratedDeriv_succ']
    exact hf _ _ ht

theorem derivs_smoothR {f : ℝ → ℝ} (hf : ∀ n : ℕ, ContDiffOn ℝ n f (Ioi 0))
    (k : ℕ) (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ (iteratedDeriv k f) x := by
  induction k generalizing f with
  | zero =>
    rw [iteratedDeriv_zero]
    exact ((hf 1).contDiffAt (Ioi_mem_nhds hx)).differentiableAt (by simp)
  | succ k ih =>
    rw [iteratedDeriv_succ']
    apply ih
    intro n
    have hd := hf (n+1)
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi] at hd
    exact hd.2.2

def claim_23 : Prop := ∀ f : ℝ → ℝ, logCompletelyR f → completelyR f

theorem prove_claim_23 : claim_23 := by
  intro f hf
  let g := fun t => log (f t)
  have hg (k : ℕ) (t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ (iteratedDeriv k g) t := by
    cases k with
    | zero => rw [iteratedDeriv_zero]; exact (hf.1 t ht).2
    | succ n => exact (hf.2 n t ht).1
  have hd : ∀ n : ℕ, ContDiffOn ℝ n f (Ioi 0) := by
    intro n
    exact (smoothR hg n).exp.congr (fun x hx => (Real.exp_log (hf.1 x hx).1).symm)
  have he {x : ℝ} (hx : 0 < x) : deriv f =ᶠ[𝓝 x] f * deriv g := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    have hh : f =ᶠ[𝓝 t] (fun s => exp (g s)) := by
      filter_upwards [eventually_gt_nhds ht] with s hs using (exp_log (hf.1 s hs).1).symm
    rw [hh.deriv_eq,((hf.1 _ ht).2.hasDerivAt.exp).deriv,exp_log (hf.1 _ ht).1]
    rfl
  intro k t ht
  refine ⟨derivs_smoothR hd _ _ ht,?_⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simpa using (hf.1 t ht).1.le
    | succ k =>
      have hg' : ContDiffOn ℝ k (deriv g) (Ioi 0) := by
        apply smoothR
        intro r x hx
        rw [← iteratedDeriv_succ']
        exact hg _ _ hx
      rw [iteratedDeriv_succ',(he ht).iteratedDeriv_eq,
        iteratedDeriv_mul ((hd k).contDiffAt (Ioi_mem_nhds ht)) (hg'.contDiffAt (Ioi_mem_nhds ht)),
        Finset.mul_sum]
      apply Finset.sum_nonneg
      intro i hi
      have hik := Finset.mem_range.mp hi
      have hh := mul_nonneg (mul_nonneg (Nat.cast_nonneg (k.choose i) (α := ℝ))
        (ih i hik)) (hf.2 (k-i) t ht).2
      change 0 ≤ (k.choose i : ℝ) * _ *
        ((-1:ℝ)^(k-i+1) * iteratedDeriv (k-i+1) g t) at hh
      rw [iteratedDeriv_succ'] at hh
      have heq : (-1:ℝ)^(k+1) = (-1:ℝ)^i * (-1:ℝ)^(k-i+1) := by
        rw [← pow_add,show i+(k-i+1) = k+1 by omega]
      rw [heq]
      convert hh using 1
      ring

theorem supported_decay {g : ℝ → ℝ} {σ : Measure ℝ} (hs : ∀ᵐ u ∂σ, 0 < u)
    (he : hasLaplaceR g σ) : Tendsto g atTop (𝓝 0) := by
  have hl := tendsto_integral_filter_of_dominated_convergence
    (F := fun (t u : ℝ) => exp (-t*u)) (f := fun _ => (0:ℝ)) (l := atTop)
    (fun u => exp (-1*u)) (by
      exact Eventually.of_forall fun _ => Measurable.aestronglyMeasurable (by fun_prop)) (by
      filter_upwards [eventually_ge_atTop 1] with t ht
      filter_upwards [hs] with u hu
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ht) hu.le))
    (he 1 one_pos).1 (by
      filter_upwards [hs] with u hu
      have hx := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hu))
      simpa [Function.comp_def,neg_mul] using hx)
  rw [integral_zero] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht using (he _ ht).2.symm

def proofStep3919_24 : Prop :=
  ∀ f : ℝ → ℝ, completelyR f ↔ ∃ σ : Measure ℝ, (∀ᵐ u ∂σ, 0 < u) ∧ hasLaplaceR f σ

theorem refute_proofStep3919_24 : ¬ proofStep3919_24 := by
  intro he
  have hf : completelyR (fun _ => 1) := by
    intro k t _
    have hz : iteratedDeriv k (fun _ : ℝ => (1:ℝ)) = fun _ => if k = 0 then 1 else 0 := by
      ext x
      rw [iteratedDeriv_const]
    rw [hz]
    refine ⟨differentiableAt_const _,?_⟩
    by_cases hk : k = 0 <;> simp [hk]
  obtain ⟨σ,hs,hg⟩ := (he _).mp hf
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (supported_decay hs hg))

theorem subcritical_no_levy :
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ ρ : ℝ, ρ < 2 → ¬ bernsteinR (deriv (lnR L ρ)) ∧
      ¬ ∃ (a b : ℝ) (σ : Measure ℝ), levyR (deriv (lnR L ρ)) a b σ := by
  intro m n _ _ L h ρ hr
  obtain ⟨t,ht,hneg⟩ := (prove_parameterVariantR m n L h ρ hr).2.2.2.1
  refine ⟨fun hb => hneg.not_ge (hb.1 t ht).1,?_⟩
  rintro ⟨a,b,σ,ha,hb,hs,_,he⟩
  rw [(he t ht).2] at hneg
  apply hneg.not_ge
  refine add_nonneg (add_nonneg ha (mul_nonneg hb ht.le)) (integral_nonneg_of_ae ?_)
  filter_upwards [hs] with u hu using jump_nonneg ht.le hu

def claim_25 : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ ρ : ℝ, bernsteinR (deriv (lnR L ρ))

theorem refute_claim_25 : ¬ claim_25 := by
  intro hh
  let L : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
  have h : positiveGrid L := fun _ _ => one_pos
  exact (subcritical_no_levy 1 1 L h 1 one_lt_two).1 (hh 1 1 L h 1)

noncomputable def cmD (f : ℝ → ℝ) (k : ℕ) (t : ℝ) := (-1:ℝ)^k * iteratedDeriv k f t
noncomputable def cmTaylor (f : ℝ → ℝ) (x : ℝ) (n : ℕ) (s : ℝ) :=
  ∑ k ∈ Finset.range (n+1), cmD f k s * (s-x)^k / k.factorial

theorem cmD_deriv {f : ℝ → ℝ} (hf : completelyR f) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (cmD f k) (-cmD f (k+1) s) s := by
  have hd := (hf k s hs).1.hasDerivAt.const_mul ((-1:ℝ)^k)
  unfold cmD
  simpa [iteratedDeriv_succ,pow_succ] using hd

theorem cm_nonneg {f : ℝ → ℝ} (hf : completelyR f) {x : ℝ} (hx : 0 < x) : 0 ≤ f x := by
  simpa using (hf 0 x hx).2

theorem cmTaylor_at {f : ℝ → ℝ} (x : ℝ) (n : ℕ) : cmTaylor f x n x = f x := by
  rw [cmTaylor,Finset.sum_range_succ']
  simp [cmD]

theorem cmTaylor_nonneg {f : ℝ → ℝ} (hf : completelyR f)
    {x s : ℝ} (hx : 0 < x) (hxs : x ≤ s) (n : ℕ) : 0 ≤ cmTaylor f x n s :=
  Finset.sum_nonneg fun k _ => div_nonneg (mul_nonneg (hf k s (hx.trans_le hxs)).2
    (pow_nonneg (sub_nonneg.mpr hxs) _)) (Nat.cast_nonneg _)

theorem cmTaylor_deriv {f : ℝ → ℝ} (hf : completelyR f) (x : ℝ) (n : ℕ)
    {s : ℝ} (hs : 0 < s) : HasDerivAt (cmTaylor f x n)
      (-(cmD f (n+1) s * (s-x)^n / n.factorial)) s := by
  induction n with
  | zero =>
    unfold cmTaylor
    simpa using cmD_deriv hf 0 hs
  | succ n ih =>
    have he : cmTaylor f x (n+1) = fun u => cmTaylor f x n u +
        cmD f (n+1) u * (u-x)^(n+1) / ((n+1).factorial:ℝ) := by
      ext u
      rw [cmTaylor,Finset.sum_range_succ,cmTaylor]
    rw [he]
    have hd := ((cmD_deriv hf (n+1) hs).mul
      (((hasDerivAt_id' s).sub_const x).pow (n+1))).div_const ((n+1).factorial:ℝ)
    convert (ih.add hd) using 1
    simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Pi.pow_apply,
      Nat.add_sub_cancel]
    field_simp
    ring

theorem cmTaylor_le {f : ℝ → ℝ} (hf : completelyR f)
    {x s : ℝ} (hx : 0 < x) (hxs : x ≤ s) (n : ℕ) : cmTaylor f x n s ≤ f x := by
  have hd (u : ℝ) (hu : x ≤ u) := cmTaylor_deriv hf x n (hx.trans_le hu)
  have hm : AntitoneOn (cmTaylor f x n) (Ici x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    · exact fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt
    intro u hu
    have hu' : x ≤ u := interior_subset hu
    rw [(hd u hu').deriv]
    exact neg_nonpos.mpr (div_nonneg (mul_nonneg (hf _ _ (hx.trans_le hu')).2
      (pow_nonneg (sub_nonneg.mpr hu') _)) (Nat.cast_nonneg _))
  exact (hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hxs) hxs).trans_eq (cmTaylor_at x n)

theorem cmTaylor_gap {f : ℝ → ℝ} (hf : completelyR f)
    {x s : ℝ} (hx : 0 < x) (hxs : x ≤ s) (n : ℕ) :
    f x - cmTaylor f x n s ≤ ((s-x)/(s-x/2))^n * f (x/2) := by
  let r := (s-x)/(s-x/2)
  have ha := half_pos hx
  have hb := half_lt_self hx
  have hc : 0 < s-x/2 := by linarith
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hxs) hc.le
  have hgap (u : ℝ) (hu : x ≤ u) (hus : u ≤ s) : u-x ≤ r*(u-x/2) := by
    rw [show r = (s-x)/(s-x/2) from rfl,div_mul_eq_mul_div,le_div_iff₀ hc]
    nlinarith
  let g := fun u => cmTaylor f x n u - r^n * cmTaylor f (x/2) n u
  have hd (u : ℝ) (hu : x ≤ u) := (cmTaylor_deriv hf x n (hx.trans_le hu)).sub
    ((cmTaylor_deriv hf (x/2) n (hx.trans_le hu)).const_mul (r^n))
  have hm : MonotoneOn g (Icc x s) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun u hu => (hd u hu.1).continuousAt.continuousWithinAt)
    · exact fun u hu => (hd u (interior_subset hu).1).differentiableAt.differentiableWithinAt
    intro u hu
    obtain ⟨hu1,hu2⟩ := mem_Icc.mp (interior_subset hu)
    have hp := pow_le_pow_left₀ (sub_nonneg.mpr hu1) (hgap u hu1 hu2) n
    rw [mul_pow] at hp
    have hr' := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (show 0 ≤ cmD f (n+1) u from (hf _ _ (hx.trans_le hu1)).2))
      (Nat.cast_nonneg n.factorial (α := ℝ))
    change 0 ≤ deriv (cmTaylor f x n - fun z => r^n * cmTaylor f (x/2) n z) u
    rw [(hd u hu1).deriv]
    simp only [div_eq_mul_inv] at hr' ⊢
    linarith
  have hh := hm (left_mem_Icc.mpr hxs) (right_mem_Icc.mpr hxs) hxs
  simp only [g,cmTaylor_at] at hh
  have hj := mul_le_mul_of_nonneg_left (cmTaylor_le hf ha hb.le n) (pow_nonneg hr n)
  have hk := mul_nonneg (pow_nonneg hr n) (cmTaylor_nonneg hf ha (hb.le.trans hxs) n)
  change _ ≤ r^n * _
  linarith

theorem cmTaylor_sum {f : ℝ → ℝ} (hf : completelyR f)
    {x s : ℝ} (hx : 0 < x) (hxs : x ≤ s) :
    HasSum (fun k : ℕ => cmD f k s * (s-x)^k / k.factorial) (f x) := by
  have hh (k : ℕ) : 0 ≤ cmD f k s * (s-x)^k / k.factorial :=
    div_nonneg (mul_nonneg (hf k s (hx.trans_le hxs)).2
      (pow_nonneg (sub_nonneg.mpr hxs) _)) (Nat.cast_nonneg _)
  rw [hasSum_iff_tendsto_nat_of_nonneg hh,← tendsto_add_atTop_iff_nat 1]
  have hd : 0 < s-x/2 := by linarith
  have hr := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (sub_nonneg.mpr hxs) hd.le)
    ((div_lt_one hd).mpr (by linarith))
  have hl := (hr.mul_const (f (x/2))).const_sub (f x)
  rw [zero_mul,sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun n => sub_le_comm.mp (cmTaylor_gap hf hx hxs n)) (cmTaylor_le hf hx hxs)

noncomputable def meshR (n : ℕ) : ℝ := (n:ℝ)+1
noncomputable def offsetR (a : ℝ) (n : ℕ) :=
  meshR n - meshR n * exp (-a/meshR n)
noncomputable def coeffR (f : ℝ → ℝ) (a : ℝ) (n k : ℕ) :=
  cmD f k (meshR n) * (meshR n * exp (-a/meshR n))^k / k.factorial

theorem mesh_pos (n : ℕ) : 0 < meshR n := by unfold meshR; positivity

noncomputable def atomR (n k : ℕ) : Icc (0:ℝ) 1 :=
  ⟨exp (-(k:ℝ)/meshR n),(exp_pos _).le,
    exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) (mesh_pos n).le)⟩

theorem offset_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < offsetR a n := by
  have hh := mesh_pos n
  exact sub_pos.mpr (mul_lt_of_lt_one_right hh
    (exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr ha) hh)))

theorem offset_limit (a : ℝ) : Tendsto (offsetR a) atTop (𝓝 a) := by
  have hh : Tendsto meshR atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hd := (((hasDerivAt_id' (0:ℝ)).const_mul (-a)).exp).tendsto_slope_zero_right
  have ht := (hd.comp (tendsto_inv_atTop_nhdsGT_zero.comp hh)).neg
  simp only [Function.comp_def,smul_eq_mul,zero_add,mul_zero,exp_zero,one_mul,mul_one,
    inv_inv,neg_neg] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  rw [offsetR,div_eq_mul_inv]
  ring

theorem coeff_nn {f : ℝ → ℝ} (hf : completelyR f) (a : ℝ) (n k : ℕ) :
    0 ≤ coeffR f a n k :=
  div_nonneg (mul_nonneg (hf _ _ (mesh_pos n)).2
    (pow_nonneg (mul_pos (mesh_pos n) (exp_pos _)).le _)) (Nat.cast_nonneg _)

theorem coeff_sum {f : ℝ → ℝ} (hf : completelyR f) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    HasSum (coeffR f a n) (f (offsetR a n)) := by
  have he : offsetR a n ≤ meshR n := sub_le_self _ (mul_pos (mesh_pos n) (exp_pos _)).le
  refine (cmTaylor_sum hf (offset_pos ha n) he).congr_fun ?_
  intro k
  rw [coeffR,offsetR,sub_sub_cancel]

theorem coeff_tilt (f : ℝ → ℝ) (a b : ℝ) (n k : ℕ) :
    coeffR f a n k * (atomR n k : ℝ)^(b-a) = coeffR f b n k := by
  simp only [coeffR,atomR,← Real.exp_mul,mul_pow,← exp_nat_mul]
  rw [div_mul_eq_mul_div,mul_assoc, mul_assoc (meshR n ^ k),← Real.exp_add]
  rw [show (k:ℝ)*(-a/meshR n) + (-(k:ℝ)/meshR n)*(b-a) = (k:ℝ)*(-b/meshR n) by ring]

abbrev UnitR := ↥(Icc (0:ℝ) 1)

noncomputable def discreteR (f : ℝ → ℝ) (a : ℝ) (n : ℕ) : Measure UnitR :=
  Measure.sum (fun k => ENNReal.ofReal (coeffR f a n k) • Measure.dirac (atomR n k))

theorem discrete_mass {f : ℝ → ℝ} (hf : completelyR f) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    discreteR f a n univ = ENNReal.ofReal (f (offsetR a n)) := by
  rw [discreteR,Measure.sum_apply _ MeasurableSet.univ,
    ← (coeff_sum hf ha n).tsum_eq,ENNReal.ofReal_tsum_of_nonneg
      (coeff_nn hf _ n) (coeff_sum hf ha n).summable]
  simp

noncomputable def finiteR {f : ℝ → ℝ} (hf : completelyR f) {a : ℝ} (ha : 0 < a)
    (n : ℕ) : FiniteMeasure UnitR :=
  ⟨discreteR f a n,⟨by rw [discrete_mass hf ha n];exact ENNReal.ofReal_lt_top⟩⟩

theorem discrete_integral {f : ℝ → ℝ} (hf : completelyR f) {a : ℝ} (ha : 0 < a)
    (n : ℕ) (g : BoundedContinuousFunction UnitR ℝ) :
    (∫ x, g x ∂(finiteR hf ha n : Measure UnitR)) =
      ∑' k, coeffR f a n k * g (atomR n k) := by
  have hi := g.integrable (finiteR hf ha n : Measure UnitR)
  change Integrable g (Measure.sum (fun k => ENNReal.ofReal (coeffR f a n k) •
    Measure.dirac (atomR n k))) at hi
  refine (integral_sum_measure hi).trans ?_
  apply tsum_congr
  intro k
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (coeff_nn hf a n k),smul_eq_mul]

noncomputable def ulR := Ultrafilter.of (atTop : Filter ℕ)

theorem offset_f_lim {f : ℝ → ℝ} (hf : completelyR f) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => f (offsetR a n)) atTop (𝓝 (f a)) := by
  have hc : ContinuousAt f a := by simpa using (hf 0 a ha).1.continuousAt
  exact hc.tendsto.comp (offset_limit a)

theorem finiteR_limit {f : ℝ → ℝ} (hf : completelyR f) {a : ℝ} (ha : 0 < a) :
    ∃ μ : FiniteMeasure UnitR, Tendsto (finiteR hf ha) (ulR : Filter ℕ) (𝓝 μ) := by
  have hK := isCompact_setOfPred_finiteMeasure_le_of_compactSpace UnitR (f a + 1).toNNReal
  have hh := (offset_f_lim hf ha).eventually_lt_const (lt_add_one (f a))
  have hle : (↑(Ultrafilter.map (finiteR hf ha) ulR) : Filter (FiniteMeasure UnitR)) ≤
      𝓟 {μ : FiniteMeasure UnitR | μ.mass ≤ (f a + 1).toNNReal} := by
    rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
    apply (Ultrafilter.of_le (atTop : Filter ℕ))
    filter_upwards [hh] with n hn
    change (finiteR hf ha n).mass ≤ (f a + 1).toNNReal
    rw [← ENNReal.coe_le_coe,FiniteMeasure.ennreal_mass]
    change discreteR f a n univ ≤ _
    rw [discrete_mass hf ha n]
    exact ENNReal.ofReal_le_ofReal hn.le
  obtain ⟨μ,_,hm⟩ := hK.ultrafilter_le_nhds _ hle
  rw [Ultrafilter.coe_map] at hm
  exact ⟨μ,hm⟩

noncomputable def weightedBy {α : Type} [MeasurableSpace α] (μ : Measure α) (W : α → ℝ) :=
  μ.withDensity (fun x => ((W x).toNNReal : ENNReal))

theorem weighted_int {α : Type} [MeasurableSpace α] {μ : Measure α} {W : α → ℝ}
    (hm : Measurable W) (hp : ∀ x, 0 ≤ W x) (g : α → ℝ) :
    Integrable g (weightedBy μ W) ↔ Integrable (fun x => W x * g x) μ := by
  rw [weightedBy,integrable_withDensity_iff_integrable_coe_smul hm.real_toNNReal]
  simp only [smul_eq_mul,Real.coe_toNNReal _ (hp _)]

theorem weighted_val {α : Type} [MeasurableSpace α] {μ : Measure α} {W : α → ℝ}
    (hm : Measurable W) (hp : ∀ x, 0 ≤ W x) (g : α → ℝ) :
    (∫ x, g x ∂weightedBy μ W) = ∫ x, W x * g x ∂μ := by
  rw [weightedBy,integral_withDensity_eq_integral_smul hm.real_toNNReal]
  apply integral_congr_ae
  filter_upwards with x
  change ((W x).toNNReal : ℝ) * g x = _
  rw [Real.coe_toNNReal _ (hp x)]

theorem weighted_finite {α : Type} [MeasurableSpace α] {μ : Measure α} {W : α → ℝ}
    (hm : Measurable W) (hp : ∀ x, 0 ≤ W x) (hi : Integrable W μ) :
    IsFiniteMeasure (weightedBy μ W) := by
  have h : Integrable (fun _ => (1:ℝ)) (weightedBy μ W) := by
    rw [weighted_int hm hp]
    simpa using hi
  exact (integrable_const_iff.mp h).resolve_left one_ne_zero

noncomputable def testPower {a b : ℝ} (hab : a < b) : BoundedContinuousFunction UnitR ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x : UnitR => (x:ℝ)^(b-a), continuous_subtype_val.rpow_const
      (fun _ => .inr (sub_nonneg.mpr hab.le))⟩

theorem power_nn {a b : ℝ} (hab : a < b) (x : UnitR) :
    0 ≤ testPower hab x := rpow_nonneg x.property.1 _

theorem test_moment {f : ℝ → ℝ} (hf : completelyR f) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) {μ : FiniteMeasure UnitR} (hl : Tendsto (finiteR hf ha) (ulR : Filter ℕ) (𝓝 μ)) :
    (∫ x, testPower hab x ∂(μ : Measure UnitR)) = f b := by
  have ht := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hl (testPower hab)
  have he := (offset_f_lim hf (ha.trans hab)).mono_left (Ultrafilter.of_le atTop)
  apply tendsto_nhds_unique ht
  refine he.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [discrete_integral hf ha,← (coeff_sum hf (ha.trans hab) n).tsum_eq]
  exact tsum_congr fun k => (coeff_tilt f a b n k).symm

theorem tilt_eq {f : ℝ → ℝ} (hf : completelyR f) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a < b) {μ ν : FiniteMeasure UnitR}
    (hl : Tendsto (finiteR hf ha) (ulR : Filter ℕ) (𝓝 μ))
    (hl' : Tendsto (finiteR hf hb) (ulR : Filter ℕ) (𝓝 ν)) :
    (ν : Measure UnitR) = weightedBy (μ : Measure UnitR) (testPower hab) := by
  have hm := (testPower hab).continuous.measurable
  have := weighted_finite hm (power_nn hab) ((testPower hab).integrable (μ : Measure UnitR))
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [weighted_val hm (power_nn hab)]
  have hx := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hl (testPower hab * g)
  have hy := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hl' g
  apply tendsto_nhds_unique hy
  refine hx.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [discrete_integral hf ha,discrete_integral hf hb]
  apply tsum_congr
  intro k
  rw [mul_apply,← mul_assoc]
  exact congrArg (fun z => z * g (atomR n k)) (coeff_tilt f a b n k)

noncomputable def logAxis (x : UnitR) := if (x:ℝ) = 0 then 0 else -log (x:ℝ)
noncomputable def unweight (x : UnitR) := if (x:ℝ) = 0 then 0 else (x:ℝ)⁻¹

theorem logAxis_meas : Measurable logAxis := by
  unfold logAxis
  exact Measurable.ite (measurableSet_eq_fun measurable_subtype_coe measurable_const)
    measurable_const (by fun_prop)
theorem unweight_meas : Measurable unweight := by
  unfold unweight
  exact Measurable.ite (measurableSet_eq_fun measurable_subtype_coe measurable_const)
    measurable_const (by fun_prop)
theorem unweight_nn (x : UnitR) : 0 ≤ unweight x := by
  unfold unweight
  split
  · exact le_rfl
  exact inv_nonneg.mpr x.property.1

theorem weight_cancel {a t : ℝ} (ha : a < 1) (ht : a < t) :
    (fun x : UnitR => testPower ha x * (unweight x * exp (-t * logAxis x))) = testPower ht := by
  ext x
  change (x:ℝ)^(1-a) * (unweight x * exp (-t*logAxis x)) = (x:ℝ)^(t-a)
  rcases x.property.1.eq_or_lt with h|h
  · rw [← h,Real.zero_rpow (sub_pos.mpr ha).ne',Real.zero_rpow (sub_pos.mpr ht).ne',zero_mul]
  rw [unweight,ite_eq_right h.ne',logAxis,ite_eq_right h.ne',neg_mul_neg,mul_comm t,← Real.rpow_def_of_pos h,
    ← Real.rpow_neg_one,← Real.rpow_add h,← Real.rpow_add h]
  congr 1
  ring

theorem widder_forward {f : ℝ → ℝ} (hf : completelyR f) :
    ∃ σ : Measure ℝ, (∀ᵐ u ∂σ, 0 ≤ u) ∧ hasLaplaceR f σ := by
  obtain ⟨μ,hμ⟩ := finiteR_limit hf one_pos
  refine ⟨(weightedBy (μ : Measure UnitR) unweight).map logAxis,?_,?_⟩
  · apply (ae_map_iff logAxis_meas.aemeasurable measurableSet_Ici).mpr
    filter_upwards with x
    change 0 ≤ logAxis x
    unfold logAxis
    split
    · exact le_rfl
    exact neg_nonneg.mpr (log_nonpos x.property.1 x.property.2)
  intro t ht
  let a := min t 1 / 2
  have ha : 0 < a := half_pos (lt_min ht one_pos)
  have hab : a < 1 := (half_lt_self (lt_min ht one_pos)).trans_le (min_le_right _ _)
  have hat : a < t := (half_lt_self (lt_min ht one_pos)).trans_le (min_le_left _ _)
  obtain ⟨ν,hν⟩ := finiteR_limit hf ha
  have he := tilt_eq hf ha one_pos hab hν hμ
  have hm := (testPower hab).continuous.measurable
  have hg : Measurable (fun u : ℝ => exp (-t*u)) := by fun_prop
  rw [integrable_map_measure hg.aestronglyMeasurable logAxis_meas.aemeasurable,
    integral_map logAxis_meas.aemeasurable hg.aestronglyMeasurable,
    weighted_int unweight_meas unweight_nn,weighted_val unweight_meas unweight_nn,he,
    weighted_int hm (power_nn hab),weighted_val hm (power_nn hab)]
  simp only [Function.comp_def]
  rw [weight_cancel hab hat]
  exact ⟨(testPower hat).integrable _, (test_moment hf ha hat hν).symm⟩

noncomputable def lapT (k : ℕ) (t u : ℝ) := u^k * exp (-t*u)
noncomputable def lapM (σ : Measure ℝ) (k : ℕ) (t : ℝ) := ∫ u, lapT k t u ∂σ

theorem lapT_nonneg (k : ℕ) (t : ℝ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ lapT k t u :=
  mul_nonneg (pow_nonneg hu _) (exp_pos _).le

theorem lapT_bound {s a u : ℝ} (ha : 0 < a) (hs : 2*a ≤ s) (hu : 0 ≤ u) (k : ℕ) :
    ‖lapT k s u‖ ≤ ((k.factorial:ℝ)/a^k)*exp (-a*u) := by
  rw [Real.norm_of_nonneg (lapT_nonneg k s hu),lapT]
  rcases hu.eq_or_lt with rfl|hp
  · cases k with
    | zero => simp
    | succ k => simp; positivity
  have hh := mul_le_mul_of_nonneg_right
    (pow_exp_bound k ha (by linarith : a ≤ s-a) hp) (exp_pos (-a*u)).le
  rwa [mul_assoc,← exp_add,show -(s-a)*u + -a*u = -s*u by ring] at hh

theorem lapT_int {σ : Measure ℝ} (hs : ∀ᵐ u ∂σ, 0 ≤ u)
    (hi : ∀ t : ℝ, 0 < t → Integrable (fun u => exp (-t*u)) σ)
    (k : ℕ) {t : ℝ} (ht : 0 < t) : Integrable (lapT k t) σ := by
  refine ((hi (t/2) (half_pos ht)).const_mul ((k.factorial:ℝ)/(t/2)^k)).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold lapT
    fun_prop
  filter_upwards [hs] with u hu using lapT_bound (half_pos ht) (by linarith) hu k

theorem lapM_deriv {σ : Measure ℝ} (hs : ∀ᵐ u ∂σ, 0 ≤ u)
    (hi : ∀ t : ℝ, 0 < t → Integrable (fun u => exp (-t*u)) σ)
    (k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (lapM σ k) (-lapM σ (k+1) t) t := by
  have ha : 0 < t/4 := by positivity
  have hm (j : ℕ) (s : ℝ) : Measurable (lapT j s) := by unfold lapT; fun_prop
  unfold lapM
  rw [← integral_neg]
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := lapT k)
    (F' := fun s u => -lapT (k+1) s u) (Ioi_mem_nhds (half_lt_self ht))
    (Eventually.of_forall fun s => (hm _ s).aestronglyMeasurable)
    (lapT_int hs hi k ht) (hm (k+1) t).neg.aestronglyMeasurable _
    ((hi _ ha).const_mul (((k+1).factorial:ℝ)/(t/4)^(k+1))) _).2
  · filter_upwards [hs] with u hu
    intro s hst
    rw [norm_neg]
    exact lapT_bound ha (by linarith [mem_Ioi.mp hst]) hu _
  filter_upwards with u
  intro s _
  convert ((((hasDerivAt_id' s).neg.mul_const u).exp).const_mul (u^k)) using 1 <;> try rfl
  simp only [lapT,pow_succ,Pi.neg_apply]
  ring

theorem lapM_iter {σ : Measure ℝ} {g : ℝ → ℝ} (hs : ∀ᵐ u ∂σ, 0 ≤ u)
    (hi : ∀ t : ℝ, 0 < t → Integrable (fun u => exp (-t*u)) σ)
    (he : ∀ t, 0 < t → g t = lapM σ 0 t) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv k g t = (-1:ℝ)^k * lapM σ k t ∧
    HasDerivAt (iteratedDeriv k g) ((-1:ℝ)^(k+1) * lapM σ (k+1) t) t := by
  induction k generalizing t with
  | zero =>
    refine ⟨by simp [he t ht],?_⟩
    simp only [iteratedDeriv_zero,Nat.zero_add,pow_one,neg_one_mul]
    apply (lapM_deriv hs hi 0 ht).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds ht] with s hp using he s hp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    refine ⟨(ih ht).2.deriv,?_⟩
    rw [pow_succ (-1:ℝ) (k+1),mul_assoc,neg_one_mul]
    apply ((lapM_deriv hs hi (k+1) ht).const_mul ((-1:ℝ)^(k+1))).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds ht] with s hp using (ih hp).2.deriv

def reading_26 : Prop :=
  ∀ f : ℝ → ℝ, completelyR f ↔ ∃ σ : Measure ℝ, (∀ᵐ u ∂σ, 0 ≤ u) ∧ hasLaplaceR f σ

theorem prove_reading_26 : reading_26 := by
  intro f
  refine ⟨widder_forward,?_⟩
  rintro ⟨σ,hs,hg⟩ k t ht
  have he (s : ℝ) (hp : 0 < s) : f s = lapM σ 0 s := by
    simp [lapM,lapT,(hg s hp).2]
  obtain ⟨hv,hd⟩ := lapM_iter hs (fun t ht => (hg t ht).1) he k ht
  refine ⟨hd.differentiableAt,?_⟩
  rw [hv,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]
  apply integral_nonneg_of_ae
  filter_upwards [hs] with u hu using lapT_nonneg k t hu

noncomputable def removeZero (u : ℝ) := if 0 < u then u⁻¹ else 0

theorem remove_meas : Measurable removeZero :=
  Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

theorem remove_nn (u : ℝ) : 0 ≤ removeZero u := by
  unfold removeZero
  split
  · exact (inv_pos.mpr ‹0 < u›).le
  exact le_rfl

theorem remove_support (σ : Measure ℝ) : ∀ᵐ u ∂weightedBy σ removeZero, 0 < u := by
  rw [weightedBy,ae_withDensity_iff remove_meas.real_toNNReal.coe_nnreal_ennreal]
  filter_upwards with u
  intro hu
  by_contra h
  simp [removeZero,h] at hu

theorem split_at_zero {g : ℝ → ℝ} {σ : Measure ℝ} (hs : ∀ᵐ u ∂σ, 0 ≤ u)
    (hg : hasLaplaceR g σ) {t : ℝ} (ht : 0 < t) :
    Integrable (lapT 1 t) (weightedBy σ removeZero) ∧
    g t = σ.real {0} + lapM (weightedBy σ removeZero) 1 t := by
  have hi := (hg _ ht).1
  have hI := hi.indicator (measurableSet_singleton 0)
  have he : (fun u => removeZero u * lapT 1 t u) =ᵐ[σ] (fun u => exp (-t*u)) -
      ({0} : Set ℝ).indicator (fun u => exp (-t*u)) := by
    filter_upwards [hs] with u hu
    rcases hu.eq_or_lt with rfl|h
    · simp [removeZero]
    simp [removeZero,h,h.ne',lapT]
  rw [lapM,weighted_int remove_meas remove_nn,weighted_val remove_meas remove_nn]
  refine ⟨(hi.sub hI).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_sub' hi hI,integral_indicator (measurableSet_singleton _),
    Measure.restrict_singleton,integral_smul_measure,integral_dirac,(hg t ht).2]
  simp [Measure.real]

def hasExpFirst (σ : Measure ℝ) := ∀ t : ℝ, 0 < t → Integrable (lapT 1 t) σ

noncomputable def shiftedJump (a t u : ℝ) := exp (-a*u) * jump t u
noncomputable def levyInt (σ : Measure ℝ) (a t : ℝ) := ∫ u, shiftedJump a t u ∂σ

theorem shifted_int {σ : Measure ℝ} (hs : ∀ᵐ u ∂σ, 0 < u) (hi : hasExpFirst σ)
    {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) : Integrable (shiftedJump a t) σ := by
  refine ((hi _ ha).const_mul t).mono_nonneg ?_ ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold shiftedJump jump
    fun_prop
  · filter_upwards [hs] with u hu using mul_nonneg (exp_pos _).le (jump_nonneg ht hu)
  filter_upwards [hs] with u hu
  exact (mul_le_mul_of_nonneg_left (jump_bound ht hu) (exp_pos (-a*u)).le).trans_eq (by
    simp only [lapT,pow_one]; ring)

theorem shift_deriv {σ : Measure ℝ} (hs : ∀ᵐ u ∂σ, 0 < u) (hi : hasExpFirst σ)
    {a t : ℝ} (hat : 0 < a+t) (hj : Integrable (shiftedJump a t) σ) :
    HasDerivAt (levyInt σ a) (lapM σ 1 (a+t)) t := by
  have hh := half_pos hat
  have hm (s) : Measurable (lapT 1 (a+s)) := by unfold lapT; fun_prop
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := shiftedJump a)
    (F' := fun s => lapT 1 (a+s)) (Ioi_mem_nhds (by linarith : (a+t)/2-a < t))
    _ hj (hm t).aestronglyMeasurable _ (hi _ hh) _).2
  · apply Eventually.of_forall
    intro s
    apply Measurable.aestronglyMeasurable
    unfold shiftedJump jump
    fun_prop
  · filter_upwards [hs] with u hu
    intro s hst
    rw [Real.norm_of_nonneg (lapT_nonneg _ _ hu.le)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hu.le _)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [mem_Ioi.mp hst]) hu.le)
  filter_upwards with u
  intro s _
  convert (((((hasDerivAt_id' s).neg.mul_const u).exp).const_sub 1).const_mul (exp (-a*u)))
    using 1 <;> try rfl
  simp only [lapT,pow_one,Pi.neg_apply,neg_add,add_mul,exp_add]
  ring

theorem shift_value {σ : Measure ℝ} (hs : ∀ᵐ u ∂σ, 0 < u) (hi : hasExpFirst σ)
    {f : ℝ → ℝ} {b : ℝ} (hd : ∀ x, 0 < x → HasDerivAt f (b + lapM σ 1 x) x)
    {a : ℝ} (ha : 0 < a) : levyInt σ a 1 = f (a+1) - f a - b := by
  let g := fun t => f (a+t) - b*t - levyInt σ a t
  have hz (t : ℝ) (ht : 0 ≤ t) : HasDerivAt g 0 t := by
    have hp : 0 < a+t := by linarith
    have hh := (hd _ hp).comp t ((hasDerivAt_id' t).const_add a)
    convert ((hh.sub ((hasDerivAt_id' t).const_mul b)).sub
      (shift_deriv hs hi hp (shifted_int hs hi ha ht))) using 1 <;> try rfl
    simp
  obtain ⟨_,_,h⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) zero_lt_one
    (fun t ht => (hz t ht.1).continuousAt.continuousWithinAt) (fun t ht => hz t ht.1.le)
  have h0 : levyInt σ a 0 = 0 := by simp [levyInt,shiftedJump,jump]
  simp only [g,sub_zero,div_one,mul_one,mul_zero,add_zero,h0] at h
  linarith

theorem shift_bound {σ : Measure ℝ} (hs : ∀ᵐ u ∂σ, 0 < u) (hi : hasExpFirst σ)
    {f : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hf : ∀ t, 0 < t → 0 ≤ f t)
    (hd : ∀ x, 0 < x → HasDerivAt f (b + lapM σ 1 x) x) :
    Integrable (jump 1) σ := by
  have hh : Tendsto (fun n : ℕ => (meshR n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (show Tendsto meshR atTop atTop from
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hp (n : ℕ) := inv_pos.mpr (mesh_pos n)
  let G := fun n => shiftedJump (meshR n)⁻¹ 1
  have hg (n) : Integrable (G n) σ := shifted_int hs hi (hp n) zero_le_one
  have hl : Tendsto (fun n => f ((meshR n)⁻¹+1)) atTop (𝓝 (f 1)) := by
    have h0 := hh.add_const 1
    rw [zero_add] at h0
    exact (hd 1 one_pos).continuousAt.tendsto.comp h0
  refine integrable_of_tendsto (G := G) ?_ (fun n => (hg n).aestronglyMeasurable) ?_
  · filter_upwards with u
    simpa [G,shiftedJump] using ((hh.neg.mul_const u).rexp.mul_const (jump 1 u))
  refine ne_of_lt (lt_of_le_of_lt (liminf_le_of_frequently_le ?_)
    (ENNReal.ofReal_lt_top (r := f 1 + 1)))
  apply Eventually.frequently
  filter_upwards [hl.eventually_lt_const (lt_add_one (f 1))] with n hn
  have hnn : 0 ≤ᵐ[σ] G n := by
    filter_upwards [hs] with u hu using mul_nonneg (exp_pos _).le (jump_nonneg zero_le_one hu)
  have he : (∫⁻ u, ‖G n u‖ₑ ∂σ) = ENNReal.ofReal (levyInt σ (meshR n)⁻¹ 1) := by
    change _ = ENNReal.ofReal (∫ u, G n u ∂σ)
    rw [ofReal_integral_eq_lintegral_ofReal (hg n) hnn]
    apply lintegral_congr_ae
    filter_upwards [hnn] with u hu using Real.eNorm_eq_ofReal hu
  rw [he,shift_value hs hi hd (hp n)]
  exact ENNReal.ofReal_le_ofReal (by linarith [hf _ (hp n)])

theorem jump_min_lower {u : ℝ} (hu : 0 < u) : min 1 u ≤ 2 * jump 1 u := by
  have he := add_one_le_exp u
  have hp : u/(u+1) ≤ jump 1 u := by
    rw [jump,neg_one_mul,exp_neg]
    have h := one_div_le_one_div_of_le (by positivity : 0 < u+1) he
    rw [one_div,one_div] at h
    have hl : u/(u+1) = 1-(u+1)⁻¹ := by field_simp; ring
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 2))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  rcases le_total 1 u with h|h
  · rw [min_eq_left h]; linarith
  rw [min_eq_right h]
  nlinarith

theorem jump_min_upper {t u : ℝ} (ht : 0 ≤ t) (hu : 0 < u) :
    jump t u ≤ max 1 t * min 1 u := by
  rcases le_total 1 u with h|h
  · rw [min_eq_left h,mul_one]
    exact (sub_le_self _ (exp_pos _).le).trans (le_max_left _ _)
  rw [min_eq_right h]
  exact (jump_bound ht hu).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hu.le)

theorem min_int {σ : Measure ℝ} (hs : ∀ᵐ u ∂σ, 0 < u) (hj : Integrable (jump 1) σ) :
    Integrable (fun u => min 1 u) σ := by
  refine (hj.const_mul 2).mono_nonneg (Measurable.aestronglyMeasurable (by fun_prop)) ?_ ?_
  · filter_upwards [hs] with u hu using le_min zero_le_one hu.le
  filter_upwards [hs] with u hu using jump_min_lower hu

theorem jump_levy_int {σ : Measure ℝ} (hs : ∀ᵐ u ∂σ, 0 < u)
    (hi : Integrable (fun u => min 1 u) σ) {t : ℝ} (ht : 0 ≤ t) : Integrable (jump t) σ := by
  refine (hi.const_mul (max 1 t)).mono_nonneg ?_ ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold jump
    fun_prop
  · filter_upwards [hs] with u hu using jump_nonneg ht hu
  filter_upwards [hs] with u hu using jump_min_upper ht hu

theorem jump_levy_zero {σ : Measure ℝ} (hs : ∀ᵐ u ∂σ, 0 < u)
    (hi : Integrable (fun u => min 1 u) σ) :
    Tendsto (fun t => ∫ u, jump t u ∂σ) (𝓝[>] 0) (𝓝 0) := by
  have hl := tendsto_integral_filter_of_dominated_convergence (F := jump) (l := 𝓝[>] (0:ℝ))
    (f := fun _ => (0:ℝ)) (fun u => min 1 u) (by
      filter_upwards [self_mem_nhdsWithin] with t ht using
        (jump_levy_int hs hi (le_of_lt ht)).aestronglyMeasurable) (by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 from one_pos))] with t ht ht'
      filter_upwards [hs] with u hu
      rw [Real.norm_of_nonneg (jump_nonneg (le_of_lt ht) hu)]
      simpa [max_eq_left (mem_Iio.mp ht').le] using jump_min_upper (le_of_lt ht) hu) hi (by
      filter_upwards with u
      have hc : Continuous (fun t => jump t u) := by unfold jump; fun_prop
      simpa [jump] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  simpa using hl

theorem jump_levy_D {σ : Measure ℝ} (hs : ∀ᵐ u ∂σ, 0 < u) (hi : hasExpFirst σ)
    {t : ℝ} (ht : 0 < t) (hj : Integrable (jump t) σ) :
    HasDerivAt (fun x => ∫ u, jump x u ∂σ) (lapM σ 1 t) t := by
  have he (x) : shiftedJump 0 x = jump x := by ext u; simp [shiftedJump]
  have hh := shift_deriv hs hi (show 0 < 0+t by simpa)
    (show Integrable (shiftedJump 0 t) σ by rwa [he])
  unfold levyInt at hh
  simpa only [he,zero_add] using hh

theorem levy_forward {f : ℝ → ℝ} (hf : bernsteinR f) :
    ∃ (a b : ℝ) (σ : Measure ℝ), levyR f a b σ := by
  obtain ⟨μ,hm,hg⟩ := widder_forward hf.2
  let σ := weightedBy μ removeZero
  let b := μ.real {0}
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have hs : ∀ᵐ u ∂σ, 0 < u := remove_support _
  have hi : hasExpFirst σ := fun _ ht => (split_at_zero hm hg ht).1
  have hd (x) (hx : 0 < x) : HasDerivAt f (b + lapM σ 1 x) x :=
    (split_at_zero hm hg hx).2 ▸ (hf.1 _ hx).2.hasDerivAt
  have hm1 := min_int hs (shift_bound hs hi hb (fun t ht => (hf.1 t ht).1) hd)
  let F := fun t => f t - b*t - ∫ u, jump t u ∂σ
  have hd0 (t) (ht : 0 < t) : HasDerivAt F 0 t := by
    convert (((hd t ht).sub ((hasDerivAt_id' t).const_mul b)).sub
      (jump_levy_D hs hi ht (jump_levy_int hs hm1 ht.le))) using 1
    simp
  have he (t : ℝ) (ht : 0 < t) : f t = F 1 + b*t + ∫ u, jump t u ∂σ := by
    have hh := const_on_positive hd0 ht one_pos
    change f t - b*t - (∫ u, jump t u ∂σ) = F 1 at hh
    linarith
  refine ⟨F 1,b,σ,?_,hb,hs,hm1,fun t ht => ⟨jump_levy_int hs hm1 ht.le,he t ht⟩⟩
  have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl := (h0.const_mul b).const_add (F 1)
  have hh := hl.add (jump_levy_zero hs hm1)
  simp only [mul_zero,add_zero] at hh
  apply ge_of_tendsto hh
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hf.1 _ ht).1.trans_eq (he t ht)

theorem levy_exp_first {σ : Measure ℝ} (hs : ∀ᵐ u ∂σ, 0 < u)
    (hi : Integrable (fun u => min 1 u) σ) : hasExpFirst σ := by
  intro t ht
  refine (hi.const_mul (max 1 (1/t))).mono_nonneg ?_ ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold lapT
    fun_prop
  · filter_upwards [hs] with u hu using lapT_nonneg _ _ hu.le
  filter_upwards [hs] with u hu
  rcases le_total 1 u with h|h
  · rw [min_eq_left h,mul_one]
    apply le_trans _ (le_max_right _ _)
    simpa [lapT] using pow_exp_bound 1 ht le_rfl hu
  rw [min_eq_right h,lapT,pow_one,mul_comm u]
  exact mul_le_mul_of_nonneg_right
    ((exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) hu.le)).trans
      (le_max_left _ _)) hu.le

theorem levy_reverse {f : ℝ → ℝ} {a b : ℝ} {σ : Measure ℝ}
    (hg : levyR f a b σ) : bernsteinR f := by
  obtain ⟨ha,hb,hs,hi,he⟩ := hg
  have hm := levy_exp_first hs hi
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt f (b + lapM σ 1 t) t := by
    have hj := jump_levy_D hs hm ht (he t ht).1
    have hh := (((hasDerivAt_id' t).const_mul b).const_add a).add hj
    rw [mul_one] at hh
    apply hh.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds ht] with x hx using (he x hx).2
  constructor
  · intro t ht
    refine ⟨?_,(hd t ht).differentiableAt⟩
    rw [(he t ht).2]
    refine add_nonneg (add_nonneg ha (mul_nonneg hb ht.le)) (integral_nonneg_of_ae ?_)
    filter_upwards [hs] with u hu using jump_nonneg ht.le hu
  apply (prove_reading_26 _).mpr
  let W := fun u : ℝ => max 0 u
  have hW : Measurable W := by unfold W; fun_prop
  have hn : ∀ u, 0 ≤ W u := fun _ => le_max_left _ _
  refine ⟨ENNReal.ofReal b • Measure.dirac 0 + weightedBy σ W,?_,?_⟩
  · rw [ae_add_measure_iff]
    refine ⟨Measure.ae_smul_measure ((ae_dirac_iff measurableSet_Ici).mpr le_rfl) _,?_⟩
    apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [hs] with u hu using hu.le
  intro t ht
  have hmu : Integrable (fun u => exp (-t*u)) (ENNReal.ofReal b • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have heq : (fun u => W u * exp (-t*u)) =ᵐ[σ] lapT 1 t := by
    filter_upwards [hs] with u hu
    simp [lapT,W,max_eq_right hu.le]
  have hnu : Integrable (fun u => exp (-t*u)) (weightedBy σ W) :=
    (weighted_int hW hn _).mpr ((hm _ ht).congr heq.symm)
  refine ⟨hmu.add_measure hnu,?_⟩
  rw [integral_add_measure hmu hnu,integral_smul_measure,integral_dirac,weighted_val hW hn,
    integral_congr_ae heq,ENNReal.toReal_ofReal hb,(hd t ht).deriv]
  simp [lapM]

def claim_27 : Prop := ∀ f : ℝ → ℝ, (∀ t : ℝ, 0 < t → 0 ≤ f t) →
  (bernsteinR f ↔ ∃ (a b : ℝ) (σ : Measure ℝ), levyR f a b σ)

theorem prove_claim_27 : claim_27 := by
  intro f _
  exact ⟨levy_forward,fun ⟨_,_,_,hg⟩ => levy_reverse hg⟩

noncomputable def repeatProduct {m n : ℕ} (L : Fin m → Fin n → ℝ) (i : Fin m)
    (ρ : ℝ) (g : ℝ → ℝ) :=
  (∏ r, g (rowMass L r)) * (∏ j, g (colMass L j)) / (∏ _ : Fin n, ∏ j, g (L i j))^ρ

noncomputable def printedAsymOne {m n : ℕ} (L : Fin m → Fin n → ℝ) (i : Fin m)
    (ρ t : ℝ) :=
  log (repeatProduct L i ρ (fun a => (a*t)^(a*t+1/2))) - (2-ρ)*t*totalMass L

noncomputable def printedAsymTwo {m n : ℕ} (L : Fin m → Fin n → ℝ) (i : Fin m)
    (ρ t : ℝ) :=
  ((m:ℝ)+n-m*n*ρ)/2 * log t + t * log (repeatProduct L i ρ (fun a => a^a)) +
    t * (log t-1) * (2-ρ) * totalMass L

def proofStep3919_28 : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ i : Fin m, ∀ ρ : ℝ, ρ ≤ 2 → Tendsto (printedAsymOne L i ρ) atTop atTop

theorem refute_proofStep3919_28 : ¬ proofStep3919_28 := by
  intro he
  let L : Fin 1 → Fin 2 → ℝ := fun _ _ => 1
  obtain ⟨t,ht,hv⟩ := ((eventually_gt_atTop (2:ℝ)).and
    ((he 1 2 L (fun _ _ => one_pos) 0 2 le_rfl).eventually (eventually_gt_atTop 0))).exists
  have ht' : 0 < t := by linarith
  have h2 := log_pos one_lt_two
  have hl := log_lt_log (show (0:ℝ) < 2 by norm_num) ht
  change 0 < printedAsymOne L 0 2 t at hv
  simp only [printedAsymOne,repeatProduct,L,rowMass,colMass,Fin.prod_univ_one,
    Fin.sum_univ_one,Fin.prod_univ_two,Fin.sum_univ_two,one_mul,sub_self,zero_mul,sub_zero,
    show (1:ℝ)+1 = 2 by norm_num] at hv
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_rpow (by positivity),log_mul (by norm_num) ht'.ne',log_mul (by positivity) (by positivity),
    log_rpow ht',log_rpow (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_rpow ht'] at hv
  nlinarith

def proofStep3919_29 : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ i : Fin m, ∀ ρ : ℝ, ρ ≤ 2 → Tendsto (printedAsymTwo L i ρ) atTop atTop

theorem refute_proofStep3919_29 : ¬ proofStep3919_29 := by
  intro he
  let L : Fin 1 → Fin 2 → ℝ := fun _ _ => 2
  obtain ⟨t,ht,hv⟩ := ((eventually_gt_atTop (1:ℝ)).and
    ((he 1 2 L (fun _ _ => by norm_num) 0 2 le_rfl).eventually (eventually_gt_atTop 0))).exists
  have hp : repeatProduct L 0 2 (fun a => a^a) = 1/16 := by
    norm_num [repeatProduct,L,rowMass,colMass,Fin.sum_univ_two,Fin.prod_univ_two,Real.rpow_ofNat]
  change 0 < printedAsymTwo L 0 2 t at hv
  rw [printedAsymTwo,hp] at hv
  norm_num at hv
  have hn : log (1/16) < 0 := Real.log_neg (by norm_num) (by norm_num)
  nlinarith [log_pos ht,mul_neg_of_pos_of_neg (by linarith : (0:ℝ) < t) hn]

noncomputable def wrongExponent {m n : ℕ} (L : Fin m → Fin n → ℝ)
    (ι : Fin n → Fin m) (l : Fin n) :=
  (∏ i, (∏ j, (rowMass L i)^(L i j)) / (∏ j, (L i j)^(L i j))) *
    (∏ j, (∏ _ : Fin m, (colMass L j)^(L (ι j) l)) / (∏ i, (L i j)^(L i j)))

noncomputable def wrongRatio {m n : ℕ} (L : Fin m → Fin n → ℝ)
    (ι : Fin n → Fin m) (l : Fin n) :=
  (∏ i, ∏ j, (rowMass L i / L i j) ^ L i j) *
    (∏ j, ∏ i, (colMass L j / L i j) ^ L (ι j) l)

def validProductR : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ (ι : Fin n → Fin m), (∀ j, (ι j).val = j.val) → ∀ l : Fin n,
      productR L 2 (fun a => a^a) = wrongExponent L ι l

noncomputable def colExample (_ : Fin 2) (j : Fin 2) : ℝ := if j = 0 then 1 else 2

theorem colExample_pos : positiveGrid colExample := by
  intro i j
  unfold colExample
  split <;> norm_num

theorem refute_validProductR : ¬ validProductR := by
  intro he
  have hv := he 2 2 colExample colExample_pos id (fun _ => rfl) 0
  norm_num [productR,wrongExponent,colExample,rowMass,colMass,Fin.sum_univ_two,Fin.prod_univ_two,
    Real.rpow_ofNat] at hv

def validRatioR : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ (ι : Fin n → Fin m), (∀ j, (ι j).val = j.val) → ∀ l : Fin n,
      wrongExponent L ι l = wrongRatio L ι l

theorem refute_validRatioR : ¬ validRatioR := by
  intro he
  have hv := he 2 2 colExample colExample_pos id (fun _ => rfl) 0
  norm_num [wrongRatio,wrongExponent,colExample,rowMass,colMass,Fin.sum_univ_two,Fin.prod_univ_two,
    Real.rpow_ofNat] at hv

def claim_30 : Prop :=
  ∀ z : ℂ, (∀ m : ℕ, z ≠ -(m:ℂ)) →
    Tendsto (fun n : ℕ => ((n.factorial:ℂ)*(n:ℂ)^z) /
      ∏ j ∈ Finset.range (n+1), (z+(j:ℂ))) atTop (𝓝 (Complex.Gamma z)) ∧
    Complex.digamma z = deriv Complex.Gamma z / Complex.Gamma z

theorem prove_claim_30 : claim_30 := by
  intro z _
  constructor
  · refine (Complex.GammaSeq_tendsto_Gamma z).congr' (Eventually.of_forall fun n => ?_)
    rw [Complex.GammaSeq,mul_comm]
  exact logDeriv_apply _ _

def rePosR : Set ℂ := {z : ℂ | 0 < z.re}

theorem rePos_open : IsOpen rePosR := isOpen_lt continuous_const Complex.continuous_re

theorem rePos_pre : IsPreconnected rePosR :=
  (convex_halfSpace_gt Complex.reLm.isLinear 0).isPreconnected

theorem rePos_nonpole {z : ℂ} (hz : 0 < z.re) : ∀ n : ℕ, z ≠ -(n:ℂ) := by
  intro n he
  rw [he] at hz
  simp at hz
  exact (Nat.cast_nonneg n).not_gt hz

theorem rePos_ext {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f rePosR)
    (hg : DifferentiableOn ℂ g rePosR) (hfg : ∀ x : ℝ, 1 < x → f x = g x) :
    EqOn f g rePosR := by
  have hh : Tendsto Complex.ofReal (𝓝[>] (1:ℝ)) (𝓝[≠] ((1:ℝ):ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun h => (mem_Ioi.mp hx).ne' (Complex.ofReal_inj.mp h)
  apply (hf.analyticOnNhd rePos_open).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd rePos_open) rePos_pre (z₀ := ((1:ℝ):ℂ))
      (show 0 < ((1:ℝ):ℂ).re by simp)
  apply hh.frequently
  exact ((eventually_mem_set.mpr self_mem_nhdsWithin).mono (fun x hx => hfg x hx)).frequently

theorem digamma_diff : DifferentiableOn ℂ Complex.digamma rePosR := by
  have hg : DifferentiableOn ℂ Complex.Gamma rePosR := fun z hz =>
    (Complex.differentiableAt_Gamma z (rePos_nonpole hz)).differentiableWithinAt
  exact (hg.deriv rePos_open).div hg (fun _ hz => Complex.Gamma_ne_zero (rePos_nonpole hz))

theorem digamma_real {x : ℝ} (hx : 0 < x) : Complex.digamma x = (psiR x : ℂ) := by
  have hxc : 0 < (x:ℂ).re := hx
  have hd := (Complex.differentiableAt_Gamma x (rePos_nonpole hxc)).hasDerivAt.comp_ofReal
  have hr := Real.differentiableAt_Gamma (s := x) (fun _ => ne_of_gt (by linarith))
  have he : deriv Complex.Gamma (x:ℂ) = ↑(deriv Gamma x) :=
    hd.unique (by simpa only [Complex.Gamma_ofReal] using hr.hasDerivAt.ofReal_comp)
  rw [Complex.digamma_def,logDeriv_apply,he,Complex.Gamma_ofReal,psiR,
    show lg = (fun z => log (Gamma z)) from rfl,deriv.log hr (Gamma_pos_of_pos hx).ne',
    Complex.ofReal_div]

noncomputable def cTermR (W : ℝ → ℝ) (k : ℕ) (z : ℂ) (u : ℝ) :=
  (u:ℂ)^k * Complex.exp (-z*(u:ℂ)) * (W u:ℂ)
noncomputable def cIntR (W : ℝ → ℝ) (k : ℕ) (z : ℂ) :=
  ∫ u in Ioi (0:ℝ), cTermR W k z u

def damped (W : ℝ → ℝ) :=
  Measurable W ∧ ∀ t : ℝ, 0 < t → IntegrableOn (fun u => exp (-t*u)*W u) (Ioi 0)

theorem damped_moment {W : ℝ → ℝ} (hw : damped W) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (mTerm W k t) (Ioi 0) := by
  have hm := hw.1
  have hh := term_int (W := fun u => exp (-(t/2)*u)*W u)
    (by fun_prop) (hw.2 _ (half_pos ht)) k (half_pos ht)
  convert hh using 1
  ext u
  simp only [mTerm,mul_assoc,← mul_assoc (exp _) (exp _) (W u),← exp_add]
  rw [show -(t/2)*u + -(t/2)*u = -t*u by ring]

theorem cTerm_norm {W : ℝ → ℝ} (k : ℕ) (z : ℂ) (u : ℝ) :
    ‖cTermR W k z u‖ = ‖mTerm W k z.re u‖ := by
  simp only [cTermR,mTerm,norm_mul,norm_pow,Complex.norm_real,Complex.norm_exp,Complex.mul_re,
    Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    Real.norm_of_nonneg (exp_pos _).le]

theorem cTerm_meas {W : ℝ → ℝ} (hw : damped W) (k : ℕ) (z : ℂ) :
    Measurable (cTermR W k z) := by
  have hm := hw.1
  unfold cTermR
  fun_prop

theorem cTerm_int {W : ℝ → ℝ} (hw : damped W) (k : ℕ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (cTermR W k z) (Ioi 0) :=
  Integrable.mono (damped_moment hw k hz) (cTerm_meas hw k z).aestronglyMeasurable
    (Eventually.of_forall fun u => (cTerm_norm (W := W) k z u).le)

theorem cInt_D {W : ℝ → ℝ} (hw : damped W) (k : ℕ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (cIntR W k) (-cIntR W (k+1) z) z := by
  have hs : {y : ℂ | z.re/2 < y.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (half_lt_self hz)
  unfold cIntR
  rw [← integral_neg]
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := cTermR W k) (F' := fun w u => -cTermR W (k+1) w u) hs
    (Eventually.of_forall fun w => (cTerm_meas hw _ w).aestronglyMeasurable)
    (cTerm_int hw k hz) (cTerm_meas hw (k+1) z).neg.aestronglyMeasurable _
    (damped_moment hw (k+1) (half_pos hz)).norm _).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    intro w hwz
    have hlt : z.re/2 < w.re := hwz
    simp only [norm_neg,cTerm_norm,mTerm,norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hlt.le) (le_of_lt hu)))
      (norm_nonneg _)) (norm_nonneg _)
  filter_upwards with u
  intro w _
  convert (((((hasDerivAt_id' w).neg.mul_const (u:ℂ)).cexp).const_mul ((u:ℂ)^k)).mul_const
    (W u:ℂ)) using 1 <;> try rfl
  simp only [cTermR,pow_succ,Pi.neg_apply]
  ring

theorem cInt_real (W : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    cIntR W k t = (moment W k t : ℂ) := by
  rw [cIntR,moment,← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  simp [mTerm,cTermR,Complex.ofReal_exp]

noncomputable def triWeight (u : ℝ) := u/(1-exp (-u))

theorem triWeight_eq {u : ℝ} (hu : 0 < u) : triWeight u = u + u*bh u := by
  have he := exp_minus_pos hu
  have he' := exp_pos u
  have hp : 1-exp (-u) ≠ 0 :=
    (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))).ne'
  rw [triWeight,div_eq_iff hp,bh,exp_neg]
  field_simp
  ring

theorem tri_damped : damped triWeight := by
  refine ⟨by unfold triWeight; fun_prop,?_⟩
  intro t ht
  have hi : IntegrableOn (fun u => u*bh u) (Ioi 0) := by simpa using intable_moment_one one_pos
  have hg := term_int (W := fun u => u*bh u) (by unfold bh; fun_prop) hi 0 ht
  have he : IntegrableOn (fun u => u * exp (-t*u)) (Ioi 0) :=
    Integrable.of_integral_ne_zero (by rw [int_u_exp ht]; positivity)
  refine (he.add hg).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Pi.add_apply,triWeight_eq hu,mTerm,pow_zero,one_mul]
  ring

theorem tri_pos_real {t : ℝ} (ht : 1 < t) :
    deriv psiR t = moment triWeight 0 t := by
  have hp : 0 < t-1 := sub_pos.mpr ht
  have hh := trigamma_integral hp
  rw [show 1+(t-1) = t by ring] at hh
  rw [hh,moment]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hp' : 0 < u := hu
  have he := exp_minus_pos hp'
  dsimp only
  rw [mTerm,pow_zero,one_mul,triWeight_eq hp',bh,
    show -(t-1)*u = -t*u + u by ring,exp_add]
  field_simp
  ring

theorem digamma_deriv_real {t : ℝ} (ht : 1 < t) :
    deriv Complex.digamma (t:ℂ) = ↑(deriv psiR t) := by
  have h0 : 0 < t := by linarith
  have hr : (t:ℂ) ∈ rePosR := h0
  have hd := (digamma_diff.differentiableAt (rePos_open.mem_nhds hr)).hasDerivAt.comp_ofReal
  have hv : HasDerivAt psiR (deriv psiR t) t := by
    have hh := scaled_psi_D one_pos (sub_pos.mpr ht)
    have h1 : HasDerivAt (fun s => psiR (1+s)) (deriv psiR t) (t-1) := by simpa using hh
    have h2 := h1.comp t ((hasDerivAt_id' t).sub_const 1)
    simpa [Function.comp_def] using h2
  apply hd.unique
  apply hv.ofReal_comp.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds h0] with x hx using digamma_real hx

theorem tri_extend {z : ℂ} (hz : 0 < z.re) :
    deriv Complex.digamma z = cIntR triWeight 0 z := by
  apply rePos_ext (digamma_diff.deriv rePos_open)
    (g := cIntR triWeight 0)
    (fun _ hw => (cInt_D tri_damped 0 hw).differentiableAt.differentiableWithinAt) _ hz
  intro t ht
  rw [digamma_deriv_real ht,cInt_real,tri_pos_real ht]

theorem higher_extend (k : ℕ) {z : ℂ} (hz : 0 < z.re) :
    iteratedDeriv (k+1) Complex.digamma z = (-1:ℂ)^(k+2) * cIntR triWeight k z := by
  induction k generalizing z with
  | zero => simp [tri_extend hz]
  | succ k ih =>
    have he : iteratedDeriv (k+1) Complex.digamma =ᶠ[𝓝 z]
        fun w => (-1:ℂ)^(k+2) * cIntR triWeight k w := by
      filter_upwards [rePos_open.mem_nhds hz] with w hw using ih hw
    rw [iteratedDeriv_succ,he.deriv_eq,((cInt_D tri_damped k hz).const_mul _).deriv]
    ring

noncomputable def polyR (n : ℕ) (z : ℂ) (u : ℝ) :=
  (u:ℂ)^n / (1 - Complex.exp (-(u:ℂ))) * Complex.exp (-z*(u:ℂ))

def proofStep3919_31 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ z : ℂ, 0 < z.re →
    IntegrableOn (polyR n z) (Ioi (0:ℝ)) ∧
    iteratedDeriv n Complex.digamma z =
      (-1:ℂ)^(n+1) * ∫ u in Ioi (0:ℝ), polyR n z u

theorem prove_proofStep3919_31 : proofStep3919_31 := by
  rintro (_|k) hk z hz
  · exact (lt_irrefl _ hk).elim
  have he : polyR (k+1) z = cTermR triWeight k z := by
    ext u
    simp only [polyR,cTermR,triWeight,pow_succ,Complex.ofReal_div,Complex.ofReal_sub,
      Complex.ofReal_one,Complex.ofReal_exp,Complex.ofReal_neg]
    simp only [div_eq_mul_inv]
    ring
  rw [he]
  exact ⟨cTerm_int tri_damped k hz,higher_extend k hz⟩

noncomputable def binetLog (z : ℂ) :=
  (z + 1/2) * Complex.log z - z + 1/2 * ((log (2*π)):ℂ) + cIntR betaB 0 z

theorem betaB_damped : damped betaB := ⟨betaB_meas,fun _ => betaB_exp_int⟩

theorem binet_diff : DifferentiableOn ℂ binetLog rePosR := by
  intro z hz
  have hh : DifferentiableAt ℂ Complex.log z :=
    (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (.inl hz))).differentiableAt
  have hi := (cInt_D betaB_damped 0 hz).differentiableAt
  unfold binetLog
  apply DifferentiableAt.differentiableWithinAt
  fun_prop

theorem binet_real {t : ℝ} (ht : 0 < t) : binetLog t = ↑(lg (t+1)) := by
  have hh := diffB_eq ht
  rw [diffB,sub_eq_zero,sub_eq_iff_eq_add',add_comm (1:ℝ) t] at hh
  rw [hh,binetLog,mainB,cInt_real]
  push_cast
  rw [Complex.ofReal_log ht.le]

def claim_32 : Prop :=
  DifferentiableOn ℂ binetLog rePosR ∧
  (∀ t : ℝ, 0 < t → binetLog t = ↑(lg (t+1))) ∧
  ∀ z : ℂ, 0 < z.re → Complex.exp (binetLog z) = Complex.Gamma (z+1) ∧
    IntegrableOn (fun u : ℝ => (betaB u:ℂ) * Complex.exp (-z*(u:ℂ))) (Ioi 0) ∧
    binetLog z = (z+1/2)*Complex.log z-z+1/2*((log (2*π)):ℂ) +
      ∫ u in Ioi (0:ℝ), (betaB u:ℂ) * Complex.exp (-z*(u:ℂ))

theorem prove_claim_32 : claim_32 := by
  refine ⟨binet_diff,fun _ => binet_real,?_⟩
  have hg : DifferentiableOn ℂ (fun z => Complex.Gamma (z+1)) rePosR := by
    intro w hw
    have hw' : 0 < w.re := hw
    exact ((Complex.differentiableAt_Gamma (w+1) (rePos_nonpole (by simp; linarith))).comp
      w (differentiableAt_id.add_const 1)).differentiableWithinAt
  have he : EqOn (fun z => Complex.exp (binetLog z)) (fun z => Complex.Gamma (z+1)) rePosR := by
    apply rePos_ext binet_diff.cexp hg
    intro t ht
    have ht' : 0 < t := by linarith
    rw [binet_real ht',← Complex.ofReal_exp,lg,exp_log (Gamma_pos_of_pos (by positivity)),
      ← Complex.Gamma_ofReal]
    push_cast
    rfl
  intro z hz
  have hv : (fun u : ℝ => (betaB u:ℂ) * Complex.exp (-z*(u:ℂ))) = cTermR betaB 0 z := by
    ext u
    rw [cTermR,pow_zero,one_mul,mul_comm]
  refine ⟨he hz,?_,?_⟩
  · rw [hv]
    exact cTerm_int betaB_damped _ hz
  rw [hv]
  rfl

noncomputable def stK (x u : ℝ) := (x+u)⁻¹
noncomputable def stKpow (k : ℕ) (x u : ℝ) := (stK x u)^(k+1)
noncomputable def stMoment (σ : Measure ℝ) (k : ℕ) (x : ℝ) := ∫ u, stKpow k x u ∂σ

def stieltjesR (f : ℝ → ℝ) :=
  ∃ (b : ℝ) (σ : Measure ℝ), 0 ≤ b ∧ (∀ᵐ u ∂σ, 0 ≤ u) ∧
    Integrable (stK 1) σ ∧ ∀ x : ℝ, 0 < x → f x = b + ∫ u, stK x u ∂σ

theorem st_pos {x u : ℝ} (hx : 0 < x) (hu : 0 ≤ u) : 0 < stK x u :=
  inv_pos.mpr (add_pos_of_pos_of_nonneg hx hu)

theorem st_bound {x u : ℝ} (hx : 0 < x) (hu : 0 ≤ u) :
    stK x u ≤ (1+x⁻¹)*stK 1 u := by
  unfold stK
  field_simp
  nlinarith

theorem st_int {σ : Measure ℝ} (hs : ∀ᵐ u ∂σ, 0 ≤ u) (hi : Integrable (stK 1) σ)
    (k : ℕ) {x : ℝ} (hx : 0 < x) : Integrable (stKpow k x) σ := by
  refine (hi.const_mul ((x⁻¹)^k * (1+x⁻¹))).mono_nonneg ?_ ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold stKpow stK
    fun_prop
  · filter_upwards [hs] with u hu using (pow_pos (st_pos hx hu) (k+1)).le
  filter_upwards [hs] with u hu
  rw [stKpow,pow_succ,mul_assoc ((x⁻¹)^k)]
  have hp : stK x u ≤ x⁻¹ := inv_anti₀ hx (le_add_of_nonneg_right hu)
  exact mul_le_mul (pow_le_pow_left₀ (st_pos hx hu).le hp k) (st_bound hx hu)
    (st_pos hx hu).le (by positivity)

theorem stMoment_D {σ : Measure ℝ} (hs : ∀ᵐ u ∂σ, 0 ≤ u) (hi : Integrable (stK 1) σ)
    (k : ℕ) {x : ℝ} (hx : 0 < x) : HasDerivAt (stMoment σ k) (-((k:ℝ)+1)*stMoment σ (k+1) x) x := by
  have hm (j : ℕ) (s : ℝ) : Measurable (stKpow j s) := by unfold stKpow stK; fun_prop
  have hp : 0 < (k:ℝ)+1 := by positivity
  unfold stMoment
  rw [← integral_const_mul]
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := stKpow k)
    (F' := fun t u => -((k:ℝ)+1)*stKpow (k+1) t u) (Ioi_mem_nhds (half_lt_self hx))
    (Eventually.of_forall fun s => (hm _ s).aestronglyMeasurable)
    (st_int hs hi k hx) (measurable_const.mul (hm (k+1) x)).aestronglyMeasurable _
    ((st_int hs hi (k+1) (half_pos hx)).const_mul ((k:ℝ)+1)) _).2
  · filter_upwards [hs] with u hu
    intro t ht
    have ht' := mem_Ioi.mp ht
    have ht0 := (half_pos hx).trans ht'
    rw [stKpow,stKpow,norm_mul,norm_neg,Real.norm_of_nonneg hp.le,
      Real.norm_of_nonneg (pow_pos (st_pos ht0 hu) (k+1+1)).le]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (st_pos ht0 hu).le
      (inv_anti₀ (add_pos_of_pos_of_nonneg (half_pos hx) hu) (add_le_add_left ht'.le u)) _) hp.le
  filter_upwards [hs] with u hu
  intro t ht
  have ht' := (half_pos hx).trans (mem_Ioi.mp ht)
  convert ((((hasDerivAt_id' t).add_const u).inv (by simpa using
    (add_pos_of_pos_of_nonneg ht' hu).ne')).pow (k+1)) using 1 <;> try rfl
  simp only [stKpow,stK,Pi.inv_apply,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ,
    div_eq_mul_inv]
  rw [pow_zero,one_mul,mul_inv_rev]
  ring

theorem stMoment_pos {σ : Measure ℝ} (hσ : σ ≠ 0) (hs : ∀ᵐ u ∂σ, 0 ≤ u)
    (hi : Integrable (stK 1) σ) (k : ℕ) {x : ℝ} (hx : 0 < x) : 0 < stMoment σ k x := by
  have hp : ∀ᵐ u ∂σ, 0 < stKpow k x u := by
    filter_upwards [hs] with u hu using pow_pos (st_pos hx hu) _
  have hnn : 0 ≤ᵐ[σ] stKpow k x := hp.mono fun _ h => h.le
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) ?_
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn (st_int hs hi k hx)).mp he.symm
  have : (ae σ).NeBot := ae_neBot.mpr hσ
  obtain ⟨_,h1,h2⟩ := (hp.and hz).exists
  exact h1.ne' h2

theorem stMoment_lc {σ : Measure ℝ} (hσ : σ ≠ 0) (hs : ∀ᵐ u ∂σ, 0 ≤ u)
    (hi : Integrable (stK 1) σ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    stMoment σ (k+1) x ^ 2 ≤ stMoment σ k x * stMoment σ (k+2) x := by
  let a := stMoment σ k x
  let b := stMoment σ (k+1) x
  have ha : 0 < a := stMoment_pos hσ hs hi k hx
  have h1 := (st_int hs hi k hx).const_mul (b^2)
  have h2 := (st_int hs hi (k+1) hx).const_mul (2*a*b)
  have h3 := (st_int hs hi (k+2) hx).const_mul (a^2)
  have hh : 0 ≤ ∫ u, b^2 * stKpow k x u - 2*a*b * stKpow (k+1) x u +
      a^2 * stKpow (k+2) x u ∂σ := by
    apply integral_nonneg_of_ae
    filter_upwards [hs] with u hu
    change 0 ≤ b^2 * stKpow k x u - 2*a*b * stKpow (k+1) x u + a^2 * stKpow (k+2) x u
    have he : 0 ≤ stK x u ^ (k+1) * (b-a*stK x u)^2 :=
      mul_nonneg (pow_nonneg (st_pos hx hu).le _) (sq_nonneg _)
    simp only [stKpow,pow_succ] at he ⊢
    nlinarith
  have h12 := h1.sub h2
  simp only [Pi.sub_def] at h12
  rw [integral_add h12 h3,integral_sub h1 h2,integral_const_mul,integral_const_mul,
    integral_const_mul] at hh
  change 0 ≤ b^2*a - 2*a*b*b + a^2*stMoment σ (k+2) x at hh
  change b^2 ≤ a*stMoment σ (k+2) x
  apply le_of_mul_le_mul_left _ ha
  linarith

noncomputable def stN (b : ℝ) (σ : Measure ℝ) (k : ℕ) (x : ℝ) :=
  (if k = 0 then b else 0) + stMoment σ k x

theorem stN_D {b : ℝ} {σ : Measure ℝ} (hs : ∀ᵐ u ∂σ, 0 ≤ u)
    (hi : Integrable (stK 1) σ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (stN b σ k) (-((k:ℝ)+1)*stN b σ (k+1) x) x := by
  unfold stN
  simpa only [Nat.succ_ne_zero,ite_false,zero_add] using
    (stMoment_D hs hi k hx).const_add (if k = 0 then b else 0)

theorem stN_pos {b : ℝ} (hb : 0 ≤ b) {σ : Measure ℝ} (hσ : σ ≠ 0)
    (hs : ∀ᵐ u ∂σ, 0 ≤ u) (hi : Integrable (stK 1) σ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < stN b σ k x := add_pos_of_nonneg_of_pos (by split <;> simp [hb]) (stMoment_pos hσ hs hi k hx)

theorem stN_lc {b : ℝ} (hb : 0 ≤ b) {σ : Measure ℝ} (hσ : σ ≠ 0)
    (hs : ∀ᵐ u ∂σ, 0 ≤ u) (hi : Integrable (stK 1) σ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    stN b σ (k+1) x ^ 2 ≤ stN b σ k x * stN b σ (k+2) x := by
  simp only [stN,Nat.succ_ne_zero,ite_false,zero_add]
  refine (stMoment_lc hσ hs hi k hx).trans ?_
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by split <;> simp [hb]))
    (stMoment_pos hσ hs hi _ hx).le

theorem series_pos_R {M Q : ℕ → ℝ} (hp : ∀ n, 0 < M n)
    (hc : ∀ n, M (n+1)^2 ≤ M n * M (n+2))
    (he : ∀ n : ℕ, ((n:ℝ)+1)*M (n+1) = ∑ j ∈ Finset.range (n+1), Q j * M (n-j)) :
    ∀ n, 0 ≤ Q n := by
  have hm : Monotone (fun n => M (n+1) / M n) := by
    apply monotone_nat_of_le_succ
    intro n
    apply (div_le_div_iff₀ (hp _) (hp _)).mpr
    rw [← sq,mul_comm (M (n+1+1))]
    exact hc n
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      have hh := he 0
      simp at hh
      apply nonneg_of_mul_nonneg_left _ (hp 0)
      exact hh ▸ (hp 1).le
    | succ n =>
      have hlo : (∑ j ∈ Finset.range (n+1), Q j * M (n+1-j)) * M (n+1) ≤
          ((n:ℝ)+1)*M (n+1)*M (n+2) := by
        rw [he n,Finset.sum_mul,Finset.sum_mul]
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have hr := hm (show n-j ≤ n+1 by omega)
        have hle := (div_le_div_iff₀ (hp (n-j)) (hp (n+1))).mp hr
        rw [show n+1-j = n-j+1 by omega,mul_assoc,mul_assoc]
        rw [mul_comm (M (n-j)) (M (n+2))]
        exact mul_le_mul_of_nonneg_left hle (ih _ hj')
      have he' := he (n+1)
      rw [Finset.sum_range_succ,Nat.sub_self,Nat.cast_add,Nat.cast_one] at he'
      have h1 : 0 < M (n+1)*M (n+2) := mul_pos (hp _) (hp _)
      apply nonneg_of_mul_nonneg_left _ (hp 0)
      apply nonneg_of_mul_nonneg_left _ (hp (n+1))
      linarith [congrArg (fun t => t * M (n+1)) he']

theorem st_iter {f : ℝ → ℝ} {b : ℝ} {σ : Measure ℝ} (hs : ∀ᵐ u ∂σ, 0 ≤ u)
    (hi : Integrable (stK 1) σ) (he : ∀ t, 0 < t → f t = b + ∫ u, stK t u ∂σ)
    (n : ℕ) (x : ℝ) (hx : 0 < x) :
    iteratedDeriv n f x = (-1:ℝ)^n * (n.factorial:ℝ) * stN b σ n x ∧
    DifferentiableAt ℝ (iteratedDeriv n f) x := by
  induction n generalizing x with
  | zero =>
    have heq (t) (ht : 0 < t) : f t = stN b σ 0 t := by
      simp [he t ht,stN,stMoment,stKpow]
    rw [iteratedDeriv_zero,pow_zero,Nat.factorial_zero,Nat.cast_one,one_mul,one_mul]
    refine ⟨heq _ hx,(stN_D (b := b) hs hi 0 hx).differentiableAt.congr_of_eventuallyEq ?_⟩
    filter_upwards [eventually_gt_nhds hx] with t ht using heq t ht
  | succ n ih =>
    have h1 (t : ℝ) (ht : 0 < t) : iteratedDeriv (n+1) f t =
        (-1:ℝ)^(n+1) * ((n+1).factorial:ℝ) * stN b σ (n+1) t := by
      have heq : iteratedDeriv n f =ᶠ[𝓝 t] fun s => (-1:ℝ)^n * (n.factorial:ℝ) * stN b σ n s := by
        filter_upwards [eventually_gt_nhds ht] with s hu using (ih s hu).1
      rw [iteratedDeriv_succ,heq.deriv_eq,((stN_D hs hi n ht).const_mul _).deriv,
        pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      ring
    refine ⟨h1 _ hx,((stN_D (b := b) hs hi (n+1) hx).const_mul
      ((-1:ℝ)^(n+1)*((n+1).factorial:ℝ))).differentiableAt.congr_of_eventuallyEq ?_⟩
    filter_upwards [eventually_gt_nhds hx] with t ht using h1 t ht

noncomputable def logCoeff (f : ℝ → ℝ) (t : ℝ) (n : ℕ) :=
  cmD (fun u => log (f u)) (n+1) t / (n.factorial:ℝ)

theorem st_conv {f : ℝ → ℝ} (hp : ∀ t, 0 < t → 0 < f t)
    {b : ℝ} {σ : Measure ℝ} (hs : ∀ᵐ u ∂σ, 0 ≤ u) (hi : Integrable (stK 1) σ)
    (he : ∀ t, 0 < t → f t = b + ∫ u, stK t u ∂σ) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ((n:ℝ)+1)*stN b σ (n+1) x =
      ∑ j ∈ Finset.range (n+1), logCoeff f x j * stN b σ (n-j) x := by
  let g := fun t => log (f t)
  have hd (k t) (ht : 0 < t) := (st_iter hs hi he k t ht).2
  have hdc (k : ℕ) := smoothR hd k
  have hgc (k : ℕ) : ContDiffOn ℝ k g (Ioi 0) :=
    (hdc k).log (fun t ht => (hp t ht).ne')
  have hgp : ContDiffOn ℝ n (deriv g) (Ioi 0) := by
    have h := hgc (n+1)
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi] at h
    exact h.2.2
  have heq : deriv f =ᶠ[𝓝 x] deriv g * f := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    have ht' : DifferentiableAt ℝ f t := by simpa using hd 0 t ht
    rw [Pi.mul_apply,deriv.log ht' (hp t ht).ne',div_mul_cancel₀ _ (hp t ht).ne']
  calc
    _ = ((-1:ℝ)^(n+1) / n.factorial) * iteratedDeriv (n+1) f x := by
      rw [(st_iter hs hi he (n+1) x hx).1,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      have hn : (-1:ℝ)^(n+1) * (-1:ℝ)^(n+1) = 1 := by rw [← mul_pow];simp
      rw [div_mul_eq_mul_div,← mul_assoc,← mul_assoc,hn,one_mul]
      field_simp
    _ = _ := by
      rw [iteratedDeriv_succ',heq.iteratedDeriv_eq,
        iteratedDeriv_mul (hgp.contDiffAt (Ioi_mem_nhds hx)) ((hdc n).contDiffAt (Ioi_mem_nhds hx)),
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      change _ = cmD g (j+1) x / (j.factorial:ℝ) * _
      rw [(st_iter hs hi he (n-j) x hx).1,cmD,iteratedDeriv_succ',Nat.cast_choose ℝ hj']
      have hsg : (-1:ℝ)^(n+1) * (-1:ℝ)^(n-j) = (-1:ℝ)^(j+1) := by
        rw [← pow_add,show n+1+(n-j) = j+1+2*(n-j) by omega,pow_add,pow_mul]
        norm_num
      field_simp
      linear_combination iteratedDeriv j (deriv g) x * stN b σ (n-j) x * hsg

theorem st_zero_measure {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (he : ∀ x, 0 < x → f x = b) : logCompletelyR f := by
  let g := fun s => log (f s)
  have hg (x) (hx : 0 < x) : g =ᶠ[𝓝 x] fun _ => log b := by
    filter_upwards [eventually_gt_nhds hx] with t ht using congrArg log (he t ht)
  constructor
  · intro x hx
    exact ⟨(he x hx).symm ▸ hb,(differentiableAt_const _).congr_of_eventuallyEq (hg x hx)⟩
  intro k t ht
  have hz (x) (hx : 0 < x) : iteratedDeriv (k+1) g x = 0 := by
    rw [(hg x hx).iteratedDeriv_eq,iteratedDeriv_const]
    simp
  have h1 : iteratedDeriv (k+1) g =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [eventually_gt_nhds ht] with x hx using hz x hx
  refine ⟨(differentiableAt_const _).congr_of_eventuallyEq h1,?_⟩
  change 0 ≤ (-1:ℝ)^(k+1) * iteratedDeriv (k+1) g t
  rw [hz _ ht,mul_zero]

def claim_33 : Prop :=
  ∀ f : ℝ → ℝ, stieltjesR f → (∃ x : ℝ, 0 < x ∧ f x ≠ 0) → logCompletelyR f

theorem prove_claim_33 : claim_33 := by
  rintro f ⟨b,σ,hb,hs,hi,he⟩ ⟨u,hu,hfu⟩
  by_cases hσ : σ = 0
  · subst σ
    simp only [integral_zero_measure,add_zero] at he
    rw [he _ hu] at hfu
    exact st_zero_measure (lt_of_le_of_ne hb (Ne.symm hfu)) he
  have hp (x : ℝ) (hx : 0 < x) : 0 < f x := by
    rw [he _ hx]
    apply add_pos_of_nonneg_of_pos hb
    simpa [stMoment,stKpow] using stMoment_pos hσ hs hi 0 hx
  have hgd (n : ℕ) : ContDiffOn ℝ n (fun x => log (f x)) (Ioi 0) :=
    (smoothR (fun k t ht => (st_iter hs hi he k t ht).2) n).log (fun _ ht => (hp _ ht).ne')
  refine ⟨fun t ht => ⟨hp t ht,?_⟩,?_⟩
  · simpa using derivs_smoothR hgd 0 t ht
  intro n t ht
  refine ⟨derivs_smoothR hgd _ _ ht,?_⟩
  have hh := series_pos_R (M := fun k => stN b σ k t) (Q := logCoeff f t)
    (fun k => stN_pos hb hσ hs hi k ht) (fun k => stN_lc hb hσ hs hi k ht)
    (st_conv hp hs hi he ht) n
  rw [logCoeff,le_div_iff₀ (by positivity : 0 < (n.factorial:ℝ)),zero_mul] at hh
  exact hh

def reading_34 : Prop := ∀ f : ℝ → ℝ, stieltjesR f → logCompletelyR f

theorem refute_reading_34 : ¬ reading_34 := by
  intro he
  have h : stieltjesR (fun _ => 0) := by
    exact ⟨0,0,le_rfl,by simp,by simp,by simp⟩
  exact lt_irrefl (0:ℝ) ((he _ h).1 1 one_pos).1

theorem exp_lcm : logCompletelyR (fun t => exp (-t)) := by
  have hh : (fun t : ℝ => log (exp (-t))) = -id := by ext x; simp
  unfold logCompletelyR
  rw [hh]
  refine ⟨fun t _ => ⟨exp_pos _,differentiableAt_id.neg⟩,?_⟩
  intro k t _
  have he : iteratedDeriv (k+1) (-id : ℝ → ℝ) =
      fun _ => -(if k+1 = 1 then (1:ℝ) else 0) := by
    ext x
    rw [iteratedDeriv_neg,iteratedDeriv_id]
    simp
  rw [he]
  refine ⟨differentiableAt_const _,?_⟩
  cases k <;> simp

theorem exp_not_st : ¬ stieltjesR (fun t => exp (-t)) := by
  rintro ⟨b,σ,hb,hs,hi,he⟩
  have hi2 : Integrable (stK 2) σ := by
    convert st_int hs hi 0 (by norm_num : (0:ℝ) < 2) using 1
    ext x
    simp [stKpow]
  have hv : (∫ u, stK 1 u ∂σ) ≤ ∫ u, 2 * stK 2 u ∂σ := by
    apply integral_mono_ae hi (hi2.const_mul 2)
    filter_upwards [hs] with u hu
    change stK 1 u ≤ 2 * stK 2 u
    unfold stK
    field_simp
    linarith
  rw [integral_const_mul] at hv
  have hh : exp (-1) ≤ 2 * exp (-2) := by
    linarith [he 1 one_pos,he 2 (by norm_num)]
  rw [show (-1:ℝ) = 1+(-2) by norm_num,exp_add] at hh
  have := le_of_mul_le_mul_right hh (exp_pos _)
  linarith [add_one_lt_exp (one_ne_zero : (1:ℝ) ≠ 0)]

noncomputable def twoAtoms (x : ℝ) := 1+exp (-x)
noncomputable def logisticR (x : ℝ) := 1/(1+exp x)

theorem twoAtoms_cm : completelyR twoAtoms := by
  apply (prove_reading_26 _).mpr
  refine ⟨Measure.dirac 0 + Measure.dirac 1,?_,?_⟩
  · apply ae_add_measure_iff.mpr
    exact ⟨(ae_dirac_iff measurableSet_Ici).mpr le_rfl,(ae_dirac_iff measurableSet_Ici).mpr zero_le_one⟩
  intro t _
  have hi (a : ℝ) : Integrable (fun u => exp (-t*u)) (Measure.dirac a) := by
    exact integrable_dirac (by simp)
  refine ⟨(hi 0).add_measure (hi 1),?_⟩
  rw [integral_add_measure (hi 0) (hi 1)]
  simp [twoAtoms]

theorem logistic_D (x : ℝ) : HasDerivAt logisticR (-logisticR x*(1-logisticR x)) x := by
  have he := (Real.hasDerivAt_exp x).const_add 1
  convert ((hasDerivAt_const x (1:ℝ)).div he (by simpa using
    (show 1+exp x ≠ 0 by positivity))) using 1 <;> try rfl
  unfold logisticR
  field_simp
  ring

theorem twoAtoms_not_lcm : ¬ logCompletelyR twoAtoms := by
  intro h
  let g := fun x => log (twoAtoms x)
  have h1 : deriv g = fun x => -logisticR x := by
    ext x
    have hd := ((hasDerivAt_id' x).neg.exp).const_add 1
    simp only [Pi.neg_apply] at hd
    change deriv (fun s => log (1+exp (-s))) x = _
    rw [(hd.log (by simpa using (show 1+exp (-x) ≠ 0 by positivity))).deriv]
    simp only [logisticR,exp_neg]
    field_simp
    ring
  have h2 : deriv (deriv g) = fun x => logisticR x*(1-logisticR x) := by
    ext x
    rw [h1,deriv.fun_neg,(logistic_D x).deriv,neg_mul,neg_neg]
  have h3 : deriv (deriv (deriv g)) = fun x => -logisticR x*(1-logisticR x)*(1-2*logisticR x) := by
    ext x
    have hd := logistic_D x
    rw [h2]
    refine (hd.mul (hd.const_sub 1)).deriv.trans ?_
    ring
  have hv := (h.2 3 (log 2) (log_pos one_lt_two)).2
  change 0 ≤ (-1:ℝ)^(3+1:ℕ) * iteratedDeriv (3+1) g (log 2) at hv
  have hd := logistic_D (log 2)
  have hp := ((hd.neg.mul (hd.const_sub 1)).mul ((hd.const_mul 2).const_sub 1)).deriv
  rw [iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_zero,
    h3] at hv
  simp only [Pi.neg_def,Pi.mul_def] at hp
  rw [hp] at hv
  norm_num [logisticR,exp_log] at hv

def strictClassesR : Prop :=
  (∃ f : ℝ → ℝ, logCompletelyR f ∧ ¬ stieltjesR f) ∧
  (∃ f : ℝ → ℝ, (∀ t, 0 < t → 0 < f t) ∧ completelyR f ∧ ¬ logCompletelyR f)

theorem prove_strictClassesR : strictClassesR :=
  ⟨⟨_,exp_lcm,exp_not_st⟩,⟨twoAtoms,fun _ _ => add_pos one_pos (exp_pos _),twoAtoms_cm,
    twoAtoms_not_lcm⟩⟩

theorem bh_small {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => t*bh (t/a)) (𝓝[>] 0) (𝓝 a) := by
  have hd := (((hasDerivAt_id' (0:ℝ)).div_const a).exp).tendsto_slope_zero_right
  simp only [zero_div,exp_zero,one_mul,zero_add,smul_eq_mul] at hd
  have hh := hd.inv₀ (by positivity)
  rw [one_div,inv_inv] at hh
  refine hh.congr' (Eventually.of_forall fun t => ?_)
  simp only [bh,mul_inv_rev,inv_inv,one_div,mul_comm]

theorem sharpEveryR :
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ c : ℝ, (∀ x : ℝ, 0 < x →
      (∑ i, bh (x / rowMass L i)) + (∑ j, bh (x / colMass L j)) ≥ c * allTerms L x) ↔ c ≤ 2 := by
  intro m n _ _ L h c
  constructor
  · intro hc
    have hl := bal_limit h c (f := fun a t => t*bh (t/a)) (g := fun a => a)
      (fun a ha => bh_small ha)
    have ho : 0 ≤ balance L c (fun a => a) := by
      apply ge_of_tendsto hl
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [bal_mul]
      exact mul_nonneg (le_of_lt ht) (sub_nonneg.mpr (hc t ht))
    have he := bal_linear L c 1
    simp only [mul_one] at he
    rw [he] at ho
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left ho (total_pos h))
  intro hc t ht
  exact (mul_le_mul_of_nonneg_right hc (terms_pos h ht).le).trans (prove_claim_3 _ _ L h t ht)

def claim_35 : Prop := Tendsto (fun x : ℝ => psiR x - log x) atTop (𝓝 0)

theorem prove_claim_35 : claim_35 := by
  have hl := psi_asymp.sub (show Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) by
    simp only [one_div]; exact tendsto_inv_atTop_zero)
  rw [sub_zero] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [psiR_succ hx]
  ring

noncomputable def corrR (c x : ℝ) := (1/2)*x⁻¹ - (1/12)*(x⁻¹)^2 + c*(x⁻¹)^4
noncomputable def corrD (c x : ℝ) := -(1/2)/x^2 + (1/6)/x^3 - (4*c)/x^5
noncomputable def deltaR (c x : ℝ) :=
  (x+1)⁻¹ - (log (x+1)-log x) - corrR c (x+1) + corrR c x
noncomputable def errorR (c x : ℝ) := psiR (x+1) - log x - corrR c x

theorem corrR_D (c : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (corrR c) (corrD c x) x := by
  have hi := (hasDerivAt_id' x).inv hx.ne'
  convert (((hi.const_mul (1/2)).sub ((hi.pow 2).const_mul (1/12))).add
    ((hi.pow 4).const_mul c)) using 1 <;> try rfl
  simp only [corrD,Pi.inv_apply]
  norm_num
  field_simp
  ring

theorem deltaR_D (c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deltaR c)
      (-1/(x+1)^2 - ((x+1)⁻¹ - x⁻¹) - corrD c (x+1) + corrD c x) x := by
  have hp : 0 < x+1 := by positivity
  have hh := (hasDerivAt_id' x).add_const 1
  have hd := ((hh.inv hp.ne').sub ((hh.log hp.ne').sub (hasDerivAt_log hx.ne'))).sub
    ((corrR_D c hp).comp x hh)
  convert hd.add (corrR_D c hx) using 1 <;> try rfl
  simp only [one_div,mul_one]

theorem corrR_lim (c : ℝ) : Tendsto (corrR c) atTop (𝓝 0) := by
  have hh : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hl := ((hh.const_mul (1/2)).sub ((hh.pow 2).const_mul (1/12))).add
    ((hh.pow 4).const_mul c)
  simp only [mul_zero,sub_zero,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 4 ≠ 0),
    add_zero] at hl
  exact hl

theorem deltaR_lim (c : ℝ) : Tendsto (deltaR c) atTop (𝓝 0) := by
  have hh := tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_id
  have hl := (((tendsto_inv_atTop_zero.comp hh).sub (log_shift_limit 1)).sub
    ((corrR_lim c).comp hh)).add (corrR_lim c)
  simp only [sub_zero,add_zero] at hl
  exact hl

theorem deltaR_sign {x : ℝ} (hx : 0 < x) : deltaR 0 x < 0 ∧ 0 < deltaR (1/120) x := by
  constructor
  · apply mono_limit_lt _ (deltaR_lim 0) hx
    apply strictMonoOn_of_deriv_pos (convex_Ioi _)
      (fun _ ht => (deltaR_D 0 ht).continuousAt.continuousWithinAt)
    rw [isOpen_Ioi.interior_eq]
    intro t ht
    have ht' := mem_Ioi.mp ht
    rw [(deltaR_D 0 ht').deriv,corrD,corrD]
    have e : (0:ℝ) < 1/(6*t^3*(t+1)^3) := by positivity
    convert e using 1
    field_simp
    ring
  apply anti_limit_gt _ (deltaR_lim (1/120)) hx
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
    (fun _ ht => (deltaR_D (1/120) ht).continuousAt.continuousWithinAt)
  rw [isOpen_Ioi.interior_eq]
  intro t ht
  have ht' := mem_Ioi.mp ht
  rw [(deltaR_D _ ht').deriv,corrD,corrD]
  have e : -((5*t^2+5*t+1)/(30*t^5*(t+1)^5)) < 0 := neg_lt_zero.mpr (by positivity)
  convert e using 1
  field_simp
  ring

theorem errorR_diff (c : ℝ) {x : ℝ} (hx : 0 < x) :
    errorR c (x+1) - errorR c x = deltaR c x := by
  unfold errorR deltaR
  rw [psiR_succ (show 0 < x+1 by positivity),one_div]
  ring

theorem errorR_bounds {x : ℝ} (hx : 0 < x) :
    0 ≤ errorR 0 x ∧ errorR (1/120) x ≤ 0 := by
  have ht (c : ℝ) : Tendsto (fun n : ℕ => errorR c (x+n)) atTop (𝓝 0) := by
    have hl := (psi_asymp.sub (corrR_lim c)).comp
      (tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hl
    exact hl
  have h₁ : Antitone (fun n : ℕ => errorR 0 (x+n)) := by
    apply antitone_nat_of_succ_le
    intro n
    simp only [Nat.cast_succ,← add_assoc]
    exact sub_nonpos.mp (by rw [errorR_diff 0 (by positivity)]; exact (deltaR_sign (by positivity)).1.le)
  have h₂ : Monotone (fun n : ℕ => errorR (1/120) (x+n)) := by
    apply monotone_nat_of_le_succ
    intro n
    simp only [Nat.cast_succ,← add_assoc]
    exact sub_nonneg.mp (by rw [errorR_diff _ (by positivity)]; exact (deltaR_sign (by positivity)).2.le)
  simpa using And.intro (h₁.le_of_tendsto (ht _) 0) (h₂.ge_of_tendsto (ht _) 0)

theorem psiR_H (n : ℕ) :
    psiR ((n:ℝ)+1) = (∑ k ∈ Finset.range n, 1 / ((k:ℝ)+1)) - eulerMascheroniConstant := by
  induction n with
  | zero => simp [psiR_one]
  | succ n ih =>
    rw [Nat.cast_succ,psiR_succ (by positivity),ih,Finset.sum_range_succ]
    ring

set_option maxHeartbeats 800000 in
theorem harmonicR_64 : (∑ k ∈ Finset.range 64, 1 / ((k:ℝ)+1)) =
    623171679694215690971693339 / 131362987122535807501262400 := by
  norm_num [Finset.sum_range_succ]

def claim_36 : Prop :=
  0.57721566 < eulerMascheroniConstant ∧ eulerMascheroniConstant < 0.57721567

theorem prove_claim_36 : claim_36 := by
  have h := errorR_bounds (show (0:ℝ) < 64 by norm_num)
  have hv := psiR_H 64
  rw [harmonicR_64] at hv
  norm_num only [Nat.cast_ofNat] at hv
  have hlog : log 64 = 6 * log 2 := by
    convert log_pow 2 6 using 1; norm_num
  unfold errorR corrR at h
  rw [show (64:ℝ)+1 = 65 by norm_num,hv,hlog] at h
  norm_num at h
  constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9]

def claim_24 : Prop :=
  ∀ f : ℝ → ℝ, completelyR f ↔ ∃ σ : Measure ℝ, (∀ᵐ u ∂σ, 0 ≤ u) ∧ hasLaplaceR f σ

theorem prove_claim_24 : claim_24 := prove_reading_26

end Audit.A4028
