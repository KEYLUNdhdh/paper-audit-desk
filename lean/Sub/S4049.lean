import Audit.A4011
import Audit.A4011s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4049

open Audit.A4011 Audit.A4011s13
open scoped Classical Topology
open Filter Finset

theorem deriv_embed {f : ℝ → ℝ} {F : ℂ → ℂ} {x : ℝ} (k : ℕ)
    (hf : AnalyticAt ℂ F x) (h : ∀ᶠ y : ℝ in 𝓝 x, F (y:ℂ) = Complex.ofReal (f y)) :
    iteratedDeriv k F (x:ℂ) = Complex.ofReal (iteratedDeriv k f x) := by
  induction k generalizing F f with
  | zero => simpa using h.self_of_nhds
  | succ k ih =>
    rw [iteratedDeriv_succ',iteratedDeriv_succ']
    apply ih hf.deriv
    have ht := (Complex.continuous_ofReal.tendsto x).eventually hf.eventually_analyticAt
    filter_upwards [ht,eventually_eventually_nhds.mpr h] with y hy he
    have hy' : HasDerivAt F (deriv F (y:ℂ)) (y:ℂ) := hy.differentiableAt.hasDerivAt
    have hs : HasDerivAt f (deriv F (y:ℂ)).re y := by
      apply hy'.real_of_complex.congr_of_eventuallyEq
      filter_upwards [he] with z hz
      rw [hz,Complex.ofReal_re]
    rw [hs.deriv]
    exact hy'.comp_ofReal.unique (hs.ofReal_comp.congr_of_eventuallyEq he)

noncomputable def resFun (a r n j : ℕ) (t : ℂ) :=
  rivoalNumerator a r n t / ∏ l ∈ (range (n+1)).erase j, (t+l+1)^a

theorem resAnalytic (a r n j : ℕ) :
    AnalyticAt ℂ (resFun a r n j) (-((j : ℂ)+1)) := by
  unfold resFun
  apply AnalyticAt.div
  · unfold rivoalNumerator rising
    apply AnalyticAt.mul
    · apply AnalyticAt.mul analyticAt_const
      apply Finset.analyticAt_fun_prod
      intro k _
      exact (((analyticAt_id.sub analyticAt_const).add analyticAt_const).add analyticAt_const)
    · apply Finset.analyticAt_fun_prod
      intro k _
      exact (((analyticAt_id.add analyticAt_const).add analyticAt_const).add analyticAt_const)
  · apply Finset.analyticAt_fun_prod
    intro l _
    exact ((analyticAt_id.add analyticAt_const).add analyticAt_const).pow _
  · apply prod_ne_zero_iff.mpr
    intro l hl
    refine pow_ne_zero _ (fun he => (mem_erase.mp hl).1 ?_)
    have he' : (l:ℂ) = j := by linear_combination he
    exact_mod_cast he'

theorem resValue (a r n j : ℕ) (x : ℝ) :
    resFun a r n j x = Complex.ofReal (removePole a r n j x) := by
  simp only [resFun,removePole,rivoalNumerator,rising,prod_mul_distrib,prod_pow]
  push_cast
  simp only [add_assoc,add_comm,add_left_comm,mul_assoc]

theorem same_coeff (a r n i j : ℕ) :
    rivoalCoeff a r n i j = Complex.ofReal (residueC a r n i j) := by
  have h : AnalyticAt ℂ (resFun a r n j) ((-(j:ℝ)-1:ℝ):ℂ) := by
    rw [Complex.ofReal_sub,Complex.ofReal_neg,Complex.ofReal_natCast,Complex.ofReal_one,
      show -(j:ℂ)-1 = -((j:ℂ)+1) by ring]
    exact resAnalytic a r n j
  have e := deriv_embed (f := removePole a r n j) (a-i) h (Eventually.of_forall (resValue a r n j))
  rw [Complex.ofReal_sub,Complex.ofReal_neg,Complex.ofReal_natCast,Complex.ofReal_one,
    show -(j:ℂ)-1 = -((j:ℂ)+1) by ring] at e
  unfold residueC
  rw [Complex.ofReal_div,Complex.ofReal_natCast,← e]
  rfl

theorem sum_pos (n : ℕ) (f : ℕ → ℂ) :
    ∑ h ∈ Icc 1 n, f h = ∑ h ∈ range n, f (h+1) := by
  rw [show Icc 1 n = Ico 1 (n+1) by ext; simp, sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  simp only [add_comm]

theorem same_P (a r n i : ℕ) : rivoalP a r n i 1 = Complex.ofReal (coeffOne a r n i) := by
  unfold rivoalP coeffOne
  split
  · simp only [Complex.ofReal_neg,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_div,
      Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_one,Complex.ofReal_natCast,
      same_coeff,sum_pos,one_pow]
  · simp only [same_coeff,one_pow,mul_one,Complex.ofReal_sum]

theorem same_den (n : ℕ) : rivoalLCM n = sharedDen n := by
  have hi : Icc 1 n = (range n).image (·+1) := by
    ext x
    simp only [mem_image,mem_range,mem_Icc]
    constructor
    · intro h
      exact ⟨x-1,by omega,by omega⟩
    · rintro ⟨y,hy,rfl⟩; omega
  unfold sharedDen rivoalLCM
  rw [hi,lcm_image]
  rfl

theorem same_integrality (a r n i : ℕ) (b : ℤ) :
    (rivoalLCM n:ℂ)^(a-i) * rivoalP a r n i 1 = (b:ℂ) ↔
    (sharedDen n:ℝ)^(a-i) * coeffOne a r n i = (b:ℝ) := by
  rw [same_den,same_P,← Complex.ofReal_inj (z := (sharedDen n:ℝ)^(a-i) * coeffOne a r n i)]
  push_cast
  rfl

theorem solution : Audit.A4011.claim_13 ↔ Audit.A4011s13.claim_1 := by
  constructor
  · intro h a r n ha hr i hi
    exact (h a r n i ⟨ha,hr⟩ hi).imp fun b => (same_integrality a r n i b).mp
  · rintro h a r n i ⟨ha,hr⟩ hi
    exact (h a r n ha hr i hi).imp fun b => (same_integrality a r n i b).mpr

end Sub.S4049
