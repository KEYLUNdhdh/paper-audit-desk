import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4042

open Filter
open scoped BigOperators Topology

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

structure Problem (d N : ℕ) where
  p : Fin N → ℝ
  p_nonneg : ∀ k, 0 ≤ p k
  p_sum : ∑ k, p k = 1
  F : Fin N → Vec d → ℝ
  L : ℝ
  mu : ℝ
  L_pos : 0 < L
  mu_pos : 0 < mu
  differentiable : ∀ k, Differentiable ℝ (F k)
  smooth : ∀ k x y, F k y ≤ F k x + inner ℝ (gradient (F k) x) (y - x) + L / 2 * ‖y - x‖ ^ 2
  convex : ∀ k x y, F k x + inner ℝ (gradient (F k) x) (y - x) + mu / 2 * ‖y - x‖ ^ 2 ≤ F k y
  localMin : Fin N → Vec d
  local_minimal : ∀ k, IsMinOn (F k) Set.univ (localMin k)
  optimum : Vec d
  global_minimal : IsMinOn (fun x => ∑ k, p k * F k x) Set.univ optimum

noncomputable def globalF {d N} (P : Problem d N) (x : Vec d) : ℝ := ∑ k, P.p k * P.F k x

noncomputable def weightedMean {d N} (p : Fin N → ℝ) (x : Fin N → Vec d) : Vec d := ∑ k, p k • x k

noncomputable def roundMap {d N} (P : Problem d N) (E : ℕ) (eta : ℝ) (x : Vec d) : Vec d := weightedMean P.p (fun k => (fun y => y - eta • gradient (P.F k) y)^[E] x)

def claim_1 : Prop :=
  ∃ (d N : ℕ) (P : Problem d N), 0 < d ∧ 1 < N ∧ P.optimum ≠ 0 ∧
    ∃ c : ℝ, 0 < c ∧
      ∀ E : ℕ, 1 < E → ∃ eta0 : ℝ, 0 < eta0 ∧
        ∀ eta : ℝ, 0 < eta → eta < eta0 → ∃ limit : Vec d,
          (∀ x : Vec d, Tendsto (fun t : ℕ => (roundMap P E eta)^[t] x) atTop (𝓝 limit)) ∧
          c * ((E : ℝ) - 1) * eta * ‖P.optimum‖ ≤ ‖limit - P.optimum‖

noncomputable def scalar (x : ℝ) : Vec 1 := WithLp.toLp 2 (fun _ => x)
@[simp] theorem scalar_apply (x : ℝ) (i : Fin 1) : scalar x i = x := rfl
theorem scalar_ext (x : Vec 1) : scalar (x 0) = x := by ext i; fin_cases i; rfl
@[simp] theorem scalar_norm (x : ℝ) : ‖scalar x‖ = |x| := by
  simp [EuclideanSpace.norm_eq, scalar, Real.sqrt_sq_eq_abs]
theorem scalar_inner (x y : Vec 1) : inner ℝ x y = x 0 * y 0 := by
  simp [PiLp.inner_apply, mul_comm]
theorem scalar_norm_sq (x : Vec 1) : ‖x‖^2 = (x 0)^2 := by
  rw [← scalar_ext x, scalar_norm, sq_abs]; rfl
theorem scalar_quad_grad (a b : ℝ) (x : Vec 1) :
    HasGradientAt (fun y : Vec 1 => a / 2 * (y 0)^2 + b * y 0) (scalar (a*x 0+b)) x := by
  let l : Vec 1 →L[ℝ] ℝ := (EuclideanSpace.proj 0)
  have h := ((((l.hasFDerivAt (x := x)).pow 2).const_mul (a/2)).add ((l.hasFDerivAt (x := x)).const_mul b))
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert h using 1 <;> ext y <;> simp [scalar_inner, l] <;> ring

noncomputable def biasProblem : Problem 1 2 where
  p := fun _ => 1/2
  p_nonneg := by intro k; norm_num
  p_sum := by norm_num [Fin.sum_univ_two]
  F := fun k x => (if k = 0 then 2 else 1) / 2 * (x 0)^2 + (if k = 0 then -1 else 0) * x 0
  L := 2
  mu := 1
  L_pos := by norm_num
  mu_pos := by norm_num
  differentiable := by intro k x; exact (scalar_quad_grad _ _ x).differentiableAt
  smooth := by
    intro k x y
    rw [(scalar_quad_grad _ _ x).gradient]
    simp only [scalar_inner, scalar_apply, scalar_norm_sq, PiLp.sub_apply]
    fin_cases k <;> norm_num <;> nlinarith [sq_nonneg (y 0-x 0)]
  convex := by
    intro k x y
    rw [(scalar_quad_grad _ _ x).gradient]
    simp only [scalar_inner, scalar_apply, scalar_norm_sq, PiLp.sub_apply]
    fin_cases k <;> norm_num <;> nlinarith [sq_nonneg (y 0-x 0)]
  localMin := fun k => scalar (if k = 0 then 1/2 else 0)
  local_minimal := by
    intro k x hx
    fin_cases k <;> norm_num <;> nlinarith [sq_nonneg (x 0-1/2), sq_nonneg (x 0)]
  optimum := scalar (1/3)
  global_minimal := by
    intro x hx
    norm_num [Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 0-1/3)]

theorem bias_gradient (k : Fin 2) (x : Vec 1) : gradient (biasProblem.F k) x =
    scalar ((if k = 0 then 2 else 1)*x 0+(if k = 0 then -1 else 0)) :=
  (scalar_quad_grad _ _ x).gradient

theorem scalar_iterate (a b : ℝ) (f : Vec 1 → Vec 1)
    (hf : ∀ x, (f x) 0 = a*(x 0-b)+b) (n : ℕ) (x : Vec 1) :
    (f^[n] x) 0 = a^n*(x 0-b)+b := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', hf, ih, pow_succ]; ring

theorem bias_round (E : ℕ) (eta : ℝ) (x : Vec 1) :
    (roundMap biasProblem E eta x) 0 =
      (((1-2*eta)^E+(1-eta)^E)/2)*x 0+(1-(1-2*eta)^E)/4 := by
  have h0 := scalar_iterate (1-2*eta) (1/2)
    (fun y => y-eta • gradient (biasProblem.F 0) y)
    (by intro y; rw [bias_gradient]; simp; ring) E x
  have h1 := scalar_iterate (1-eta) 0
    (fun y => y-eta • gradient (biasProblem.F 1) y)
    (by intro y; rw [bias_gradient]; simp; ring) E x
  unfold roundMap weightedMean
  rw [Fin.sum_univ_two]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h0, h1, show biasProblem.p 0 = 1/2 from rfl, show biasProblem.p 1 = 1/2 from rfl]
  ring
theorem bias_power_difference (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    (n : ℝ)*(b-a)*a^(n-1) ≤ b^n-a^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      have hp := pow_le_pow_left₀ ha hab (n+1)
      have hh := mul_le_mul_of_nonneg_left ih ha
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] at *
      calc
        _ ≤ a*((n : ℝ)+1)*(b-a)*a^n+(b-a)*a^(n+1) := by rw [pow_succ]; ring_nf; rfl
        _ ≤ a*(b^(n+1)-a^(n+1))+(b-a)*a^(n+1) := by nlinarith only [hh]
        _ ≤ a*(b^(n+1)-a^(n+1))+(b-a)*b^(n+1) := by gcongr
        _ = _ := by rw [pow_succ b (n+1), pow_succ a (n+1)]; ring
theorem sum_range_real (n : ℕ) : (∑ i ∈ Finset.range n, (i : ℝ)) = (n : ℝ)*((n : ℝ)-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem bias_sum_bounds (E : ℕ) (hE : 1 < E) (eta : ℝ)
    (he : 0 < eta) (he' : eta < 1/(4*(E : ℝ))) :
    let A := ∑ i ∈ Finset.range E, (1-2*eta)^i
    let B := ∑ i ∈ Finset.range E, (1-eta)^i
    0 < 2*A+B ∧ 2*A+B ≤ 3*E ∧
      (E : ℝ)*((E : ℝ)-1)*eta/4 ≤ B-A := by
  dsimp only
  have hEr : (0 : ℝ) < E := by exact_mod_cast (by omega : 0 < E)
  have het : eta * (4*(E : ℝ)) < 1 := (lt_div_iff₀ (by positivity)).mp he'
  have hE1 : (1 : ℝ) ≤ E := by exact_mod_cast hE.le
  have ha : 0 ≤ 1-2*eta := by nlinarith
  have hb : 0 ≤ 1-eta := by linarith
  have hp (i : ℕ) (hi : i ≤ E) : 1/2 ≤ (1-2*eta)^i := by
    have hh := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -2*eta) i
    have hir : (i : ℝ) ≤ E := by exact_mod_cast hi
    have heq : 1+ -2*eta = 1-2*eta := by ring
    rw [heq] at hh
    nlinarith
  have hA : 0 < ∑ i ∈ Finset.range E, (1-2*eta)^i :=
    Finset.sum_pos (fun i hi => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) (hp i (Finset.mem_range.mp hi).le))
      (Finset.nonempty_range_iff.mpr (by omega))
  have hB : 0 ≤ ∑ i ∈ Finset.range E, (1-eta)^i := Finset.sum_nonneg (fun _ _ => pow_nonneg hb _)
  have hAu : (∑ i ∈ Finset.range E, (1-2*eta)^i) ≤ E := by
    calc _ ≤ ∑ i ∈ Finset.range E, (1 : ℝ) := Finset.sum_le_sum (fun i _ => pow_le_one₀ ha (by linarith))
         _ = _ := by simp
  have hBu : (∑ i ∈ Finset.range E, (1-eta)^i) ≤ E := by
    calc _ ≤ ∑ i ∈ Finset.range E, (1 : ℝ) := Finset.sum_le_sum (fun i _ => pow_le_one₀ hb (by linarith))
         _ = _ := by simp
  refine ⟨by linarith, by linarith, ?_⟩
  have hd (i : ℕ) (hi : i ∈ Finset.range E) : (i : ℝ)*eta/2 ≤ (1-eta)^i-(1-2*eta)^i := by
    have hh := bias_power_difference (1-2*eta) (1-eta) ha (by linarith) i
    have hl := mul_le_mul_of_nonneg_left (hp (i-1) (by have := Finset.mem_range.mp hi; omega))
      (show 0 ≤ (i : ℝ)*eta by positivity)
    nlinarith
  have hs := Finset.sum_le_sum hd
  rw [Finset.sum_sub_distrib] at hs
  have hi : (∑ i ∈ Finset.range E, (i : ℝ)*eta/2) = (E : ℝ)*((E : ℝ)-1)*eta/4 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [sum_range_real]; ring
  rw [hi] at hs
  exact hs
theorem prove_claim_1 : claim_1 := by
  refine ⟨1, 2, biasProblem, by norm_num, by norm_num, ?_, ?_⟩
  · intro h
    have hh := congrArg (fun x : Vec 1 => x 0) h
    norm_num [biasProblem] at hh
  refine ⟨1/12, by norm_num, ?_⟩
  intro E hE
  have hEr : (0 : ℝ) < E := by exact_mod_cast (by omega : 0 < E)
  refine ⟨min (1/4) (1/(4*(E : ℝ))), by positivity, ?_⟩
  intro eta he he0
  have he4 : eta < 1/4 := he0.trans_le (min_le_left _ _)
  have heE : eta < 1/(4*(E : ℝ)) := he0.trans_le (min_le_right _ _)
  let a := 1-2*eta
  let b := 1-eta
  let A := ∑ i ∈ Finset.range E, a^i
  let B := ∑ i ∈ Finset.range E, b^i
  let D := 2*A+B
  obtain ⟨hD, hDu, hdiff⟩ := bias_sum_bounds E hE eta he heE
  change 0 < D at hD
  change D ≤ 3*E at hDu
  change (E : ℝ)*((E : ℝ)-1)*eta/4 ≤ B-A at hdiff
  have hA : 2*eta*A = 1-a^E := by
    have hh := geom_sum_mul a E
    change A*(a-1) = a^E-1 at hh
    dsimp [a] at *; nlinarith
  have hB : eta*B = 1-b^E := by
    have hh := geom_sum_mul b E
    change B*(b-1) = b^E-1 at hh
    dsimp [b] at *; nlinarith
  let r := (a^E+b^E)/2
  let l := A/D
  have hr0 : 0 ≤ r := by
    exact div_nonneg (add_nonneg (pow_nonneg (by dsimp [a]; linarith) _) (pow_nonneg (by dsimp [b]; linarith) _)) (by norm_num)
  have hr1 : r < 1 := by
    have hpa : a^E < 1 := pow_lt_one₀ (by dsimp [a]; linarith) (by dsimp [a]; linarith) (by omega)
    have hpb : b^E < 1 := pow_lt_one₀ (by dsimp [b]; linarith) (by dsimp [b]; linarith) (by omega)
    dsimp [r]; linarith
  have hfix : r*l+(1-a^E)/4 = l := by
    dsimp [l, r]
    apply (eq_div_iff (ne_of_gt hD)).mpr
    have heq : (1-a^E)/4 = eta*A/2 := by linarith
    rw [heq]
    field_simp
    have hd : a^E+b^E+D*eta = 2 := by dsimp [D]; nlinarith [hA, hB]
    nlinarith [congrArg (fun z => A*z) hd]
  have hf (x : Vec 1) : (roundMap biasProblem E eta x) 0 = r*(x 0-l)+l := by
    rw [bias_round]
    change r*x 0+(1-a^E)/4 = _
    nlinarith [hfix]
  refine ⟨scalar l, ?_, ?_⟩
  · intro x
    have hs := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (x 0-l)).add_const l
    have hc : Continuous scalar := by unfold scalar; fun_prop
    have ht := hc.continuousAt.tendsto.comp hs
    simp only [zero_mul, zero_add] at ht
    convert ht using 1
    funext t
    rw [← scalar_ext ((roundMap biasProblem E eta)^[t] x), scalar_iterate r l _ hf]
    rfl
  · have hlow : ((E : ℝ)-1)*eta/36 ≤ 1/3-l := by
      have hid : 1/3-l = (B-A)/(3*D) := by dsimp [l]; field_simp; dsimp [D]; ring
      rw [hid]
      apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 36) (by positivity : 0 < 3*D)).mpr
      have hnon : 0 ≤ ((E : ℝ)-1)*eta := by
        have : (1 : ℝ) ≤ E := by exact_mod_cast hE.le
        positivity
      nlinarith [mul_le_mul_of_nonneg_left hDu hnon]
    have hn : ‖scalar l-biasProblem.optimum‖ = |l-1/3| := by
      change ‖scalar l-scalar (1/3)‖ = _
      have hh : scalar l-scalar (1/3) = scalar (l-1/3) := by ext i; rfl
      rw [hh, scalar_norm]
    rw [hn]
    have hop : ‖biasProblem.optimum‖ = 1/3 := by change ‖scalar (1/3)‖ = _; norm_num
    rw [hop]
    have hh := neg_le_abs (l-1/3)
    nlinarith

end Audit.A4042
