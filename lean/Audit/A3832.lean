import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3832

open scoped BigOperators

noncomputable instance auditSetoidFintype (A : Type*) [Fintype A] : Fintype (Setoid A) := by
  classical
  exact Fintype.ofInjective (fun r : Setoid A => r.r) (by
    intro a b h
    exact Setoid.ext (fun x y => (congrFun (congrFun h x) y).to_iff))

noncomputable instance auditSetoidDecidableEq (A : Type*) : DecidableEq (Setoid A) := Classical.decEq _

noncomputable def blocks {A : Type*} [Fintype A] [DecidableEq A]
    (r : Setoid A) : Finset (Finset A) := by
  classical
  exact Finset.univ.image (fun a => Finset.univ.filter (fun b => r.r a b))

noncomputable def numClasses {A : Type*} [Fintype A] [DecidableEq A]
    (r : Setoid A) : ℕ := (blocks r).card

noncomputable def omegaExact {A G : Type*} [Fintype A] [Fintype G]
    (r : Setoid A) : Finset (A → G) := by
  classical
  exact Finset.univ.filter (fun w => ∀ a b, w a = w b ↔ r.r a b)

noncomputable def omegaLe {A G : Type*} [Fintype A] [Fintype G]
    (r : Setoid A) : Finset (A → G) := by
  classical
  exact Finset.univ.filter (fun w => ∀ a b, r.r a b → w a = w b)

noncomputable def stirling2 (n k : ℕ) : ℕ := Nat.stirlingSecond n k

noncomputable def F_poly (n : ℕ) (τ : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, ((k - 1).factorial : ℝ) * (stirling2 n k : ℝ) *
    (-1 : ℝ) ^ (n - k) * τ ^ k

noncomputable def claim_1 : Prop := by
  classical
  exact ∀ (n N : ℕ) [NeZero N], 1 ≤ n → 1 ≤ N →
    ∀ (τ : ℝ), 0 ≤ τ → τ < 1 / 2 →
    ∀ (f : (Fin (2 * n) → ZMod N) → ℂ),
    (∑ r : Setoid (Fin (2 * n)), (τ : ℂ) ^ numClasses r *
      (∑ w ∈ omegaExact r, f w)) =
    ∑ r : Setoid (Fin (2 * n)), (∑ w ∈ omegaLe r, f w) *
      ∏ B ∈ blocks r, (F_poly B.card τ : ℂ)

noncomputable def G_u (u : ℝ) (m : ℕ) : ℝ :=
  if Real.log u ≤ 1 - (m : ℝ) then u else
    Real.exp (((m : ℝ) - 1) *
      (Real.log ((m : ℝ) - 1) - Real.log (Real.log (1 / u)) - 1))

noncomputable def f_conv (N T_card n : ℕ) (τ : ℝ) (k : ℕ) : ℝ :=
  (N : ℝ) ^ k * (T_card : ℝ) ^ (2 * n - k) *
    (∏ j ∈ Finset.range k, ((2 * n - 1 - 2 * j : ℕ) : ℝ)) *
    G_u (τ / (1 - τ)) 2 ^ ((k : ℤ) - 1) * G_u (τ / (1 - τ)) (2 * n - 2 * k + 2)

theorem corrected_exponent_zero (x : ℝ) : x ^ (((0 : ℕ) : ℤ) - 1) = x⁻¹ := by
  simp

theorem corrected_exponent_positive (x : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    x ^ ((k : ℤ) - 1) = x ^ (k - 1) := by
  have he : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
  rw [he, zpow_natCast]

def claim_2 : Prop :=
  ∀ (N T_card n k : ℕ) (τ : ℝ), 1 ≤ T_card → T_card ≤ N →
  2 ≤ n → 1 ≤ k → k ≤ n - 1 → 0 < τ → τ < 1 / 2 →
  f_conv N T_card n τ k - f_conv N T_card n τ (k - 1) ≤
    f_conv N T_card n τ (k + 1) - f_conv N T_card n τ k

noncomputable def dft (N : ℕ) [NeZero N] (f : ZMod N → ℂ) (k : ZMod N) : ℂ :=
  ∑ t, f t * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
    (k.val : ℂ) * (t.val : ℂ) / (N : ℂ))

noncomputable def supp {N : ℕ} [NeZero N] (f : ZMod N → ℂ) : Finset (ZMod N) := by
  classical
  exact Finset.univ.filter (fun t => f t ≠ 0)

noncomputable def bernoulliProbabilityGeneric {G : Type*} [Fintype G]
    (τ : ℝ) (E : Finset G → Prop) : ℝ := by
  classical
  exact ∑ Ω : Finset G,
    if E Ω then τ ^ Ω.card * (1 - τ) ^ (Fintype.card G - Ω.card) else 0

noncomputable def periodicDifference {N : ℕ} [NeZero N]
    (f : ZMod N → ℂ) (t : ZMod N) : ℂ := f t - f (t - 1)

theorem log_small_parameter : Real.log (1 / 1000 : ℝ) ≤ -5 := by
  have h : Real.exp 5 < (1000 : ℝ) := by
    have he := Real.exp_one_lt_d9
    have hp := pow_lt_pow_left₀ (by linarith : Real.exp 1 < 3)
      (Real.exp_pos 1).le (by norm_num : (5 : ℕ) ≠ 0)
    rw [← Real.exp_nat_mul] at hp
    norm_num at hp
    linarith
  have hlog : (5 : ℝ) ≤ Real.log 1000 := by
    exact (Real.le_log_iff_exp_le (by norm_num)).mpr h.le
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]
  linarith

theorem setoids_two : (Finset.univ : Finset (Setoid (Fin 2))) = {⊥, ⊤} := by
  classical
  ext r
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  by_cases h : r.r 0 1
  · right
    apply Setoid.ext
    intro a b
    change r.r a b ↔ True
    rw [iff_true]
    fin_cases a <;> fin_cases b
    · exact r.refl _
    · exact h
    · exact r.symm h
    · exact r.refl _
  · left
    apply Setoid.ext
    intro a b
    change r.r a b ↔ a = b
    fin_cases a <;> fin_cases b <;> simp_all
    intro hh
    exact h (r.symm hh)

theorem blocks_two_bot : blocks (⊥ : Setoid (Fin 2)) = {{0}, {1}} := by
  classical
  simp [blocks, Fin.univ_succ, Finset.image_insert, Finset.filter_insert, Finset.filter_singleton]

theorem blocks_two_top : blocks (⊤ : Setoid (Fin 2)) = {{0, 1}} := by
  classical
  simp [blocks, Fin.univ_succ, Finset.image_insert]

theorem F_poly_one (τ : ℝ) : F_poly 1 τ = τ := by
  norm_num [F_poly, stirling2, Nat.stirlingSecond]

theorem F_poly_two (τ : ℝ) : F_poly 2 τ = -τ + τ ^ 2 := by
  have hi : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  simp only [F_poly, hi]
  norm_num [stirling2, Nat.stirlingSecond]

theorem omegaLe_bot_two : (omegaLe (⊥ : Setoid (Fin 2)) : Finset (Fin 2 → ZMod 2)) = Finset.univ := by
  classical
  ext w
  simp [omegaLe]

theorem omegaExact_top_two : (omegaExact (⊤ : Setoid (Fin 2)) : Finset (Fin 2 → ZMod 2)) = omegaLe ⊤ := by
  classical
  ext w
  simp [omegaExact, omegaLe]

theorem refute_claim_1 : ¬ claim_1 := by
  classical
  intro h
  have hh := h 1 2 (by norm_num) (by norm_num) (1 / 4) (by norm_num)
    (by norm_num) (fun _ => 1)
  have hne : (⊥ : Setoid (Fin 2)) ≠ ⊤ := by
    intro he
    have ht : (⊥ : Setoid (Fin 2)).r 0 1 := by rw [he]; trivial
    exact (by decide : (0 : Fin 2) ≠ 1) ht
  change (∑ r : Setoid (Fin 2), ((1 / 4 : ℝ) : ℂ) ^ numClasses r *
    (∑ w ∈ (omegaExact r : Finset (Fin 2 → ZMod 2)), (1 : ℂ))) =
    ∑ r : Setoid (Fin 2), (∑ w ∈ (omegaLe r : Finset (Fin 2 → ZMod 2)), (1 : ℂ)) *
      ∏ B ∈ blocks r, (F_poly B.card (1 / 4) : ℂ) at hh
  rw [setoids_two] at hh
  simp only [Finset.sum_insert (show (⊥ : Setoid (Fin 2)) ∉ ({⊤} : Finset _) from by
    simpa only [Finset.mem_singleton] using hne), Finset.sum_singleton] at hh
  simp only [numClasses, blocks_two_bot, blocks_two_top, omegaLe_bot_two, omegaExact_top_two] at hh
  norm_num [F_poly_one, F_poly_two, Fintype.card_fun] at hh
  have he : (1 : ℝ) ≤ ((omegaLe (⊤ : Setoid (Fin 2)) : Finset (Fin 2 → ZMod 2)).card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨fun _ => 0, by simp [omegaLe]⟩ :
      0 < (omegaLe (⊤ : Setoid (Fin 2)) : Finset (Fin 2 → ZMod 2)).card)
  have hn : (0 : ℝ) ≤ ((omegaExact (⊥ : Setoid (Fin 2)) : Finset (Fin 2 → ZMod 2)).card : ℝ) := by positivity
  have hhRe := congrArg Complex.re hh
  norm_num at hhRe
  linarith

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  have hb (m : ℕ) (hm : m ≤ 6) : G_u (1 / 1000) m = 1 / 1000 := by
    have hc : (m : ℝ) ≤ 6 := by exact_mod_cast hm
    exact ite_eq_left (by linarith [log_small_parameter])
  have hh := h 577 1 3 2 (1 / 1001) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [f_conv, Finset.prod_range_succ, hb] at hh

noncomputable def tvNorm {N : ℕ} [NeZero N] (f : ZMod N → ℂ) : ℝ :=
  ∑ t, ‖periodicDifference f t‖

noncomputable def isUniqueTVMinimizer (N : ℕ) [NeZero N] (Ω : Finset (ZMod N))
    (f : ZMod N → ℂ) : Prop :=
  ∀ g : ZMod N → ℂ, (∀ k ∈ Ω, dft N g k = dft N f k) →
    tvNorm f ≤ tvNorm g ∧ (tvNorm g = tvNorm f → g = f)

noncomputable def claim_3 : Prop :=
  ∀ M : ℝ, 0 < M → ∃ α : ℝ, 0 < α ∧ ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ τ : ℝ, 0 < τ → τ < 1 →
    ∀ f : ZMod N → ℂ,
    ((supp (periodicDifference f)).card : ℝ) ≤
      α * (Real.log (N : ℝ))⁻¹ * (τ * (N : ℝ)) →
    (∑ t, f t) = dft N f 0 →
      1 - C * (N : ℝ) ^ (-M) ≤
        bernoulliProbabilityGeneric τ (fun Ω => isUniqueTVMinimizer N Ω f)

theorem dft_constant_nonzero (N : ℕ) [NeZero N] (k : ZMod N) (hk : k ≠ 0) :
    dft N (fun _ => 1) k = 0 := by
  classical
  let z : ℂ := Complex.exp (-2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))
  have hz : IsPrimitiveRoot z N := by
    have h := (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).inv
    rw [← Complex.exp_neg] at h
    dsimp [z]
    convert h using 1
    congr 1
    ring
  have hkval : k.val ≠ 0 := by
    intro h
    apply hk
    exact (ZMod.val_eq_zero k).mp h
  have hne : z ^ k.val ≠ 1 := hz.pow_ne_one_of_pos_of_lt hkval k.val_lt
  have hpow : (z ^ k.val) ^ N = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  have hsum : (∑ j ∈ Finset.range N, (z ^ k.val) ^ j) = 0 := by
    have h := geom_sum_mul (z ^ k.val) N
    rw [hpow, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)
  have hterm (j : ℕ) :
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (j : ℂ) / (N : ℂ)) =
        (z ^ k.val) ^ j := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp only [dft, one_mul, hterm]
  have hs : (∑ t : ZMod N, (z ^ k.val) ^ t.val) =
      ∑ j ∈ Finset.range N, (z ^ k.val) ^ j := by
    cases N with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => exact Fin.sum_univ_eq_sum_range _ _
  rw [hs, hsum]

theorem tv_event_requires_zero (N : ℕ) [NeZero N] (Ω : Finset (ZMod N))
    (h : isUniqueTVMinimizer N Ω (fun _ => 0)) : (0 : ZMod N) ∈ Ω := by
  classical
  by_contra hn
  have hg := h (fun _ => 1) (by
    intro k hk
    rw [dft_constant_nonzero N k (by intro he; subst k; exact hn hk)]
    simp [dft])
  have he := hg.2 (by simp [tvNorm, periodicDifference])
  have hh := congrFun he 0
  norm_num at hh

theorem bernoulli_contains {G : Type*} [Fintype G] [DecidableEq G] (a : G) (τ : ℝ) :
    bernoulliProbabilityGeneric τ (fun Ω => a ∈ Ω) = τ := by
  classical
  let s : Finset G := Finset.univ.erase a
  have ha : a ∉ s := Finset.notMem_erase a _
  have hu : insert a s = Finset.univ := Finset.insert_erase (Finset.mem_univ a)
  have hc : Fintype.card G = s.card + 1 := by
    rw [← Finset.card_univ, ← hu, Finset.card_insert_of_notMem ha]
  unfold bernoulliProbabilityGeneric
  rw [← Finset.powerset_univ]
  rw [← hu, Finset.sum_powerset_insert ha]
  have hn (Ω : Finset G) (hΩ : Ω ∈ s.powerset) : a ∉ Ω :=
    fun h => ha (Finset.mem_powerset.mp hΩ h)
  conv_lhs =>
    arg 1
    equals 0 =>
      apply Finset.sum_eq_zero
      intro Ω hΩ
      exact ite_eq_right (hn Ω hΩ)
  rw [zero_add]
  calc
    _ = τ * ∑ Ω ∈ s.powerset, τ ^ Ω.card * (1 - τ) ^ (s.card - Ω.card) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro Ω hΩ
      have hn : a ∉ Ω := fun h => ha (Finset.mem_powerset.mp hΩ h)
      simp only [Finset.mem_insert_self, ite_true, Finset.card_insert_of_notMem hn, hc,
        Nat.add_sub_add_right, pow_succ]
      ring
    _ = τ := by rw [Finset.sum_pow_mul_eq_add_pow]; simp

theorem tv_probability_bound (N : ℕ) [NeZero N] (τ : ℝ) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    bernoulliProbabilityGeneric τ (fun Ω => isUniqueTVMinimizer N Ω (fun _ => 0)) ≤ τ := by
  classical
  calc
    _ ≤ bernoulliProbabilityGeneric τ (fun Ω => (0 : ZMod N) ∈ Ω) := by
      unfold bernoulliProbabilityGeneric
      apply Finset.sum_le_sum
      intro Ω hΩ
      by_cases he : isUniqueTVMinimizer N Ω (fun _ => 0)
      · simp [he, tv_event_requires_zero N Ω he]
      · simp only [he, ite_false]
        split_ifs <;> positivity
    _ = τ := bernoulli_contains (0 : ZMod N) τ

theorem refute_claim_3 : ¬ claim_3 := by
  classical
  intro h
  obtain ⟨α, hα, C, hC, hmain⟩ := h 1 (by norm_num)
  let N : ℕ := max 2 (Nat.ceil (2 * C) + 1)
  have hN : 2 ≤ N := le_max_left _ _
  have hNpos : 0 < N := by omega
  have : NeZero N := ⟨by omega⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hCN : 2 * C < (N : ℝ) := by
    have hc : 2 * C ≤ (Nat.ceil (2 * C) : ℝ) := Nat.le_ceil _
    have hn : Nat.ceil (2 * C) + 1 ≤ N := le_max_right _ _
    have hn' : (Nat.ceil (2 * C) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hn
    linarith
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hs : ((supp (periodicDifference (fun _ : ZMod N => (0 : ℂ)))).card : ℝ) ≤
      α * (Real.log (N : ℝ))⁻¹ * ((1 / 4 : ℝ) * (N : ℝ)) := by
    have hz : supp (periodicDifference (fun _ : ZMod N => (0 : ℂ))) = ∅ := by
      ext t
      simp [supp, periodicDifference]
    rw [hz, Finset.card_empty, Nat.cast_zero]
    positivity
  have hh := hmain N hN (1 / 4) (by norm_num) (by norm_num) (fun _ => 0) hs
    (by simp [dft])
  have hb := tv_probability_bound N (1 / 4) (by norm_num) (by norm_num)
  have hp : (N : ℝ) ^ (-(1 : ℝ)) = (N : ℝ)⁻¹ := by rw [Real.rpow_neg_one]
  rw [hp] at hh
  have hhalf : C * (N : ℝ)⁻¹ < 1 / 2 := by
    rw [← div_eq_mul_inv]
    apply (div_lt_iff₀ hNr).mpr
    linarith
  linarith

end Audit.A3832
