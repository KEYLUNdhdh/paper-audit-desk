import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Nat.ModEq
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

set_option autoImplicit false

namespace Audit.A2787

open Finset

def den (a : ℕ) : List ℕ → ℕ → ℕ
  | [], n => if a ∣ n then 1 else 0
  | b :: bs, n => ∑ j ∈ range (n / b + 1), den a bs (n - b*j)

def coins (a : ℕ) (bs : List ℕ) : Prop :=
  0 < a ∧ bs ≠ [] ∧ (∀ b ∈ bs, a ≤ b) ∧ bs.foldr Nat.gcd a = 1

def ap (a : ℕ) (bs : List ℕ) (p : ℕ) (m : ℕ → ℕ) : Prop :=
  (∀ i < a, m i % a = i) ∧ ∀ n, den a bs n ≤ p ↔ n < m (n % a)

noncomputable def gaps {K : Type} [AddCommMonoid K] (a : ℕ) (bs : List ℕ)
    (p : ℕ) (f : ℕ → K) : K :=
  ∑ᶠ n, if den a bs n ≤ p then f n else 0

theorem grouped {K : Type} [AddCommMonoid K] {a p : ℕ} {bs : List ℕ} {m : ℕ → ℕ}
    (ha : 0 < a) (h : ap a bs p m) (f : ℕ → K) :
    gaps a bs p f = ∑ i ∈ range a, ∑ j ∈ range (m i / a), f (i + a*j) := by
  let s := (range a).sigma fun i => range (m i / a)
  let g : (Σ _ : ℕ, ℕ) → ℕ := fun x => x.1 + a*x.2
  have modg (x) (hx : x ∈ s) : g x % a = x.1 := by
    rw [show g x = x.1 + a*x.2 from rfl, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (mem_range.mp (mem_sigma.mp hx).1)]
  have decomp (i) (hi : i < a) : i + a * (m i / a) = m i := by
    simpa only [h.1 i hi] using Nat.mod_add_div (m i) a
  unfold gaps
  rw [finsum_eq_sum_of_support_subset _ (s := s.image g) (by
    intro n hn
    have hd : den a bs n ≤ p := by
      by_contra he
      exact hn (ite_eq_right he)
    refine mem_image.mpr ⟨⟨n%a,n/a⟩, mem_sigma.mpr ⟨mem_range.mpr (Nat.mod_lt _ ha), mem_range.mpr ?_⟩,
      Nat.mod_add_div n a⟩
    have ht := (h.2 n).mp hd
    exact (Nat.mul_lt_mul_left ha).mp (Nat.lt_of_add_lt_add_left
      (show n%a + a*(n/a) < n%a + a*(m (n%a)/a) by
        rw [Nat.mod_add_div, decomp _ (Nat.mod_lt _ ha)]
        exact ht)))]
  rw [sum_image (by
    intro x hx y hy e
    have eq := (modg x hx).symm.trans ((congrArg (· % a) e).trans (modg y hy))
    have ej : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left ha (Nat.add_left_cancel
      (show y.1 + a*x.2 = y.1 + a*y.2 by unfold g at e; rw [eq] at e; exact e))
    exact Sigma.ext eq (heq_of_eq ej))]
  have aux : ∑ x ∈ s, f (g x) = ∑ i ∈ range a, ∑ j ∈ range (m i / a), f (i + a*j) :=
    sum_sigma (range a) (fun i => range (m i / a)) (fun x => f (g x))
  rw [← aux]
  refine sum_congr rfl fun x hx => ite_eq_left ((h.2 _).mpr ?_)
  rw [modg x hx, ← decomp x.1 (mem_range.mp (mem_sigma.mp hx).1)]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (mem_range.mp (mem_sigma.mp hx).2) ha) _

theorem boundary {K : Type} [AddCommGroup K] {a p : ℕ} {bs : List ℕ} {m : ℕ → ℕ}
    (ha : 0 < a) (h : ap a bs p m) (f F : ℕ → K)
    (step : ∀ n, F (n+a) - F n = f n) :
    gaps a bs p f = (∑ i ∈ range a, F (m i)) - ∑ i ∈ range a, F i := by
  rw [grouped ha h, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have e : i + a * (m i / a) = m i := by
    simpa only [h.1 i (mem_range.mp hi)] using Nat.mod_add_div (m i) a
  simpa only [Nat.mul_succ, ← add_assoc, step, mul_zero, add_zero, e] using
    sum_range_sub (fun j => F (i + a*j)) (m i / a)

def topGap (a : ℕ) (bs : List ℕ) (p : ℕ) (v : ℤ) : Prop :=
  (∀ n, den a bs n ≤ p → (n : ℤ) ≤ v) ∧
    (v = -1 ∨ ∃ n, den a bs n ≤ p ∧ (n : ℤ) = v)

theorem topFromAp {a p r : ℕ} {bs : List ℕ} {m : ℕ → ℕ} (ha : 0 < a)
    (h : ap a bs p m) (hr : r < a) (hm : ∀ i < a, m i ≤ m r) :
    topGap a bs p ((m r : ℤ) - a) := by
  constructor
  · intro n hn
    have lt := (h.2 _).mp hn
    have he : n ≡ m (n%a) [MOD a] := (h.1 _ (Nat.mod_lt _ ha)).symm
    have le := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) ((Nat.modEq_iff_dvd' lt.le).mp he)
    have := hm _ (Nat.mod_lt n ha)
    omega
  · have bd := hm (a-1) (by omega)
    have lo := Nat.mod_le (m (a-1)) a
    rw [h.1 _ (by omega)] at lo
    by_cases e : m r < a
    · left; omega
    right
    refine ⟨m r - a, (h.2 _).mpr ?_, by omega⟩
    have eq : (m r - a) % a = r := by
      have w := Nat.add_mod_right (m r - a) a
      rw [Nat.sub_add_cancel (by omega), h.1 _ hr] at w
      exact w.symm
    rw [eq]
    omega

theorem linSum {K : Type} [Field K] [CharZero K] (n : ℕ) :
    (∑ i ∈ range n, (i : K)) = (n : K)*(n-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

theorem sqSum {K : Type} [Field K] [CharZero K] (n : ℕ) :
    (∑ i ∈ range n, (i : K)^2) = (n : K)*(n-1)*(2*n-1)/6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

theorem smallSums {a p : ℕ} {bs : List ℕ} {m : ℕ → ℕ}
    (ha : 0 < a) (h : ap a bs p m) :
    gaps a bs p (fun _ => (1 : ℚ)) = (∑ i ∈ range a, (m i : ℚ)) / a - (a-1 : ℚ)/2 ∧
    gaps a bs p (fun n => (n : ℚ)) = (∑ i ∈ range a, (m i : ℚ)^2) / (2*a) -
      (∑ i ∈ range a, (m i : ℚ))/2 + ((a : ℚ)^2-1)/12 := by
  have haq : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  constructor
  · rw [boundary ha h _ (fun n => (n : ℚ)/a) (by intro n; push_cast; field_simp; ring)]
    rw [← sum_div, ← sum_div, linSum]
    field_simp
  · rw [boundary ha h _ (fun n => (n : ℚ)^2/(2*a) - n/2) (by
      intro n; push_cast; field_simp; ring)]
    simp only [sum_sub_distrib, ← sum_div, linSum, sqSum]
    field_simp
    ring

def claim_2 : Prop := ∀ (a : ℕ) (bs : List ℕ) (p : ℕ) (m : ℕ → ℕ),
  coins a bs → ap a bs p m →
  (∃ r < a, (∀ i < a, m i ≤ m r) ∧ topGap a bs p ((m r : ℤ) - a)) ∧
  gaps a bs p (fun _ => (1 : ℚ)) = (∑ i ∈ range a, (m i : ℚ)) / a - (a-1 : ℚ)/2 ∧
  gaps a bs p (fun n => (n : ℚ)) = (∑ i ∈ range a, (m i : ℚ)^2) / (2*a) -
    (∑ i ∈ range a, (m i : ℚ))/2 + ((a : ℚ)^2-1)/12

theorem prove_claim_2 : claim_2 := by
  intro a bs p m hc h
  obtain ⟨r,hr,hm⟩ := exists_max_image (range a) m ⟨0, mem_range.mpr hc.1⟩
  simp only [mem_range] at hr hm
  exact ⟨⟨r,hr,hm,topFromAp hc.1 h hr hm⟩,smallSums hc.1 h⟩

noncomputable def bp (u a : ℕ) (x : ℚ) : ℚ :=
  (a : ℚ)^u * (Polynomial.bernoulli (u+1)).eval (x/a)

theorem bp_step (u a : ℕ) (ha : 0 < a) (x : ℚ) :
    bp u a (x+a) - bp u a x = (u+1 : ℚ)*x^u := by
  have e : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  unfold bp
  rw [show (x+a)/a = 1+x/a by field_simp; ring, Polynomial.bernoulli_eval_one_add,
    Nat.add_sub_cancel, div_pow]
  push_cast
  field_simp
  ring

noncomputable def bval := bernoulli

open Polynomial in
theorem bp_sum (u a : ℕ) (ha : 0 < a) :
    (∑ i ∈ range a, bp u a i) = bval (u+1) := by
  have e : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  let q (i : ℕ) : ℚ[X] := (X + C (i : ℚ)) * C (a : ℚ)⁻¹
  let P : ℚ[X] := (∑ i ∈ range a, C ((a : ℚ)^(u+1)) *
    (Polynomial.bernoulli (u+1+1)).comp (q i)) - Polynomial.bernoulli (u+1+1)
  have pe (x : ℚ) : P.eval x = (∑ i ∈ range a, bp (u+1) a (x+i)) -
      (Polynomial.bernoulli (u+1+1)).eval x := by
    simp only [P, q, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_comp, eval_add, eval_X,
      bp, div_eq_mul_inv]
  have step (x : ℚ) : P.eval (1+x) = P.eval x := by
    rw [pe, pe, bernoulli_eval_one_add, Nat.add_sub_cancel]
    have w := sum_range_sub (fun j => bp (u+1) a (x+j)) a
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero,
      show ∀ j : ℕ, x + ((j : ℚ)+1) = 1+x+j by intro j; ring, sum_sub_distrib,
      bp_step _ _ ha] at w
    push_cast
    linear_combination w
  have cp : P = C (P.eval 0) := by
    apply eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono ?_
    rintro _ ⟨n,rfl⟩
    change P.eval (n : ℚ) = eval _ (C _)
    rw [eval_C]
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, add_comm, step, ih]
  have d : (derivative P).eval 0 = 0 := by rw [cp, derivative_C, eval_zero]
  have term (i : ℕ) :
      (derivative (C ((a : ℚ)^(u+1)) * (Polynomial.bernoulli (u+1+1)).comp (q i))).eval 0 =
        ((u : ℚ)+1+1)*bp u a i := by
    simp only [derivative_comp, q, derivative_mul, derivative_add,
      derivative_X, derivative_C, zero_mul, mul_zero, add_zero, one_mul, derivative_bernoulli_add_one,
      eval_mul, eval_C, eval_comp, eval_add, eval_X, zero_add, eval_natCast, eval_one,
      bp, div_eq_mul_inv, Nat.cast_succ, pow_succ]
    field_simp
  unfold P at d
  rw [map_sub, derivative_sum, eval_sub, eval_finsetSum, derivative_bernoulli_add_one,
    eval_mul, eval_add, eval_natCast, eval_one, bernoulli_eval_zero] at d
  simp only [term, ← Finset.mul_sum, Nat.cast_succ] at d
  exact mul_left_cancel₀ (by have : (0 : ℚ) ≤ u := Nat.cast_nonneg _; linarith : (u : ℚ)+1+1 ≠ 0) (sub_eq_zero.mp d)

theorem bp_expand (u a x : ℕ) (ha : 0 < a) :
    bp u a x = (∑ k ∈ range (u+1), ((u+1).choose k : ℚ)*bernoulli k*
      ((a : ℚ)^k/a)*(x : ℚ)^(u+1-k)) + (a : ℚ)^u*bernoulli (u+1) := by
  have e : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  unfold bp
  rw [Polynomial.bernoulli, Polynomial.eval_finsetSum, sum_range_succ, mul_add, mul_sum]
  congr 1
  · refine sum_congr rfl fun k hk => ?_
    rw [Polynomial.eval_monomial, div_pow]
    have w : (a : ℚ)^(u+1) = (a : ℚ)^k*a^(u+1-k) := by
      rw [← pow_add, Nat.add_sub_of_le (mem_range.mp hk).le]
    field_simp
    linear_combination (norm := ring) ((↑((u+1).choose k) : ℚ)*bernoulli k*(x : ℚ)^(u+1-k)) * w
  · simp

def claim_1 : Prop := ∀ (a : ℕ) (bs : List ℕ) (p u : ℕ) (m : ℕ → ℕ),
  coins a bs → ap a bs p m →
  gaps a bs p (fun n => (n : ℚ)^u) =
    (∑ k ∈ range (u+1), ((u+1).choose k : ℚ)*bernoulli k*((a : ℚ)^k/a)*
      ∑ i ∈ range a, (m i : ℚ)^(u+1-k))/(u+1) +
    bernoulli (u+1)/(u+1)*((a : ℚ)^(u+1)-1)

theorem prove_claim_1 : claim_1 := by
  intro a bs p u m hc h
  have eu : (u : ℚ)+1 ≠ 0 := by have : (0 : ℚ) ≤ u := Nat.cast_nonneg _; linarith
  rw [boundary hc.1 h _ (fun n => bp u a n / (u+1)) (by
    intro n; rw [← sub_div, Nat.cast_add, bp_step u a hc.1]; field_simp)]
  rw [← sum_div, ← sum_div, bp_sum u a hc.1, bval]
  simp_rw [fun x => bp_expand u a x hc.1]
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_comm]
  simp only [← mul_sum, pow_succ]
  ring

theorem geomLin (n : ℕ) (z : ℂ) (hz : z ≠ 1) :
    (∑ i ∈ range n, z^i) = (z^n-1)/(z-1) ∧
    (∑ i ∈ range n, (i : ℂ)*z^i) = n*z^n/(z-1) - z*(z^n-1)/(z-1)^2 := by
  have e := sub_ne_zero.mpr hz
  induction n with
  | zero => simp
  | succ n ih =>
    constructor
    · rw [sum_range_succ, ih.1, pow_succ]; field_simp; ring
    · rw [sum_range_succ, ih.2, pow_succ]; push_cast; field_simp; ring

theorem geomSq (n : ℕ) (z : ℂ) (hz : z ≠ 1) :
    (∑ i ∈ range n, (i : ℂ)^2*z^i) = (n : ℂ)^2*z^n/(z-1) -
    2*n*z*z^n/(z-1)^2 + z*(z+1)*(z^n-1)/(z-1)^3 := by
  have e := sub_ne_zero.mpr hz
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, pow_succ]; push_cast; field_simp; ring

noncomputable def weight (a : ℕ) (bs : List ℕ) (p : ℕ) (z : ℂ) : ℂ :=
  gaps a bs p (fun n => (n : ℂ)*z^n)

theorem firstMoment {a p : ℕ} {bs : List ℕ} {m : ℕ → ℕ}
    (ha : 0 < a) (h : ap a bs p m) (z : ℂ) (hz : z^a ≠ 1) :
    weight a bs p z =
    (∑ i ∈ range a, (m i : ℂ)*z^(m i))/(z^a-1) -
    a*z^a*(∑ i ∈ range a, z^(m i))/(z^a-1)^2 + z/(z-1)^2 := by
  have h1 : z ≠ 1 := by intro e; simp [e] at hz
  have e := sub_ne_zero.mpr hz
  have e1 := sub_ne_zero.mpr h1
  unfold weight
  rw [boundary ha h _ (fun n => (n : ℂ)*z^n/(z^a-1) - a*z^a*z^n/(z^a-1)^2) (by
    intro n; rw [pow_add]; push_cast; field_simp; ring)]
  simp only [sum_sub_distrib, ← sum_div, ← mul_sum]
  rw [(geomLin a z h1).1, (geomLin a z h1).2]
  field_simp
  ring

def claim_5 : Prop := ∀ (a : ℕ) (bs : List ℕ) (p : ℕ) (m : ℕ → ℕ) (z : ℂ),
  coins a bs → ap a bs p m → z^a ≠ 1 →
  weight a bs p z =
    (∑ i ∈ range a, (m i : ℂ)*z^(m i))/(z^a-1) -
    a*z^a*(∑ i ∈ range a, z^(m i))/(z^a-1)^2 + z/(z-1)^2

theorem prove_claim_5 : claim_5 := by
  intro a bs p m z hc h hz
  exact firstMoment hc.1 h z hz

def claim_7 : Prop := ∀ (a : ℕ) (bs : List ℕ) (p : ℕ) (m : ℕ → ℕ) (z : ℂ),
  coins a bs → ap a bs p m → z ≠ 0 → z ≠ 1 → z^a = 1 →
  weight a bs p z = (∑ i ∈ range a, (m i : ℂ)^2*z^i)/(2*a) -
    (∑ i ∈ range a, (m i : ℂ)*z^i)/2 + z/(z-1)^2

theorem prove_claim_7 : claim_7 := by
  intro a bs p m z hc h _ hz he
  have e := sub_ne_zero.mpr hz
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast hc.1.ne'
  have powm (i) (hi : i ∈ range a) : z^(m i) = z^i := by
    have t := Nat.mod_add_div (m i) a
    rw [h.1 i (mem_range.mp hi)] at t
    calc
      _ = z^(i+a*(m i/a)) := congrArg (z^·) t.symm
      _ = _ := by rw [pow_add, pow_mul, he, one_pow, mul_one]
  unfold weight
  rw [boundary hc.1 h _ (fun n => (n : ℂ)^2*z^n/(2*a) - n*z^n/2) (by
    intro n; rw [pow_add, he]; push_cast; field_simp; ring)]
  simp only [sum_sub_distrib, ← sum_div]
  rw [sum_congr rfl (show ∀ i ∈ range a, (m i : ℂ)^2*z^(m i) = (m i : ℂ)^2*z^i from
    fun i hi => by rw [powm i hi]), sum_congr rfl (show ∀ i ∈ range a,
    (m i : ℂ)*z^(m i) = (m i : ℂ)*z^i from fun i hi => by rw [powm i hi])]
  rw [(geomLin a z hz).2, geomSq a z hz, he]
  field_simp
  ring

def claim_8 : Prop := ∀ (a : ℕ) (bs : List ℕ) (p : ℕ) (m : ℕ → ℕ),
  coins a bs → ap a bs p m → Odd a →
  weight a bs p (-1) = -1/2*(∑ i ∈ range a, (-1 : ℂ)^(m i)*m i) +
    (a : ℂ)/4*(∑ i ∈ range a, (-1 : ℂ)^(m i)) - 1/4

theorem prove_claim_8 : claim_8 := by
  intro a bs p m hc h ho
  rw [prove_claim_5 a bs p m (-1) hc h (by rw [ho.neg_one_pow]; norm_num), ho.neg_one_pow]
  simp_rw [show ∀ i, (m i : ℂ)*(-1)^(m i) = (-1 : ℂ)^(m i)*m i from fun i => mul_comm _ _]
  ring

theorem pairCut {a b i n : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hi : i < a) (hn : b*i ≡ n [MOD a]) (p : ℕ) :
    den a [b] n ≤ p ↔ n < b*(p*a+i) := by
  let s := (range (n/b+1)).filter (fun j => a ∣ n - b*j)
  have ds : den a [b] n = s.card := by
    simp [den, s]
  have mem (j) : j ∈ s ↔ b*j ≤ n ∧ j%a = i := by
    simp only [s, mem_filter, mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hb,
      mul_comm j b]
    refine and_congr_right fun le => ?_
    rw [← Nat.modEq_iff_dvd' le]
    constructor
    · intro w
      have u := Nat.ModEq.cancel_left_of_coprime hc (w.trans hn.symm)
      exact (show j%a = i%a from u).trans (Nat.mod_eq_of_lt hi)
    · intro w
      have u : j ≡ i [MOD a] := w.trans (Nat.mod_eq_of_lt hi).symm
      exact (u.mul_left b).trans hn
  have dec (j) (hj : j ∈ s) : i + a*(j/a) = j := by
    simpa only [(mem j).mp hj |>.2] using Nat.mod_add_div j a
  rw [ds]
  constructor
  · intro le
    by_contra! e
    have k : (range (p+1)).card ≤ s.card := by
      refine card_le_card_of_injOn (fun t => i+a*t) ?_ ?_
      · intro t ht
        have ht' := Nat.le_of_lt_succ (mem_range.mp ht)
        apply (mem _).mpr
        refine ⟨le_trans (Nat.mul_le_mul_left b ?_) e, ?_⟩
        · rw [mul_comm p a, add_comm (a*p)]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left a ht') i
        · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
      · intro x _ y _ eq
        exact Nat.eq_of_mul_eq_mul_left ha (Nat.add_left_cancel eq)
    rw [card_range] at k
    omega
  · intro lt
    rw [← card_range p]
    refine card_le_card_of_injOn (fun j => j/a) ?_ ?_
    · intro j hj
      apply mem_range.mpr
      have u := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt ((mem j).mp hj).1 lt)
      rw [mul_comm p a, add_comm (a*p), ← dec j hj] at u
      exact (Nat.mul_lt_mul_left ha).mp (Nat.lt_of_add_lt_add_left u)
    · intro x hx y hy eq
      exact (dec x hx).symm.trans ((congrArg (fun t => i+a*t) eq).trans (dec y hy))

def claim_9 : Prop := ∀ (a b p : ℕ), 0 < a → 0 < b → a.Coprime b →
  ∃ m : ℕ → ℕ, ap a [b] p m ∧
    (range a).image m = (range a).image (fun i => b*(p*a+i))

theorem pairData {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (p : ℕ) :
    ∃ m : ℕ → ℕ, ap a [b] p m ∧ ∀ i < a, m (b*i%a) = b*(p*a+i) := by
  let u : Fin a → Fin a := fun i => ⟨b*i.val%a, Nat.mod_lt _ ha⟩
  have inj : Function.Injective u := by
    intro i j e
    have w : b*i.val ≡ b*j.val [MOD a] := congrArg Fin.val e
    exact Fin.ext ((w.cancel_left_of_coprime hc).eq_of_lt_of_lt i.isLt j.isLt)
  have sur := Finite.surjective_of_injective inj
  choose v hv using sur
  let k : ℕ → ℕ := fun n => (v ⟨n%a,Nat.mod_lt _ ha⟩).val
  have hk (n) : b*k n ≡ n [MOD a] := congrArg Fin.val (hv ⟨n%a,Nat.mod_lt _ ha⟩)
  have lt (n) : k n < a := (v ⟨n%a,Nat.mod_lt _ ha⟩).isLt
  let m := fun n => b*(p*a+k n)
  have key (i) (hi : i < a) : m (b*i%a) = b*(p*a+i) := by
    have w := (hk (b*i%a)).trans (Nat.mod_modEq (b*i) a)
    unfold m
    rw [(w.cancel_left_of_coprime hc).eq_of_lt_of_lt (lt _) hi]
  refine ⟨m, ⟨?_, ?_⟩, key⟩
  · intro i hi
    unfold m
    rw [mul_add, ← mul_assoc, mul_comm (b*p) a, Nat.mul_add_mod, show b*k i%a = i%a from hk i, Nat.mod_eq_of_lt hi]
  · intro n
    have w := (hk (n%a)).trans (Nat.mod_modEq n a)
    exact pairCut ha hb hc (lt _) w p

theorem pairSur {a b : ℕ} (ha : 0 < a) (hc : a.Coprime b) (j : ℕ) (hj : j < a) :
    ∃ i < a, b*i%a = j := by
  let u : Fin a → Fin a := fun i => ⟨b*i.val%a, Nat.mod_lt _ ha⟩
  have inj : Function.Injective u := by
    intro i k e
    have w : b*i.val ≡ b*k.val [MOD a] := congrArg Fin.val e
    exact Fin.ext ((w.cancel_left_of_coprime hc).eq_of_lt_of_lt i.isLt k.isLt)
  obtain ⟨i,e⟩ := Finite.surjective_of_injective inj ⟨j,hj⟩
  exact ⟨i.val,i.isLt,congrArg Fin.val e⟩

theorem prove_claim_9 : claim_9 := by
  intro a b p ha hb hc
  obtain ⟨m,h,key⟩ := pairData ha hb hc p
  refine ⟨m,h,?_⟩
  ext x
  simp only [mem_image, mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨i,hi,rfl⟩ := pairSur ha hc j hj
    exact ⟨i,hi,(key i hi).symm⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨_,Nat.mod_lt _ ha,key i hi⟩

theorem pairSum {K : Type} [AddCommMonoid K] {a b p : ℕ} {m : ℕ → ℕ}
    (ha : 0 < a) (hc : a.Coprime b) (key : ∀ i < a, m (b*i%a) = b*(p*a+i)) (f : ℕ → K) :
    (∑ i ∈ range a, f (m i)) = ∑ i ∈ range a, f (b*(p*a+i)) := by
  symm
  refine sum_bij (fun i _ => b*i%a) (fun i _ => mem_range.mpr (Nat.mod_lt _ ha)) ?_ ?_ ?_
  · intro i hi j hj e
    exact (Nat.ModEq.cancel_left_of_coprime hc e).eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  · intro j hj
    obtain ⟨i,hi,e⟩ := pairSur ha hc j (mem_range.mp hj)
    exact ⟨i,mem_range.mpr hi,e⟩
  · intro i hi
    rw [key i (mem_range.mp hi)]

def claim_3 : Prop := ∀ (a b p : ℕ), 0 < a → 0 < b → a.Coprime b →
  topGap a [b] p (((p : ℤ)+1)*a*b-a-b) ∧
  gaps a [b] p (fun _ => (1 : ℚ)) = ((2*(p : ℚ)+1)*a*b-a-b+1)/2 ∧
  gaps a [b] p (fun n => (n : ℚ)) =
    (2*(3*(p : ℚ)^2+3*p+1)*a^2*b^2-3*(2*p+1)*a*b*(a+b)+a^2+b^2+3*a*b-1)/12

set_option maxHeartbeats 900000 in
theorem prove_claim_3 : claim_3 := by
  intro a b p ha hb hc
  obtain ⟨m,h,key⟩ := pairData ha hb hc p
  have e : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  constructor
  · have ht := topFromAp ha h (Nat.mod_lt (b*(a-1)) ha) (by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := pairSur ha hc j hj
      rw [key i hi, key (a-1) (by omega)]
      exact Nat.mul_le_mul_left _ (by omega))
    rw [key (a-1) (by omega)] at ht
    convert ht using 1
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub ha]
    push_cast
    ring
  · obtain ⟨l,r⟩ := smallSums ha h
    rw [pairSum ha hc key (fun t => (t : ℚ))] at l r
    rw [pairSum ha hc key (fun t => (t : ℚ)^2)] at r
    constructor
    · rw [l]
      push_cast
      simp only [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, linSum]
      field_simp
      ring
    · rw [r]
      push_cast
      simp only [mul_pow, add_sq, ← mul_sum, sum_add_distrib, sum_const, card_range,
        nsmul_eq_mul, linSum, sqSum]
      field_simp
      ring

theorem pairMoment {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (p : ℕ) (z : ℂ) (hz : z^a ≠ 1) :
    weight a [b] p z =
    (∑ i ∈ range a, (↑(b*(p*a+i) : ℕ) : ℂ)*z^(b*(p*a+i)))/(z^a-1) -
    a*z^a*(∑ i ∈ range a, z^(b*(p*a+i)))/(z^a-1)^2 + z/(z-1)^2 := by
  obtain ⟨m,h,key⟩ := pairData ha hb hc p
  rw [firstMoment ha h z hz, pairSum ha hc key (fun t => (t : ℂ)*z^t),
    pairSum ha hc key (fun t => z^t)]

def claim_6 : Prop := ∀ (a b p : ℕ) (z : ℂ), 0 < a → 0 < b → a.Coprime b →
  z^a ≠ 1 → z^b ≠ 1 →
  weight a [b] p z = z/(z-1)^2 +
    a*b*z^(p*a*b)*(((p : ℂ)+1)*z^(a*b)-p)/((z^a-1)*(z^b-1)) -
    z^(p*a*b)*(z^(a*b)-1)*(((a : ℂ)+b)*z^(a+b)-a*z^a-b*z^b)/((z^a-1)^2*(z^b-1)^2)

set_option maxHeartbeats 1500000 in
theorem prove_claim_6 : claim_6 := by
  intro a b p z ha hb hc hza hzb
  have e := sub_ne_zero.mpr hza
  have d := sub_ne_zero.mpr hzb
  have e1 := sub_ne_zero.mpr (show z ≠ 1 by intro eq; simp [eq] at hza)
  have ex (i : ℕ) : z^(b*(p*a+i)) = z^(p*a*b)*(z^b)^i := by
    rw [mul_add, mul_comm b (p*a), pow_add, pow_mul z b]
  rw [pairMoment ha hb hc p z hza]
  simp_rw [ex]
  push_cast
  simp only [mul_add, add_mul, sum_add_distrib, ← mul_assoc, ← mul_sum]
  have t (i : ℕ) : (b : ℂ)*i*z^(p*a*b)*(z^b)^i = b*z^(p*a*b)*(i*(z^b)^i) := by ring
  simp_rw [t]
  rw [← mul_sum, (geomLin a (z^b) hzb).1, (geomLin a (z^b) hzb).2, ← pow_mul,
    mul_comm b a, pow_add z a b]
  field_simp
  ring

def claim_10 : Prop := ∀ (a b p : ℕ) (z : ℂ), 0 < a → 0 < b → a.Coprime b →
  z ≠ 1 → z^b = 1 →
  weight a [b] p z = a*b*((2*(p : ℂ)+1)*a-1)/(2*(z^a-1)) -
    (a : ℂ)^2*z^a/(z^a-1)^2 + z/(z-1)^2

theorem prove_claim_10 : claim_10 := by
  intro a b p z ha hb hc hz he
  have hza : z^a ≠ 1 := by
    intro ea
    have w : z^(a.gcd b) = 1 := pow_gcd_eq_one.mpr ⟨ea,he⟩
    rw [hc.gcd_eq_one, pow_one] at w
    exact hz w
  have e := sub_ne_zero.mpr hza
  have e1 := sub_ne_zero.mpr hz
  rw [pairMoment ha hb hc p z hza]
  simp only [pow_mul z b, he, one_pow, mul_one, Nat.cast_mul, Nat.cast_add,
    ← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, linSum]
  field_simp
  ring

open Polynomial in
noncomputable def ep : ℕ → ℂ[X]
  | 0 => 1
  | n+1 => X * (C ((n : ℂ)+1) * ep n - (X - C 1) * derivative (ep n))

open Polynomial in
theorem ep_deg (n : ℕ) : (ep n).natDegree ≤ n := by
  induction n with
  | zero => simp [ep]
  | succ n ih =>
    cases n with
    | zero => simp [ep]
    | succ n =>
      rw [ep]
      refine natDegree_mul_le.trans ?_
      rw [natDegree_X, add_comm]
      apply Nat.add_le_add_right
      refine (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans ih) ?_)
      refine natDegree_mul_le.trans ?_
      rw [natDegree_X_sub_C]
      have := natDegree_derivative_le (ep (n+1))
      omega

def theta (z : ℂ) (f : ℂ → ℂ) (v : ℂ) : Prop := ∃ d, HasDerivAt f d z ∧ z*d = v

theorem thSum {z : ℂ} {f : ℕ → ℂ → ℂ} {v : ℕ → ℂ} (s : Finset ℕ)
    (h : ∀ i, theta z (f i) (v i)) :
    theta z (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, v i) := by
  unfold theta at h
  choose d hd he using h
  refine ⟨_, HasDerivAt.fun_sum (u := s) (fun i _ => hd i), ?_⟩
  simp only [mul_sum, he]

theorem thPow (n u : ℕ) (z : ℂ) :
    theta z (fun x => (n : ℂ)^u*x^n) ((n : ℂ)^(u+1)*z^n) := by
  refine ⟨_, (hasDerivAt_pow n z).const_mul ((n : ℂ)^u), ?_⟩
  cases n with
  | zero => simp [pow_succ]
  | succ n => rw [Nat.add_sub_cancel, pow_succ z]; ring

noncomputable def kernelE (a n : ℕ) (z : ℂ) : ℂ :=
  (-(a : ℂ))^n * ((ep n).eval (z^a) / (z^a-1)^(n+1))

open Polynomial in
theorem thKernel (a n : ℕ) (z : ℂ) (hz : z^a ≠ 1) :
    theta z (kernelE a n) (kernelE a (n+1) z) := by
  have h := sub_ne_zero.mpr hz
  have der := ((ep n).hasDerivAt (z^a)).fun_div
    (((hasDerivAt_id' (z^a)).sub_const 1).fun_pow (n+1)) (pow_ne_zero _ h)
  refine ⟨_, ((der.comp z (hasDerivAt_pow a z)).const_mul ((-(a : ℂ))^n)), ?_⟩
  have wa : z * ((a : ℂ) * z^(a-1)) = a*z^a := by
    cases a with
    | zero => simp
    | succ a => rw [Nat.add_sub_cancel, pow_succ]; ring
  rw [show ∀ x y : ℂ, z*(x*(y*((a : ℂ)*z^(a-1)))) = x*y*(a*z^a)
    from fun x y => by rw [← wa]; ring]
  simp only [kernelE, ep, eval_mul, eval_X, eval_sub, eval_C, Nat.add_sub_cancel, Nat.cast_add,
    Nat.cast_one, pow_succ]
  field_simp
  ring

theorem pascalSum (u : ℕ) (f : ℕ → ℂ) :
    (∑ k ∈ range (u+1+1), (((u+1).choose k) : ℂ)*f k) =
    ∑ k ∈ range (u+1), (u.choose k : ℂ)*(f (k+1)+f k) := by
  simp only [mul_add, sum_add_distrib]
  rw [sum_range_succ' _ (u+1), sum_range_succ _ u,
    sum_range_succ (fun k => (u.choose k : ℂ)*f (k+1)) u,
    sum_range_succ' (fun k => (u.choose k : ℂ)*f k) u]
  simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, sum_add_distrib, Nat.choose_self,
    Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self u),
    Nat.cast_zero, zero_mul]
  ring

noncomputable def convE (u : ℕ) (f g : ℕ → ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ range (u+1), (u.choose k : ℂ)*(f k z * g (u-k) z)

theorem thConv (u : ℕ) (f g : ℕ → ℂ → ℂ) (z : ℂ)
    (hf : ∀ k, theta z (f k) (f (k+1) z)) (hg : ∀ k, theta z (g k) (g (k+1) z)) :
    theta z (convE u f g) (convE (u+1) f g z) := by
  unfold convE
  rw [pascalSum (u) (fun k => f k z * g (u+1-k) z)]
  have e : (∑ k ∈ range (u+1), (u.choose k : ℂ)*
      (f (k+1) z * g (u+1-(k+1)) z + f k z * g (u+1-k) z)) =
      ∑ k ∈ range (u+1), (u.choose k : ℂ)*
        (f (k+1) z * g (u-k) z + f k z * g (u-k+1) z) := by
    apply sum_congr rfl
    intro k hk
    have := mem_range.mp hk
    rw [Nat.add_sub_add_right, show u+1-k = u-k+1 by omega]
  rw [e]
  apply thSum
  intro k
  obtain ⟨d,hd,ed⟩ := hf k
  obtain ⟨c,hc,ec⟩ := hg (u-k)
  refine ⟨_,(hd.fun_mul hc).const_mul (u.choose k : ℂ),?_⟩
  rw [← ed, ← ec]
  ring

noncomputable def moments (a : ℕ) (m : ℕ → ℕ) (u : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ range a, (m i : ℂ)^u * z^(m i)

noncomputable def powers (a : ℕ) (bs : List ℕ) (p u : ℕ) (z : ℂ) : ℂ :=
  gaps a bs p (fun n => (n : ℂ)^u * z^n)

theorem thPowers {a p : ℕ} {bs : List ℕ} {m : ℕ → ℕ}
    (ha : 0 < a) (h : ap a bs p m) (u : ℕ) (z : ℂ) :
    theta z (powers a bs p u) (powers a bs p (u+1) z) := by
  unfold powers
  simp_rw [grouped ha h]
  apply thSum
  intro i
  apply thSum
  intro j
  exact thPow _ _ _

theorem eFormula {a p : ℕ} {bs : List ℕ} {m : ℕ → ℕ}
    (ha : 0 < a) (h : ap a bs p m) (u : ℕ) (z : ℂ) (hz : z^a ≠ 1) :
    powers a bs p u z = convE u (kernelE a) (moments a m) z - kernelE 1 u z := by
  have hz1 : z ≠ 1 := by intro e; simp [e] at hz
  induction u generalizing z with
  | zero =>
    have e := sub_ne_zero.mpr hz
    have e1 := sub_ne_zero.mpr hz1
    unfold powers
    rw [boundary ha h _ (fun n => z^n/(z^a-1)) (by
      intro n; rw [pow_add, pow_zero]; field_simp)]
    rw [← sum_div, ← sum_div, (geomLin a z hz1).1]
    simp [convE, kernelE, moments, ep]
    field_simp
  | succ u ih =>
    have hn : z^1 ≠ 1 := by simpa using hz1
    have hm (k) : theta z (moments a m k) (moments a m (k+1) z) :=
      thSum (f := fun i x => (m i : ℂ)^k*x^(m i)) (range a) (fun i => thPow (m i) k z)
    obtain ⟨d,hd,ed⟩ := thConv u _ _ z (fun k => thKernel a k z hz) hm
    obtain ⟨c,hc,ec⟩ := thKernel 1 u z hn
    obtain ⟨t,ht,et⟩ := thPowers ha h u z
    have w : HasDerivAt (powers a bs p u) (d-c) z := by
      apply (hd.fun_sub hc).congr_of_eventuallyEq
      exact ((hasDerivAt_pow a z).continuousAt.eventually_ne hz).mono fun x hx =>
        ih x hx (by intro e; simp [e] at hx)
    rw [← et, ht.unique w, mul_sub, ed, ec]

noncomputable def eulerNo (n k : ℕ) : ℂ := (ep n).coeff (n-k)

def claim_4 : Prop := ∀ (a : ℕ) (bs : List ℕ) (p u : ℕ) (m : ℕ → ℕ) (z : ℂ),
  coins a bs → ap a bs p m → z^a ≠ 1 →
  powers a bs p u z =
    (∑ n ∈ range (u+1), (-(a : ℂ))^n/(z^a-1)^(n+1)*(u.choose n : ℂ)*
      (∑ j ∈ range (n+1), eulerNo n (n-j)*z^(j*a))*
      ∑ i ∈ range a, (m i : ℂ)^(u-n)*z^(m i)) +
    (-1 : ℂ)^(u+1)/(z-1)^(u+1)*(∑ j ∈ range (u+1), eulerNo u (u-j)*z^j)

theorem prove_claim_4 : claim_4 := by
  intro a bs p u m z hc h hz
  have ev (n b : ℕ) : (ep n).eval (z^b) =
      ∑ j ∈ range (n+1), eulerNo n (n-j)*z^(j*b) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (ep_deg n))]
    refine sum_congr rfl fun j hj => ?_
    rw [eulerNo, Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hj)), ← pow_mul, mul_comm b j]
  rw [eFormula hc.1 h u z hz, sub_eq_add_neg]
  congr 1
  · unfold convE
    refine sum_congr rfl fun n hn => ?_
    rw [kernelE, ev n a, moments]
    ring
  · rw [kernelE, ev u 1]
    simp only [Nat.cast_one, mul_one, pow_succ]
    ring

def claim_11 : Prop := ∀ (a : ℕ) (bs : List ℕ) (p : ℕ) (m : ℕ → ℕ),
  coins a bs → ap a bs p m →
  gaps a bs p (fun n => (n : ℚ)^6) =
    (∑ i ∈ Ico 1 a, (m i : ℚ)^7)/(7*a) - (∑ i ∈ Ico 1 a, (m i : ℚ)^6)/2 +
    (a : ℚ)/2*(∑ i ∈ Ico 1 a, (m i : ℚ)^5) - (a : ℚ)^3/6*(∑ i ∈ Ico 1 a, (m i : ℚ)^3) +
    (a : ℚ)^5/42*(∑ i ∈ Ico 1 a, (m i : ℚ))

theorem refute_claim_11 : ¬ claim_11 := by
  intro w
  obtain ⟨m,h,key⟩ := pairData (a := 2) (b := 3) (by decide) (by decide) (by decide) 1
  have e0 : m 0 = 6 := key 0 (by decide)
  have e1 : m 1 = 9 := key 1 (by decide)
  have hc : coins 2 [3] := by simp [coins]
  have e := w 2 [3] 1 m hc h
  rw [grouped hc.1 h, show Ico 1 2 = {1} by decide] at e
  norm_num [sum_range_succ, e0, e1] at e

noncomputable def fifthValue (p z : ℂ) : ℂ :=
  ((245*p^2-35*p) + (245*p^2+259*p+68)*z + (245*p^2+63*p+4)*z^2 +
    (245*p^2+357*p+130)*z^3 + (245*p^2+161*p+26)*z^4)/2

set_option maxHeartbeats 1200000 in
theorem atFifth (p : ℕ) {z : ℂ} (hz : IsPrimitiveRoot z 5) :
    weight 7 [5] p z = fifthValue p z := by
  have h5 := hz.pow_eq_one
  have h1 := hz.ne_one (by decide)
  have e := sub_ne_zero.mpr h1
  have d := sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt (l := 2) (by decide) (by decide))
  have geom : 1+z+z^2+z^3+z^4 = 0 := by
    simpa [sum_range_succ] using hz.geom_sum_eq_zero (by decide)
  rw [prove_claim_10 7 5 p z (by decide) (by decide) (by decide) h1 h5,
    show z^7 = z^2 by rw [show 7 = 5+2 by decide, pow_add, h5, one_mul]]
  push_cast
  have t : z/(z-1)^2 = z*(z+1)^2/(z^2-1)^2 := by field_simp; ring
  rw [t, fifthValue]
  field_simp
  linear_combination
    (192+48*z-130*z^2-26*z^3 + p*(455+259*z-357*z^2-161*z^3) +
      (p : ℂ)^2*(245+245*z-245*z^2-245*z^3)) * h5 - 18 * geom

def claim_12 : Prop := ∀ z : ℂ, IsPrimitiveRoot z 5 →
  weight 7 [5] 0 z = 34*z+2*z^2+65*z^3+13*z^4

theorem prove_claim_12 : claim_12 := by
  intro z hz
  rw [atFifth 0 hz, fifthValue]
  push_cast
  ring

def claim_13 : Prop := ∀ z : ℂ, IsPrimitiveRoot z 5 →
  weight 7 [5] 1 z = 286*z+156*z^2+366*z^3+216*z^4+105

theorem prove_claim_13 : claim_13 := by
  intro z hz
  rw [atFifth 1 hz, fifthValue]
  push_cast
  ring

def claim_14 : Prop := ∀ z : ℂ, IsPrimitiveRoot z 5 →
  weight 7 [5] 2 z = 784*z+555*z^2+912*z^3+664*z^4+455

theorem refute_claim_14 : ¬ claim_14 := by
  intro h
  obtain ⟨z,hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z 5 := ⟨_,Complex.isPrimitiveRoot_exp 5 (by decide)⟩
  have eq := h z hz
  rw [atFifth 2 hz, fifthValue] at eq
  apply hz.ne_zero (by decide)
  push_cast at eq
  linear_combination -eq

def claim_15 : Prop := ∀ z : ℂ, IsPrimitiveRoot z 5 →
  weight 7 [5] 3 z = 1525*z+1199*z^2+1703*z^3+1357*z^4+1050

theorem prove_claim_15 : claim_15 := by
  intro z hz
  rw [atFifth 3 hz, fifthValue]
  push_cast
  ring

def claim_16 : Prop := ∀ z : ℂ, IsPrimitiveRoot z 5 →
  weight 7 [5] 4 z = 2512*z+2088*z^2+2739*z^3+2295*z^4+1890

theorem prove_claim_16 : claim_16 := by
  intro z hz
  rw [atFifth 4 hz, fifthValue]
  push_cast
  ring

def claim_17 : Prop := ∀ z : ℂ, IsPrimitiveRoot z 5 →
  weight 7 [5] 5 z = 3744*z+3222*z^2+4020*z^3+3478*z^4+2975

theorem prove_claim_17 : claim_17 := by
  intro z hz
  rw [atFifth 5 hz, fifthValue]
  push_cast
  ring

theorem monotoneDen (a : ℕ) (bs : List ℕ) (n : ℕ) :
    den a bs n ≤ den a bs (n+a) := by
  induction bs generalizing n with
  | nil =>
    simp only [den]
    split
    · next e => rw [ite_eq_left (dvd_add e (dvd_refl a))]
    · exact Nat.zero_le _
  | cons b bs ih =>
    simp only [den]
    refine le_trans ?_ (sum_le_sum_of_subset (s := range (n/b+1))
      (range_mono (Nat.add_le_add_right (Nat.div_le_div_right (Nat.le_add_right n a)) 1)))
    apply sum_le_sum
    intro i hi
    have le : b*i ≤ n := by
      by_cases hb : b = 0
      · simp [hb]
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le (by omega : 0 < b)).mp (Nat.le_of_lt_succ (mem_range.mp hi))
    rw [show n+a-b*i = n-b*i+a by omega]
    exact ih _

theorem apCheck {a p : ℕ} {bs : List ℕ} (ha : 0 < a) (m : ℕ → ℕ)
    (cert : ∀ i < a, m i % a = i ∧ p < den a bs (m i) ∧
      (a ≤ m i → den a bs (m i-a) ≤ p)) :
    ap a bs p m := by
  have mon (n k : ℕ) : den a bs n ≤ den a bs (n+a*k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← add_assoc]; exact ih.trans (monotoneDen _ _ _)
  have chain (n t : ℕ) (w : n ≡ t [MOD a]) (le : n ≤ t) :
      den a bs n ≤ den a bs t := by
    obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' le).mp w
    convert mon n k using 2
    omega
  refine ⟨fun i hi => (cert i hi).1, fun n => ?_⟩
  obtain ⟨e,u,v⟩ := cert (n%a) (Nat.mod_lt _ ha)
  constructor
  · intro h
    by_contra! he
    exact (not_le_of_gt u) ((chain _ _ e he).trans h)
  · intro lt
    have w : n ≡ m (n%a) [MOD a] := e.symm
    have bd := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) ((Nat.modEq_iff_dvd' lt.le).mp w)
    apply le_trans _ (v (by omega))
    apply chain _ _ _ (by omega)
    change n%a = (m (n%a)-a)%a
    have x := Nat.add_mod_right (m (n%a)-a) a
    rw [Nat.sub_add_cancel (by omega), e] at x
    exact x

def mFive (i : ℕ) : ℕ := [50,51,47,53,49][i]?.getD 0
def mFourteen (i : ℕ) : ℕ := [0,29,58,17,46,75,20,49,78,23,52,81,26,55][i]?.getD 0

set_option maxRecDepth 4000 in
theorem apFive : ap 5 [7,11] 4 mFive := by
  apply apCheck (by decide)
  intro i hi
  have mem : i ∈ range 5 := mem_range.mpr hi
  fin_cases mem <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem apFourteen : ap 14 [17,20,23,26,29] 0 mFourteen := by
  apply apCheck (by decide)
  intro i hi
  have mem : i ∈ range 14 := mem_range.mpr hi
  fin_cases mem <;> decide +kernel

def claim_18 : Prop :=
  (List.range 100).map (fun i => den 5 [7,11] (i+1)) =
    [0,0,0,0,1,0,1,0,0,1,1,1,0,1,1,1,1,1,1,1,
     2,2,1,1,2,2,2,2,2,2,2,3,3,2,3,3,3,3,3,4,
     3,4,4,4,4,4,5,4,5,5,5,5,5,6,6,6,6,6,6,7,
     7,7,7,7,8,8,8,8,8,9,9,9,9,9,10,10,11,10,10,11,
     11,12,11,12,12,12,13,13,13,13,14,14,14,14,15,15,15,16,16,16]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem prove_claim_18 : claim_18 := by
  unfold claim_18
  decide +kernel

def claim_19 : Prop := ap 5 [7,11] 4 mFive ∧ topGap 5 [7,11] 4 48 ∧
  gaps 5 [7,11] 4 (fun _ => (1 : ℚ)) = 48 ∧ gaps 5 [7,11] 4 (fun n => (n : ℚ)) = 1129

theorem prove_claim_19 : claim_19 := by
  refine ⟨apFive, ?_, ?_⟩
  · have t := topFromAp (by decide) apFive (r := 3) (by decide) (by
      intro i hi
      have mem : i ∈ range 5 := mem_range.mpr hi
      fin_cases mem <;> decide)
    exact t
  · obtain ⟨e,f⟩ := smallSums (by decide) apFive
    rw [e,f]
    norm_num [sum_range_succ,mFive]

def claim_20 : Prop := gaps 5 [7,11] 4 (fun n => (n : ℚ)^6) = 79330369495

set_option maxHeartbeats 1500000 in
theorem prove_claim_20 : claim_20 := by
  unfold claim_20
  rw [grouped (by decide) apFive]
  norm_num [mFive, sum_range_succ]

def missing14 : List ℕ := [1,2,3,4,5,6,7,8,9,10,11,12,13,15,16,18,19,21,22,24,25,27,
  30,32,33,35,36,38,39,41,44,47,50,53,61,64,67]

theorem grouped14 (f : ℕ → ℂ) :
    gaps 14 [17,20,23,26,29] 0 f = (missing14.map f).sum := by
  rw [grouped (by decide) apFourteen]
  norm_num [mFourteen, missing14, sum_range_succ]
  ac_rfl

def claim_21 : Prop := ∀ (u : ℕ) (z : ℂ), z ≠ 1 →
  powers 14 [17,20,23,26,29] 0 u z = (missing14.map (fun (n : ℕ) => (n : ℂ)^u*z^n)).sum

theorem prove_claim_21 : claim_21 := by
  intro u z _
  exact grouped14 (fun n => (n : ℂ)^u*z^n)

def claim_22 : Prop := ∀ x : ℝ, 0 < x → x^3 = 2 →
  powers 14 [17,20,23,26,29] 0 2 x = 21528522+31320173525*(x : ℂ)+659369214*(x : ℂ)^2

set_option maxHeartbeats 3000000 in
theorem prove_claim_22 : claim_22 := by
  intro x _ hx
  have e : (x : ℂ)^3 = 2 := by exact_mod_cast hx
  have w (k : ℕ) : (k : ℂ)^2 * (x : ℂ)^k =
      (k : ℂ)^2 * ((x : ℂ)^(k%3) * 2^(k/3)) := by
    conv => lhs; rhs; arg 2; rw [← Nat.mod_add_div k 3]
    rw [pow_add, pow_mul, e]
  rw [powers, grouped14]
  simp_rw [w]
  norm_num [missing14]
  ring

def claim_23 : Prop := powers 14 [17,20,23,26,29] 0 3 7 =
  126153136547718860397749189364814847897329040723302499959511892

set_option maxHeartbeats 1500000 in
theorem prove_claim_23 : claim_23 := by
  rw [claim_23, powers, grouped14]
  norm_num [missing14]

def claim_24 : Prop := powers 14 [17,20,23,26,29] 0 4 (-1/2) =
  -252455039549405466513/147573952589676412928

set_option maxHeartbeats 1500000 in
theorem prove_claim_24 : claim_24 := by
  rw [claim_24, powers, grouped14]
  norm_num [missing14]

def gauss : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | n+1 => (4*(gauss n).1-3*(gauss n).2, 3*(gauss n).1+4*(gauss n).2)

theorem gaussPow (n : ℕ) :
    (4+3*Complex.I)^n = ((gauss n).1 : ℂ) + ((gauss n).2 : ℂ)*Complex.I := by
  induction n with
  | zero => simp [gauss]
  | succ n ih =>
    rw [pow_succ, ih, gauss]
    dsimp only
    push_cast
    linear_combination 3*((gauss n).2 : ℂ)*Complex.I_sq

def claim_25 : Prop := powers 14 [17,20,23,26,29] 0 5 (4+3*Complex.I) =
  58604955584641578954030966530484875253297329000101560480 -
  69984733631939902694215153740002368436325991046609895240*Complex.I

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem prove_claim_25 : claim_25 := by
  have h (n : ℕ) : (n : ℂ)^5*(4+3*Complex.I)^n =
      (↑((n : ℤ)^5*(gauss n).1) : ℂ) + (↑((n : ℤ)^5*(gauss n).2) : ℂ)*Complex.I := by
    rw [gaussPow]; push_cast; ring
  have l (s : List ℕ) :
      (s.map (fun (n : ℕ) => (n : ℂ)^5*(4+3*Complex.I)^n)).sum =
      (↑((s.map (fun (n : ℕ) => (n : ℤ)^5*(gauss n).1)).sum) : ℂ) +
      (↑((s.map (fun (n : ℕ) => (n : ℤ)^5*(gauss n).2)).sum) : ℂ)*Complex.I := by
    induction s with
    | nil => simp
    | cons n t ih =>
      simp only [List.map_cons, List.sum_cons, ih, Int.cast_add]
      rw [h n]
      ring
  have re : (missing14.map (fun (n : ℕ) => (n : ℤ)^5*(gauss n).1)).sum =
    58604955584641578954030966530484875253297329000101560480 := by decide +kernel
  have im : (missing14.map (fun (n : ℕ) => (n : ℤ)^5*(gauss n).2)).sum =
    -69984733631939902694215153740002368436325991046609895240 := by decide +kernel
  rw [claim_25, powers, grouped14, l, re, im]
  push_cast
  ring

theorem denStep (a : ℕ) (bs : List ℕ) (n k : ℕ) : den a bs n ≤ den a bs (n+a*k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← add_assoc]; exact ih.trans (monotoneDen _ _ _)

theorem gcdTail (a : ℕ) (bs : List ℕ) : bs.foldr Nat.gcd a ∣ a := by
  induction bs with
  | nil => exact dvd_refl a
  | cons b bs ih => exact dvd_trans (Nat.gcd_dvd_right b _) ih

theorem initialRep {a : ℕ} (ha : 0 < a) (bs : List ℕ) (pos : ∀ b ∈ bs, a ≤ b)
    (n : ℕ) (hn : bs.foldr Nat.gcd a ∣ n) : ∃ t, 0 < den a bs (n+a*t) := by
  induction bs generalizing n with
  | nil =>
    refine ⟨0,?_⟩
    change a ∣ n at hn
    simp [den,hn]
  | cons b bs ih =>
    let c := bs.foldr Nat.gcd a
    have ca : c ∣ a := gcdTail a bs
    have cp := Nat.pos_of_dvd_of_pos ca ha
    have hb : 0 < b := lt_of_lt_of_le ha (pos b (by simp))
    let g := c.gcd b
    have gp : 0 < g := Nat.gcd_pos_of_pos_left b cp
    have gn : g ∣ n := by simpa [g,c,Nat.gcd_comm] using hn
    have gc : g ∣ c := Nat.gcd_dvd_left _ _
    have gb : g ∣ b := Nat.gcd_dvd_right _ _
    have hcp : 0 < c/g := Nat.div_pos (Nat.le_of_dvd cp gc) gp
    have cop : (c/g).Coprime (b/g) := Nat.coprime_div_gcd_div_gcd gp
    obtain ⟨j,_,ej⟩ := pairSur hcp cop _ (Nat.mod_lt (n/g) hcp)
    have w : b/g*j ≡ n/g [MOD c/g] := ej
    have v := w.mul_left' g
    rw [← mul_assoc, Nat.mul_div_cancel' gb, Nat.mul_div_cancel' gn, Nat.mul_div_cancel' gc] at v
    have le : b*j ≤ n+a*(b*j) := by
      have := Nat.mul_le_mul_right (b*j) ha
      omega
    have dc : c ∣ n+a*(b*j)-b*j := by
      apply (Nat.modEq_iff_dvd' le).mp
      exact v.trans (by
        change n%c = (n+a*(b*j))%c
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left ca _), add_zero,Nat.mod_mod])
    obtain ⟨t,ht⟩ := ih (fun x hx => pos x (by simp [hx])) _ dc
    refine ⟨b*j+t,?_⟩
    rw [den]
    have le' : b*j ≤ n+a*(b*j+t) := by rw [mul_add]; omega
    have hj : j ∈ range ((n+a*(b*j+t))/b+1) := by
      rw [mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hb,mul_comm]
      exact le'
    apply lt_of_lt_of_le _ (single_le_sum (f := fun l => den a bs (n+a*(b*j+t)-b*l))
      (fun _ _ => Nat.zero_le _) hj)
    rwa [show n+a*(b*j+t)-b*j = n+a*(b*j)-b*j+a*t by rw [mul_add]; omega]

theorem moreRep {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (bs : List ℕ) (n : ℕ) :
    ∃ t, den a (b::bs) n + den a (b::bs) n ≤ den a (b::bs) (n+a*t) := by
  let k := n/b+1
  let l := a*k
  have kl : k ≤ l := Nat.le_mul_of_pos_left _ ha
  refine ⟨b*k,?_⟩
  rw [show a*(b*k) = b*l by unfold l; ring, den, den, Nat.add_mul_div_left _ _ hb,
    show n/b+l+1 = l+k by unfold k; omega, sum_range_add _ l k]
  apply Nat.add_le_add
  · refine le_trans ?_ (sum_le_sum_of_subset (s := range k) (range_mono kl))
    apply sum_le_sum
    intro i hi
    have le : b*i ≤ n := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hb).mp (Nat.le_of_lt_succ (mem_range.mp hi))
    rw [show b*l = a*(b*k) by unfold l; ring, show n+a*(b*k)-b*i = n-b*i+a*(b*k) by omega]
    exact denStep _ _ _ _
  · apply sum_le_sum
    intro i _
    rw [mul_add, add_comm (b*l) (b*i), Nat.add_sub_add_right]

def claim_26 : Prop := ∀ (a : ℕ) (bs : List ℕ) (p : ℕ), coins a bs →
  ∃ m, ap a bs p m ∧ ∀ i < a, ∀ n, (n%a = i ∧ p < den a bs n ∧
    (a ≤ n → den a bs (n-a) ≤ p)) ↔ n = m i

theorem prove_claim_26 : claim_26 := by
  intro a bs p hc
  have ha := hc.1
  have reps (i : ℕ) : ∃ t, p < den a bs (i+a*t) := by
    induction p with
    | zero => exact initialRep ha bs hc.2.2.1 i (by rw [hc.2.2.2]; exact one_dvd _)
    | succ p ih =>
      obtain ⟨t,ht⟩ := ih
      cases bs with
      | nil => exact (hc.2.1 rfl).elim
      | cons b bs =>
        obtain ⟨k,hk⟩ := moreRep ha (lt_of_lt_of_le ha (hc.2.2.1 b (by simp))) bs (i+a*t)
        refine ⟨t+k,?_⟩
        rw [mul_add, ← add_assoc]
        omega
  let m (i : ℕ) := i+a*Nat.find (reps i)
  have cert (i) (hi : i < a) : m i%a = i ∧ p < den a bs (m i) ∧
      (a ≤ m i → den a bs (m i-a) ≤ p) := by
    refine ⟨by unfold m; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi],
      Nat.find_spec (reps i), ?_⟩
    unfold m
    intro he
    have ne : Nat.find (reps i) ≠ 0 := by intro e; rw [e,mul_zero,add_zero] at he; omega
    have lt : Nat.find (reps i)-1 < Nat.find (reps i) := by omega
    have w := Nat.find_min (reps i) lt
    rw [Nat.mul_sub, mul_one] at w
    have bd : a ≤ a*Nat.find (reps i) := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.add_sub_assoc bd]
    exact le_of_not_gt w
  have h := apCheck ha m cert
  refine ⟨m,h,?_⟩
  intro i hi n
  constructor
  · rintro ⟨e,hn,hprev⟩
    have le : m i ≤ n := le_of_not_gt (fun he => (not_le_of_gt hn) ((h.2 n).mpr (by rw [e]; exact he)))
    by_contra ne
    have w : m i ≡ n [MOD a] := (h.1 _ hi).trans e.symm
    have bd := Nat.le_of_dvd (Nat.sub_pos_of_lt (lt_of_le_of_ne le (Ne.symm ne)))
      ((Nat.modEq_iff_dvd' le).mp w)
    have v := (h.2 _).mp (hprev (by omega))
    have r := Nat.add_mod_right (n-a) a
    rw [Nat.sub_add_cancel (by omega), e] at r
    rw [← r] at v
    omega
  · rintro rfl
    exact cert i hi

def claim_27 : Prop := ∀ (a : ℕ) (bs : List ℕ) (z : ℂ), coins a bs → z ≠ 1 →
  ∃ j ∈ a::bs, z^j ≠ 1

theorem prove_claim_27 : claim_27 := by
  intro a bs z hc hz
  by_contra! w
  have aux (l : List ℕ) (h : ∀ j ∈ l, z^j = 1) : z^(l.foldr Nat.gcd a) = 1 := by
    induction l with
    | nil => exact w a (by simp)
    | cons b l ih =>
      exact pow_gcd_eq_one.mpr ⟨h b (by simp), ih (fun j hj => h j (by simp [hj]))⟩
  have e := aux bs (fun j hj => w j (by simp [hj]))
  rw [hc.2.2.2,pow_one] at e
  exact hz e

def claim_28 : Prop := ∀ (a b : ℕ), 0 < a → 0 < b → a.Coprime b →
  topGap a [b] 0 (((a : ℤ)-1)*(b-1)-1) ∧
  gaps a [b] 0 (fun _ => (1 : ℚ)) = ((a : ℚ)-1)*(b-1)/2 ∧
  gaps a [b] 0 (fun n => (n : ℚ)) = ((a : ℚ)-1)*(b-1)*(2*a*b-a-b-1)/12

theorem prove_claim_28 : claim_28 := by
  intro a b ha hb hc
  obtain ⟨h,l,r⟩ := prove_claim_3 a b 0 ha hb hc
  rw [l,r]
  push_cast at *
  refine ⟨?_, by ring, by ring⟩
  convert h using 1
  ring

def claim_29 : Prop := ∀ (a : ℕ) (bs : List ℕ) (p u : ℕ) (m : ℕ → ℕ) (z : ℂ),
  coins a bs → ap a bs p m → z^a ≠ 1 →
  powers a bs p u z =
    (∑ n ∈ range u, (u.choose n : ℂ)*(kernelE a n z * moments a m (u-n) z)) +
    kernelE a u z * (∑ i ∈ range a, z^(m i)) - kernelE 1 u z

theorem prove_claim_29 : claim_29 := by
  intro a bs p u m z hc h hz
  rw [eFormula hc.1 h u z hz,convE,sum_range_succ]
  simp [moments]

def claim_30 : Prop := ∀ (a : ℕ) (bs : List ℕ) (m : ℕ → ℕ), coins a bs → ap a bs 0 m →
  m 0 = 0 ∧
  (1 < a → ∃ r ∈ Ico 1 a, (∀ i ∈ Ico 1 a, m i ≤ m r) ∧ topGap a bs 0 ((m r : ℤ)-a)) ∧
  gaps a bs 0 (fun _ => (1 : ℚ)) = (∑ i ∈ Ico 1 a, (m i : ℚ)) / a - (a-1 : ℚ)/2 ∧
  gaps a bs 0 (fun n => (n : ℚ)) = (∑ i ∈ Ico 1 a, (m i : ℚ)^2) / (2*a) -
    (∑ i ∈ Ico 1 a, (m i : ℚ))/2 + ((a : ℚ)^2-1)/12

theorem prove_claim_30 : claim_30 := by
  intro a bs m hc h
  have zero (l : List ℕ) : den a l 0 = 1 := by
    induction l with
    | nil => simp [den]
    | cons b l ih => simp [den,ih]
  have e : m 0 = 0 := by
    have w := h.2 0
    simpa [zero] using w
  have ha := hc.1
  obtain ⟨⟨r,hr,hm,ht⟩,l,s⟩ := prove_claim_2 a bs 0 m hc h
  refine ⟨e, ?_, ?_⟩
  · intro hh
    have he := hm 1 hh
    have lo := Nat.mod_le (m 1) a
    rw [h.1 1 hh] at lo
    have ne : r ≠ 0 := by intro er; rw [er,e] at he; omega
    exact ⟨r, mem_Ico.mpr ⟨by omega, hr⟩, fun i hi => hm _ (mem_Ico.mp hi).2,ht⟩
  · rw [l,s]
    rw [← sum_range_add_sum_Ico (fun i => (m i : ℚ)) ha,
      ← sum_range_add_sum_Ico (fun i => (m i : ℚ)^2) ha]
    simp [e]

def claim_31 : Prop := ∀ (a : ℕ) (bs : List ℕ) (p u : ℕ) (m : ℕ → ℕ) (z : ℂ),
  coins a bs → ap a bs p m → z ≠ 0 → z^a ≠ 1 →
  powers a bs p u z =
    (∑ i ∈ Ico 1 a, ∑ j ∈ Icc 1 (m i/a), z^(m i-j*a)*(↑(m i-j*a : ℕ) : ℂ)^u) +
      ∑ j ∈ Ico 1 (m 0/a), z^(m 0-j*a)*(↑(m 0-j*a : ℕ) : ℂ)^u

theorem refute_claim_31 : ¬ claim_31 := by
  intro w
  obtain ⟨m,h,key⟩ := pairData (a := 2) (b := 3) (by decide) (by decide) (by decide) 1
  have e0 : m 0 = 6 := key 0 (by decide)
  have e1 : m 1 = 9 := key 1 (by decide)
  have hc : coins 2 [3] := by simp [coins]
  have e := w 2 [3] 1 0 m 2 hc h (by norm_num) (by norm_num)
  rw [powers, grouped hc.1 h, show Ico 1 2 = {1} by decide, sum_singleton, e0,e1,
    show Icc 1 (9/2 : ℕ) = {1,2,3,4} by decide, show Ico 1 (6/2 : ℕ) = {1,2} by decide] at e
  norm_num [sum_range_succ,e0,e1] at e

end Audit.A2787
