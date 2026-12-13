import Mathlib

set_option autoImplicit false

namespace Audit.A3019

/-
Audit of arXiv:2404.04486 (Becker, Ivanisvili, Krachun, Madrid),
Discrete Brunn-Minkowski inequality for subsets of the cube.
-/

/-- P_n(x) = 1 + x + ... + x^n. -/
noncomputable def polySum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), x ^ i

/-- F_n(x) = P_n(x^{log(n+1)/n})^{1/log(n+1)}, the function of Lemma 2.6 / Proposition 2.7. -/
noncomputable def Ffunc (n : ℕ) (x : ℝ) : ℝ :=
  (polySum n (x ^ (Real.log ((n : ℝ) + 1) / (n : ℝ)))) ^ (1 / Real.log ((n : ℝ) + 1))

lemma log_succ_pos {n : ℕ} (hn : 1 ≤ n) : 0 < Real.log ((n : ℝ) + 1) := by
  apply Real.log_pos
  have h : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

lemma alpha_pos_aux {n : ℕ} (hn : 1 ≤ n) : 0 < Real.log ((n : ℝ) + 1) / (n : ℝ) := by
  have h1 := log_succ_pos hn
  have h2 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact div_pos h1 h2

lemma polySum_pos (n : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 < polySum n z := by
  have hnonneg : ∀ i ∈ Finset.range (n + 1), (0 : ℝ) ≤ z ^ i := fun i _ => pow_nonneg hz i
  have hmem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
  have h1 : (1 : ℝ) ≤ ∑ i ∈ Finset.range (n + 1), z ^ i := by
    calc (1 : ℝ) = z ^ 0 := (pow_zero z).symm
      _ ≤ ∑ i ∈ Finset.range (n + 1), z ^ i := Finset.single_le_sum hnonneg hmem
  rw [polySum]
  linarith

lemma polySum_zero (n : ℕ) : polySum n 0 = 1 := by
  rw [polySum, Finset.sum_eq_single 0]
  · exact pow_zero (0 : ℝ)
  · intro b _ hb
    exact zero_pow hb
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h

lemma polySum_one (n : ℕ) : polySum n 1 = (n : ℝ) + 1 := by
  rw [polySum]
  have h1 : ∀ i ∈ Finset.range (n + 1), (1 : ℝ) ^ i = 1 := by
    intro i _
    exact one_pow i
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast
  ring

lemma polySum_succ (n : ℕ) (z : ℝ) : polySum (n + 1) z = 1 + z * polySum n z := by
  rw [polySum, Finset.sum_range_succ' (f := fun i => z ^ i), pow_zero]
  have h2 : (∑ i ∈ Finset.range (n + 1), z ^ (i + 1))
      = z * (∑ i ∈ Finset.range (n + 1), z ^ i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => pow_succ' z i)
  rw [h2, polySum]
  ring

lemma polySum_succ_add (n : ℕ) (z : ℝ) : polySum (n + 1) z = polySum n z + z ^ (n + 1) := by
  rw [polySum, polySum, Finset.sum_range_succ]

lemma polySum_inv_mul (n : ℕ) {z : ℝ} (hz : z ≠ 0) :
    polySum n z⁻¹ * z ^ n = polySum n z := by
  induction n with
  | zero => simp [polySum]
  | succ n ih =>
    have hA : polySum (n + 1) z⁻¹ = 1 + z⁻¹ * polySum n z⁻¹ := polySum_succ n z⁻¹
    have hstep : (z⁻¹ * polySum n z⁻¹) * z ^ (n + 1) = polySum n z := by
      rw [pow_succ, ← ih]
      field_simp
      try ring
    rw [hA, add_mul, one_mul, hstep, polySum_succ_add n z]
    try ring

lemma polySum_inv (n : ℕ) {z : ℝ} (hz : 0 < z) :
    polySum n z⁻¹ = z ^ (-(n : ℝ)) * polySum n z := by
  have hz0 : z ≠ 0 := ne_of_gt hz
  have hmain : polySum n z⁻¹ * z ^ n = polySum n z := polySum_inv_mul n hz0
  have h3 : (z ^ n)⁻¹ = z ^ (-(n : ℝ)) := by
    rw [← Real.rpow_natCast z n, ← Real.rpow_neg (le_of_lt hz)]
  calc polySum n z⁻¹ = polySum n z / z ^ n := (eq_div_iff (pow_ne_zero n hz0)).mpr hmain
    _ = polySum n z * (z ^ n)⁻¹ := div_eq_mul_inv (polySum n z) (z ^ n)
    _ = polySum n z * z ^ (-(n : ℝ)) := by rw [h3]
    _ = z ^ (-(n : ℝ)) * polySum n z := mul_comm _ _

lemma sum_range_cast_id (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (i : ℝ)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Proposition 2.7 (prop:properties): the four properties of F_n. -/
def claim_1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    Ffunc n 0 = 1 ∧
    Ffunc n 1 = Real.exp 1 ∧
    (∀ x : ℝ, 0 < x → Ffunc n (1 / x) = Ffunc n x / x) ∧
    HasDerivAt (Ffunc n) (Real.exp 1 / 2) 1

set_option maxHeartbeats 1200000 in
theorem prove_claim_1 : claim_1 := by
  intro n hn
  have hαne : Real.log ((n : ℝ) + 1) / (n : ℝ) ≠ 0 := ne_of_gt (alpha_pos_aux hn)
  have hlog : Real.log ((n : ℝ) + 1) ≠ 0 := ne_of_gt (log_succ_pos hn)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
  have hbase : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Ffunc, Real.zero_rpow hαne, polySum_zero n]
    exact Real.one_rpow _
  · rw [Ffunc, Real.one_rpow, polySum_one n, Real.rpow_def_of_pos hbase, mul_one_div,
      div_self hlog]
  · intro x hx
    have hx0 : (0 : ℝ) < x := hx
    set a : ℝ := Real.log ((n : ℝ) + 1) / (n : ℝ) with ha
    have haz : (0 : ℝ) < x ^ a := Real.rpow_pos_of_pos hx0 a
    have hpsz : (0 : ℝ) < polySum n (x ^ a) := polySum_pos n (le_of_lt haz)
    have hinv : (1 / x) ^ a = (x ^ a)⁻¹ := by
      rw [one_div, Real.inv_rpow (le_of_lt hx0)]
    have hps : polySum n ((x ^ a)⁻¹) = (x ^ a) ^ (-(n : ℝ)) * polySum n (x ^ a) :=
      polySum_inv n haz
    have hmul := Real.mul_rpow (x := (x ^ a) ^ (-(n : ℝ))) (y := polySum n (x ^ a))
      (z := 1 / Real.log ((n : ℝ) + 1))
      (le_of_lt (Real.rpow_pos_of_pos haz (-(n : ℝ)))) (le_of_lt hpsz)
    have hexp : ((x ^ a) ^ (-(n : ℝ))) ^ (1 / Real.log ((n : ℝ) + 1)) = x ^ (-1 : ℝ) := by
      rw [← Real.rpow_mul (le_of_lt hx0), ← Real.rpow_mul (le_of_lt hx0)]
      congr 1
      rw [ha]
      field_simp
    calc Ffunc n (1 / x) = (polySum n ((x ^ a)⁻¹)) ^ (1 / Real.log ((n : ℝ) + 1)) := by
          rw [Ffunc, hinv]
      _ = ((x ^ a) ^ (-(n : ℝ)) * polySum n (x ^ a)) ^ (1 / Real.log ((n : ℝ) + 1)) := by
          rw [hps]
      _ = ((x ^ a) ^ (-(n : ℝ))) ^ (1 / Real.log ((n : ℝ) + 1)) *
            (polySum n (x ^ a)) ^ (1 / Real.log ((n : ℝ) + 1)) := hmul
      _ = x ^ (-1 : ℝ) * ((polySum n (x ^ a)) ^ (1 / Real.log ((n : ℝ) + 1))) := by
          rw [hexp]
      _ = x ^ (-1 : ℝ) * Ffunc n x := by
          rw [Ffunc, ← ha]
      _ = Ffunc n x / x := by
          rw [Real.rpow_neg_one, div_eq_mul_inv, mul_comm]
  · set a : ℝ := Real.log ((n : ℝ) + 1) / (n : ℝ) with ha
    set b : ℝ := 1 / Real.log ((n : ℝ) + 1) with hb
    have hgoal : Ffunc n = fun x : ℝ => (polySum n (x ^ a)) ^ b := by
      funext x
      rw [Ffunc, ← ha, ← hb]
    rw [hgoal]
    have hder : HasDerivAt (fun x : ℝ => x ^ a) a 1 := by
      have h := Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := a) (Or.inl one_ne_zero)
      simpa using h
    have hterm : ∀ i ∈ Finset.range (n + 1),
        HasDerivAt (fun x : ℝ => (x ^ a) ^ i) ((i : ℝ) * a) 1 := by
      intro i _
      have houter : HasDerivAt (fun y : ℝ => y ^ i)
          ((i : ℝ) * ((1 : ℝ) ^ a) ^ (i - 1)) ((1 : ℝ) ^ a) := by
        have h := hasDerivAt_pow i (1 : ℝ)
        simpa using h
      have hc := houter.comp (1 : ℝ) hder
      simpa [Function.comp_def] using hc
    have hinner : HasDerivAt (fun x : ℝ => polySum n (x ^ a))
        (∑ i ∈ Finset.range (n + 1), (i : ℝ) * a) 1 := by
      have hsum := HasDerivAt.sum hterm
      have hfun : (∑ i ∈ Finset.range (n + 1), (fun x : ℝ => (x ^ a) ^ i))
          = (fun x : ℝ => polySum n (x ^ a)) := by
        funext x
        rw [polySum, Finset.sum_apply]
      rw [hfun] at hsum
      exact hsum
    have hval : polySum n ((1 : ℝ) ^ a) = (n : ℝ) + 1 := by
      rw [Real.one_rpow]
      exact polySum_one n
    have houter2 : HasDerivAt (fun y : ℝ => y ^ b)
        (b * (polySum n ((1 : ℝ) ^ a)) ^ (b - 1)) (polySum n ((1 : ℝ) ^ a)) := by
      rw [hval]
      exact Real.hasDerivAt_rpow_const (x := (n : ℝ) + 1) (p := b) (Or.inl (ne_of_gt hbase))
    have hcomp := houter2.comp (1 : ℝ) hinner
    have hS : (∑ i ∈ Finset.range (n + 1), (i : ℝ) * a)
        = a * ((n : ℝ) * ((n : ℝ) + 1) / 2) := by
      rw [← Finset.sum_mul, sum_range_cast_id n, mul_comm]
    have hlogb : Real.log ((n : ℝ) + 1) * b = 1 := by
      rw [hb]
      field_simp
    have hpow : ((n : ℝ) + 1) ^ (b - 1) * ((n : ℝ) + 1) = Real.exp 1 := by
      rw [← Real.rpow_add_one (ne_of_gt hbase), sub_add_cancel,
        Real.rpow_def_of_pos hbase, hlogb]
    have hab : b * a * (n : ℝ) = 1 := by
      rw [ha, hb]
      field_simp
    have hkey : (b * (polySum n ((1 : ℝ) ^ a)) ^ (b - 1)) *
        (∑ i ∈ Finset.range (n + 1), (i : ℝ) * a) = Real.exp 1 / 2 := by
      rw [hval, hS]
      calc b * ((n : ℝ) + 1) ^ (b - 1) * (a * ((n : ℝ) * ((n : ℝ) + 1) / 2))
          = (b * a * (n : ℝ)) * (((n : ℝ) + 1) ^ (b - 1) * ((n : ℝ) + 1)) / 2 := by
            field_simp
            try ring
        _ = Real.exp 1 / 2 := by rw [hab, hpow]; try ring
    rw [hkey] at hcomp
    simpa [Function.comp_def] using hcomp

/-- The integer interval {0,1,...,m-1} as a finite set of integers. -/
def zrange (m : ℕ) : Finset ℤ :=
  (Finset.range m).image (fun i : ℕ => (i : ℤ))

lemma zrange_card (m : ℕ) : (zrange m).card = m := by
  rw [zrange, Finset.card_image_of_injective]
  · exact Finset.card_range m
  · intro a b hab
    exact Nat.cast_injective hab

lemma mem_zrange {m : ℕ} {a : ℤ} (h0 : 0 ≤ a) (h1 : a < (m : ℤ)) : a ∈ zrange m := by
  rw [zrange, Finset.mem_image]
  exact ⟨a.toNat, Finset.mem_range.mpr (by omega), by omega⟩

lemma zrange_bounds {m : ℕ} {a : ℤ} (ha : a ∈ zrange m) : 0 ≤ a ∧ a < (m : ℤ) := by
  rw [zrange, Finset.mem_image] at ha
  obtain ⟨i, hi, rfl⟩ := ha
  have := Finset.mem_range.mp hi
  omega

/-- The discrete cube {0,1,...,k-1}^d inside Z^d. -/
def cube (d k : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ => zrange k)

lemma cube_card (d k : ℕ) : (cube d k).card = k ^ d := by
  rw [cube, Fintype.card_piFinset_const, zrange_card]

lemma mem_cube {d k : ℕ} {f : Fin d → ℤ} : f ∈ cube d k ↔ ∀ i, f i ∈ zrange k :=
  Fintype.mem_piFinset

/-- The k-fold sumset kA = A + A + ... + A (k times). -/
def ksmul (d k : ℕ) (A : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset (fun _ : Fin k => A)).image (fun x => ∑ i : Fin k, x i)

/-- The maximum of g over a finite set, with the convention that it is 0 on the empty set. -/
noncomputable def maxOver {α : Type*} (s : Finset α) (g : α → ℝ) : ℝ :=
  if h : s.Nonempty then (s.image g).max' (h.image g) else 0

/-- The left hand side of the functional inequality (fbur) of Theorem 2.1 in dimension d:
the sum over z of the maximum of the product over decompositions z = x^(1) + ... + x^(n). -/
noncomputable def fburLhs (n : ℕ) (p : Fin n → ℝ) (S : Fin n → Finset ℤ) (d : ℕ)
    (f : Fin n → (Fin d → ℤ) → ℝ) : ℝ :=
  ∑ z ∈ (Fintype.piFinset (fun j : Fin n => Fintype.piFinset (fun _ : Fin d => S j))).image
      (fun x => ∑ j, x j),
    maxOver
      ((Fintype.piFinset (fun j : Fin n => Fintype.piFinset (fun _ : Fin d => S j))).filter
        (fun x => ∑ j, x j = z))
      (fun x => ∏ j, (f j (x j)) ^ (p j))

/-- The right hand side of (fbur): the product of the p_j-th powers of the total masses. -/
noncomputable def fburRhs (n : ℕ) (p : Fin n → ℝ) (S : Fin n → Finset ℤ) (d : ℕ)
    (f : Fin n → (Fin d → ℤ) → ℝ) : ℝ :=
  ∏ j, (∑ x ∈ Fintype.piFinset (fun _ : Fin d => S j), f j x) ^ (p j)

/-- The inequality (fbur) in dimension d, for non-negative functions supported on S_j^d. -/
def FburHolds (n : ℕ) (p : Fin n → ℝ) (S : Fin n → Finset ℤ) (d : ℕ) : Prop :=
  ∀ f : Fin n → (Fin d → ℤ) → ℝ,
    (∀ j x, 0 ≤ f j x) →
    (∀ j x, ¬ (∀ i, x i ∈ S j) → f j x = 0) →
    fburRhs n p S d f ≤ fburLhs n p S d f

/-- Theorem 2.1 (compressing dimension): the family of inequalities (fbur), for all d >= 1,
holds if and only if it holds in dimension d = 1. -/
def claim_2 : Prop :=
  ∀ (n : ℕ) (p : Fin n → ℝ) (S : Fin n → Finset ℤ),
    (∀ j, 0 < p j) → (∀ j, (S j).Nonempty) →
    ((∀ d : ℕ, 1 ≤ d → FburHolds n p S d) ↔ FburHolds n p S 1)

/-- Theorem 1.5, upper bound half only (the printed theorem is a two-sided chain
inequality: the lower bound, which needs Pluennecke, is listed under skipped):
some finite set A containing the cube has |kA|/|A| at most (k-1+1/k)^d. -/
def claim_3 : Prop :=
  ∀ d k : ℕ, 1 ≤ d → 1 ≤ k →
    ∃ A : Finset (Fin d → ℤ), cube d k ⊆ A ∧
      ((ksmul d k A).card : ℚ) / (A.card : ℚ) ≤
        (((k : ℚ) * (k : ℚ) - (k : ℚ) + 1) / (k : ℚ)) ^ d

lemma ksmul_cube_subset (d k : ℕ) (hk : 1 ≤ k) :
    ksmul d k (cube d k) ⊆ cube d (k * (k - 1) + 1) := by
  intro z hz
  rw [ksmul, Finset.mem_image] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  rw [Fintype.mem_piFinset] at hx
  rw [mem_cube]
  intro j
  have hb : ∀ i : Fin k, 0 ≤ x i j ∧ x i j < (k : ℤ) := by
    intro i
    have h1 : x i ∈ cube d k := hx i
    rw [mem_cube] at h1
    exact zrange_bounds (h1 j)
  have hsum : (∑ i : Fin k, x i) j = ∑ i : Fin k, (x i) j := Finset.sum_apply ..
  rw [hsum]
  have h0 : 0 ≤ ∑ i : Fin k, (x i) j :=
    Finset.sum_nonneg (fun i _ => (hb i).1)
  have h1 : ∑ i : Fin k, (x i) j ≤ (k : ℤ) * ((k : ℤ) - 1) := by
    calc ∑ i : Fin k, (x i) j ≤ ∑ _i : Fin k, ((k : ℤ) - 1) :=
          Finset.sum_le_sum (fun i _ => by have := (hb i).2; omega)
      _ = (k : ℤ) * ((k : ℤ) - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcast : ((k * (k - 1) + 1 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) + 1 := by
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub hk]
    push_cast
    ring
  refine mem_zrange h0 ?_
  rw [hcast]
  linarith

theorem prove_claim_3 : claim_3 := by
  intro d k hd hk
  refine ⟨cube d k, Finset.Subset.refl _, ?_⟩
  have hcard : ((ksmul d k (cube d k)).card : ℚ) ≤ ((k * (k - 1) + 1 : ℕ) : ℚ) ^ d := by
    have h1 : (ksmul d k (cube d k)).card ≤ (cube d (k * (k - 1) + 1)).card :=
      Finset.card_le_card (ksmul_cube_subset d k hk)
    rw [cube_card] at h1
    exact_mod_cast h1
  have hAcard : ((cube d k).card : ℚ) = (k : ℚ) ^ d := by
    rw [cube_card]
    push_cast
    ring
  have hnonneg : (0 : ℚ) ≤ (k : ℚ) ^ d := by
    have h : (0 : ℚ) ≤ (k : ℚ) := by positivity
    exact pow_nonneg h d
  have hcast : ((k * (k - 1) + 1 : ℕ) : ℚ) = (k : ℚ) * (k : ℚ) - (k : ℚ) + 1 := by
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub hk]
    push_cast
    ring
  calc ((ksmul d k (cube d k)).card : ℚ) / ((cube d k).card : ℚ)
      = ((ksmul d k (cube d k)).card : ℚ) / ((k : ℚ) ^ d) := by rw [hAcard]
    _ ≤ (((k * (k - 1) + 1 : ℕ) : ℚ) ^ d) / ((k : ℚ) ^ d) :=
        div_le_div_of_nonneg_right hcard hnonneg
    _ = (((k * (k - 1) + 1 : ℕ) : ℚ) / (k : ℚ)) ^ d := by rw [div_pow]
    _ = (((k : ℚ) * (k : ℚ) - (k : ℚ) + 1) / (k : ℚ)) ^ d := by rw [hcast]

end Audit.A3019
