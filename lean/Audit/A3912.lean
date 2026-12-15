import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3912

open Finset Matrix Equiv Equiv.Perm

/-- The indexing equivalence lists every nonzero element exactly once. -/
def entryDen {K : Type*} [Field K] (x y : K) : K := x ^ 2 - x * y + y ^ 2

def sunMatrix {K : Type*} [Field K] {n : ℕ} (a : Fin n → K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => 1 / entryDen (a i) (a j)

def listing {K : Type*} [Field K] {n : ℕ} (e : Fin n ≃ Kˣ) (i : Fin n) : K := ↑(e i)

/-- Theorem 1.1. The bottom subfield is the prime field. -/
def claim_1 : Prop :=
  ∀ (K : Type*) [Field K] [Fintype K] (q : ℕ), Fintype.card K = q →
  Odd q → q % 3 = 2 → ∀ e : Fin (q - 1) ≃ Kˣ,
    (∀ i j, entryDen (listing e i) (listing e j) ≠ 0) ∧
    (sunMatrix (listing e)).det = (-1 : K) ^ ((q + 1) / 2) * 2 ^ ((q - 2) / 3) ∧
    (sunMatrix (listing e)).det ∈ (⊥ : Subfield K)

def primeList (p : ℕ) (i : Fin (p - 1)) : ZMod p := (i.val + 1 : ℕ)

/-- Corollary 1.1, i.e. Conjecture 1.1, with a nonzero quadratic residue. -/
def claim_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Odd p → p % 3 = 2 →
    (∀ i j, entryDen (primeList p i) (primeList p j) ≠ 0) ∧
    2 * (sunMatrix (primeList p)).det ≠ 0 ∧
    IsSquare (2 * (sunMatrix (primeList p)).det)

/-- Both character arguments are integers, including when k is larger than one. -/
def chiPair (k : ℕ) : ℤ := legendreSym 3 (k : ℤ) + legendreSym 3 (1 - (k : ℤ))

def midSum {K : Type*} [Field K] (q : ℕ) (x : K) : K :=
  ∑ k ∈ Icc 2 (q - 2), (chiPair k : K) * x ^ (k - 1)

def polyG {K : Type*} [Field K] (q : ℕ) (x : K) : K :=
  1 + (1 / 3) * midSum q x + (1 / 3) * x ^ (q - 2) - (2 / 3) * x ^ (q - 1)

def polyH {K : Type*} [Field K] (q : ℕ) (x : K) : K :=
  1 / 3 + (1 / 3) * midSum q x + (1 / 3) * x ^ (q - 2)

/-- Lemma 2.1. Equivalence is equality of values at every element, including zero. -/
def claim_3 : Prop :=
  ∀ (K : Type*) [Field K] [Fintype K] (q : ℕ), Fintype.card K = q →
    Odd q → q % 3 = 2 → ∀ x : K, (x ^ 2 + x + 1) ^ (q - 2) = polyG q x

/-- Lemma 2.2. Coefficient and variable indices are shifted to start at zero. -/
def claim_4 : Prop :=
  ∀ (R : Type*) [CommRing R] (n : ℕ), 0 < n → ∀ p X Y : Fin n → R,
    (Matrix.of fun i j => ∑ k : Fin n, p k * (X i * Y j) ^ k.val).det =
    (∏ k, p k) * ∏ i, ∏ j ∈ Ioi i, (X j - X i) * (Y j - Y i)

noncomputable def timesMod (m : ℕ) (a : ℤ) (h : IsCoprime (m : ℤ) a) :
    Perm (ZMod m) := ((ZMod.isUnit_intCast_iff_isCoprime a m).mpr h).unit.mulLeft

theorem timesMod_apply {m : ℕ} {a : ℤ} {h : IsCoprime (m : ℤ) a} (x : ZMod m) :
    timesMod m a h x = a * x := rfl

/-- Lemma 2.3. The last exponent is signed, since a can be negative. -/
def claim_5 : Prop :=
  ∀ (m : ℕ) [NeZero m] (a : ℤ) (h : IsCoprime (m : ℤ) a),
    (sign (timesMod m a h) : ℤ) =
    if Odd m then jacobiSym a m else if m % 4 = 2 then 1
    else Units.val ((-1 : ℤˣ) ^ ((a - 1) / 2 : ℤ))

/-- Lemma 2.4. Inversion and the residue class permutation j ↦ -j. -/
def claim_6 : Prop :=
  ∀ (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ)
    [NeZero (q - 1)], Fintype.card K = q → Odd q →
    sign (Equiv.inv Kˣ) = sign (Equiv.neg (ZMod (q - 1))) ∧
    sign (Equiv.neg (ZMod (q - 1))) = (-1 : ℤˣ) ^ ((q + 1) / 2)

/-- Equation (3.2). -/
def claim_7 : Prop :=
  ∀ (K : Type*) [Field K] [Fintype K] (q : ℕ), Fintype.card K = q →
  Odd q → q % 3 = 2 → ∀ e : Fin (q - 1) ≃ Kˣ, ∏ j, listing e j = -1

/-- Equation (3.3). -/
def claim_8 : Prop :=
  ∀ (K : Type*) [Field K] [Fintype K] (q : ℕ), Fintype.card K = q →
  Odd q → q % 3 = 2 → ∀ e : Fin (q - 1) ≃ Kˣ,
    (sunMatrix (listing e)).det = (-1 : K) ^ ((q - 1) / 2) *
      (Matrix.of fun i j => polyH q (listing e i / listing e j)).det

/-- Equation (3.4). -/
def claim_9 : Prop :=
  ∀ (K : Type*) [Field K] [Fintype K] (q : ℕ), Fintype.card K = q →
  Odd q → q % 3 = 2 → ∀ e : Fin (q - 1) ≃ Kˣ,
    ∏ i, ∏ j ∈ Ioi i, (listing e j - listing e i) *
      (1 / listing e j - 1 / listing e i) = 1

/-- Equation (3.5), as an integer identity before reduction to the field. -/
def claim_10 : Prop :=
  ∀ q : ℕ, IsPrimePow q → Odd q → q % 3 = 2 →
    ∏ k ∈ Icc 2 (q - 2), chiPair k = (-2 : ℤ) ^ ((q - 2) / 3)

theorem listing_ne {K : Type*} [Field K] {n : ℕ} (e : Fin n ≃ Kˣ) (i : Fin n) :
    listing e i ≠ 0 := (e i).ne_zero

theorem listing_inj {K : Type*} [Field K] {n : ℕ} (e : Fin n ≃ Kˣ) :
    Function.Injective (listing e) :=
  fun _ _ h => e.injective (Units.ext h)

theorem prove_claim_4 : claim_4 := by
  intro R _ n _ p X Y
  have hm : (Matrix.of fun i j => ∑ k : Fin n, p k * (X i * Y j) ^ k.val) =
      vandermonde X * diagonal p * (vandermonde Y)ᵀ := by
    ext i j
    rw [of_apply, Matrix.mul_apply]
    simp only [mul_diagonal, transpose_apply, vandermonde_apply]
    apply sum_congr rfl
    intro k _
    rw [mul_pow]
    ring
  rw [hm, det_mul, det_mul, det_diagonal, det_transpose, det_vandermonde, det_vandermonde]
  simp only [prod_mul_distrib]
  ring

theorem prove_claim_7 : claim_7 := by
  intro K _ _ q _ _ _ e
  let _ : Fintype Kˣ := Fintype.ofEquiv _ e
  have h : (∏ i, e i) = -1 :=
    (Equiv.prod_comp e (fun u => u)).trans FiniteField.prod_univ_units_id_eq_neg_one
  simpa [listing] using congrArg (Units.val : Kˣ → K) h

theorem chi3_two : legendreSym 3 2 = -1 := by
  have h : (2 : ZMod 3) = -1 := by decide
  unfold legendreSym
  rw [Int.cast_ofNat, h, quadraticChar_neg_one (by rw [ZMod.ringChar_zmod_n]; decide),
    ZMod.card, ZMod.χ₄_nat_eq_if_mod_four]
  decide

theorem chiPair_mod (k : ℕ) : chiPair k = if k % 3 = 2 then -2 else 1 := by
  unfold chiPair
  rw [legendreSym.mod 3 (k : ℤ), legendreSym.mod 3 (1 - (k : ℤ))]
  have h : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  norm_num only [Nat.cast_ofNat]
  rcases h with h | h | h
  · rw [show (k : ℤ) % 3 = 0 by omega, show (1 - (k : ℤ)) % 3 = 1 by omega]
    simp [h]
  · rw [show (k : ℤ) % 3 = 1 by omega, show (1 - (k : ℤ)) % 3 = 0 by omega]
    simp [h]
  · rw [show (k : ℤ) % 3 = 2 by omega, show (1 - (k : ℤ)) % 3 = 2 by omega]
    norm_num [h, chi3_two]

theorem char_conditions {K : Type*} [Field K] [Fintype K] {q : ℕ}
    (hq : Fintype.card K = q) (ho : Odd q) (hm : q % 3 = 2) :
    ringChar K ≠ 2 ∧ ringChar K ≠ 3 ∧ (3 : K) ≠ 0 := by
  have h := ringChar.dvd (FiniteField.cast_card_eq_zero K)
  rw [hq] at h
  rw [Nat.odd_iff] at ho
  have hc : ringChar K ≠ 3 := by
    intro he
    rw [he] at h
    omega
  refine ⟨?_, hc, ?_⟩
  · intro he
    rw [he] at h
    omega
  · intro he
    have h3 : CharP K 3 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr
      (by simpa using he)
    exact hc (ringChar.eq K 3)

/-- Reciprocity for the fields of orders three and q gives the nonsquare
    used in the proof of Lemma 2.1. -/
theorem no_neg_three_square {K : Type*} [Field K] [Fintype K] {q : ℕ}
    (hq : Fintype.card K = q) (ho : Odd q) (hm : q % 3 = 2) : ¬ IsSquare (-3 : K) := by
  classical
  obtain ⟨hc2, hc3, _⟩ := char_conditions hq ho hm
  have h := quadraticChar_card_card (F := ZMod 3) (by rw [ZMod.ringChar_zmod_n]; decide)
    hc2 (by rwa [ZMod.ringChar_zmod_n])
  have hq3 : (q : ZMod 3) = -1 := by rw [← ZMod.natCast_mod q 3, hm]; decide
  have h3 : quadraticChar (ZMod 3) (-1) = -1 := by
    rw [quadraticChar_neg_one (by rw [ZMod.ringChar_zmod_n]; decide), ZMod.card,
      ZMod.χ₄_nat_eq_if_mod_four]
    decide
  rw [hq, hq3, h3, ZMod.card] at h
  apply quadraticChar_neg_one_iff_not_isSquare.mp
  simpa using h.symm

theorem quad_ne {K : Type*} [Field K] [Fintype K] {q : ℕ} (hq : Fintype.card K = q)
    (ho : Odd q) (hm : q % 3 = 2) (x : K) : x ^ 2 + x + 1 ≠ 0 := by
  intro hz
  apply no_neg_three_square hq ho hm
  refine ⟨2 * x + 1, ?_⟩
  linear_combination -4 * hz

def weight (i : ℕ) : ℤ := chiPair (i + 1)

theorem weights (i : ℕ) : weight i = if i % 3 = 1 then -2 else 1 := by
  simp only [weight, chiPair_mod, show (i + 1) % 3 = 2 ↔ i % 3 = 1 by omega]

theorem sum_expand {K : Type*} [Field K] {q : ℕ} (hq : q % 3 = 2) (h : 2 < q) (x : K) :
    ∑ i ∈ range (q - 1), (weight i : K) * x ^ i =
      1 + midSum q x + x ^ (q - 2) := by
  have hw : weight (q - 2) = 1 := by rw [weights, ite_eq_right (by omega)]
  have hw0 : weight 0 = 1 := by rw [weights]; decide
  have hu : 1 ≤ q - 2 := by omega
  rw [show q - 1 = q - 2 + 1 by omega, sum_range_succ, hw,
      ← sum_range_add_sum_Ico _ hu]
  simp only [sum_range_one, hw0, pow_zero, Int.cast_one, mul_one, one_mul]
  have he := sum_Ico_add' (fun k => (chiPair k : K) * x ^ (k - 1)) 1 (q - 2) 1
  simp only [Nat.add_sub_cancel, Ico_add_one_right_eq_Icc, show 1 + 1 = (2 : ℕ) from rfl] at he
  rw [show ∑ i ∈ Ico 1 (q - 2), (weight i : K) * x ^ i = midSum q x from he]

theorem weight_product (m : ℕ) :
    ∏ i ∈ range (3 * m), weight i = (-2 : ℤ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, prod_range_add, ih, pow_succ]
    have h0 : weight (3 * m) = 1 := by rw [weights, ite_eq_right (by omega)]
    have h1 : weight (3 * m + 1) = -2 := by rw [weights, ite_eq_left (by omega)]
    have h2 : weight (3 * m + 2) = 1 := by rw [weights, ite_eq_right (by omega)]
    simp [prod_range_succ, h0, h1, h2]

theorem prove_claim_10 : claim_10 := by
  intro q _ ho hm
  have hq : 2 < q := by rw [Nat.odd_iff] at ho; omega
  have h := weight_product ((q - 2) / 3)
  rw [show 3 * ((q - 2) / 3) = q - 2 by omega,
    ← prod_range_mul_prod_Ico _ (show 1 ≤ q - 2 by omega)] at h
  have hw : weight 0 = 1 := by rw [weights]; decide
  simp only [prod_range_one, hw, one_mul] at h
  have he := prod_Ico_add' chiPair 1 (q - 2) 1
  rw [Ico_add_one_right_eq_Icc] at he
  exact he.symm.trans h

theorem weight_sum {K : Type*} [Field K] (m : ℕ) (x : K) :
    (x ^ 2 + x + 1) * (∑ i ∈ range (3 * m), (weight i : K) * x ^ i) =
    (1 - x) * (1 - x ^ (3 * m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h0 : weight (3 * m) = 1 := by rw [weights, ite_eq_right (by omega)]
    have h1 : weight (3 * m + 1) = -2 := by rw [weights, ite_eq_left (by omega)]
    have h2 : weight (3 * m + 2) = 1 := by rw [weights, ite_eq_right (by omega)]
    rw [Nat.mul_succ, sum_range_add, mul_add, ih]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.add_zero, h0, h1, h2,
      Int.cast_one, Int.cast_neg, Int.cast_ofNat, pow_add]
    ring

theorem field_pow {K : Type*} [Field K] [Fintype K] {q : ℕ}
    (hq : Fintype.card K = q) {x : K} (hx : x ≠ 0) : x ^ (q - 1) = 1 := by
  rw [← hq]
  exact FiniteField.pow_card_sub_one_eq_one x hx

theorem field_inverse {K : Type*} [Field K] [Fintype K] {q : ℕ}
    (hq : Fintype.card K = q) {x : K} (hx : x ≠ 0) : x ^ (q - 2) = x⁻¹ := by
  have hq' : 1 < q := hq ▸ Fintype.one_lt_card
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_succ', show q - 2 + 1 = q - 1 by omega, field_pow hq hx]

theorem H_expansion {K : Type*} [Field K] {q : ℕ} (hm : q % 3 = 2) (h : 2 < q) (x : K) :
    polyH q x = (1 / 3) * ∑ i ∈ range (q - 1), (weight i : K) * x ^ i := by
  rw [sum_expand hm h, polyH]
  ring

theorem GH_equal {K : Type*} [Field K] [Fintype K] {q : ℕ}
    (hq : Fintype.card K = q) (ho : Odd q) (hm : q % 3 = 2)
    {x : K} (hx : x ≠ 0) : polyG q x = polyH q x := by
  have h3 := (char_conditions hq ho hm).2.2
  rw [polyG, polyH, field_pow hq hx]
  field_simp
  ring

/-- The computation modulo X^q - X, evaluated in the field. The three-term
    coefficient blocks telescope. Zero is handled separately. -/
theorem quad_mul_G {K : Type*} [Field K] [Fintype K] {q : ℕ}
    (hq : Fintype.card K = q) (ho : Odd q) (hm : q % 3 = 2) (x : K) :
    (x ^ 2 + x + 1) * polyG q x = 1 := by
  have h : 2 < q := by have := Nat.odd_iff.mp ho; omega
  have h3 := (char_conditions hq ho hm).2.2
  by_cases hx : x = 0
  · subst x
    have hs : midSum q (0 : K) = 0 := by
      apply sum_eq_zero
      intro k hk
      have hk' := (mem_Icc.mp hk).1
      rw [zero_pow (show k - 1 ≠ 0 by omega), mul_zero]
    simp [polyG, hs, zero_pow (show q - 2 ≠ 0 by omega), zero_pow (show q - 1 ≠ 0 by omega)]
  have hw : weight (q - 2) = 1 := by rw [weights, ite_eq_right (by omega)]
  have ht := weight_sum ((q - 2) / 3) x
  rw [show 3 * ((q - 2) / 3) = q - 2 by omega] at ht
  have hxq : x ^ (q - 2) * x = 1 := by
    rw [← pow_succ, show q - 2 + 1 = q - 1 by omega, field_pow hq hx]
  rw [GH_equal hq ho hm hx, H_expansion hm h, show q - 1 = q - 2 + 1 by omega,
    sum_range_succ, hw, Int.cast_one, one_mul, mul_left_comm, mul_add, ht]
  field_simp
  linear_combination (x + 2) * hxq

theorem prove_claim_3 : claim_3 := by
  intro K _ _ q hq ho hm x
  rw [field_inverse hq (quad_ne hq ho hm x)]
  exact inv_eq_of_mul_eq_one_right (quad_mul_G hq ho hm x)

/-- Addition by one is a full cycle. Iterating in either direction gives
    the sign of any translation, including a negative carry. -/
theorem translate_sign (d : ℕ) [NeZero d] (c : ℤ) :
    sign (Equiv.addLeft (c : ZMod d)) = ((-1 : ℤˣ) ^ (d - 1)) ^ c := by
  have h1 : sign (Equiv.addLeft (1 : ZMod d)) = (-1 : ℤˣ) ^ (d - 1) := by
    rw [← sign_finRotate d]
    symm
    apply sign_eq_sign_of_equiv _ _ (ZMod.finEquiv d).toEquiv
    intro i
    change ZMod.finEquiv d (finRotate d i) = 1 + ZMod.finEquiv d i
    rw [finRotate_apply, map_add, map_one, add_comm]
  induction c using Int.induction_on with
  | zero => simp
  | succ i ih => rw [Int.cast_add, Int.cast_one, Equiv.addLeft_add, Perm.sign_mul,
      ih, h1, zpow_add, zpow_one]
  | pred i ih =>
    have hn : Equiv.addLeft (-1 : ZMod d) = (Equiv.addLeft (1 : ZMod d))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← Equiv.addLeft_add, neg_add_cancel, Equiv.addLeft_zero]
    rw [sub_eq_add_neg, Int.cast_add, Int.cast_neg 1, Int.cast_one,
      Equiv.addLeft_add, Perm.sign_mul, ih, hn, map_inv, h1, zpow_add, zpow_neg_one]

/-- Residue i + b j, with 0 ≤ i < b and 0 ≤ j < d. No coprimality between
    b and d is needed. -/
noncomputable def residueDigits (b d : ℕ) [NeZero b] [NeZero d] :
    ZMod b × ZMod d ≃ ZMod (b * d) :=
  Equiv.ofBijective (fun z => ((z.1.val + b * z.2.val : ℕ) : ZMod (b * d))) (by
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    refine ⟨?_, by simp only [Fintype.card_prod, ZMod.card]⟩
    intro y
    have hd : y.val / b < d := (Nat.div_lt_iff_lt_mul (NeZero.pos b)).mpr
      (by rw [mul_comm d b]; exact y.val_lt)
    refine ⟨(↑y.val, ↑(y.val / b)), ?_⟩
    dsimp
    rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hd, Nat.mod_add_div, ZMod.natCast_zmod_val])

theorem residueDigits_apply {b d : ℕ} [NeZero b] [NeZero d] (u v : ℤ) :
    residueDigits b d ((u : ZMod b), (v : ZMod d)) =
      ((u % b + (b : ℤ) * v : ℤ) : ZMod (b * d)) := by
  change (( ((u : ZMod b).val + b * (v : ZMod d).val : ℕ)) : ZMod (b * d)) = _
  rw [← Int.cast_natCast, Int.natCast_add, Int.natCast_mul, ZMod.val_intCast,
    ZMod.val_intCast, Int.emod_def v]
  push_cast
  have hz : (b : ZMod (b * d)) * d = 0 := by rw [← Nat.cast_mul, ZMod.natCast_self]
  linear_combination -((v / d : ℤ) : ZMod (b * d)) * hz

theorem digit_sign {b d : ℕ} [NeZero b] [NeZero d] {a : ℤ}
    (hb : IsCoprime (b : ℤ) a) (hd : IsCoprime (d : ℤ) a)
    (h : IsCoprime ((b * d : ℕ) : ℤ) a) :
    sign (timesMod (b * d) a h) =
      sign (timesMod b a hb) ^ d *
      ((∏ i : ZMod b, ((-1 : ℤˣ) ^ (d - 1)) ^ (a * (i.val : ℤ) / b)) *
        sign (timesMod d a hd) ^ b) := by
  let low := prodCongrLeft fun _ : ZMod d => timesMod b a hb
  let high := prodCongrRight fun i : ZMod b =>
    Equiv.addLeft (((a * (i.val : ℤ) / b : ℤ)) : ZMod d) * timesMod d a hd
  have he : sign (low * high) = sign (timesMod (b * d) a h) := by
    apply sign_eq_sign_of_equiv _ _ (residueDigits b d)
    rintro ⟨i, j⟩
    let u := a * (i.val : ℤ)
    let v := u / b + a * (j.val : ℤ)
    have hel : (low * high) (i, j) = ((u : ZMod b), (v : ZMod d)) := by
      change ((a : ZMod b) * i, ((u / b : ℤ) : ZMod d) + (a : ZMod d) * j) = _
      dsimp [v, u]
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hel, residueDigits_apply, timesMod_apply]
    have eqn : u % b + (b : ℤ) * v = a * ((i.val + b * j.val : ℕ) : ℤ) := by
      dsimp [v]
      rw [mul_add, ← add_assoc, Int.emod_add_mul_ediv]
      dsimp [u]
      ring
    rw [eqn, Int.cast_mul, Int.cast_natCast]
    rfl
  rw [← he, Perm.sign_mul]
  simp only [low, high, sign_prodCongrLeft, sign_prodCongrRight, Perm.sign_mul, translate_sign,
    prod_mul_distrib, prod_const, card_univ, ZMod.card]

theorem index_total (n : ℕ) : ∑ j : Fin n, j.val = n * (n - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => j), sum_range_id]

/-- Compare the row permutation with the column scalings in the same
    Vandermonde determinant. -/
theorem scale_sign {K : Type*} [Field K] {n : ℕ} {x : Fin n → K}
    (hx : Function.Injective x) (σ : Perm (Fin n)) (c : K) (h : ∀ i, x (σ i) = c * x i) :
    ((sign σ : ℤ) : K) = c ^ (n * (n - 1) / 2) := by
  have he : (vandermonde x).submatrix σ id =
      Matrix.of fun i j => c ^ j.val * vandermonde x i j := by
    ext i j
    simp only [submatrix_apply, id_eq, vandermonde_apply, of_apply, h, mul_pow]
  have hd := congrArg Matrix.det he
  rw [det_permute, det_mul_row (fun j : Fin n => c ^ j.val) (vandermonde x),
    Finset.prod_pow_eq_pow_sum, index_total] at hd
  exact mul_right_cancel₀ (det_vandermonde_ne_zero_iff.mpr hx) hd

theorem prime_sign {p : ℕ} [Fact p.Prime] (ho : Odd p) (a : ℤ)
    (h : IsCoprime (p : ℤ) a) : (sign (timesMod p a h) : ℤ) = legendreSym p a := by
  let e := (ZMod.finEquiv p).toEquiv
  let σ := e.symm.permCongr (timesMod p a h)
  have he : ∀ i, e (σ i) = (a : ZMod p) * e i := by
    intro i
    simp [σ, Equiv.permCongr_apply, timesMod_apply]
  have hs := scale_sign e.injective σ (a : ZMod p) he
  have ho' := Nat.odd_iff.mp ho
  have ht : p * (p - 1) / 2 = p * (p / 2) := by
    rw [Nat.mul_div_assoc _ (show 2 ∣ p - 1 by omega), show (p - 1) / 2 = p / 2 by omega]
  have hsign : sign σ = sign (timesMod p a h) := sign_permCongr e.symm _
  rw [hsign, ht, pow_mul, ZMod.pow_card, ← legendreSym.eq_pow] at hs
  have ha := ((ZMod.isUnit_intCast_iff_isCoprime a p).mpr h).ne_zero
  have hn : (-1 : ZMod p) ≠ 1 := by
    rw [Ne, ZMod.neg_one_eq_one_iff]
    have := (Fact.out : Nat.Prime p).two_le
    omega
  rcases Int.units_eq_one_or (sign (timesMod p a h)) with hu | hu <;>
    rcases legendreSym.eq_one_or_neg_one p ha with hv | hv <;>
    simp only [hu, hv, Units.val_one, Units.val_neg, Int.cast_neg, Int.cast_one] at hs ⊢ <;>
    first | exact (hn hs).elim | exact (hn hs.symm).elim

theorem unit_odd_pow (u : ℤˣ) {n : ℕ} (h : Odd n) : u ^ n = u := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact one_pow _
  · exact h.neg_one_pow

theorem odd_modulus_sign (a : ℤ) (m : ℕ) [inst : NeZero m] (ho : Odd m)
    (h : IsCoprime (m : ℤ) a) : (sign (timesMod m a h) : ℤ) = jacobiSym a m := by
  revert inst ho h
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro inst ho h
    by_cases h1 : m = 1
    · subst m
      rw [jacobiSym.one_right, show timesMod 1 a h = 1 from Subsingleton.elim _ _, Perm.sign_one]
      rfl
    obtain ⟨p, hp, d, rfl⟩ := Nat.exists_prime_and_dvd h1
    have hp2 := hp.two_le
    have hn := NeZero.pos (p * d)
    have hd0 : 0 < d := Nat.pos_of_mul_pos_left hn
    have hdlt : d < p * d := by nlinarith
    let _ : Fact p.Prime := ⟨hp⟩
    let _ : NeZero d := ⟨hd0.ne'⟩
    obtain ⟨hop, hod⟩ := Nat.odd_mul.mp ho
    have h' := h
    rw [Nat.cast_mul, IsCoprime.mul_left_iff] at h'
    have ht : (-1 : ℤˣ) ^ (d - 1) = 1 := by
      apply Even.neg_one_pow
      rw [Nat.even_iff]
      rw [Nat.odd_iff] at hod
      omega
    rw [digit_sign h'.1 h'.2, unit_odd_pow _ hod, unit_odd_pow _ hop]
    simp only [ht, one_zpow, prod_const_one, one_mul, Units.val_mul, prime_sign hop,
      ih d hdlt hod h'.2, jacobiSym.mul_right, jacobiSym.legendreSym.to_jacobiSym]

theorem even_modulus_sign (a : ℤ) (d : ℕ) [NeZero d]
    (h : IsCoprime ((2 * d : ℕ) : ℤ) a) :
    sign (timesMod (2 * d) a h) = ((-1 : ℤˣ) ^ (d - 1)) ^ ((a - 1) / 2 : ℤ) := by
  have h' := h
  rw [Nat.cast_mul, IsCoprime.mul_left_iff] at h'
  have ha : (a : ZMod 2) = 1 := by
    have hu := ((ZMod.isUnit_intCast_iff_isCoprime a 2).mpr h'.1).ne_zero
    exact (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ hu
  have ha' : a % 2 = 1 := by
    have he := ZMod.val_intCast (n := 2) a
    rw [ha, ZMod.val_one] at he
    norm_num at he
    exact he.symm
  have hlo : timesMod 2 a h'.1 = 1 := by
    ext i
    rw [timesMod_apply, ha, one_mul, Perm.one_apply]
  rw [digit_sign h'.1 h'.2, hlo, Perm.sign_one, one_pow, one_mul, Int.units_pow_two, mul_one]
  rw [← Equiv.prod_comp (ZMod.finEquiv 2).toEquiv, Fin.prod_univ_two]
  have he : (ZMod.finEquiv 2).toEquiv 0 = 0 := map_zero (ZMod.finEquiv 2)
  have he' : (ZMod.finEquiv 2).toEquiv 1 = 1 := map_one (ZMod.finEquiv 2)
  rw [he, he', ZMod.val_zero, ZMod.val_one]
  norm_num only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, mul_one,
    Int.zero_ediv, zpow_zero, one_mul]
  rw [show a / 2 = (a - 1) / 2 by omega]

/-- Lerch's formula, including both even congruence classes. -/
theorem prove_claim_5 : claim_5 := by
  intro m inst a h
  by_cases ho : Odd m
  · rw [ite_eq_left ho]
    exact odd_modulus_sign a m ho h
  rw [ite_eq_right ho]
  have hm : 2 ∣ m := by rw [Nat.odd_iff] at ho; omega
  obtain ⟨d, rfl⟩ := hm
  have hd0 := Nat.pos_of_mul_pos_left (NeZero.pos (2 * d))
  let _ : NeZero d := ⟨hd0.ne'⟩
  rw [even_modulus_sign]
  by_cases h2 : 2 * d % 4 = 2
  · have ht : Even (d - 1) := by rw [Nat.even_iff]; omega
    rw [ite_eq_left h2, ht.neg_one_pow, one_zpow, Units.val_one]
  · have ht : Odd (d - 1) := by rw [Nat.odd_iff]; omega
    rw [ite_eq_right h2, ht.neg_one_pow]

/-- Use the cyclic group identification to transport inversion to negation.
    The conjugating bijection sends the exponent j to the corresponding power. -/
theorem prove_claim_6 : claim_6 := by
  intro K _ _ _ q _ hq ho
  have hq' : 1 < q := hq ▸ Fintype.one_lt_card
  have hodd := Nat.odd_iff.mp ho
  have hc : Nat.card (Multiplicative (ZMod (q - 1))) = Nat.card Kˣ := by
    change Nat.card (ZMod (q - 1)) = _
    rw [Nat.card_eq_fintype_card, ZMod.card, Nat.card_eq_fintype_card, Fintype.card_units, hq]
  let g := mulEquivOfCyclicCardEq hc
  constructor
  · symm
    apply sign_eq_sign_of_equiv _ _ (Multiplicative.ofAdd.trans g.toEquiv)
    intro j
    change g ((Multiplicative.ofAdd j)⁻¹) = (g (Multiplicative.ofAdd j))⁻¹
    exact map_inv g _
  · have hcp : IsCoprime ((q - 1 : ℕ) : ℤ) (-1) := isCoprime_one_right.neg_right
    have he : timesMod (q - 1) (-1) hcp = Equiv.neg (ZMod (q - 1)) := by
      ext j
      rw [timesMod_apply, Int.cast_neg, Int.cast_one, neg_one_mul]
      rfl
    have hs := prove_claim_5 (q - 1) (-1) hcp
    rw [he, ite_eq_right (show ¬ Odd (q - 1) by rw [Nat.odd_iff]; omega)] at hs
    apply Units.ext
    rw [hs]
    by_cases h2 : (q - 1) % 4 = 2
    · have h : Even ((q + 1) / 2) := by rw [Nat.even_iff]; omega
      rw [ite_eq_left h2, h.neg_one_pow, Units.val_one]
    · have h : Odd ((q + 1) / 2) := by rw [Nat.odd_iff]; omega
      rw [ite_eq_right h2, h.neg_one_pow, show ((-1 - 1) / 2 : ℤ) = -1 by decide,
        zpow_neg_one, Int.units_inv_eq_self]

open Polynomial in
theorem field_roots_product {K : Type*} [Field K] [Fintype K] {q : ℕ}
    (hq : Fintype.card K = q) (ho : Odd q) (hm : q % 3 = 2) (e : Fin (q - 1) ≃ Kˣ) :
    ∏ i, (X - C (listing e i)) = X ^ (q - 1) - C (1 : K) := by
  have hq' : 1 < q := hq ▸ Fintype.one_lt_card
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ (Function.injective_id (α := K))
  · intro x
    simp only [id_eq, eval_prod, eval_sub, eval_X, eval_C, eval_pow]
    by_cases hx : x = 0
    · subst x
      have he : Even (q - 1) := by rw [Nat.even_iff]; rw [Nat.odd_iff] at ho; omega
      simp only [zero_sub, prod_neg, card_univ, Fintype.card_fin, he.neg_one_pow,
        prove_claim_7 K q hq ho hm e, one_mul, zero_pow (show q - 1 ≠ 0 by omega)]
    · obtain ⟨i, hi⟩ := e.surjective (Units.mk0 x hx)
      rw [field_pow hq hx, sub_self]
      exact prod_eq_zero (mem_univ i) (by simp [listing, hi])
  · rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _), natDegree_X_pow_sub_C,
      hq]
    simp
    omega

open Polynomial in
theorem diff_at_root {K : Type*} [Field K] [Fintype K] {q : ℕ}
    (hq : Fintype.card K = q) (ho : Odd q) (hm : q % 3 = 2)
    (e : Fin (q - 1) ≃ Kˣ) (j : Fin (q - 1)) :
    ∏ i ∈ univ.erase j, (listing e j - listing e i) = -1 / listing e j := by
  have he := field_roots_product hq ho hm e
  rw [← prod_erase_mul _ _ (mem_univ j)] at he
  have h := congrArg (fun P : K[X] => eval (listing e j) (derivative P)) he
  have hn : 1 ≤ q := hq ▸ Fintype.card_pos
  have hz : (q : K) = 0 := by rw [← hq]; exact FiniteField.cast_card_eq_zero K
  rw [derivative_mul, derivative_X_sub_C, derivative_sub, derivative_X_pow, derivative_C,
    Nat.cast_sub hn, hz, Nat.cast_one, zero_sub] at h
  simpa only [eval_add, eval_mul, eval_sub, eval_X, sub_self, mul_zero, eval_zero,
    zero_add, sub_zero, mul_one, eval_one, eval_C, eval_prod, eval_pow,
    show q - 1 - 1 = q - 2 by omega, field_inverse hq (listing_ne e j), div_eq_mul_inv] using h

theorem half_sign {K : Type*} [Field K] {n : ℕ} (he : Even n) :
    (-1 : K) ^ (n * (n - 1) / 2) = (-1 : K) ^ (n / 2) := by
  by_cases hz : n = 0
  · simp [hz]
  have ho : Odd (n - 1) := by rw [Nat.odd_iff]; rw [Nat.even_iff] at he; omega
  rw [mul_comm n, Nat.mul_div_assoc _ (even_iff_two_dvd.mp he), pow_mul, ho.neg_one_pow]

theorem directed_pairs {K : Type*} [Field K] {n : ℕ} (he : Even n) (x : Fin n → K) :
    (∏ j, ∏ i ∈ univ.erase j, (x j - x i)) =
    (-1 : K) ^ (n / 2) * (∏ i, ∏ j ∈ Ioi i, (x j - x i)) ^ 2 := by
  have hs (j : Fin n) : ∏ i ∈ univ.erase j, (x j - x i) =
      (∏ i ∈ Iio j, (x j - x i)) * ∏ i ∈ Ioi j, (x j - x i) := by
    have hset : univ.erase j = Iio j ∪ Ioi j := by
      ext i
      simp only [mem_erase, mem_univ, and_true, mem_union, mem_Iio, mem_Ioi, ne_iff_lt_or_gt]
    rw [hset, prod_union]
    exact disjoint_left.mpr fun i hi hj => (not_lt_of_ge (mem_Iio.mp hi).le) (mem_Ioi.mp hj)
  have hflip : (∏ j, ∏ i ∈ Iio j, (x j - x i)) =
      ∏ i, ∏ j ∈ Ioi i, (x j - x i) := prod_comm' (by simp)
  have hneg : (∏ j, ∏ i ∈ Ioi j, (x j - x i)) =
      ∏ i, ∏ j ∈ Iio i, -(x i - x j) := by
    simp only [neg_sub]
    exact prod_comm' (by simp)
  simp_rw [hs]
  rw [prod_mul_distrib, hneg]
  simp only [prod_neg, Fin.card_Iio, prod_mul_distrib, prod_pow_eq_pow_sum, index_total,
    half_sign he, hflip]
  ring

/-- The two Vandermonde products differ by the sign of inversion.
    The product over ordered pairs is evaluated by the derivative of S. -/
theorem prove_claim_9 : claim_9 := by
  intro K _ _ q hq ho hm e
  classical
  have hq' : 1 < q := hq ▸ Fintype.one_lt_card
  let _ : NeZero (q - 1) := ⟨by omega⟩
  have he : Even (q - 1) := by rw [Nat.even_iff]; have := Nat.odd_iff.mp ho; omega
  let σ := e.symm.permCongr (Equiv.inv Kˣ)
  have hs : sign σ = (-1 : ℤˣ) ^ ((q + 1) / 2) := by
    rw [show sign σ = sign (Equiv.inv Kˣ) from sign_permCongr e.symm _]
    exact (prove_claim_6 K q hq ho).1.trans (prove_claim_6 K q hq ho).2
  have hinv (i : Fin (q - 1)) : listing e (σ i) = 1 / listing e i := by
    simp [listing, σ, Equiv.permCongr_apply, one_div]
  have hinvprod := σ.prod_Ioi_comp_eq_sign_mul_prod
    (f := fun i j => listing e j - listing e i) (by intro i j; rw [neg_sub])
  simp only [hinv, hs, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    Int.cast_pow, Int.cast_neg, Int.cast_one] at hinvprod
  have hd := directed_pairs he (listing e)
  simp_rw [diff_at_root hq ho hm e] at hd
  rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, he.neg_one_pow,
    prove_claim_7 K q hq ho hm e, div_neg, div_one] at hd
  simp only [prod_mul_distrib]
  rw [hinvprod, show (q + 1) / 2 = (q - 1) / 2 + 1 by omega, pow_succ]
  linear_combination hd

theorem minus_den_ne {K : Type*} [Field K] [Fintype K] {q : ℕ}
    (hq : Fintype.card K = q) (ho : Odd q) (hm : q % 3 = 2)
    (x y : K) (hy : y ≠ 0) : entryDen x y ≠ 0 := by
  have h : entryDen x y = ((-x / y) ^ 2 + -x / y + 1) * y ^ 2 := by
    unfold entryDen
    field_simp
    ring
  rw [h]
  exact mul_ne_zero (quad_ne hq ho hm _) (pow_ne_zero _ hy)

theorem plus_entry {K : Type*} [Field K] [Fintype K] {q : ℕ}
    (hq : Fintype.card K = q) (ho : Odd q) (hm : q % 3 = 2)
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    1 / entryDen (-x) y = (1 / y ^ 2) * polyH q (x / y) := by
  rw [← GH_equal hq ho hm (div_ne_zero hx hy), ← prove_claim_3 K q hq ho hm,
    field_inverse hq (quad_ne hq ho hm (x / y)), one_div, one_div, ← mul_inv]
  congr 1
  unfold entryDen
  field_simp
  ring

theorem prove_claim_8 : claim_8 := by
  intro K _ _ q hq ho hm e
  let σ := e.symm.permCongr (Equiv.neg Kˣ)
  have he : Even (q - 1) := by rw [Nat.even_iff]; have := Nat.odd_iff.mp ho; omega
  have hs (i : Fin (q - 1)) : listing e (σ i) = -listing e i := by
    simp [listing, σ, Equiv.permCongr_apply]
  have hsign := scale_sign (listing_inj e) σ (-1) (by intro i; rw [hs, neg_one_mul])
  rw [half_sign he] at hsign
  let A := Matrix.of fun i j => polyH q (listing e i / listing e j)
  have heq : sunMatrix (listing e) =
      (Matrix.of fun i j => (1 / listing e j ^ 2) * A i j).submatrix σ id := by
    ext i j
    rw [submatrix_apply, id_eq, of_apply]
    change 1 / entryDen (listing e i) (listing e j) = _ * polyH q (listing e (σ i) / listing e j)
    rw [← plus_entry hq ho hm (listing_ne e (σ i)) (listing_ne e j), hs, neg_neg]
  rw [heq, det_permute, det_mul_row (fun j => 1 / listing e j ^ 2) A, hsign,
    prod_div_distrib, prod_const_one, prod_pow, prove_claim_7 K q hq ho hm e]
  simp [A]

theorem coeff_product {K : Type*} [Field K] [Fintype K] {q : ℕ}
    (hq : Fintype.card K = q) (ho : Odd q) (hm : q % 3 = 2) :
    ∏ i : Fin (q - 1), ((1 / 3 : K) * (weight i.val : K)) = (-2 : K) ^ ((q - 2) / 3) := by
  have h : 2 < q := by have := Nat.odd_iff.mp ho; omega
  have h3 := (char_conditions hq ho hm).2.2
  have hp : IsPrimePow q := hq ▸ FiniteField.isPrimePow_card K
  have hw : weight (q - 2) = 1 := by rw [weights, ite_eq_right (by omega)]
  have hw0 : weight 0 = 1 := by rw [weights]; decide
  have he : ∏ i ∈ range (q - 1), weight i = (-2 : ℤ) ^ ((q - 2) / 3) := by
    rw [show q - 1 = q - 2 + 1 by omega, prod_range_succ, hw, mul_one,
      ← prod_range_mul_prod_Ico _ (show 1 ≤ q - 2 by omega), prod_range_one, hw0, one_mul]
    have hc := prod_Ico_add' chiPair 1 (q - 2) 1
    rw [Ico_add_one_right_eq_Icc] at hc
    exact hc.trans (prove_claim_10 q hp ho hm)
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, div_pow,
    one_pow, field_pow hq h3, div_one, one_mul, ← Int.cast_prod,
    Fin.prod_univ_eq_prod_range weight, he, Int.cast_pow, Int.cast_neg, Int.cast_ofNat]

theorem H_determinant {K : Type*} [Field K] [Fintype K] {q : ℕ}
    (hq : Fintype.card K = q) (ho : Odd q) (hm : q % 3 = 2) (e : Fin (q - 1) ≃ Kˣ) :
    (Matrix.of fun i j => polyH q (listing e i / listing e j)).det =
      (-2 : K) ^ ((q - 2) / 3) := by
  have h : 2 < q := by have := Nat.odd_iff.mp ho; omega
  let p := fun i : Fin (q - 1) => (1 / 3 : K) * (weight i.val : K)
  let Y := fun j => 1 / listing e j
  have hentry (i j : Fin (q - 1)) :
      polyH q (listing e i / listing e j) =
      ∑ k : Fin (q - 1), p k * (listing e i * Y j) ^ k.val := by
    rw [H_expansion hm h, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    simp only [p, Y, mul_assoc, mul_one_div]
  simp_rw [hentry]
  rw [prove_claim_4 K (q - 1) (by omega) p (listing e) Y, prove_claim_9 K q hq ho hm e,
    mul_one]
  exact coeff_product hq ho hm

theorem prove_claim_1 : claim_1 := by
  intro K _ _ q hq ho hm e
  have hodd : Odd ((q - 2) / 3) := by rw [Nat.odd_iff] at ho ⊢; omega
  refine ⟨fun i j => minus_den_ne hq ho hm _ _ (listing_ne e j), ?_⟩
  have heq : (sunMatrix (listing e)).det =
      (-1 : K) ^ ((q + 1) / 2) * 2 ^ ((q - 2) / 3) := by
    rw [prove_claim_8 K q hq ho hm e, H_determinant hq ho hm e,
      show ((-2 : K)) = -1 * 2 by ring, mul_pow, hodd.neg_one_pow,
      show (q + 1) / 2 = (q - 1) / 2 + 1 by omega, pow_succ, mul_assoc]
  refine ⟨heq, ?_⟩
  rw [heq]
  let F : Subfield K := ⊥
  have h2 : (2 : K) ∈ F := by rw [← one_add_one_eq_two]; exact F.add_mem F.one_mem F.one_mem
  exact F.mul_mem (F.pow_mem (F.neg_mem F.one_mem) _) (F.pow_mem h2 _)

theorem prime_enumeration (p : ℕ) [Fact p.Prime] :
    ∃ e : Fin (p - 1) ≃ (ZMod p)ˣ, listing e = primeList p := by
  have hv (i : Fin (p - 1)) : (primeList p i).val = i.val + 1 :=
    ZMod.val_natCast_of_lt (by omega)
  have hn (i : Fin (p - 1)) : primeList p i ≠ 0 := (ZMod.val_ne_zero _).mp (by rw [hv]; omega)
  let f := fun i => Units.mk0 (primeList p i) (hn i)
  have hf : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, by rw [Fintype.card_fin, Fintype.card_units, ZMod.card]⟩
    intro i j hij
    have hc : (primeList p i).val = (primeList p j).val :=
      congrArg (fun u : (ZMod p)ˣ => (u : ZMod p).val) hij
    rw [hv, hv] at hc
    exact Fin.ext (Nat.succ.inj hc)
  exact ⟨Equiv.ofBijective f hf, rfl⟩

theorem prime_det (p : ℕ) [Fact p.Prime] (ho : Odd p) (hm : p % 3 = 2) :
    (∀ i j, entryDen (primeList p i) (primeList p j) ≠ 0) ∧
    (sunMatrix (primeList p)).det = (-1 : ZMod p) ^ ((p + 1) / 2) * 2 ^ ((p - 2) / 3) := by
  obtain ⟨e, he⟩ := prime_enumeration p
  obtain ⟨hn, hd, _⟩ := prove_claim_1 (ZMod p) p (ZMod.card p) ho hm e
  rw [he] at hn hd
  exact ⟨hn, hd⟩

theorem prove_claim_2 : claim_2 := by
  intro p _ ho hm
  have hp := (Fact.out : Nat.Prime p).two_le
  have hodd := Nat.odd_iff.mp ho
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero hc
  obtain ⟨hn, hd⟩ := prime_det p ho hm
  have hdet : (sunMatrix (primeList p)).det ≠ 0 := by
    rw [hd]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ h2)
  have hχ : quadraticChar (ZMod p) (sunMatrix (primeList p)).det =
      quadraticChar (ZMod p) 2 := by
    have hs : (quadraticChar (ZMod p) (-1)) ^ ((p + 1) / 2) = 1 := by
      rw [quadraticChar_neg_one hc, ZMod.card, ZMod.χ₄_nat_eq_if_mod_four,
        ite_eq_right (by omega)]
      by_cases h4 : p % 4 = 1
      · rw [ite_eq_left h4, one_pow]
      · rw [ite_eq_right h4]
        exact Even.neg_one_pow (by rw [Nat.even_iff]; omega)
    rw [hd, map_mul, map_pow, map_pow, hs, one_mul]
    have h : Odd ((p - 2) / 3) := by rw [Nat.odd_iff]; omega
    rcases quadraticChar_dichotomy h2 with hc' | hc'
    · rw [hc', one_pow]
    · rw [hc', h.neg_one_pow]
  refine ⟨hn, mul_ne_zero h2 hdet, (quadraticChar_one_iff_isSquare (mul_ne_zero h2 hdet)).mp ?_⟩
  rw [map_mul, hχ, ← pow_two, quadraticChar_sq_one h2]

/-- The scalar interpretation of the two examples is explicitly separated
    from the matrix symbol printed on the left in Remark 1.1. -/
def ratMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  sunMatrix (fun i => ((i.val + 1 : ℕ) : ℚ))

def reading_11 : Prop :=
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  (ratMatrix 4).det = 11 / 596232 ∧
  (596232 : ZMod 5) ≠ 0 ∧
  (sunMatrix (primeList 5)).det = 11 / 596232 ∧
  (11 / 596232 : ZMod 5) = 1 / 2 ∧ (1 / 2 : ZMod 5) = -2

def reading_12 : Prop :=
  letI : Fact (Nat.Prime 11) := ⟨by decide⟩
  (ratMatrix 10).det =
    393106620416000000 / 23008992710579652367225919172202284572822491031943 ∧
  (23008992710579652367225919172202284572822491031943 : ZMod 11) ≠ 0 ∧
  (sunMatrix (primeList 11)).det =
    393106620416000000 / 23008992710579652367225919172202284572822491031943 ∧
  (393106620416000000 / 23008992710579652367225919172202284572822491031943 : ZMod 11) =
    4 / 6 ∧ (4 / 6 : ZMod 11) = 2 ^ 3

/-- A lower triangular matrix of row operations turns T into an upper
    triangular matrix. Check the zeros and pivots, then cancel its determinant. -/
theorem check_elimination {n : ℕ} (L : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ)
    (v : ℚ) (hl : ∀ i j, (if i < j then L i j else 0) = 0)
    (hu : ∀ i j, j ≤ i →
      (∑ k, L i k * ratMatrix n k j) = if i = j then d i else 0)
    (hn : (∏ i, L i i) ≠ 0) (hp : (∏ i, L i i) * v = ∏ i, d i) :
    (ratMatrix n).det = v := by
  have hL : L.IsLowerTriangular := by
    intro i j hij
    have h : i < j := hij
    simpa only [ite_eq_left h] using hl i j
  have hU : (L * ratMatrix n).IsUpperTriangular := by
    intro i j hij
    have hji : j < i := hij
    rw [Matrix.mul_apply, hu i j hji.le, ite_eq_right (ne_of_gt hji)]
  apply mul_left_cancel₀ hn
  rw [hp, ← det_of_isLowerTriangular L hL, ← det_mul, det_of_isUpperTriangular hU]
  apply prod_congr rfl
  intro i _
  rw [Matrix.mul_apply, hu i i le_rfl, ite_eq_left rfl]

def elim4 : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1, 0, 0, 0;
    -1, 3, 0, 0;
    3, -24, 35, 0;
    -5, 54, -189, 182]

def pivots4 : Fin 4 → ℚ :=
  ![1,
    5/12,
    8/9,
    99/104]

set_option maxHeartbeats 2000000 in
theorem exact4 : (ratMatrix 4).det = 11 / 596232 := by
  apply check_elimination elim4 pivots4
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def elim10 : Matrix (Fin 10) (Fin 10) ℚ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 3, 0, 0, 0, 0, 0, 0, 0, 0;
    3, -24, 35, 0, 0, 0, 0, 0, 0, 0;
    -5, 54, -189, 182, 0, 0, 0, 0, 0, 0;
    11, -144, 756, -1664, 1197, 0, 0, 0, 0, 0;
    -99, 1380, -9170, 31200, -49875, 28644, 0, 0, 0, 0;
    3899, -58464, 445095, -1980160, 4937625, -6187104, 2957669, 0, 0, 0;
    -2911, 44376, -371385, 1966640, -6533625, 12796056, -13175071, 5394480, 0, 0;
    1123, -17792, 158088, -945152, 3823750, -10082688, 16215472, -14163968, 5071967, 0;
    -336589, 5348592, -49825692, 324689664, -1513714230, 4930559424, -10738696332, 14627837952, -11092391829, 3529511440]

def pivots10 : Fin 10 → ℚ :=
  ![1,
    5/12,
    8/9,
    99/104,
    4576/3325,
    44200/5859,
    186048000/1013467,
    29325/364,
    447488000/24166431,
    62239104/19513]

set_option maxHeartbeats 5000000 in
theorem exact10 : (ratMatrix 10).det =
    393106620416000000 / 23008992710579652367225919172202284572822491031943 := by
  apply check_elimination elim10 pivots10
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem prove_reading_11 : reading_11 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  unfold reading_11
  refine ⟨exact4, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · rw [(prime_det 5 (by decide) (by decide)).2]
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem prove_reading_12 : reading_12 := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  unfold reading_12
  refine ⟨exact10, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · rw [(prime_det 11 (by decide) (by decide)).2]
    decide +kernel
  · decide +kernel
  · decide +kernel

end Audit.A3912
