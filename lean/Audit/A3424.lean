import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.IsPrimePow
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic

set_option autoImplicit false

namespace Audit.A3424

def qCoset (q m i : ℕ) : Finset ℕ :=
  (Finset.range m).image (fun j => (i * q ^ j) % (q ^ m - 1))

def isCosetLeader (q m i : ℕ) : Prop :=
  i < q ^ m - 1 ∧ ∀ x ∈ qCoset q m i, i ≤ x

def delta1 (q m : ℕ) : ℕ := (q - 1) * q ^ (m - 1) - 1

def delta2 (q m : ℕ) : ℕ := (q - 1) * q ^ (m - 1) - 1 - q ^ ((m - 1) / 2)

def delta3 (q m : ℕ) : ℕ := (q - 1) * q ^ (m - 1) - 1 - q ^ ((m + 1) / 2)

theorem q_ge_two_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) : 2 ≤ q :=
  hq.two_le

theorem two_lt_pow_sub_one {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) : 2 < q ^ m - 1 := by
  have h1 : 4 ≤ q ^ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
      _ ≤ q ^ m := Nat.pow_le_pow_right (by omega) hm
  omega

theorem pow_mod_n_eq_one {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) :
    q ^ m % (q ^ m - 1) = 1 := by
  have hn : 2 < q ^ m - 1 := two_lt_pow_sub_one hq hm
  have hq1 : q ^ m = (q ^ m - 1) + 1 := by omega
  have h1 : q ^ m % (q ^ m - 1) = ((q ^ m - 1) + 1) % (q ^ m - 1) := congrArg (· % (q ^ m - 1)) hq1
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

theorem pow_add_mul_mod {q m a j : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) :
    (a * q ^ (j + m)) % (q ^ m - 1) = (a * q ^ j) % (q ^ m - 1) := by
  rw [pow_add, ← mul_assoc, Nat.mul_mod, pow_mod_n_eq_one hq hm, mul_one, Nat.mod_mod]

theorem pow_ge_mod {q m k : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) (hk : m ≤ k) :
    q ^ k % (q ^ m - 1) = q ^ (k - m) % (q ^ m - 1) := by
  have h := pow_add_mul_mod (a := 1) (j := k - m) hq hm
  rw [one_mul, one_mul, Nat.sub_add_cancel hk] at h
  exact h

theorem coprime_q_n {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) :
    Nat.Coprime q (q ^ m - 1) := by
  have h1 : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
  have hcop : Nat.Coprime (q ^ m) (q ^ m - 1) := by
    have : q ^ m = (q ^ m - 1) + 1 := by omega
    rw [this]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  exact hcop.coprime_dvd_left (dvd_pow_self q (by omega))

theorem mul_pow_mod_pos {q m y j : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m)
    (hy0 : 0 < y) (hyn : y < q ^ m - 1) :
    0 < (y * q ^ j) % (q ^ m - 1) := by
  by_contra h
  have h0 : (y * q ^ j) % (q ^ m - 1) = 0 := by omega
  have hdvd : (q ^ m - 1) ∣ y * q ^ j := Nat.dvd_of_mod_eq_zero h0
  have hcop : Nat.Coprime (q ^ m - 1) (q ^ j) := ((coprime_q_n hq hm).pow_left j).symm
  have hdvd_y : (q ^ m - 1) ∣ y := hcop.dvd_of_dvd_mul_right hdvd
  exact Nat.not_lt.mpr (Nat.le_of_dvd hy0 hdvd_y) hyn

theorem comp_mul_mod {q m x j : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m)
    (hx0 : 0 < x) (hxn : x < q ^ m - 1) :
    (x * q ^ j) % (q ^ m - 1) + ((q ^ m - 1 - x) * q ^ j) % (q ^ m - 1) = q ^ m - 1 := by
  set n := q ^ m - 1
  have hn : 2 < n := two_lt_pow_sub_one hq hm
  have hy0 : 0 < n - x := by omega
  have hyn : n - x < n := by omega
  have ha : 0 < (x * q ^ j) % n := mul_pow_mod_pos hq hm hx0 hxn
  have hb : 0 < ((n - x) * q ^ j) % n := mul_pow_mod_pos hq hm hy0 hyn
  have ha' : (x * q ^ j) % n < n := Nat.mod_lt _ (by omega)
  have hb' : ((n - x) * q ^ j) % n < n := Nat.mod_lt _ (by omega)
  have hsum : ((x * q ^ j) % n + ((n - x) * q ^ j) % n) % n = 0 := by
    rw [← Nat.add_mod, ← add_mul, Nat.add_sub_cancel' (le_of_lt hxn), Nat.mul_mod_right]
  have hdvd : n ∣ (x * q ^ j) % n + ((n - x) * q ^ j) % n := Nat.dvd_of_mod_eq_zero hsum
  obtain ⟨k, hk⟩ := hdvd
  have hk1 : k = 1 := by nlinarith
  rw [hk1, mul_one] at hk
  exact hk

theorem isCosetLeader_iff_comp_max {q m x : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m)
    (hx0 : 0 < x) (hxn : x < q ^ m - 1) :
    isCosetLeader q m x ↔ ∀ j < m, ((q ^ m - 1 - x) * q ^ j) % (q ^ m - 1) ≤ q ^ m - 1 - x := by
  constructor
  · intro ⟨_, hmin⟩ j hj
    have hmem : (x * q ^ j) % (q ^ m - 1) ∈ qCoset q m x :=
      Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
    have hle := hmin _ hmem
    have hcomp := comp_mul_mod (j := j) hq hm hx0 hxn
    omega
  · intro hmax
    refine ⟨hxn, ?_⟩
    intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    have hj' := Finset.mem_range.mp hj
    have hle := hmax j hj'
    have hcomp := comp_mul_mod (j := j) hq hm hx0 hxn
    omega

theorem card_qCoset_eq_comp {q m x : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m)
    (hx0 : 0 < x) (hxn : x < q ^ m - 1) :
    (qCoset q m x).card =
      ((Finset.range m).image (fun j => ((q ^ m - 1 - x) * q ^ j) % (q ^ m - 1))).card := by
  have h1 : qCoset q m x =
      ((Finset.range m).image (fun j => ((q ^ m - 1 - x) * q ^ j) % (q ^ m - 1))).image
        (fun z => (q ^ m - 1) - z) := by
    ext a
    simp only [qCoset, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨((q ^ m - 1 - x) * q ^ j) % (q ^ m - 1), ⟨j, hj, rfl⟩, ?_⟩
      have hc := comp_mul_mod (j := j) hq hm hx0 hxn
      omega
    · rintro ⟨z, ⟨j, hj, rfl⟩, rfl⟩
      refine ⟨j, hj, ?_⟩
      have hc := comp_mul_mod (j := j) hq hm hx0 hxn
      omega
  rw [h1]
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  dsimp only at hab
  obtain ⟨ja, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨jb, _, rfl⟩ := Finset.mem_image.mp hb
  have hn : 0 < q ^ m - 1 := by have := two_lt_pow_sub_one hq hm; omega
  have ha' : ((q ^ m - 1 - x) * q ^ ja) % (q ^ m - 1) < q ^ m - 1 := Nat.mod_lt _ hn
  have hb' : ((q ^ m - 1 - x) * q ^ jb) % (q ^ m - 1) < q ^ m - 1 := Nat.mod_lt _ hn
  omega

theorem comp_delta1 {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) :
    q ^ m - 1 - delta1 q m = q ^ (m - 1) := by
  have hqm : q ^ m = q * q ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ']
  have hge : 1 ≤ (q - 1) * q ^ (m - 1) := by
    have h1 : 1 ≤ q - 1 := by omega
    have h2 : 1 ≤ q ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hsub : (q - 1) * q ^ (m - 1) + q ^ (m - 1) = q ^ m := by
    rw [hqm, ← add_one_mul, Nat.sub_add_cancel (by omega)]
  unfold delta1
  omega

theorem delta1_bounds {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) :
    0 < delta1 q m ∧ delta1 q m < q ^ m - 1 := by
  have hqm : q ^ m = q * q ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ']
  have hpow : 2 ≤ q ^ (m - 1) := by
    calc 2 ≤ q := hq
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hq1 : 1 ≤ q - 1 := by omega
  have hmul : 2 ≤ (q - 1) * q ^ (m - 1) := by nlinarith
  have hsub : (q - 1) * q ^ (m - 1) + q ^ (m - 1) = q ^ m := by
    rw [hqm, ← add_one_mul, Nat.sub_add_cancel (by omega)]
  unfold delta1
  omega

theorem lemma1_full {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) :
    isCosetLeader q m (delta1 q m) ∧
    (∀ x : ℕ, isCosetLeader q m x → x ≤ delta1 q m) ∧
    (qCoset q m (delta1 q m)).card = m := by
  set n := q ^ m - 1
  have hn : 2 < n := two_lt_pow_sub_one hq hm
  obtain ⟨hd1_pos, hd1_lt⟩ := delta1_bounds hq hm
  have hcd1 : n - delta1 q m = q ^ (m - 1) := comp_delta1 hq hm
  have hpow_lt : ∀ j < m, q ^ j < n := by
    intro j hj
    have h1 : q ^ j ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : q * q ^ (m - 1) = q ^ m := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have h3 : 2 ≤ q ^ (m - 1) := by
      calc 2 ≤ q := hq
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : n + 1 = q ^ m := by omega
    nlinarith
  have horb : ∀ j < m, (q ^ (m - 1) * q ^ j) % n = if j = 0 then q ^ (m - 1) else q ^ (j - 1) := by
    intro j hj
    split_ifs with h0
    · subst h0; rw [pow_zero, mul_one, Nat.mod_eq_of_lt (hpow_lt (m - 1) (by omega))]
    · have hge : m ≤ (m - 1) + j := by omega
      rw [← pow_add, pow_ge_mod hq hm hge]
      have heq : m - 1 + j - m = j - 1 := by omega
      rw [heq, Nat.mod_eq_of_lt (hpow_lt (j - 1) (by omega))]
  refine ⟨?_, ?_, ?_⟩
  · rw [isCosetLeader_iff_comp_max hq hm hd1_pos hd1_lt, hcd1]
    intro j hj
    rw [horb j hj]
    split_ifs
    · exact le_refl _
    · exact Nat.pow_le_pow_right (by omega) (by omega)
  · intro x hx
    by_contra hgt
    push_neg at hgt
    have hx0 : 0 < x := by omega
    have hxn : x < n := hx.1
    rw [isCosetLeader_iff_comp_max hq hm hx0 hxn] at hx
    set y := n - x
    have hy0 : 0 < y := by omega
    have hylt : y < q ^ (m - 1) := by omega
    have hqy_lt : y * q < n := by
      have hqm : q ^ m = q * q ^ (m - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have h4 : n + 1 = q ^ m := by omega
      nlinarith
    have hstep := hx 1 (by omega)
    change (y * q ^ 1) % n ≤ y at hstep
    rw [pow_one, Nat.mod_eq_of_lt hqy_lt] at hstep
    nlinarith
  · rw [card_qCoset_eq_comp hq hm hd1_pos hd1_lt, hcd1]
    have himg : (Finset.range m).image (fun j => (q ^ (m - 1) * q ^ j) % n) =
        (Finset.range m).image (fun j => q ^ j) := by
      ext z
      simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rw [horb j hj]
        split_ifs with h0
        · exact ⟨m - 1, by omega, rfl⟩
        · exact ⟨j - 1, by omega, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        by_cases hj2 : j = m - 1
        · subst hj2; refine ⟨0, by omega, ?_⟩; rw [horb 0 (by omega)]; simp
        · refine ⟨j + 1, by omega, ?_⟩; rw [horb (j + 1) (by omega)]; simp
    rw [himg, Finset.card_image_of_injOn, Finset.card_range]
    intro a _ b _ hab
    exact Nat.pow_right_injective hq hab

theorem comp_delta2 {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) :
    q ^ m - 1 - delta2 q m = q ^ (m - 1) + q ^ ((m - 1) / 2) := by
  have h1 := comp_delta1 hq hm
  have hd1_le : delta1 q m ≤ q ^ m - 1 := le_of_lt (delta1_bounds hq hm).2
  have hpow : q ^ ((m - 1) / 2) ≤ delta1 q m := by
    have hq1 : 1 ≤ q - 1 := by omega
    unfold delta1
    by_cases hm2 : m = 2
    · subst hm2
      have h2 : 2 ≤ (q - 1) * q := by nlinarith
      simp only [Nat.reduceSub, Nat.reduceDiv, pow_zero, pow_one]
      omega
    · have hle : 2 * q ^ ((m - 1) / 2) ≤ q ^ (m - 1) := by
        calc 2 * q ^ ((m - 1) / 2) ≤ q * q ^ ((m - 1) / 2) := Nat.mul_le_mul_right _ hq
          _ = q ^ ((m - 1) / 2 + 1) := (pow_succ' q _).symm
          _ ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hge1 : 1 ≤ q ^ ((m - 1) / 2) := Nat.one_le_pow _ _ (by omega)
      have hmul : q ^ (m - 1) ≤ (q - 1) * q ^ (m - 1) := Nat.le_mul_of_pos_left _ hq1
      omega
  have hd2 : delta2 q m = delta1 q m - q ^ ((m - 1) / 2) := rfl
  rw [hd2]
  omega

theorem sum_two_pows_lt_n {q m a b : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m)
    (ha : a < m) (hb : b < m) (hne : a ≠ b) :
    q ^ a + q ^ b < q ^ m - 1 ∨ (q = 2 ∧ m = 2) := by
  by_cases h22 : q = 2 ∧ m = 2
  · exact Or.inr h22
  · left
    have hmax : max a b ≤ m - 1 := by omega
    have hmin : min a b ≤ m - 2 := by omega
    have h1 : q ^ a + q ^ b = q ^ (max a b) + q ^ (min a b) := by
      rcases le_total a b with h | h
      · rw [max_eq_right h, min_eq_left h, add_comm]
      · rw [max_eq_left h, min_eq_right h]
    rw [h1]
    have hle1 : q ^ (max a b) ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) hmax
    have hle2 : q ^ (min a b) ≤ q ^ (m - 2) := Nat.pow_le_pow_right (by omega) hmin
    have hqm : q ^ m = q * q ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hqm1 : q ^ (m - 1) = q * q ^ (m - 2) := by
      rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
    have hn1 : (q ^ m - 1) + 1 = q ^ m := by
      have := two_lt_pow_sub_one hq hm; omega
    by_cases hq2 : q = 2
    · subst hq2
      have hm3 : 3 ≤ m := by omega
      have h2m2 : 2 ≤ 2 ^ (m - 2) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (m - 2) := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    · have hq3 : 3 ≤ q := by omega
      have hpos : 1 ≤ q ^ (m - 2) := Nat.one_le_pow _ _ (by omega)
      nlinarith

theorem sum_two_pows_inj {q a b c d : ℕ} (hq : 2 ≤ q)
    (hab : a < b) (hcd : c < d) (heq : q ^ a + q ^ b = q ^ c + q ^ d) :
    a = c ∧ b = d := by
  have hbd : b = d := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : q ^ a < q ^ b := Nat.pow_lt_pow_right (by omega) hab
      have h2 : 2 * q ^ b ≤ q ^ d := by
        calc 2 * q ^ b ≤ q * q ^ b := Nat.mul_le_mul_right _ hq
          _ = q ^ (b + 1) := (pow_succ' q b).symm
          _ ≤ q ^ d := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · have h1 : q ^ c < q ^ d := Nat.pow_lt_pow_right (by omega) hcd
      have h2 : 2 * q ^ d ≤ q ^ b := by
        calc 2 * q ^ d ≤ q * q ^ d := Nat.mul_le_mul_right _ hq
          _ = q ^ (d + 1) := (pow_succ' q d).symm
          _ ≤ q ^ b := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  subst hbd
  have hac : q ^ a = q ^ c := by omega
  exact ⟨Nat.pow_right_injective hq hac, rfl⟩

theorem lemma3_full {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) :
    isCosetLeader q m (delta2 q m) ∧
    delta2 q m < delta1 q m ∧
    (∀ x : ℕ, isCosetLeader q m x → x < delta1 q m → x ≤ delta2 q m) ∧
    (Odd m → (qCoset q m (delta2 q m)).card = m) ∧
    (Even m → (qCoset q m (delta2 q m)).card = m / 2) := by
  by_cases h22 : q = 2 ∧ m = 2
  · obtain ⟨rfl, rfl⟩ := h22
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨by decide, ?_⟩
      intro x hx
      simp [qCoset, delta2] at hx ⊢
    · decide
    · intro x _ hx; unfold delta1 delta2 at *; omega
    · intro h; exfalso; obtain ⟨k, hk⟩ := h; omega
    · intro _; decide
  set n := q ^ m - 1
  set k := (m - 1) / 2
  have hn : 2 < n := two_lt_pow_sub_one hq hm
  have hcd1 : n - delta1 q m = q ^ (m - 1) := comp_delta1 hq hm
  have hcd2 : n - delta2 q m = q ^ (m - 1) + q ^ k := comp_delta2 hq hm
  have hsum_lt : ∀ a b, a < m → b < m → a ≠ b → q ^ a + q ^ b < n := by
    intro a b ha hb hne
    rcases sum_two_pows_lt_n hq hm ha hb hne with h | h
    · exact h
    · exact (h22 h).elim
  have hd2_lt_d1 : delta2 q m < delta1 q m := by
    have : 0 < q ^ k := Nat.pos_of_ne_zero (by positivity)
    omega
  have hd2_lt_n : delta2 q m < n := lt_trans hd2_lt_d1 (delta1_bounds hq hm).2
  have hd2_pos : 0 < delta2 q m := by
    have hlt := hsum_lt (m - 1) k (by omega) (by omega) (by omega)
    omega
  -- Orbit formula for y2 = q^(m-1) + q^k
  have horb : ∀ j < m, ((q ^ (m - 1) + q ^ k) * q ^ j) % n =
      q ^ ((m - 1 + j) % m) + q ^ ((k + j) % m) := by
    intro j hj
    have ha : (m - 1 + j) % m < m := Nat.mod_lt _ (by omega)
    have hb : (k + j) % m < m := Nat.mod_lt _ (by omega)
    have hne : (m - 1 + j) % m ≠ (k + j) % m := by
      intro heq
      have h1 : (m - 1 + j) % m = if j = 0 then m - 1 else j - 1 := by
        split_ifs with h0
        · subst h0; simp [Nat.mod_eq_of_lt (by omega : m - 1 < m)]
        · have : m - 1 + j = m + (j - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have h2 : (k + j) % m = if k + j < m then k + j else k + j - m := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have heq2 : k + j = m + (k + j - m) := by omega
          calc (k + j) % m = (m + (k + j - m)) % m := congrArg (· % m) heq2
            _ = (k + j - m) % m := Nat.add_mod_left _ _
            _ = k + j - m := Nat.mod_eq_of_lt (by omega)
      rw [h1, h2] at heq
      split_ifs at heq <;> omega
    have hmod_pow : ∀ e < 2 * m, q ^ e % n = q ^ (e % m) % n := by
      intro e he
      by_cases hlt : e < m
      · rw [Nat.mod_eq_of_lt hlt]
      · rw [pow_ge_mod hq hm (by omega)]
        have : e % m = e - m := by
          conv_lhs => rw [show e = m + (e - m) by omega]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [this]
    rw [add_mul, ← pow_add, ← pow_add, Nat.add_mod,
      hmod_pow (m - 1 + j) (by omega), hmod_pow (k + j) (by omega),
      ← Nat.add_mod, Nat.mod_eq_of_lt (hsum_lt _ _ ha hb hne)]
  refine ⟨?_, hd2_lt_d1, ?_, ?_, ?_⟩
  · -- delta2 is a coset leader
    rw [isCosetLeader_iff_comp_max hq hm hd2_pos hd2_lt_n, hcd2]
    intro j hj
    rw [horb j hj]
    set a := (m - 1 + j) % m
    set b := (k + j) % m
    have ha : a < m := Nat.mod_lt _ (by omega)
    have hb : b < m := Nat.mod_lt _ (by omega)
    by_cases ha1 : a = m - 1
    · have hj0 : j = 0 := by
        by_contra h0
        have : a = j - 1 := by
          show (m - 1 + j) % m = j - 1
          rw [show m - 1 + j = m + (j - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        omega
      subst hj0
      have hb1 : b = k := by show (k + 0) % m = k; simp [Nat.mod_eq_of_lt (by omega : k < m)]
      rw [ha1, hb1]
    · by_cases hb1 : b = m - 1
      · have hjv : j = m - 1 - k := by
          have : k + j < m := by
            by_contra hge
            have : b = k + j - m := by
              show (k + j) % m = k + j - m
              have heq2 : k + j = m + (k + j - m) := by omega
              calc (k + j) % m = (m + (k + j - m)) % m := congrArg (· % m) heq2
                _ = (k + j - m) % m := Nat.add_mod_left _ _
                _ = k + j - m := Nat.mod_eq_of_lt (by omega)
            omega
          have : b = k + j := Nat.mod_eq_of_lt this
          omega
        have ha_val : a ≤ k := by
          by_cases hj0 : j = 0
          · omega
          · have : a = j - 1 := by
              show (m - 1 + j) % m = j - 1
              rw [show m - 1 + j = m + (j - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            omega
        rw [hb1, add_comm]
        exact Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) ha_val) _
      · have ha2 : a ≤ m - 2 := by omega
        have hb2 : b ≤ m - 2 := by omega
        have hle1 : q ^ a ≤ q ^ (m - 2) := Nat.pow_le_pow_right (by omega) ha2
        have hle2 : q ^ b ≤ q ^ (m - 2) := Nat.pow_le_pow_right (by omega) hb2
        have hqm1 : q ^ (m - 1) = q * q ^ (m - 2) := by
          rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
        nlinarith [Nat.one_le_pow k q (by omega)]
  · -- no coset leader strictly between delta2 and delta1
    intro x hx hlt_d1
    by_contra hgt
    push_neg at hgt
    have hx0 : 0 < x := by omega
    have hxn : x < n := hx.1
    rw [isCosetLeader_iff_comp_max hq hm hx0 hxn] at hx
    set y := n - x
    have hy_gt : q ^ (m - 1) < y := by omega
    have hy_lt : y < q ^ (m - 1) + q ^ k := by omega
    set r := y - q ^ (m - 1)
    have hr0 : 0 < r := by omega
    have hr_lt : r < q ^ k := by omega
    have hm3 : 3 ≤ m := by
      by_contra hlt3
      have hm2 : m = 2 := by omega
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero] at hr_lt
      omega
    -- Let s = max {j < m | r * q^j < q^m}
    have hex : ∃ j ∈ Finset.range m, r * q ^ j < q ^ m := by
      refine ⟨m - k, Finset.mem_range.mpr (by omega), ?_⟩
      calc r * q ^ (m - k) < q ^ k * q ^ (m - k) :=
            Nat.mul_lt_mul_of_pos_right hr_lt (Nat.pos_of_ne_zero (by positivity))
        _ = q ^ m := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    set S := (Finset.range m).filter (fun j => r * q ^ j < q ^ m)
    have hSne : S.Nonempty := by
      obtain ⟨j, hj1, hj2⟩ := hex
      exact ⟨j, Finset.mem_filter.mpr ⟨hj1, hj2⟩⟩
    set s := S.max' hSne
    have hs_mem : s ∈ S := Finset.max'_mem S hSne
    have hs_lt_m : s < m := Finset.mem_range.mp (Finset.mem_filter.mp hs_mem).1
    have hrs_lt : r * q ^ s < q ^ m := (Finset.mem_filter.mp hs_mem).2
    have hs_ge : m - k ≤ s := by
      apply Finset.le_max' S (m - k)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      calc r * q ^ (m - k) < q ^ k * q ^ (m - k) :=
            Nat.mul_lt_mul_of_pos_right hr_lt (Nat.pos_of_ne_zero (by positivity))
        _ = q ^ m := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have hrs_ge : q ^ (m - 1) ≤ r * q ^ s := by
      have hnext : q ^ m ≤ r * q ^ (s + 1) := by
        by_cases hsm : s + 1 < m
        · by_contra hlt
          push_neg at hlt
          have hmem' : s + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsm, hlt⟩
          have hle := Finset.le_max' S (s + 1) hmem'
          omega
        · have hs_eq : s = m - 1 := by omega
          rw [hs_eq, Nat.sub_add_cancel (by omega)]
          exact Nat.le_mul_of_pos_left _ hr0
      have hqm : q ^ m = q ^ (m - 1) * q := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hqm, pow_succ, ← mul_assoc] at hnext
      exact Nat.le_of_mul_le_mul_right hnext (by omega)
    -- Show r * q^s + q^(s-1) < n
    have hrs_le : r * q ^ s + q ^ s ≤ q ^ m := by
      have hdiv : r < q ^ (m - s) := by
        by_contra hge
        push_neg at hge
        have : q ^ m ≤ r * q ^ s := by
          calc q ^ m = q ^ (m - s) * q ^ s := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
            _ ≤ r * q ^ s := Nat.mul_le_mul_right _ hge
        omega
      have hr_le : r + 1 ≤ q ^ (m - s) := hdiv
      calc r * q ^ s + q ^ s = (r + 1) * q ^ s := by ring
        _ ≤ q ^ (m - s) * q ^ s := Nat.mul_le_mul_right _ hr_le
        _ = q ^ m := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hs2 : 2 ≤ s := by omega
    have hqs_diff : q ^ (s - 1) + 1 < q ^ s := by
      have h1 : q ^ s = q * q ^ (s - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have h2 : 2 ≤ q ^ (s - 1) := by
        calc 2 ≤ q := hq
          _ = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ (s - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    have hval_lt_n : r * q ^ s + q ^ (s - 1) < n := by
      have hn1 : n + 1 = q ^ m := by omega
      omega
    have hy_eq : y = q ^ (m - 1) + r := by omega
    have hmod_y : (y * q ^ s) % n = r * q ^ s + q ^ (s - 1) := by
      have hm1 : q ^ (m - 1 + s) % n = q ^ (s - 1) % n := by
        rw [pow_ge_mod hq hm (by omega), show m - 1 + s - m = s - 1 by omega]
      rw [hy_eq, add_mul, ← pow_add, Nat.add_mod, hm1, ← Nat.add_mod, add_comm,
        Nat.mod_eq_of_lt hval_lt_n]
    have hstep := hx s hs_lt_m
    change (y * q ^ s) % n ≤ y at hstep
    rw [hmod_y] at hstep
    have hks : k ≤ s - 1 := by omega
    have hqks : q ^ k ≤ q ^ (s - 1) := Nat.pow_le_pow_right (by omega) hks
    omega
  · -- Odd m: card = m
    intro hodd
    rw [card_qCoset_eq_comp hq hm hd2_pos hd2_lt_n, hcd2]
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro j1 hj1 j2 hj2 heq
    dsimp only at heq
    have hj1' := Finset.mem_range.mp hj1
    have hj2' := Finset.mem_range.mp hj2
    rw [horb j1 hj1', horb j2 hj2'] at heq
    set a1 := (m - 1 + j1) % m; set b1 := (k + j1) % m
    set a2 := (m - 1 + j2) % m; set b2 := (k + j2) % m
    have hne1 : a1 ≠ b1 := by
      intro h; have h1 : (m - 1 + j1) % m = (k + j1) % m := h
      obtain ⟨t, ht⟩ := hodd
      have : (m - 1) % m = k % m := by
        have hsub : ((m - 1 + j1) + (m - j1)) % m = ((k + j1) + (m - j1)) % m := by
          rw [Nat.add_mod, h1, ← Nat.add_mod]
        rw [show m - 1 + j1 + (m - j1) = (m - 1) + m by omega, Nat.add_mod_right,
          show k + j1 + (m - j1) = k + m by omega, Nat.add_mod_right] at hsub
        exact hsub
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    have hne2 : a2 ≠ b2 := by
      intro h; have h1 : (m - 1 + j2) % m = (k + j2) % m := h
      have : (m - 1) % m = k % m := by
        have hsub : ((m - 1 + j2) + (m - j2)) % m = ((k + j2) + (m - j2)) % m := by
          rw [Nat.add_mod, h1, ← Nat.add_mod]
        rw [show m - 1 + j2 + (m - j2) = (m - 1) + m by omega, Nat.add_mod_right,
          show k + j2 + (m - j2) = k + m by omega, Nat.add_mod_right] at hsub
        exact hsub
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    -- Compare sorted pairs using sum_two_pows_inj
    have hpair : (a1 = a2 ∧ b1 = b2) ∨ (a1 = b2 ∧ b1 = a2) := by
      rcases lt_or_gt_of_ne hne1 with h1 | h1 <;> rcases lt_or_gt_of_ne hne2 with h2 | h2
      · left; exact sum_two_pows_inj hq h1 h2 heq
      · right; rw [add_comm (q ^ a2)] at heq; exact sum_two_pows_inj hq h1 h2 heq
      · right; rw [add_comm (q ^ a1)] at heq
        have ⟨p1, p2⟩ := sum_two_pows_inj hq h1 h2 heq; exact ⟨p2, p1⟩
      · left; rw [add_comm (q ^ a1), add_comm (q ^ a2)] at heq
        have ⟨p1, p2⟩ := sum_two_pows_inj hq h1 h2 heq; exact ⟨p2, p1⟩
    rcases hpair with ⟨ha, _⟩ | ⟨hab, hba⟩
    · change (m - 1 + j1) % m = (m - 1 + j2) % m at ha
      have : ((m - 1 + j1) + 1) % m = ((m - 1 + j2) + 1) % m := by
        rw [Nat.add_mod, ha, ← Nat.add_mod]
      rw [show m - 1 + j1 + 1 = m + j1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hj1',
        show m - 1 + j2 + 1 = m + j2 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hj2'] at this
      exact this
    · obtain ⟨t, ht⟩ := hodd
      change (m - 1 + j1) % m = (k + j2) % m at hab
      change (k + j1) % m = (m - 1 + j2) % m at hba
      have hsum : (m - 1 + j1 + (k + j1)) % m = (k + j2 + (m - 1 + j2)) % m := by
        rw [Nat.add_mod, hab, hba, ← Nat.add_mod]
      have h2j : (2 * j1) % m = (2 * j2) % m := by
        have hstep : (m - 1 + j1 + (k + j1) + (m - (m - 1) + (m - k))) % m =
            (k + j2 + (m - 1 + j2) + (m - (m - 1) + (m - k))) % m := by
          rw [Nat.add_mod, hsum, ← Nat.add_mod]
        have hl : m - 1 + j1 + (k + j1) + (m - (m - 1) + (m - k)) = 2 * j1 + 2 * m := by omega
        have hr : k + j2 + (m - 1 + j2) + (m - (m - 1) + (m - k)) = 2 * j2 + 2 * m := by omega
        rw [hl, hr, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at hstep
        exact hstep
      have hj_eq : j1 = j2 := by
        have hcop : Nat.Coprime m 2 := Nat.coprime_two_right.mpr ⟨t, ht⟩
        rcases le_total j1 j2 with hle | hle
        · have hdvd : m ∣ 2 * (j2 - j1) := by
            have hsub := Nat.sub_mod_eq_zero_of_mod_eq h2j.symm
            rw [← Nat.mul_sub] at hsub
            exact Nat.dvd_of_mod_eq_zero hsub
          have hdvd2 : m ∣ j2 - j1 := hcop.dvd_of_dvd_mul_left hdvd
          have h0 : j2 - j1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 (by omega)
          omega
        · have hdvd : m ∣ 2 * (j1 - j2) := by
            have hsub := Nat.sub_mod_eq_zero_of_mod_eq h2j
            rw [← Nat.mul_sub] at hsub
            exact Nat.dvd_of_mod_eq_zero hsub
          have hdvd2 : m ∣ j1 - j2 := hcop.dvd_of_dvd_mul_left hdvd
          have h0 : j1 - j2 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 (by omega)
          omega
      subst hj_eq
      exact (hne1 hab).elim
  · -- Even m: card = m / 2
    intro heven
    obtain ⟨t, ht⟩ := heven
    have ht1 : 1 ≤ t := by omega
    have hk_eq : k = t - 1 := by omega
    rw [card_qCoset_eq_comp hq hm hd2_pos hd2_lt_n, hcd2]
    have himg : (Finset.range m).image (fun j => ((q ^ (m - 1) + q ^ k) * q ^ j) % n) =
        (Finset.range t).image (fun j => ((q ^ (m - 1) + q ^ k) * q ^ j) % n) := by
      ext z
      simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩
        by_cases hjt : j < t
        · exact ⟨j, hjt, rfl⟩
        · refine ⟨j - t, by omega, ?_⟩
          rw [horb (j - t) (by omega), horb j hj]
          have h1 : (m - 1 + (j - t)) % m = (k + j) % m := by
            have : k + j = m - 1 + (j - t) := by omega
            rw [this]
          have h2 : (k + (j - t)) % m = (m - 1 + j) % m := by
            have : m - 1 + j = m + (k + (j - t)) := by omega
            rw [this, Nat.add_mod_left]
          rw [h1, h2, add_comm]
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, by omega, rfl⟩
    rw [himg, Finset.card_image_of_injOn, Finset.card_range]
    · omega
    · intro j1 hj1 j2 hj2 heq
      dsimp only at heq
      have hj1' : j1 < t := Finset.mem_range.mp hj1
      have hj2' : j2 < t := Finset.mem_range.mp hj2
      rw [horb j1 (by omega), horb j2 (by omega)] at heq
      set a1 := (m - 1 + j1) % m; set b1 := (k + j1) % m
      set a2 := (m - 1 + j2) % m; set b2 := (k + j2) % m
      have hb1_eq : b1 = k + j1 := Nat.mod_eq_of_lt (by omega)
      have hb2_eq : b2 = k + j2 := Nat.mod_eq_of_lt (by omega)
      have ha1_eq : a1 = if j1 = 0 then m - 1 else j1 - 1 := by
        split_ifs with h0
        · subst h0; exact Nat.mod_eq_of_lt (by omega)
        · show (m - 1 + j1) % m = j1 - 1
          rw [show m - 1 + j1 = m + (j1 - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have ha2_eq : a2 = if j2 = 0 then m - 1 else j2 - 1 := by
        split_ifs with h0
        · subst h0; exact Nat.mod_eq_of_lt (by omega)
        · show (m - 1 + j2) % m = j2 - 1
          rw [show m - 1 + j2 = m + (j2 - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hne1 : a1 ≠ b1 := by rw [ha1_eq, hb1_eq]; split_ifs <;> omega
      have hne2 : a2 ≠ b2 := by rw [ha2_eq, hb2_eq]; split_ifs <;> omega
      have hpair : (a1 = a2 ∧ b1 = b2) ∨ (a1 = b2 ∧ b1 = a2) := by
        rcases lt_or_gt_of_ne hne1 with h1 | h1 <;> rcases lt_or_gt_of_ne hne2 with h2 | h2
        · left; exact sum_two_pows_inj hq h1 h2 heq
        · right; rw [add_comm (q ^ a2)] at heq; exact sum_two_pows_inj hq h1 h2 heq
        · right; rw [add_comm (q ^ a1)] at heq
          have ⟨p1, p2⟩ := sum_two_pows_inj hq h1 h2 heq; exact ⟨p2, p1⟩
        · left; rw [add_comm (q ^ a1), add_comm (q ^ a2)] at heq
          have ⟨p1, p2⟩ := sum_two_pows_inj hq h1 h2 heq; exact ⟨p2, p1⟩
      rcases hpair with ⟨_, hb⟩ | ⟨hab, hba⟩
      · rw [hb1_eq, hb2_eq] at hb; omega
      · rw [ha1_eq, hb2_eq] at hab; rw [hb1_eq, ha2_eq] at hba
        split_ifs at hab hba <;> omega

theorem comp_delta3 {q m : ℕ} (hq : 2 ≤ q) (hm : 4 ≤ m) :
    q ^ m - 1 - delta3 q m = q ^ (m - 1) + q ^ ((m + 1) / 2) := by
  have h1 := comp_delta1 hq (by omega : 2 ≤ m)
  have hd1_le : delta1 q m ≤ q ^ m - 1 := le_of_lt (delta1_bounds hq (by omega)).2
  have hpow : q ^ ((m + 1) / 2) ≤ delta1 q m := by
    have hq1 : 1 ≤ q - 1 := by omega
    have hle : 2 * q ^ ((m + 1) / 2) ≤ q ^ (m - 1) := by
      calc 2 * q ^ ((m + 1) / 2) ≤ q * q ^ ((m + 1) / 2) := Nat.mul_le_mul_right _ hq
        _ = q ^ ((m + 1) / 2 + 1) := (pow_succ' q _).symm
        _ ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hge1 : 1 ≤ q ^ ((m + 1) / 2) := Nat.one_le_pow _ _ (by omega)
    have hmul : q ^ (m - 1) ≤ (q - 1) * q ^ (m - 1) := Nat.le_mul_of_pos_left _ hq1
    unfold delta1
    omega
  have hd3 : delta3 q m = delta1 q m - q ^ ((m + 1) / 2) := rfl
  rw [hd3]
  have : q ^ m - 1 - (delta1 q m - q ^ ((m + 1) / 2)) =
      (q ^ m - 1 - delta1 q m) + q ^ ((m + 1) / 2) := by omega
  rw [this, h1]

theorem lemma8_full {q m : ℕ} (hq : 2 ≤ q) (hm : 4 ≤ m) :
    isCosetLeader q m (delta3 q m) ∧
    delta3 q m < delta2 q m ∧
    (∀ x : ℕ, isCosetLeader q m x → x < delta2 q m → x ≤ delta3 q m) ∧
    (qCoset q m (delta3 q m)).card = m := by
  set n := q ^ m - 1
  set k := (m - 1) / 2
  have hk1 : (m + 1) / 2 = k + 1 := by omega
  have hn : 2 < n := two_lt_pow_sub_one hq (by omega)
  have hcd2 : n - delta2 q m = q ^ (m - 1) + q ^ k := comp_delta2 hq (by omega)
  have hcd3 : n - delta3 q m = q ^ (m - 1) + q ^ (k + 1) := by
    rw [← hk1]; exact comp_delta3 hq hm
  have hsum_lt : ∀ a b, a < m → b < m → a ≠ b → q ^ a + q ^ b < n := by
    intro a b ha hb hne
    rcases sum_two_pows_lt_n hq (by omega) ha hb hne with h | h
    · exact h
    · omega
  have hd3_lt_d2 : delta3 q m < delta2 q m := by
    have : q ^ k < q ^ (k + 1) := Nat.pow_lt_pow_right hq (by omega)
    omega
  have hd3_lt_n : delta3 q m < n :=
    lt_trans hd3_lt_d2 (lt_trans (lemma3_full hq (by omega)).2.1 (delta1_bounds hq (by omega)).2)
  have hd3_pos : 0 < delta3 q m := by
    have hlt := hsum_lt (m - 1) (k + 1) (by omega) (by omega) (by omega)
    omega
  have horb : ∀ j < m, ((q ^ (m - 1) + q ^ (k + 1)) * q ^ j) % n =
      q ^ ((m - 1 + j) % m) + q ^ ((k + 1 + j) % m) := by
    intro j hj
    have ha : (m - 1 + j) % m < m := Nat.mod_lt _ (by omega)
    have hb : (k + 1 + j) % m < m := Nat.mod_lt _ (by omega)
    have hne : (m - 1 + j) % m ≠ (k + 1 + j) % m := by
      intro heq
      have hsub : ((m - 1 + j) + (m - j)) % m = ((k + 1 + j) + (m - j)) % m := by
        rw [Nat.add_mod, heq, ← Nat.add_mod]
      rw [show m - 1 + j + (m - j) = (m - 1) + m by omega, Nat.add_mod_right,
        show k + 1 + j + (m - j) = (k + 1) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsub
      omega
    have hmod_pow : ∀ e < 2 * m, q ^ e % n = q ^ (e % m) % n := by
      intro e he
      by_cases hlt : e < m
      · rw [Nat.mod_eq_of_lt hlt]
      · rw [pow_ge_mod hq (by omega) (by omega)]
        have : e % m = e - m := by
          conv_lhs => rw [show e = m + (e - m) by omega]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [this]
    rw [add_mul, ← pow_add, ← pow_add, Nat.add_mod,
      hmod_pow (m - 1 + j) (by omega), hmod_pow (k + 1 + j) (by omega),
      ← Nat.add_mod, Nat.mod_eq_of_lt (hsum_lt _ _ ha hb hne)]
  refine ⟨?_, hd3_lt_d2, ?_, ?_⟩
  · -- delta3 is a coset leader
    rw [isCosetLeader_iff_comp_max hq (by omega) hd3_pos hd3_lt_n, hcd3]
    intro j hj
    rw [horb j hj]
    set a := (m - 1 + j) % m
    set b := (k + 1 + j) % m
    have ha : a < m := Nat.mod_lt _ (by omega)
    have hb : b < m := Nat.mod_lt _ (by omega)
    by_cases ha1 : a = m - 1
    · have hj0 : j = 0 := by
        by_contra h0
        have : a = j - 1 := by
          show (m - 1 + j) % m = j - 1
          rw [show m - 1 + j = m + (j - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        omega
      subst hj0
      have hb1 : b = k + 1 := by
        show (k + 1 + 0) % m = k + 1
        simp [Nat.mod_eq_of_lt (by omega : k + 1 < m)]
      rw [ha1, hb1]
    · by_cases hb1 : b = m - 1
      · have hjv : j = m - 2 - k := by
          have : k + 1 + j < m := by
            by_contra hge
            have : b = k + 1 + j - m := by
              show (k + 1 + j) % m = k + 1 + j - m
              have heq2 : k + 1 + j = m + (k + 1 + j - m) := by omega
              calc (k + 1 + j) % m = (m + (k + 1 + j - m)) % m := congrArg (· % m) heq2
                _ = (k + 1 + j - m) % m := Nat.add_mod_left _ _
                _ = k + 1 + j - m := Nat.mod_eq_of_lt (by omega)
            omega
          have : b = k + 1 + j := Nat.mod_eq_of_lt this
          omega
        have ha_val : a ≤ k + 1 := by
          by_cases hj0 : j = 0
          · omega
          · have : a = j - 1 := by
              show (m - 1 + j) % m = j - 1
              rw [show m - 1 + j = m + (j - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            omega
        rw [hb1, add_comm]
        exact Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) ha_val) _
      · have ha2 : a ≤ m - 2 := by omega
        have hb2 : b ≤ m - 2 := by omega
        have hle1 : q ^ a ≤ q ^ (m - 2) := Nat.pow_le_pow_right (by omega) ha2
        have hle2 : q ^ b ≤ q ^ (m - 2) := Nat.pow_le_pow_right (by omega) hb2
        have hqm1 : q ^ (m - 1) = q * q ^ (m - 2) := by
          rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
        nlinarith [Nat.one_le_pow (k + 1) q (by omega)]
  · -- no coset leader strictly between delta3 and delta2
    intro x hx hlt_d2
    by_contra hgt
    push_neg at hgt
    have hx0 : 0 < x := by omega
    have hxn : x < n := hx.1
    rw [isCosetLeader_iff_comp_max hq (by omega) hx0 hxn] at hx
    set y := n - x
    have hy_gt : q ^ (m - 1) + q ^ k < y := by omega
    have hy_lt : y < q ^ (m - 1) + q ^ (k + 1) := by omega
    set r := y - q ^ (m - 1)
    have hr_gt : q ^ k < r := by omega
    have hr_lt : r < q ^ (k + 1) := by omega
    have hy_eq : y = q ^ (m - 1) + r := by omega
    -- Subcase 1: r = q^k + 1 and m is odd (m = 2*k + 1 >= 5): use s = m - 1
    by_cases hspec : r = q ^ k + 1 ∧ m = 2 * k + 1
    · obtain ⟨hr_eq, hm_odd⟩ := hspec
      have hk2 : 2 ≤ k := by omega
      have hs_lt : m - 1 < m := by omega
      have hval_lt : q ^ (m - 1) + q ^ (m - 2) + q ^ (k - 1) < n := by
        have hqm : 2 * q ^ (m - 1) ≤ q ^ m := by
          calc 2 * q ^ (m - 1) ≤ q * q ^ (m - 1) := Nat.mul_le_mul_right _ hq
            _ = q ^ m := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        have hqm1 : 2 * q ^ (m - 2) ≤ q ^ (m - 1) := by
          calc 2 * q ^ (m - 2) ≤ q * q ^ (m - 2) := Nat.mul_le_mul_right _ hq
            _ = q ^ (m - 1) := by rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
        have hqkm : 4 * q ^ (k - 1) ≤ q ^ (m - 2) := by
          calc 4 * q ^ (k - 1) = 2 * (2 * q ^ (k - 1)) := by ring
            _ ≤ q * (q * q ^ (k - 1)) := Nat.mul_le_mul hq (Nat.mul_le_mul_right _ hq)
            _ = q ^ (k - 1 + 2) := by rw [← pow_succ', ← pow_succ']
            _ ≤ q ^ (m - 2) := Nat.pow_le_pow_right (by omega) (by omega)
        have hqkm_pos : 2 ≤ q ^ (k - 1) := by
          calc 2 ≤ q := hq
            _ = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hn1 : n + 1 = q ^ m := by omega
        omega
      have hmod : (y * q ^ (m - 1)) % n = q ^ (m - 1) + q ^ (m - 2) + q ^ (k - 1) := by
        have h1 : y * q ^ (m - 1) = q ^ (m - 1 + (m - 1)) + q ^ (k + (m - 1)) + q ^ (m - 1) := by
          rw [hy_eq, hr_eq, add_mul, add_mul, one_mul, ← pow_add, ← pow_add, add_assoc]
        have hp1 : q ^ (m - 1 + (m - 1)) % n = q ^ (m - 2) % n := by
          rw [pow_ge_mod hq (by omega) (by omega), show m - 1 + (m - 1) - m = m - 2 by omega]
        have hp2 : q ^ (k + (m - 1)) % n = q ^ (k - 1) % n := by
          rw [pow_ge_mod hq (by omega) (by omega), show k + (m - 1) - m = k - 1 by omega]
        have hmeq : (q ^ (m - 1 + (m - 1)) + q ^ (k + (m - 1)) + q ^ (m - 1)) ≡
            (q ^ (m - 2) + q ^ (k - 1) + q ^ (m - 1)) [MOD n] :=
          (Nat.ModEq.add hp1 hp2).add_right _
        rw [h1, hmeq,
          show q ^ (m - 2) + q ^ (k - 1) + q ^ (m - 1) = q ^ (m - 1) + q ^ (m - 2) + q ^ (k - 1) by omega,
          Nat.mod_eq_of_lt hval_lt]
      have hstep := hx (m - 1) hs_lt
      change (y * q ^ (m - 1)) % n ≤ y at hstep
      rw [hmod] at hstep
      have hgt1 : q ^ k < q ^ (m - 2) := Nat.pow_lt_pow_right hq (by omega)
      have hgt2 : 1 < q ^ (k - 1) := by
        calc 1 < q := by omega
          _ = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · -- General case: use s = m - 1 - k
      set s := m - 1 - k
      have hs_ge2 : 2 ≤ s := by omega
      have hs_lt : s < m := by omega
      have hrs_lt : r * q ^ s < q ^ m := by
        calc r * q ^ s < q ^ (k + 1) * q ^ s :=
              Nat.mul_lt_mul_of_pos_right hr_lt (Nat.pos_of_ne_zero (by positivity))
          _ = q ^ m := by rw [← pow_add, show k + 1 + s = m by omega]
      have hrs_le : r * q ^ s + q ^ s ≤ q ^ m := by
        have hr_le : r + 1 ≤ q ^ (k + 1) := hr_lt
        calc r * q ^ s + q ^ s = (r + 1) * q ^ s := by ring
          _ ≤ q ^ (k + 1) * q ^ s := Nat.mul_le_mul_right _ hr_le
          _ = q ^ m := by rw [← pow_add, show k + 1 + s = m by omega]
      have hqs_diff : q ^ (s - 1) + 1 < q ^ s := by
        have h1 : q ^ s = q * q ^ (s - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        have h2 : 2 ≤ q ^ (s - 1) := by
          calc 2 ≤ q := hq
            _ = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ (s - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
      have hval_lt_n : r * q ^ s + q ^ (s - 1) < n := by
        have hn1 : n + 1 = q ^ m := by omega
        omega
      have hmod : (y * q ^ s) % n = r * q ^ s + q ^ (s - 1) := by
        have hp1 : q ^ (m - 1 + s) % n = q ^ (s - 1) % n := by
          rw [pow_ge_mod hq (by omega) (by omega), show m - 1 + s - m = s - 1 by omega]
        rw [hy_eq, add_mul, ← pow_add, Nat.add_mod, hp1, ← Nat.add_mod, add_comm,
          Nat.mod_eq_of_lt hval_lt_n]
      have hstep := hx s hs_lt
      change (y * q ^ s) % n ≤ y at hstep
      rw [hmod] at hstep
      -- Compare r * q^s + q^(s-1) with y = q^(m-1) + r
      set r0 := r - q ^ k
      have hr0_pos : 1 ≤ r0 := by omega
      have hr_split : r * q ^ s = q ^ (m - 1) + r0 * q ^ s := by
        have : r = q ^ k + r0 := by omega
        rw [this, add_mul, ← pow_add, show k + s = m - 1 by omega]
      rw [hr_split] at hstep
      by_cases h2q : 2 * q ^ k ≤ r
      · -- r >= 2 * q^k -> r0 >= q^k -> r0 * q^s >= q^(m-1) >= q^(k+1) > r
        have h1 : q ^ (m - 1) ≤ r0 * q ^ s := by
          calc q ^ (m - 1) = q ^ k * q ^ s := by rw [← pow_add, show k + s = m - 1 by omega]
            _ ≤ r0 * q ^ s := Nat.mul_le_mul_right _ (by omega)
        have h2 : q ^ (k + 1) ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      · -- q^k < r < 2 * q^k, so r0 < q^k
        have hr0_lt : r0 < q ^ k := by omega
        by_cases hev : m = 2 * k + 2
        · -- even m: s = k + 1, s - 1 = k -> r0 * q^(k+1) + q^k >= q^(k+1) + q^k > r
          have h1 : q ^ (k + 1) ≤ r0 * q ^ s := by
            have : s = k + 1 := by omega
            rw [this]; exact Nat.le_mul_of_pos_left _ hr0_pos
          omega
        · -- odd m = 2*k + 1: since not hspec, r0 >= 2, and s = k, so r0 * q^k >= 2 * q^k > r!
          have hs_eq : s = k := by omega
          have hr0_ge2 : 2 ≤ r0 := by omega
          have h1 : 2 * q ^ k ≤ r0 * q ^ s := by
            rw [hs_eq]; exact Nat.mul_le_mul_right _ hr0_ge2
          omega
  · -- card = m
    rw [card_qCoset_eq_comp hq (by omega) hd3_pos hd3_lt_n, hcd3]
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro j1 hj1 j2 hj2 heq
    dsimp only at heq
    have hj1' := Finset.mem_range.mp hj1
    have hj2' := Finset.mem_range.mp hj2
    rw [horb j1 hj1', horb j2 hj2'] at heq
    set a1 := (m - 1 + j1) % m; set b1 := (k + 1 + j1) % m
    set a2 := (m - 1 + j2) % m; set b2 := (k + 1 + j2) % m
    have hne1 : a1 ≠ b1 := by
      intro h
      change (m - 1 + j1) % m = (k + 1 + j1) % m at h
      have hsub : ((m - 1 + j1) + (m - j1)) % m = ((k + 1 + j1) + (m - j1)) % m := by
        rw [Nat.add_mod, h, ← Nat.add_mod]
      rw [show m - 1 + j1 + (m - j1) = (m - 1) + m by omega, Nat.add_mod_right,
        show k + 1 + j1 + (m - j1) = (k + 1) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsub
      omega
    have hne2 : a2 ≠ b2 := by
      intro h
      change (m - 1 + j2) % m = (k + 1 + j2) % m at h
      have hsub : ((m - 1 + j2) + (m - j2)) % m = ((k + 1 + j2) + (m - j2)) % m := by
        rw [Nat.add_mod, h, ← Nat.add_mod]
      rw [show m - 1 + j2 + (m - j2) = (m - 1) + m by omega, Nat.add_mod_right,
        show k + 1 + j2 + (m - j2) = (k + 1) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsub
      omega
    have hpair : (a1 = a2 ∧ b1 = b2) ∨ (a1 = b2 ∧ b1 = a2) := by
      rcases lt_or_gt_of_ne hne1 with h1 | h1 <;> rcases lt_or_gt_of_ne hne2 with h2 | h2
      · left; exact sum_two_pows_inj hq h1 h2 heq
      · right; rw [add_comm (q ^ a2)] at heq; exact sum_two_pows_inj hq h1 h2 heq
      · right; rw [add_comm (q ^ a1)] at heq
        have ⟨p1, p2⟩ := sum_two_pows_inj hq h1 h2 heq; exact ⟨p2, p1⟩
      · left; rw [add_comm (q ^ a1), add_comm (q ^ a2)] at heq
        have ⟨p1, p2⟩ := sum_two_pows_inj hq h1 h2 heq; exact ⟨p2, p1⟩
    rcases hpair with ⟨ha, _⟩ | ⟨hab, hba⟩
    · change (m - 1 + j1) % m = (m - 1 + j2) % m at ha
      have : ((m - 1 + j1) + 1) % m = ((m - 1 + j2) + 1) % m := by
        rw [Nat.add_mod, ha, ← Nat.add_mod]
      rw [show m - 1 + j1 + 1 = m + j1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hj1',
        show m - 1 + j2 + 1 = m + j2 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hj2'] at this
      exact this
    · change (m - 1 + j1) % m = (k + 1 + j2) % m at hab
      change (k + 1 + j1) % m = (m - 1 + j2) % m at hba
      have hdiff : ((m - 1 + j1) + (m - 1 + j2)) % m = ((k + 1 + j2) + (k + 1 + j1)) % m := by
        rw [Nat.add_mod, hab, ← hba, ← Nat.add_mod]
      have h2eq : (2 * (m - 1)) % m = (2 * (k + 1)) % m := by
        have hstep : (m - 1 + j1 + (m - 1 + j2) + ((m - j1) + (m - j2))) % m =
            (k + 1 + j2 + (k + 1 + j1) + ((m - j1) + (m - j2))) % m := by
          rw [Nat.add_mod, hdiff, ← Nat.add_mod]
        have hl : m - 1 + j1 + (m - 1 + j2) + (m - j1 + (m - j2)) = 2 * (m - 1) + 2 * m := by omega
        have hr : k + 1 + j2 + (k + 1 + j1) + (m - j1 + (m - j2)) = 2 * (k + 1) + 2 * m := by omega
        rw [hl, hr, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at hstep
        exact hstep
      have hl2 : (2 * (m - 1)) % m = m - 2 := by
        have h1 : 2 * (m - 1) = m + (m - 2) := by omega
        calc (2 * (m - 1)) % m = (m + (m - 2)) % m := congrArg (· % m) h1
          _ = (m - 2) % m := Nat.add_mod_left _ _
          _ = m - 2 := Nat.mod_eq_of_lt (by omega)
      have hr2 : (2 * (k + 1)) % m = 2 * (k + 1) - m := by
        have h1 : 2 * (k + 1) = m + (2 * (k + 1) - m) := by omega
        calc (2 * (k + 1)) % m = (m + (2 * (k + 1) - m)) % m := congrArg (· % m) h1
          _ = (2 * (k + 1) - m) % m := Nat.add_mod_left _ _
          _ = 2 * (k + 1) - m := Nat.mod_eq_of_lt (by omega)
      rw [hl2, hr2] at h2eq
      omega

def claim_2 : Prop :=
  ∀ (q m : ℕ), IsPrimePow q → 1 < m →
    isCosetLeader q m (delta1 q m) ∧
    (∀ x : ℕ, isCosetLeader q m x → x ≤ delta1 q m) ∧
    (qCoset q m (delta1 q m)).card = m

theorem prove_claim_2 : claim_2 :=
  fun _ _ hq hm => lemma1_full (q_ge_two_of_isPrimePow hq) hm

def claim_4 : Prop :=
  ∀ (q m : ℕ), IsPrimePow q → 1 < m →
    isCosetLeader q m (delta2 q m) ∧
    delta2 q m < delta1 q m ∧
    (∀ x : ℕ, isCosetLeader q m x → x < delta1 q m → x ≤ delta2 q m) ∧
    (Odd m → (qCoset q m (delta2 q m)).card = m) ∧
    (Even m → (qCoset q m (delta2 q m)).card = m / 2)

theorem prove_claim_4 : claim_4 :=
  fun _ _ hq hm => lemma3_full (q_ge_two_of_isPrimePow hq) hm

def claim_15 : Prop :=
  ∀ (q m : ℕ), IsPrimePow q → 4 ≤ m →
    isCosetLeader q m (delta3 q m) ∧
    delta3 q m < delta2 q m ∧
    (∀ x : ℕ, isCosetLeader q m x → x < delta2 q m → x ≤ delta3 q m) ∧
    |(delta3 q m : ℤ)| = (m : ℤ)

theorem refute_claim_15 : ¬ claim_15 := by
  intro h
  have h2 : IsPrimePow (2 : ℕ) := Nat.Prime.isPrimePow Nat.prime_two
  have h4 := (h 2 4 h2 (by omega)).2.2.2
  simp [delta3] at h4


-- =========================================================================
-- Block B: BCH Code Definitions, Dimensions, Roots, and BCH Bound
-- =========================================================================

noncomputable def bchGenPoly (F : Type) [Field F] {K : Type} [Field K] [Algebra F K]
    (α : K) (δ : ℕ) : Polynomial F :=
  letI := Classical.decEq F
  (Finset.Ico 1 δ).lcm (fun i => minpoly F (α ^ i))

noncomputable def tildeBchGenPoly (F : Type) [Field F] {K : Type} [Field K] [Algebra F K]
    (α : K) (δ : ℕ) : Polynomial F :=
  (Polynomial.X - 1) * bchGenPoly F α δ

noncomputable def vecToPoly {F : Type} [Semiring F] {n : ℕ} (c : Fin n → F) : Polynomial F :=
  ∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)

noncomputable def cyclicCode {F : Type} [Field F] (n : ℕ) (g : Polynomial F) :
    Submodule F (Fin n → F) where
  carrier := { c | g ∣ vecToPoly c }
  add_mem' := by
    intro a b ha hb
    change g ∣ vecToPoly (a + b)
    have hadd : vecToPoly (a + b) = vecToPoly a + vecToPoly b := by
      unfold vecToPoly
      rw [← Finset.sum_add_distrib]
      congr 1; ext j; simp [Pi.add_apply, add_mul]
    rw [hadd]
    exact dvd_add ha hb
  zero_mem' := by
    change g ∣ vecToPoly (0 : Fin n → F)
    have hz : vecToPoly (0 : Fin n → F) = 0 := by unfold vecToPoly; simp
    rw [hz]
    exact dvd_zero g
  smul_mem' := by
    intro r a ha
    change g ∣ vecToPoly (r • a)
    have hsmul : vecToPoly (r • a) = Polynomial.C r * vecToPoly a := by
      unfold vecToPoly
      rw [Finset.mul_sum]
      congr 1; ext j; simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [hsmul]
    exact dvd_mul_of_dvd_right ha _

noncomputable def bchCode (F : Type) [Field F] {K : Type} [Field K] [Algebra F K]
    (α : K) (n δ : ℕ) : Submodule F (Fin n → F) :=
  cyclicCode n (bchGenPoly F α δ)

noncomputable def tildeBchCode (F : Type) [Field F] {K : Type} [Field K] [Algebra F K]
    (α : K) (n δ : ℕ) : Submodule F (Fin n → F) :=
  cyclicCode n (tildeBchGenPoly F α δ)

noncomputable def hammingWt {F : Type} [Zero F] {n : ℕ} (c : Fin n → F) : ℕ :=
  letI := Classical.decEq F
  (Finset.univ.filter (fun j : Fin n => c j ≠ 0)).card

def hasMinDist {F : Type} [Field F] {n : ℕ} (C : Submodule F (Fin n → F)) (d : ℕ) : Prop :=
  (∀ c ∈ C, c ≠ 0 → d ≤ hammingWt c) ∧ (∃ c ∈ C, c ≠ 0 ∧ hammingWt c = d)

def hasMaxWt {F : Type} [Field F] {n : ℕ} (C : Submodule F (Fin n → F)) (wmax : ℕ) : Prop :=
  (∀ c ∈ C, c ≠ 0 → hammingWt c ≤ wmax) ∧ (∃ c ∈ C, c ≠ 0 ∧ hammingWt c = wmax)

def hasParams {F : Type} [Field F] {n : ℕ} (C : Submodule F (Fin n → F)) (k d : ℕ) : Prop :=
  Module.finrank F C = k ∧ hasMinDist C d

def meetsGriesmer (q n k d : ℕ) : Prop :=
  n = ∑ i ∈ Finset.range k, Nat.ceil ((d : ℚ) / ((q ^ i : ℕ) : ℚ))

def dualCode {F : Type} [Field F] {n : ℕ} (C : Submodule F (Fin n → F)) :
    Submodule F (Fin n → F) where
  carrier := { v | ∀ c ∈ C, ∑ j : Fin n, v j * c j = 0 }
  add_mem' := by
    intro u v hu hv c hc
    calc ∑ j : Fin n, (u + v) j * c j
        = ∑ j : Fin n, (u j * c j + v j * c j) := by congr 1; ext j; simp [add_mul]
      _ = (∑ j : Fin n, u j * c j) + ∑ j : Fin n, v j * c j := Finset.sum_add_distrib
      _ = 0 + 0 := by rw [hu c hc, hv c hc]
      _ = 0 := add_zero 0
  zero_mem' := by intro c _; simp
  smul_mem' := by
    intro r u hu c hc
    calc ∑ j : Fin n, (r • u) j * c j
        = ∑ j : Fin n, r * (u j * c j) := by congr 1; ext j; simp [mul_assoc]
      _ = r * ∑ j : Fin n, u j * c j := (Finset.mul_sum _ _ _).symm
      _ = r * 0 := by rw [hu c hc]
      _ = 0 := mul_zero r

noncomputable def weightCount {F : Type} [Field F] [Fintype F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (w : ℕ) : ℕ :=
  letI := Classical.decEq F
  letI := Classical.decPred (fun c : Fin n → F => c ∈ C)
  (Finset.univ.filter (fun c : Fin n → F => c ∈ C ∧ hammingWt c = w)).card

def weightDistIs {F : Type} [Field F] [Fintype F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (rows : List (ℕ × ℚ)) : Prop :=
  (∀ p ∈ rows, (weightCount C p.1 : ℚ) = p.2) ∧
  (∀ w : ℕ, w ∉ rows.map Prod.fst → weightCount C w = 0)

-- Basic helper lemmas on vecToPoly and cyclicCode
theorem vecToPoly_coeff {F : Type} [Semiring F] {n : ℕ} (c : Fin n → F) (k : ℕ) :
    (vecToPoly c).coeff k = if h : k < n then c ⟨k, h⟩ else 0 := by
  unfold vecToPoly
  change (Polynomial.lcoeff F k) (∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hj
      have : k ≠ (j : ℕ) := fun heq => hj (Fin.ext heq.symm)
      simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · apply Finset.sum_eq_zero
    intro j _
    have : k ≠ (j : ℕ) := by omega
    simp [this]

theorem vecToPoly_injective {F : Type} [Semiring F] {n : ℕ} :
    Function.Injective (vecToPoly (F := F) (n := n)) := by
  intro a b h
  ext j
  have hc := congrArg (fun p => p.coeff (j : ℕ)) h
  rw [vecToPoly_coeff, vecToPoly_coeff, dif_pos j.2, dif_pos j.2] at hc
  exact hc

theorem vecToPoly_eq_zero_iff {F : Type} [Semiring F] {n : ℕ} (c : Fin n → F) :
    vecToPoly c = 0 ↔ c = 0 := by
  constructor
  · intro h
    apply vecToPoly_injective
    rw [h]
    unfold vecToPoly; simp
  · rintro rfl; unfold vecToPoly; simp

theorem vecToPoly_natDegree_lt {F : Type} [Semiring F] {n : ℕ} (hn : 0 < n) (c : Fin n → F) :
    (vecToPoly c).natDegree < n := by
  have hle : (vecToPoly c).natDegree ≤ n - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [vecToPoly_coeff, dif_neg (by omega)]
  omega

theorem vecToPoly_of_natDegree_lt {F : Type} [Semiring F] {n : ℕ} (p : Polynomial F)
    (hp : p = 0 ∨ p.natDegree < n) :
    vecToPoly (fun j : Fin n => p.coeff (j : ℕ)) = p := by
  ext k
  rw [vecToPoly_coeff]
  split_ifs with hk
  · rfl
  · rcases hp with rfl | hlt
    · simp
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem aeval_vecToPoly {F K : Type} [CommSemiring F] [CommSemiring K] [Algebra F K]
    {n : ℕ} (c : Fin n → F) (x : K) :
    Polynomial.aeval x (vecToPoly c) = ∑ j : Fin n, algebraMap F K (c j) * x ^ (j : ℕ) := by
  unfold vecToPoly
  rw [map_sum]
  congr 1; ext j
  simp [Polynomial.aeval_C, Polynomial.aeval_X_pow]

theorem finrank_cyclicCode {F : Type} [Field F] {n : ℕ} (hn : 0 < n)
    {g : Polynomial F} (hg0 : g ≠ 0) (hgdeg : g.natDegree ≤ n) :
    Module.finrank F (cyclicCode n g) = n - g.natDegree := by
  set k := n - g.natDegree
  let φ : (Fin k → F) →ₗ[F] cyclicCode n g :=
    { toFun := fun a =>
        ⟨fun j => (vecToPoly a * g).coeff (j : ℕ), by
          change g ∣ vecToPoly (fun j : Fin n => (vecToPoly a * g).coeff (j : ℕ))
          have hdeg : vecToPoly a * g = 0 ∨ (vecToPoly a * g).natDegree < n := by
            by_cases ha : vecToPoly a = 0
            · left; simp [ha]
            · right
              have hkpos : 0 < k := by
                by_contra hle
                have hk0 : k = 0 := by omega
                have ha0 : a = 0 := by ext i; exact Fin.elim0 (hk0 ▸ i)
                exact ha ((vecToPoly_eq_zero_iff a).mpr ha0)
              rw [Polynomial.natDegree_mul ha hg0]
              have := vecToPoly_natDegree_lt hkpos a
              omega
          rw [vecToPoly_of_natDegree_lt _ hdeg]
          exact dvd_mul_left g _⟩
      map_add' := by
        intro a b; ext j
        have hadd : vecToPoly (a + b) = vecToPoly a + vecToPoly b := by
          unfold vecToPoly; rw [← Finset.sum_add_distrib]; congr 1; ext i; simp [add_mul]
        simp [hadd, add_mul, Polynomial.coeff_add]
      map_smul' := by
        intro r a; ext j
        have hsmul : vecToPoly (r • a) = Polynomial.C r * vecToPoly a := by
          unfold vecToPoly; rw [Finset.mul_sum]; congr 1; ext i; simp [smul_eq_mul, mul_assoc]
        simp [hsmul, mul_assoc, Polynomial.coeff_C_mul] }
  have hinj : Function.Injective φ := by
    intro a b hab
    have hcoef : ∀ j : Fin n, (vecToPoly a * g).coeff (j : ℕ) = (vecToPoly b * g).coeff (j : ℕ) :=
      fun j => congrArg (fun x : cyclicCode n g => x.1 j) hab
    have hpoly : vecToPoly a * g = vecToPoly b * g := by
      have hda : vecToPoly a * g = 0 ∨ (vecToPoly a * g).natDegree < n := by
        by_cases ha : vecToPoly a = 0
        · left; simp [ha]
        · right
          have hkpos : 0 < k := by
            by_contra hle; have hk0 : k = 0 := by omega
            exact ha ((vecToPoly_eq_zero_iff a).mpr (by ext i; exact Fin.elim0 (hk0 ▸ i)))
          rw [Polynomial.natDegree_mul ha hg0]
          have := vecToPoly_natDegree_lt hkpos a; omega
      have hdb : vecToPoly b * g = 0 ∨ (vecToPoly b * g).natDegree < n := by
        by_cases hb : vecToPoly b = 0
        · left; simp [hb]
        · right
          have hkpos : 0 < k := by
            by_contra hle; have hk0 : k = 0 := by omega
            exact hb ((vecToPoly_eq_zero_iff b).mpr (by ext i; exact Fin.elim0 (hk0 ▸ i)))
          rw [Polynomial.natDegree_mul hb hg0]
          have := vecToPoly_natDegree_lt hkpos b; omega
      rw [← vecToPoly_of_natDegree_lt _ hda, ← vecToPoly_of_natDegree_lt _ hdb]
      congr 1; ext j; exact hcoef j
    exact vecToPoly_injective (mul_right_cancel₀ hg0 hpoly)
  have hsurj : Function.Surjective φ := by
    rintro ⟨c, hc⟩
    obtain ⟨q, hq⟩ := hc
    refine ⟨fun i => q.coeff (i : ℕ), ?_⟩
    ext j
    have hqdeg : q = 0 ∨ q.natDegree < k := by
      by_cases hq0 : q = 0
      · exact Or.inl hq0
      · right
        have hlt := vecToPoly_natDegree_lt hn c
        rw [hq, Polynomial.natDegree_mul hg0 hq0] at hlt
        omega
    have hqeq : vecToPoly (fun i : Fin k => q.coeff (i : ℕ)) = q :=
      vecToPoly_of_natDegree_lt q hqdeg
    change (vecToPoly (fun i : Fin k => q.coeff (i : ℕ)) * g).coeff (j : ℕ) = c j
    rw [hqeq, mul_comm, ← hq, vecToPoly_coeff, dif_pos j.2]
  have heq := LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩
  rw [← heq.finrank_eq, Module.finrank_fin_fun]

-- Basic finite field facts for K / F
theorem card_K_eq {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
    {q m : ℕ} (hq : Fintype.card F = q) (hm : Module.finrank F K = m) :
    Fintype.card K = q ^ m := by
  have h := Module.card_eq_pow_finrank (K := F) (V := K)
  rw [hq, hm] at h
  exact h

theorem q_ge_two_of_card {F : Type} [Field F] [Fintype F] {q : ℕ} (hq : Fintype.card F = q) :
    2 ≤ q := by
  rw [← hq]; exact Fintype.one_lt_card

theorem fixed_by_frob_mem_range {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] {q : ℕ} (hq : Fintype.card F = q) (x : K) (hx : x ^ q = x) :
    ∃ a : F, algebraMap F K a = x := by
  classical
  set S1 : Finset K := Finset.univ.image (algebraMap F K)
  set S2 : Finset K := Finset.univ.filter (fun y : K => y ^ q = y)
  have hsub : S1 ⊆ S2 := by
    intro y hy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← map_pow, ← hq, FiniteField.pow_card]
  have hcard1 : S1.card = q := by
    rw [Finset.card_image_of_injective _ (RingHom.injective (algebraMap F K)),
      Finset.card_univ, hq]
  have hcard2 : S2.card ≤ q := by
    set P : Polynomial K := Polynomial.X ^ q - Polynomial.X
    have hq2 : 2 ≤ q := q_ge_two_of_card hq
    have hP0 : P ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : Polynomial K => p.coeff q) h0
      simp [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        show q ≠ 1 by omega, show 1 ≠ q by omega] at hc
    have hsubR : S2 ⊆ P.roots.toFinset := by
      intro y hy
      have hy' : y ^ q = y := (Finset.mem_filter.mp hy).2
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
      simp [P, hy']
    calc S2.card ≤ P.roots.toFinset.card := Finset.card_le_card hsubR
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ q := by
          refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
          simp [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]
          omega
  have heq : S1 = S2 := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hxmem : x ∈ S1 := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hxmem
  exact ⟨a, ha⟩

theorem aeval_pow_card {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K]
    {q : ℕ} (hq : Fintype.card F = q) (p : Polynomial F) (x : K) :
    Polynomial.aeval (x ^ q) p = (Polynomial.aeval x p) ^ q := by
  have h : (FiniteField.frobeniusAlgHom F K) (Polynomial.aeval x p) =
      Polynomial.aeval ((FiniteField.frobeniusAlgHom F K) x) p :=
    (Polynomial.aeval_algHom_apply (FiniteField.frobeniusAlgHom F K) x p).symm
  simp only [FiniteField.coe_frobeniusAlgHom, hq] at h
  exact h.symm

theorem aeval_pow_card_pow {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K]
    {q : ℕ} (hq : Fintype.card F = q) (p : Polynomial F) (x : K) (j : ℕ) :
    Polynomial.aeval (x ^ (q ^ j)) p = (Polynomial.aeval x p) ^ (q ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_mul, aeval_pow_card hq, ih, ← pow_mul, ← pow_succ]

-- X^n - 1 splits into distinct linear factors over K when α is primitive root of order n
theorem natDegree_prod_X_sub_C {K : Type} [Field K] {ι : Type} (s : Finset ι) (g : ι → K) :
    (∏ j ∈ s, (Polynomial.X - Polynomial.C (g j))).natDegree = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.natDegree_mul (Polynomial.monic_X_sub_C _).ne_zero
      (Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)).ne_zero,
      Polynomial.natDegree_X_sub_C, ih, Finset.card_insert_of_notMem ha, add_comm]

theorem pow_mod_of_isPrimitiveRoot {K : Type} [Field K] {n : ℕ} {α : K}
    (hα : IsPrimitiveRoot α n) (k : ℕ) : α ^ (k % n) = α ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k n]
  rw [pow_add, pow_mul, hα.pow_eq_one, one_pow, one_mul]

theorem X_pow_sub_one_eq_prod {K : Type} [Field K] {n : ℕ} (hn : 0 < n) {α : K}
    (hα : IsPrimitiveRoot α n) :
    (Polynomial.X ^ n - 1 : Polynomial K) = ∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (α ^ j)) := by
  set P : Polynomial K := Polynomial.X ^ n - 1
  set Q : Polynomial K := ∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (α ^ j))
  have hP_eq : P = Polynomial.X ^ n - Polynomial.C (1 : K) := by simp [P]
  have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)
  have hP_monic : P.Monic := hP_eq ▸ Polynomial.monic_X_pow_sub_C (1 : K) (by omega)
  have hQ_deg : Q.natDegree = n := by
    rw [natDegree_prod_X_sub_C, Finset.card_range]
  have hP_deg : P.natDegree = n := by rw [hP_eq]; exact Polynomial.natDegree_X_pow_sub_C (1 : K)
  have hdvd : Q ∣ P := by
    apply Finset.prod_dvd_of_coprime
    · intro i hi j hj hij
      apply Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      refine IsUnit.mk0 _ (sub_ne_zero.mpr ?_)
      intro heq
      exact hij (hα.injOn_pow (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj) heq)
    · intro j _
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      rw [← pow_mul, mul_comm j n, pow_mul, hα.pow_eq_one, one_pow, sub_self]
  obtain ⟨r, hr⟩ := hdvd
  have hr0 : r ≠ 0 := by intro h0; rw [h0, mul_zero] at hr; exact hP_monic.ne_zero hr
  have hr_deg : r.natDegree = 0 := by
    have := congrArg Polynomial.natDegree hr
    rw [hP_deg, Polynomial.natDegree_mul hQ_monic.ne_zero hr0, hQ_deg] at this
    omega
  have hr_lc : r.leadingCoeff = 1 := by
    have := congrArg Polynomial.leadingCoeff hr
    rw [hP_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hQ_monic.leadingCoeff, one_mul] at this
    exact this.symm
  have hr_c0 : r.coeff 0 = 1 := by rw [← hr_deg]; exact hr_lc
  have hr_one : r = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hr_deg, hr_c0, map_one]
  rw [hr, hr_one, mul_one]

theorem monic_dvd_X_pow_sub_one_eq_prod {K : Type} [Field K] [DecidableEq K] {n : ℕ} (hn : 0 < n)
    {α : K} (hα : IsPrimitiveRoot α n) {h : Polynomial K} (hh : h.Monic)
    (hdvd : h ∣ Polynomial.X ^ n - 1) :
    h = ∏ j ∈ (Finset.range n).filter (fun j => h.eval (α ^ j) = 0),
          (Polynomial.X - Polynomial.C (α ^ j)) := by
  set R := (Finset.range n).filter (fun j => h.eval (α ^ j) = 0)
  set S := (Finset.range n).filter (fun j => h.eval (α ^ j) ≠ 0)
  have hpart : Finset.range n = R ∪ S := by
    ext j; simp [R, S]; tauto
  have hdisj : Disjoint R S := by
    rw [Finset.disjoint_left]; intro j hjR hjS
    exact (Finset.mem_filter.mp hjS).2 (Finset.mem_filter.mp hjR).2
  obtain ⟨h', hh'⟩ := hdvd
  have hP_eq : (Polynomial.X ^ n - 1 : Polynomial K) = Polynomial.X ^ n - Polynomial.C (1 : K) := by simp
  have hP_monic : (Polynomial.X ^ n - 1 : Polynomial K).Monic :=
    hP_eq ▸ Polynomial.monic_X_pow_sub_C (1 : K) (by omega)
  have hP_deg : (Polynomial.X ^ n - 1 : Polynomial K).natDegree = n := by
    rw [hP_eq]; exact Polynomial.natDegree_X_pow_sub_C (1 : K)
  have hR_dvd : (∏ j ∈ R, (Polynomial.X - Polynomial.C (α ^ j))) ∣ h := by
    apply Finset.prod_dvd_of_coprime
    · intro i hi j hj hij
      apply Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      refine IsUnit.mk0 _ (sub_ne_zero.mpr ?_)
      intro heq
      exact hij (hα.injOn_pow (Finset.mem_coe.mpr (Finset.mem_filter.mp hi).1)
        (Finset.mem_coe.mpr (Finset.mem_filter.mp hj).1) heq)
    · intro j hj
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      exact (Finset.mem_filter.mp hj).2
  have hS_dvd : (∏ j ∈ S, (Polynomial.X - Polynomial.C (α ^ j))) ∣ h' := by
    apply Finset.prod_dvd_of_coprime
    · intro i hi j hj hij
      apply Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      refine IsUnit.mk0 _ (sub_ne_zero.mpr ?_)
      intro heq
      exact hij (hα.injOn_pow (Finset.mem_coe.mpr (Finset.mem_filter.mp hi).1)
        (Finset.mem_coe.mpr (Finset.mem_filter.mp hj).1) heq)
    · intro j hj
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      have hroot : (Polynomial.X ^ n - 1 : Polynomial K).eval (α ^ j) = 0 := by
        simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
        rw [← pow_mul, mul_comm j n, pow_mul, hα.pow_eq_one, one_pow, sub_self]
      rw [hh', Polynomial.eval_mul] at hroot
      exact (mul_eq_zero.mp hroot).resolve_left (Finset.mem_filter.mp hj).2
  have hQR_monic : (∏ j ∈ R, (Polynomial.X - Polynomial.C (α ^ j))).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
  have hh'0 : h' ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hh'
    exact hP_monic.ne_zero hh'
  have hdegR : (∏ j ∈ R, (Polynomial.X - Polynomial.C (α ^ j))).natDegree = R.card :=
    natDegree_prod_X_sub_C R (fun j => α ^ j)
  have hdegS : (∏ j ∈ S, (Polynomial.X - Polynomial.C (α ^ j))).natDegree = S.card :=
    natDegree_prod_X_sub_C S (fun j => α ^ j)
  have hle1 : R.card ≤ h.natDegree := hdegR ▸ Polynomial.natDegree_le_of_dvd hR_dvd hh.ne_zero
  have hle2 : S.card ≤ h'.natDegree := hdegS ▸ Polynomial.natDegree_le_of_dvd hS_dvd hh'0
  have hsum : h.natDegree + h'.natDegree = n := by
    rw [← Polynomial.natDegree_mul hh.ne_zero hh'0, ← hh', hP_deg]
  have hcard : R.card + S.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hpart, Finset.card_range]
  have hdeg_eq : h.natDegree = (∏ j ∈ R, (Polynomial.X - Polynomial.C (α ^ j))).natDegree := by omega
  obtain ⟨r, hr⟩ := hR_dvd
  have hr0 : r ≠ 0 := by intro h0; rw [h0, mul_zero] at hr; exact hh.ne_zero hr
  have hr_deg : r.natDegree = 0 := by
    have := congrArg Polynomial.natDegree hr
    rw [Polynomial.natDegree_mul hQR_monic.ne_zero hr0] at this; omega
  have hr_lc : r.leadingCoeff = 1 := by
    have := congrArg Polynomial.leadingCoeff hr
    rw [hh.leadingCoeff, Polynomial.leadingCoeff_mul, hQR_monic.leadingCoeff, one_mul] at this
    exact this.symm
  have hr_c0 : r.coeff 0 = 1 := by rw [← hr_deg]; exact hr_lc
  have hr_one : r = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hr_deg, hr_c0, map_one]
  rw [hr, hr_one, mul_one]

-- Roots of minpoly F (α^i) in {α^j | j < n} are exactly qCoset q m i
theorem aeval_minpoly_eq_zero_iff_mem_qCoset {F K : Type} [Field F] [Fintype F]
    [Field K] [Fintype K] [Algebra F K] {q m : ℕ} (hq : Fintype.card F = q)
    (hm : Module.finrank F K = m) (hm2 : 2 ≤ m) {α : K}
    (hα : IsPrimitiveRoot α (q ^ m - 1)) {i j : ℕ} (hj : j < q ^ m - 1) :
    Polynomial.aeval (α ^ j) (minpoly F (α ^ i)) = 0 ↔ j ∈ qCoset q m i := by
  set n := q ^ m - 1
  have hq2 : 2 ≤ q := q_ge_two_of_card hq
  have hn : 2 < n := two_lt_pow_sub_one hq2 hm2
  constructor
  · intro hroot
    -- Build P(X) = ∏ r ∈ qCoset q m i, (X - C (α^r)) in K[X] and show all its coeffs lie in F
    set P : Polynomial K := ∏ r ∈ qCoset q m i, (Polynomial.X - Polynomial.C (α ^ r))
    have hPfrob : P.map (FiniteField.frobeniusAlgHom F K).toRingHom = P := by
      have hmap : P.map (FiniteField.frobeniusAlgHom F K).toRingHom =
          ∏ r ∈ qCoset q m i, (Polynomial.X - Polynomial.C ((α ^ r) ^ q)) := by
        simp only [P, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, FiniteField.coe_frobeniusAlgHom, hq]
      rw [hmap]
      -- r ↦ (r * q) % n is a bijection on qCoset q m i
      have hbij : ∀ r ∈ qCoset q m i, (r * q) % n ∈ qCoset q m i := by
        intro r hr
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
        have ht' := Finset.mem_range.mp ht
        refine Finset.mem_image.mpr ⟨(t + 1) % m, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
        by_cases htm : t + 1 < m
        · rw [Nat.mod_eq_of_lt htm]
          calc i * q ^ (t + 1) % n = (i * q ^ t * q) % n := by rw [pow_succ, mul_assoc]
            _ = (i * q ^ t % n * q) % n := by rw [Nat.mod_mul_mod]
        · have ht_eq : t + 1 = m := by omega
          rw [ht_eq, Nat.mod_self, pow_zero, mul_one]
          calc i % n = (i * q ^ 0) % n := by rw [pow_zero, mul_one]
            _ = (i * q ^ (0 + m)) % n := (pow_add_mul_mod hq2 hm2).symm
            _ = (i * q ^ (t + 1)) % n := by rw [zero_add, ht_eq]
            _ = (i * q ^ t * q) % n := by rw [pow_succ, mul_assoc]
            _ = (i * q ^ t % n * q) % n := by rw [Nat.mod_mul_mod]
      have hinj : Set.InjOn (fun r => (r * q) % n) (qCoset q m i : Set ℕ) := by
        intro r1 hr1 r2 hr2 heq
        have hr1_lt : r1 < n := by
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hr1; exact Nat.mod_lt _ (by omega)
        have hr2_lt : r2 < n := by
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hr2; exact Nat.mod_lt _ (by omega)
        have hcop : Nat.Coprime n q := (coprime_q_n hq2 hm2).symm
        rcases le_total r1 r2 with hle | hle
        · have hdvd : n ∣ (r2 - r1) * q := by
            have hsub := Nat.sub_mod_eq_zero_of_mod_eq heq.symm
            rw [← Nat.sub_mul] at hsub
            exact Nat.dvd_of_mod_eq_zero hsub
          have hdvd2 : n ∣ r2 - r1 := hcop.dvd_of_dvd_mul_right hdvd
          have h0 : r2 - r1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 (by omega)
          omega
        · have hdvd : n ∣ (r1 - r2) * q := by
            have hsub := Nat.sub_mod_eq_zero_of_mod_eq heq
            rw [← Nat.sub_mul] at hsub
            exact Nat.dvd_of_mod_eq_zero hsub
          have hdvd2 : n ∣ r1 - r2 := hcop.dvd_of_dvd_mul_right hdvd
          have h0 : r1 - r2 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 (by omega)
          omega
      have himg : (qCoset q m i).image (fun r => (r * q) % n) = qCoset q m i :=
        Finset.eq_of_subset_of_card_le
          (Finset.image_subset_iff.mpr hbij)
          (by rw [Finset.card_image_of_injOn hinj])
      have hP_eq : P = ∏ r ∈ (qCoset q m i).image (fun r => (r * q) % n),
          (Polynomial.X - Polynomial.C (α ^ r)) := by rw [himg]
      rw [hP_eq, Finset.prod_image hinj]
      apply Finset.prod_congr rfl
      intro r _
      congr 2
      rw [← pow_mul, pow_mod_of_isPrimitiveRoot hα]
    -- Every coeff of P is fixed by frobenius, so lies in F
    have hcoeffs : ∀ k : ℕ, ∃ a : F, algebraMap F K a = P.coeff k := by
      intro k
      apply fixed_by_frob_mem_range hq
      have hc := congrArg (fun f : Polynomial K => f.coeff k) hPfrob
      rw [Polynomial.coeff_map] at hc
      simpa [FiniteField.coe_frobeniusAlgHom, hq] using hc
    choose f_coeff hf_coeff using hcoeffs
    set P0 : Polynomial F := ∑ k ∈ Finset.range (P.natDegree + 1), Polynomial.C (f_coeff k) * Polynomial.X ^ k
    have hP0_map : P0.map (algebraMap F K) = P := by
      ext k
      rw [Polynomial.coeff_map]
      change algebraMap F K ((Polynomial.lcoeff F k) (∑ j ∈ Finset.range (P.natDegree + 1),
        Polynomial.C (f_coeff j) * Polynomial.X ^ j)) = P.coeff k
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hk : k < P.natDegree + 1
      · rw [Finset.sum_eq_single k]
        · simp [hf_coeff k]
        · intro b _ hbk; simp [Ne.symm hbk]
        · intro h; exact (h (Finset.mem_range.mpr hk)).elim
      · rw [Finset.sum_eq_zero]
        · rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        · intro b hb; have := Finset.mem_range.mp hb; simp [show k ≠ b by omega]
    have hP0_root : Polynomial.aeval (α ^ i) P0 = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hP0_map]
      rw [Polynomial.eval_prod]
      apply Finset.prod_eq_zero (i := i % n)
      · exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp [n]⟩
      · simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
        rw [pow_mod_of_isPrimitiveRoot hα]
    have hdvd : minpoly F (α ^ i) ∣ P0 := minpoly.dvd F (α ^ i) hP0_root
    have hP_eval : P.eval (α ^ j) = 0 := by
      obtain ⟨r, hr⟩ := hdvd
      have := congrArg (Polynomial.aeval (α ^ j)) hr
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hP0_map] at this
      rw [this, map_mul, hroot, zero_mul]
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hP_eval
    obtain ⟨r, hr_mem, hr_zero⟩ := hP_eval
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hr_zero
    have hr_lt : r < n := by
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hr_mem; exact Nat.mod_lt _ (by omega)
    have hreq : j = r := hα.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr hj))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr hr_lt)) hr_zero
    exact hreq ▸ hr_mem
  · intro hjmem
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hjmem
    rw [pow_mod_of_isPrimitiveRoot hα, pow_mul, aeval_pow_card_pow hq,
      minpoly.aeval, zero_pow (by positivity)]

theorem bchGenPoly_monic_dvd {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] {q m : ℕ} (hq : Fintype.card F = q) (hm : Module.finrank F K = m)
    (hm2 : 2 ≤ m) {α : K} (hα : IsPrimitiveRoot α (q ^ m - 1)) (δ : ℕ) :
    (bchGenPoly F α δ).Monic ∧ (bchGenPoly F α δ) ∣ Polynomial.X ^ (q ^ m - 1) - 1 := by
  classical
  set n := q ^ m - 1
  have hq2 : 2 ≤ q := q_ge_two_of_card hq
  have hn : 2 < n := two_lt_pow_sub_one hq2 hm2
  have hXn_eq : (Polynomial.X ^ n - 1 : Polynomial F) = Polynomial.X ^ n - Polynomial.C 1 := by simp
  have hdvd : bchGenPoly F α δ ∣ Polynomial.X ^ n - 1 := by
    unfold bchGenPoly
    rw [Finset.lcm_dvd_iff]
    intro i _
    apply minpoly.dvd
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_one]
    rw [← pow_mul, mul_comm i n, pow_mul, hα.pow_eq_one, one_pow, sub_self]
  have hne0 : bchGenPoly F α δ ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff, hXn_eq] at hdvd
    exact (Polynomial.monic_X_pow_sub_C (R := F) 1 (by omega)).ne_zero hdvd
  have hnorm : normalize (bchGenPoly F α δ) = bchGenPoly F α δ := by
    unfold bchGenPoly
    suffices ∀ (s : Finset ℕ), normalize (s.lcm (fun i => minpoly F (α ^ i))) =
        s.lcm (fun i => minpoly F (α ^ i)) from this _
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s _ _ => rw [Finset.lcm_insert, normalize_lcm]
  have hmonic : (bchGenPoly F α δ).Monic := by
    rw [← hnorm]
    exact Polynomial.monic_normalize hne0
  exact ⟨hmonic, hdvd⟩

theorem aeval_bchGenPoly_eq_zero_iff {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] {q m : ℕ} (hq : Fintype.card F = q) (hm : Module.finrank F K = m)
    (hm2 : 2 ≤ m) {α : K} (hα : IsPrimitiveRoot α (q ^ m - 1)) (δ : ℕ)
    {j : ℕ} (hj : j < q ^ m - 1) :
    Polynomial.aeval (α ^ j) (bchGenPoly F α δ) = 0 ↔
      j ∈ (Finset.Ico 1 δ).biUnion (qCoset q m) := by
  classical
  have hirr : Irreducible (minpoly F (α ^ j)) :=
    minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := F) (α ^ j))
  have hprime : Prime (minpoly F (α ^ j)) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  constructor
  · intro h0
    have hdvd : minpoly F (α ^ j) ∣ bchGenPoly F α δ := minpoly.dvd F (α ^ j) h0
    unfold bchGenPoly at hdvd
    -- By induction on Finset.Ico 1 δ, prime dividing Finset.lcm divides one element
    have hex : ∃ i ∈ Finset.Ico 1 δ, minpoly F (α ^ j) ∣ minpoly F (α ^ i) := by
      suffices ∀ (s : Finset ℕ), minpoly F (α ^ j) ∣ s.lcm (fun i => minpoly F (α ^ i)) →
          ∃ i ∈ s, minpoly F (α ^ j) ∣ minpoly F (α ^ i) from this _ hdvd
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro h1
        rw [Finset.lcm_empty] at h1
        exact (hprime.not_unit (isUnit_of_dvd_one h1)).elim
      | insert a s ha ih =>
        intro h1
        rw [Finset.lcm_insert] at h1
        -- prime divides lcm x y -> prime divides x or y (since lcm x y ∣ x * y)
        have hmul : minpoly F (α ^ j) ∣ minpoly F (α ^ a) * s.lcm (fun i => minpoly F (α ^ i)) :=
          dvd_trans h1 (lcm_dvd_mul _ _)
        rcases hprime.dvd_or_dvd hmul with hda | hds
        · exact ⟨a, Finset.mem_insert_self a s, hda⟩
        · obtain ⟨i, hi, hdi⟩ := ih hds
          exact ⟨i, Finset.mem_insert_of_mem hi, hdi⟩
    obtain ⟨i, hi, hdi⟩ := hex
    refine Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩
    rw [← aeval_minpoly_eq_zero_iff_mem_qCoset hq hm hm2 hα hj]
    obtain ⟨r, hr⟩ := hdi
    rw [hr, map_mul, minpoly.aeval, zero_mul]
  · intro hmem
    obtain ⟨i, hi, hjc⟩ := Finset.mem_biUnion.mp hmem
    have h0 : Polynomial.aeval (α ^ j) (minpoly F (α ^ i)) = 0 :=
      (aeval_minpoly_eq_zero_iff_mem_qCoset hq hm hm2 hα hj).mpr hjc
    have hdvd : minpoly F (α ^ i) ∣ bchGenPoly F α δ := Finset.dvd_lcm hi
    obtain ⟨r, hr⟩ := hdvd
    rw [hr, map_mul, h0, zero_mul]

theorem bchGenPoly_natDegree {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] {q m : ℕ} (hq : Fintype.card F = q) (hm : Module.finrank F K = m)
    (hm2 : 2 ≤ m) {α : K} (hα : IsPrimitiveRoot α (q ^ m - 1)) (δ : ℕ) :
    (bchGenPoly F α δ).natDegree = ((Finset.Ico 1 δ).biUnion (qCoset q m)).card := by
  classical
  set n := q ^ m - 1
  have hq2 : 2 ≤ q := q_ge_two_of_card hq
  have hn : 0 < n := by have := two_lt_pow_sub_one hq2 hm2; omega
  obtain ⟨hmon, hdvd⟩ := bchGenPoly_monic_dvd hq hm hm2 hα δ
  have hmap_mon : ((bchGenPoly F α δ).map (algebraMap F K)).Monic := hmon.map _
  have hmap_dvd : (bchGenPoly F α δ).map (algebraMap F K) ∣ Polynomial.X ^ n - 1 := by
    obtain ⟨r, hr⟩ := hdvd
    refine ⟨r.map (algebraMap F K), ?_⟩
    have := congrArg (Polynomial.map (algebraMap F K)) hr
    simpa [Polynomial.map_sub, Polynomial.map_pow] using this
  have hprod := monic_dvd_X_pow_sub_one_eq_prod hn hα hmap_mon hmap_dvd
  have hfilter : (Finset.range n).filter (fun j => ((bchGenPoly F α δ).map (algebraMap F K)).eval (α ^ j) = 0) =
      (Finset.Ico 1 δ).biUnion (qCoset q m) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
    constructor
    · intro ⟨hj, hev⟩
      exact (aeval_bchGenPoly_eq_zero_iff hq hm hm2 hα δ hj).mp hev
    · intro hmem
      obtain ⟨i, _, hjc⟩ := Finset.mem_biUnion.mp hmem
      have hj : j < n := by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hjc; exact Nat.mod_lt _ hn
      exact ⟨hj, (aeval_bchGenPoly_eq_zero_iff hq hm hm2 hα δ hj).mpr hmem⟩
  rw [hfilter] at hprod
  have hdeg1 : (bchGenPoly F α δ).natDegree = ((bchGenPoly F α δ).map (algebraMap F K)).natDegree :=
    (Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap F K)) _).symm
  rw [hdeg1, hprod, natDegree_prod_X_sub_C]

theorem mem_bchCode_iff {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] {q m : ℕ} (hq : Fintype.card F = q) (hm : Module.finrank F K = m)
    (hm2 : 2 ≤ m) {α : K} (hα : IsPrimitiveRoot α (q ^ m - 1)) {δ : ℕ}
    (c : Fin (q ^ m - 1) → F) :
    c ∈ bchCode F α (q ^ m - 1) δ ↔
      ∀ i ∈ Finset.Ico 1 δ, Polynomial.aeval (α ^ i) (vecToPoly c) = 0 := by
  classical
  change bchGenPoly F α δ ∣ vecToPoly c ↔ _
  unfold bchGenPoly
  rw [Finset.lcm_dvd_iff]
  constructor
  · intro h i hi
    obtain ⟨r, hr⟩ := h i hi
    rw [hr, map_mul, minpoly.aeval, zero_mul]
  · intro h i hi
    exact minpoly.dvd F (α ^ i) (h i hi)

theorem mem_tildeBchCode_iff {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] {q m : ℕ} (hq : Fintype.card F = q) (hm : Module.finrank F K = m)
    (hm2 : 2 ≤ m) {α : K} (hα : IsPrimitiveRoot α (q ^ m - 1)) {δ : ℕ} (hδ1 : 1 ≤ δ)
    (hδ : δ ≤ q ^ m - 1) (c : Fin (q ^ m - 1) → F) :
    c ∈ tildeBchCode F α (q ^ m - 1) δ ↔
      ∀ i ∈ Finset.range δ, Polynomial.aeval (α ^ i) (vecToPoly c) = 0 := by
  change (Polynomial.X - 1) * bchGenPoly F α δ ∣ vecToPoly c ↔ _
  have hq2 : 2 ≤ q := q_ge_two_of_card hq
  have hn : 2 < q ^ m - 1 := two_lt_pow_sub_one hq2 hm2
  have hcop : IsCoprime (Polynomial.X - 1 : Polynomial F) (bchGenPoly F α δ) := by
    have hX1 : (Polynomial.X - 1 : Polynomial F) = Polynomial.X - Polynomial.C 1 := by simp
    have hirr : Irreducible (Polynomial.X - 1 : Polynomial F) :=
      hX1 ▸ Polynomial.irreducible_X_sub_C (1 : F)
    rw [hirr.coprime_iff_not_dvd]
    intro hdvd
    have h0 : Polynomial.aeval (α ^ 0) (bchGenPoly F α δ) = 0 := by
      obtain ⟨r, hr⟩ := hdvd
      rw [hr, map_mul, pow_zero, map_sub, Polynomial.aeval_X, map_one, sub_self, zero_mul]
    have hmem := (aeval_bchGenPoly_eq_zero_iff hq hm hm2 hα δ (by omega : 0 < q ^ m - 1)).mp h0
    obtain ⟨i, hi, h0c⟩ := Finset.mem_biUnion.mp hmem
    have hi' := Finset.mem_Ico.mp hi
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h0c
    have hpos := mul_pow_mod_pos (j := t) hq2 hm2 (by omega : 0 < i) (by omega : i < q ^ m - 1)
    omega
  have hdiv_iff : (Polynomial.X - 1) * bchGenPoly F α δ ∣ vecToPoly c ↔
      (Polynomial.X - 1) ∣ vecToPoly c ∧ bchGenPoly F α δ ∣ vecToPoly c :=
    ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩, fun ⟨h1, h2⟩ => hcop.mul_dvd h1 h2⟩
  rw [hdiv_iff]
  constructor
  · intro ⟨h1, h2⟩ i hi
    have hi' := Finset.mem_range.mp hi
    by_cases h0 : i = 0
    · subst h0
      obtain ⟨r, hr⟩ := h1
      rw [hr, map_mul, pow_zero, map_sub, Polynomial.aeval_X, map_one, sub_self, zero_mul]
    · exact (mem_bchCode_iff hq hm hm2 hα c).mp h2 i (Finset.mem_Ico.mpr ⟨by omega, hi'⟩)
  · intro h
    constructor
    · have hX1 : (Polynomial.X - 1 : Polynomial F) = Polynomial.X - Polynomial.C 1 := by simp
      rw [hX1, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      have h0 := h 0 (Finset.mem_range.mpr (by omega))
      rw [pow_zero] at h0
      have hev : algebraMap F K ((vecToPoly c).eval 1) = Polynomial.aeval (1 : K) (vecToPoly c) := by
        rw [← map_one (algebraMap F K), Polynomial.aeval_algebraMap_apply]; rfl
      exact (RingHom.injective (algebraMap F K)) (by rw [map_zero, hev]; exact h0)
    · exact (mem_bchCode_iff hq hm hm2 hα c).mpr (fun i hi => h i (Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2))

theorem finrank_bchCode {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] {q m : ℕ} (hq : Fintype.card F = q) (hm : Module.finrank F K = m)
    (hm2 : 2 ≤ m) {α : K} (hα : IsPrimitiveRoot α (q ^ m - 1)) (δ : ℕ) :
    Module.finrank F (bchCode F α (q ^ m - 1) δ) =
      (q ^ m - 1) - ((Finset.Ico 1 δ).biUnion (qCoset q m)).card := by
  have hq2 : 2 ≤ q := q_ge_two_of_card hq
  have hn : 0 < q ^ m - 1 := by have := two_lt_pow_sub_one hq2 hm2; omega
  obtain ⟨hmon, hdvd⟩ := bchGenPoly_monic_dvd hq hm hm2 hα δ
  have hdeg_le : (bchGenPoly F α δ).natDegree ≤ q ^ m - 1 := by
    have hXn_eq : (Polynomial.X ^ (q ^ m - 1) - 1 : Polynomial F) =
        Polynomial.X ^ (q ^ m - 1) - Polynomial.C 1 := by simp
    rw [hXn_eq] at hdvd
    have := Polynomial.natDegree_le_of_dvd hdvd
      (Polynomial.monic_X_pow_sub_C (R := F) 1 (by omega)).ne_zero
    rwa [Polynomial.natDegree_X_pow_sub_C (1 : F)] at this
  rw [bchCode, finrank_cyclicCode hn hmon.ne_zero hdeg_le, bchGenPoly_natDegree hq hm hm2 hα δ]

theorem finrank_tildeBchCode {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] {q m : ℕ} (hq : Fintype.card F = q) (hm : Module.finrank F K = m)
    (hm2 : 2 ≤ m) {α : K} (hα : IsPrimitiveRoot α (q ^ m - 1)) {δ : ℕ} (hδ : δ ≤ q ^ m - 1) :
    Module.finrank F (tildeBchCode F α (q ^ m - 1) δ) =
      (q ^ m - 1) - 1 - ((Finset.Ico 1 δ).biUnion (qCoset q m)).card := by
  set n := q ^ m - 1
  have hq2 : 2 ≤ q := q_ge_two_of_card hq
  have hn : 2 < n := two_lt_pow_sub_one hq2 hm2
  have hX1 : (Polynomial.X - 1 : Polynomial F) = Polynomial.X - Polynomial.C 1 := by simp
  have hXn : (Polynomial.X ^ n - 1 : Polynomial F) = Polynomial.X ^ n - Polynomial.C 1 := by simp
  obtain ⟨hmon, hdvd⟩ := bchGenPoly_monic_dvd hq hm hm2 hα δ
  have hcop : IsCoprime (Polynomial.X - 1 : Polynomial F) (bchGenPoly F α δ) := by
    have hirr : Irreducible (Polynomial.X - 1 : Polynomial F) :=
      hX1 ▸ Polynomial.irreducible_X_sub_C (1 : F)
    rw [hirr.coprime_iff_not_dvd]
    intro hd
    have h0 : Polynomial.aeval (α ^ 0) (bchGenPoly F α δ) = 0 := by
      obtain ⟨r, hr⟩ := hd
      rw [hr, map_mul, pow_zero, map_sub, Polynomial.aeval_X, map_one, sub_self, zero_mul]
    have hmem := (aeval_bchGenPoly_eq_zero_iff hq hm hm2 hα δ (by omega : 0 < n)).mp h0
    obtain ⟨i, hi, h0c⟩ := Finset.mem_biUnion.mp hmem
    have hi' := Finset.mem_Ico.mp hi
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h0c
    have hpos := mul_pow_mod_pos (j := t) hq2 hm2 (by omega : 0 < i) (by omega : i < n)
    omega
  have hdvd1 : (Polynomial.X - 1 : Polynomial F) ∣ Polynomial.X ^ n - 1 := by
    rw [hX1, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]; simp
  have hdvd_t : tildeBchGenPoly F α δ ∣ Polynomial.X ^ n - 1 := hcop.mul_dvd hdvd1 hdvd
  have hmon_x1 : (Polynomial.X - 1 : Polynomial F).Monic := hX1 ▸ Polynomial.monic_X_sub_C (1 : F)
  have hmon_t : (tildeBchGenPoly F α δ).Monic := hmon_x1.mul hmon
  have hdeg_le : (tildeBchGenPoly F α δ).natDegree ≤ n := by
    rw [hXn] at hdvd_t
    have := Polynomial.natDegree_le_of_dvd hdvd_t
      (Polynomial.monic_X_pow_sub_C (R := F) 1 (by omega)).ne_zero
    rwa [Polynomial.natDegree_X_pow_sub_C (1 : F)] at this
  have hdeg_t : (tildeBchGenPoly F α δ).natDegree = 1 + (bchGenPoly F α δ).natDegree := by
    unfold tildeBchGenPoly
    rw [Polynomial.natDegree_mul hmon_x1.ne_zero hmon.ne_zero, hX1, Polynomial.natDegree_X_sub_C]
  rw [tildeBchCode, finrank_cyclicCode (by omega) hmon_t.ne_zero hdeg_le, hdeg_t,
    bchGenPoly_natDegree hq hm hm2 hα δ, Nat.sub_add_eq]

-- General BCH Bound via Vandermonde matrix!
theorem bch_bound_general {F K : Type} [Field F] [Field K] [Algebra F K]
    {n : ℕ} {α : K} (hα : IsPrimitiveRoot α n) {c : Fin n → F} (hc0 : c ≠ 0)
    (a d : ℕ) (hvan : ∀ r < d, Polynomial.aeval (α ^ (a + r)) (vecToPoly c) = 0) :
    d + 1 ≤ hammingWt c := by
  classical
  set supp := Finset.univ.filter (fun j : Fin n => c j ≠ 0)
  have hwt : hammingWt c = supp.card := by
    unfold hammingWt; rfl
  rw [hwt]
  by_contra hlt
  push Not at hlt
  set s := supp.card
  have hs_pos : 0 < s := by
    by_contra hs0
    have hemp : supp = ∅ := Finset.card_eq_zero.mp (by omega)
    apply hc0; ext j
    by_contra hne
    have : j ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    rw [hemp] at this; exact Finset.notMem_empty _ this
  let e : Fin s ≃ supp := supp.equivFin.symm
  let x : Fin s → K := fun t => α ^ ((e t).1 : ℕ)
  let v : Fin s → K := fun t => algebraMap F K (c (e t).1) * x t ^ a
  have hx_inj : Function.Injective x := by
    intro t1 t2 heq
    have h1 := hα.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr (e t1).1.2))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (e t2).1.2)) heq
    exact e.injective (Subtype.ext (Fin.ext h1))
  have hmul : (Matrix.transpose (Matrix.vandermonde x)).mulVec v = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]
    have h0 := hvan (r : ℕ) (by omega)
    rw [aeval_vecToPoly] at h0
    have hsum : ∑ j : Fin n, algebraMap F K (c j) * (α ^ (a + (r : ℕ))) ^ (j : ℕ) =
        ∑ t : Fin s, x t ^ (r : ℕ) * v t := by
      have hfilt : ∑ j : Fin n, algebraMap F K (c j) * (α ^ (a + (r : ℕ))) ^ (j : ℕ) =
          ∑ j ∈ supp, algebraMap F K (c j) * (α ^ (a + (r : ℕ))) ^ (j : ℕ) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hnot
        have hcj : c j = 0 := by
          by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        simp [hcj]
      rw [hfilt, ← Finset.sum_attach supp]
      refine Fintype.sum_equiv e.symm _ _ (fun y => ?_)
      have hy : e (e.symm y) = y := e.apply_symm_apply y
      simp only [v, x, hy]
      rw [← pow_mul, ← pow_mul, ← pow_mul, add_mul, pow_add]
      ring
    rw [← hsum]
    exact h0
  have hdet : (Matrix.transpose (Matrix.vandermonde x)).det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    exact hx_inj
  have hv0 : v = 0 := by
    have hunit : IsUnit (Matrix.transpose (Matrix.vandermonde x)).det := isUnit_iff_ne_zero.mpr hdet
    have h := congrArg ((Matrix.transpose (Matrix.vandermonde x))⁻¹.mulVec) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec, Matrix.mulVec_zero] at h
    exact h
  have hv0_0 : v ⟨0, hs_pos⟩ = 0 := congrFun hv0 ⟨0, hs_pos⟩
  simp only [v, x] at hv0_0
  have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (e ⟨0, hs_pos⟩).1.2
  rcases mul_eq_zero.mp hv0_0 with hc_zero | hα_zero
  · have hcj0 : c (e ⟨0, hs_pos⟩).1 = 0 :=
      (RingHom.injective (algebraMap F K)) (by rw [map_zero]; exact hc_zero)
    exact (Finset.mem_filter.mp (e ⟨0, hs_pos⟩).2).2 hcj0
  · exact pow_ne_zero _ (pow_ne_zero _ (hα.ne_zero (by omega))) hα_zero

theorem bch_bound_bchCode {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] {q m : ℕ} (hq : Fintype.card F = q) (hm : Module.finrank F K = m)
    (hm2 : 2 ≤ m) {α : K} (hα : IsPrimitiveRoot α (q ^ m - 1)) {δ : ℕ} (hδ : 1 ≤ δ)
    {c : Fin (q ^ m - 1) → F} (hc : c ∈ bchCode F α (q ^ m - 1) δ) (hc0 : c ≠ 0) :
    δ ≤ hammingWt c := by
  have h := bch_bound_general hα hc0 1 (δ - 1) (fun r hr =>
    (mem_bchCode_iff hq hm hm2 hα c).mp hc (1 + r) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
  omega

theorem bch_bound_tildeBchCode {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] {q m : ℕ} (hq : Fintype.card F = q) (hm : Module.finrank F K = m)
    (hm2 : 2 ≤ m) {α : K} (hα : IsPrimitiveRoot α (q ^ m - 1)) {δ : ℕ} (hδ1 : 1 ≤ δ)
    (hδn : δ ≤ q ^ m - 1) {c : Fin (q ^ m - 1) → F}
    (hc : c ∈ tildeBchCode F α (q ^ m - 1) δ) (hc0 : c ≠ 0) :
    δ + 1 ≤ hammingWt c := by
  have h := bch_bound_general hα hc0 0 δ (fun r hr => by
    rw [zero_add]
    exact (mem_tildeBchCode_iff hq hm hm2 hα hδ1 hδn c).mp hc r (Finset.mem_range.mpr hr))
  exact h


-- =========================================================================
-- Block C: Coset Partitions, Trace Representation, and Theorems 2, 6, 12
-- =========================================================================

theorem mem_qCoset_self {q m x : ℕ} (hm : 1 ≤ m) (hx : x < q ^ m - 1) :
    x ∈ qCoset q m x := by
  refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
  simp [Nat.mod_eq_of_lt hx]

theorem qCoset_eq_of_mem {q m x y : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m)
    (hx : x < q ^ m - 1) (hy : y ∈ qCoset q m x) :
    qCoset q m y = qCoset q m x := by
  set n := q ^ m - 1
  obtain ⟨j1, hj1, rfl⟩ := Finset.mem_image.mp hy
  have hj1' := Finset.mem_range.mp hj1
  have hmod_pow : ∀ (a e : ℕ), (a * q ^ e) % n = (a * q ^ (e % m)) % n := by
    intro a e
    induction e using Nat.strongRecOn with
    | ind e ih =>
      by_cases hlt : e < m
      · rw [Nat.mod_eq_of_lt hlt]
      · have h1 : (a * q ^ e) % n = (a * q ^ (e - m)) % n := by
          conv_lhs => rw [show e = (e - m) + m by omega]
          exact pow_add_mul_mod hq hm
        rw [h1, ih (e - m) (by omega)]
        congr 2
        have : e = (e - m) + m := by omega
        conv_rhs => rw [this]
        rw [Nat.add_mod_right]
  ext z
  simp only [qCoset, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j2, hj2, rfl⟩
    refine ⟨(j1 + j2) % m, Nat.mod_lt _ (by omega), ?_⟩
    calc (x * q ^ ((j1 + j2) % m)) % n = (x * q ^ (j1 + j2)) % n := (hmod_pow x (j1 + j2)).symm
      _ = (x * q ^ j1 * q ^ j2) % n := by rw [pow_add, mul_assoc]
      _ = ((x * q ^ j1) % n * q ^ j2) % n := by rw [Nat.mod_mul_mod]
  · rintro ⟨j2, hj2, rfl⟩
    refine ⟨(m + j2 - j1) % m, Nat.mod_lt _ (by omega), ?_⟩
    calc ((x * q ^ j1) % n * q ^ ((m + j2 - j1) % m)) % n
        = (x * q ^ j1 * q ^ ((m + j2 - j1) % m)) % n := by rw [Nat.mod_mul_mod]
      _ = (x * q ^ (j1 + (m + j2 - j1) % m)) % n := by rw [pow_add, mul_assoc]
      _ = (x * q ^ ((j1 + (m + j2 - j1) % m) % m)) % n := hmod_pow x _
      _ = (x * q ^ j2) % n := by
          congr 2
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show j1 + (m + j2 - j1) = j2 + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hj2]

noncomputable def cosetLeaderOf (q m x : ℕ) : ℕ :=
  if h : (qCoset q m x).Nonempty then (qCoset q m x).min' h else 0

theorem cosetLeaderOf_mem {q m x : ℕ} (hm : 1 ≤ m) (hx : x < q ^ m - 1) :
    cosetLeaderOf q m x ∈ qCoset q m x := by
  have hne : (qCoset q m x).Nonempty := ⟨x, mem_qCoset_self hm hx⟩
  unfold cosetLeaderOf
  rw [dif_pos hne]
  exact Finset.min'_mem _ hne

theorem cosetLeaderOf_isLeader {q m x : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) (hx : x < q ^ m - 1) :
    isCosetLeader q m (cosetLeaderOf q m x) := by
  have hne : (qCoset q m x).Nonempty := ⟨x, mem_qCoset_self (by omega) hx⟩
  have hmem : cosetLeaderOf q m x ∈ qCoset q m x := cosetLeaderOf_mem (by omega) hx
  have heq : qCoset q m (cosetLeaderOf q m x) = qCoset q m x := qCoset_eq_of_mem hq hm hx hmem
  have hlt : cosetLeaderOf q m x < q ^ m - 1 := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    rw [← hj]
    exact Nat.mod_lt _ (by have := two_lt_pow_sub_one hq hm; omega)
  refine ⟨hlt, ?_⟩
  intro z hz
  rw [heq] at hz
  unfold cosetLeaderOf
  rw [dif_pos hne]
  exact Finset.min'_le _ z hz

theorem cosetLeaderOf_le {q m x y : ℕ} (hm : 1 ≤ m) (hx : x < q ^ m - 1)
    (hy : y ∈ qCoset q m x) : cosetLeaderOf q m x ≤ y := by
  have hne : (qCoset q m x).Nonempty := ⟨x, mem_qCoset_self hm hx⟩
  unfold cosetLeaderOf
  rw [dif_pos hne]
  exact Finset.min'_le _ y hy

theorem mem_biUnion_qCoset_iff {q m δ x : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m)
    (hδ : δ ≤ q ^ m - 1) (hx1 : 1 ≤ x) (hxn : x < q ^ m - 1) :
    x ∈ (Finset.Ico 1 δ).biUnion (qCoset q m) ↔ cosetLeaderOf q m x < δ := by
  constructor
  · intro hmem
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hmem
    have hi' := Finset.mem_Ico.mp hi
    have heq : qCoset q m x = qCoset q m i := qCoset_eq_of_mem hq hm (by omega) hxi
    have him : i ∈ qCoset q m x := heq ▸ mem_qCoset_self (by omega) (by omega)
    exact lt_of_le_of_lt (cosetLeaderOf_le (by omega) hxn him) hi'.2
  · intro hlt
    set L := cosetLeaderOf q m x
    have hLmem : L ∈ qCoset q m x := cosetLeaderOf_mem (by omega) hxn
    have hLpos : 1 ≤ L := by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hLmem
      have := mul_pow_mod_pos (j := j) hq hm (by omega) hxn
      omega
    have heq : qCoset q m L = qCoset q m x := qCoset_eq_of_mem hq hm hxn hLmem
    refine Finset.mem_biUnion.mpr ⟨L, Finset.mem_Ico.mpr ⟨hLpos, hlt⟩, ?_⟩
    rw [heq]
    exact mem_qCoset_self (by omega) hxn

theorem cosetLeaderOf_eq_of_isLeader {q m x : ℕ} (hm : 1 ≤ m) (hx : isCosetLeader q m x) :
    cosetLeaderOf q m x = x :=
  le_antisymm (cosetLeaderOf_le hm hx.1 (mem_qCoset_self hm hx.1))
    (hx.2 _ (cosetLeaderOf_mem hm hx.1))

theorem biUnion_card_delta1 {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) :
    ((Finset.Ico 1 (delta1 q m)).biUnion (qCoset q m)).card + m = q ^ m - 1 - 1 := by
  set n := q ^ m - 1
  have hn : 2 < n := two_lt_pow_sub_one hq hm
  obtain ⟨hd1_lead, hd1_max, hd1_card⟩ := lemma1_full hq hm
  have hd1_pos : 0 < delta1 q m := (delta1_bounds hq hm).1
  have hd1_lt : delta1 q m < n := hd1_lead.1
  set U := (Finset.Ico 1 (delta1 q m)).biUnion (qCoset q m)
  set C1 := qCoset q m (delta1 q m)
  have hdisj : Disjoint U C1 := by
    rw [Finset.disjoint_left]
    intro x hxU hxC1
    have hx_lt : x < n := by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxC1; exact Nat.mod_lt _ (by omega)
    have hx_pos : 1 ≤ x := by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxC1
      exact mul_pow_mod_pos hq hm hd1_pos hd1_lt
    have hlt := (mem_biUnion_qCoset_iff hq hm (le_of_lt hd1_lt) hx_pos hx_lt).mp hxU
    have heq : qCoset q m x = C1 := qCoset_eq_of_mem hq hm hd1_lt hxC1
    have hL : cosetLeaderOf q m x = delta1 q m := by
      unfold cosetLeaderOf; rw [heq]; exact cosetLeaderOf_eq_of_isLeader (by omega) hd1_lead
    omega
  have hunion : U ∪ C1 = Finset.Ico 1 n := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Ico]
    constructor
    · rintro (hxU | hxC1)
      · obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hxU
        have hi' := Finset.mem_Ico.mp hi
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxi
        exact ⟨mul_pow_mod_pos hq hm hi'.1 (by omega), Nat.mod_lt _ (by omega)⟩
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxC1
        exact ⟨mul_pow_mod_pos hq hm hd1_pos hd1_lt, Nat.mod_lt _ (by omega)⟩
    · intro ⟨hx1, hxn⟩
      have hL_lead := cosetLeaderOf_isLeader hq hm hxn
      have hL_le := hd1_max _ hL_lead
      by_cases hlt : cosetLeaderOf q m x < delta1 q m
      · exact Or.inl ((mem_biUnion_qCoset_iff hq hm (le_of_lt hd1_lt) hx1 hxn).mpr hlt)
      · right
        have hLeq : cosetLeaderOf q m x = delta1 q m := by omega
        have heq := qCoset_eq_of_mem hq hm hxn (cosetLeaderOf_mem (by omega) hxn)
        rw [hLeq] at heq
        rw [show C1 = qCoset q m (delta1 q m) from rfl, heq]
        exact mem_qCoset_self (by omega) hxn
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Nat.card_Ico, hd1_card] at hcard
  exact hcard

theorem biUnion_card_delta2 {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) (hd2_pos : 1 ≤ delta2 q m) :
    ((Finset.Ico 1 (delta2 q m)).biUnion (qCoset q m)).card + m + (qCoset q m (delta2 q m)).card =
      q ^ m - 1 - 1 := by
  set n := q ^ m - 1
  have hn : 2 < n := two_lt_pow_sub_one hq hm
  obtain ⟨hd1_lead, hd1_max, hd1_card⟩ := lemma1_full hq hm
  obtain ⟨hd2_lead, hd2_lt_d1, hd2_max, _, _⟩ := lemma3_full hq hm
  have hd1_pos : 0 < delta1 q m := (delta1_bounds hq hm).1
  have hd1_lt : delta1 q m < n := hd1_lead.1
  have hd2_lt : delta2 q m < n := lt_trans hd2_lt_d1 hd1_lt
  set U := (Finset.Ico 1 (delta2 q m)).biUnion (qCoset q m)
  set C1 := qCoset q m (delta1 q m)
  set C2 := qCoset q m (delta2 q m)
  have hdisj12 : Disjoint C1 C2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := qCoset_eq_of_mem hq hm hd1_lt hx1
    have h2 := qCoset_eq_of_mem hq hm hd2_lt hx2
    have heq : qCoset q m (delta1 q m) = qCoset q m (delta2 q m) := h1.symm.trans h2
    have hL1 : cosetLeaderOf q m (delta1 q m) = delta1 q m := cosetLeaderOf_eq_of_isLeader (by omega) hd1_lead
    have hL2 : cosetLeaderOf q m (delta2 q m) = delta2 q m := cosetLeaderOf_eq_of_isLeader (by omega) hd2_lead
    have hLeq : cosetLeaderOf q m (delta1 q m) = cosetLeaderOf q m (delta2 q m) := by
      unfold cosetLeaderOf; rw [heq]
    omega
  have hdisjU1 : Disjoint U C1 := by
    rw [Finset.disjoint_left]
    intro x hxU hx1
    have hx_lt : x < n := by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx1; exact Nat.mod_lt _ (by omega)
    have hx_pos : 1 ≤ x := by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx1; exact mul_pow_mod_pos hq hm hd1_pos hd1_lt
    have hlt := (mem_biUnion_qCoset_iff hq hm (le_of_lt hd2_lt) hx_pos hx_lt).mp hxU
    have heq : qCoset q m x = C1 := qCoset_eq_of_mem hq hm hd1_lt hx1
    have hL : cosetLeaderOf q m x = delta1 q m := by
      unfold cosetLeaderOf; rw [heq]; exact cosetLeaderOf_eq_of_isLeader (by omega) hd1_lead
    omega
  have hdisjU2 : Disjoint U C2 := by
    rw [Finset.disjoint_left]
    intro x hxU hx2
    have hx_lt : x < n := by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx2; exact Nat.mod_lt _ (by omega)
    have hx_pos : 1 ≤ x := by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx2; exact mul_pow_mod_pos hq hm (by omega) hd2_lt
    have hlt := (mem_biUnion_qCoset_iff hq hm (le_of_lt hd2_lt) hx_pos hx_lt).mp hxU
    have heq : qCoset q m x = C2 := qCoset_eq_of_mem hq hm hd2_lt hx2
    have hL : cosetLeaderOf q m x = delta2 q m := by
      unfold cosetLeaderOf; rw [heq]; exact cosetLeaderOf_eq_of_isLeader (by omega) hd2_lead
    omega
  have hunion : (U ∪ C1) ∪ C2 = Finset.Ico 1 n := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Ico]
    constructor
    · rintro ((hxU | hx1) | hx2)
      · obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hxU
        have hi' := Finset.mem_Ico.mp hi
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxi
        exact ⟨mul_pow_mod_pos hq hm hi'.1 (by omega), Nat.mod_lt _ (by omega)⟩
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx1
        exact ⟨mul_pow_mod_pos hq hm hd1_pos hd1_lt, Nat.mod_lt _ (by omega)⟩
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx2
        exact ⟨mul_pow_mod_pos hq hm (by omega) hd2_lt, Nat.mod_lt _ (by omega)⟩
    · intro ⟨hx1, hxn⟩
      have hL_lead := cosetLeaderOf_isLeader hq hm hxn
      have hL_le := hd1_max _ hL_lead
      by_cases hL1 : cosetLeaderOf q m x = delta1 q m
      · left; right
        have heq := qCoset_eq_of_mem hq hm hxn (cosetLeaderOf_mem (by omega) hxn)
        rw [hL1] at heq
        rw [show C1 = qCoset q m (delta1 q m) from rfl, heq]
        exact mem_qCoset_self (by omega) hxn
      · have hL_le2 := hd2_max _ hL_lead (by omega)
        by_cases hL2 : cosetLeaderOf q m x = delta2 q m
        · right
          have heq := qCoset_eq_of_mem hq hm hxn (cosetLeaderOf_mem (by omega) hxn)
          rw [hL2] at heq
          rw [show C2 = qCoset q m (delta2 q m) from rfl, heq]
          exact mem_qCoset_self (by omega) hxn
        · left; left
          exact (mem_biUnion_qCoset_iff hq hm (le_of_lt hd2_lt) hx1 hxn).mpr (by omega)
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisjU2, hdisj12⟩),
    Finset.card_union_of_disjoint hdisjU1, Nat.card_Ico, hd1_card] at hcard
  exact hcard

-- Helper: any finite-dimensional linear code of positive finrank has a minimum distance
theorem exists_hasMinDist_of_finrank_pos {F : Type} [Field F] [Fintype F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (hk : 0 < Module.finrank F C) :
    ∃ d, hasMinDist C d := by
  classical
  have hne : ∃ c ∈ C, c ≠ 0 := by
    by_contra hall
    push Not at hall
    have hbot : C = ⊥ := by
      ext c; simp only [Submodule.mem_bot]
      exact ⟨fun hc => hall c hc, fun h0 => h0 ▸ C.zero_mem⟩
    rw [hbot, finrank_bot] at hk
    omega
  set W : Finset ℕ := (Finset.univ.filter (fun c : Fin n → F => c ∈ C ∧ c ≠ 0)).image hammingWt
  have hWne : W.Nonempty := by
    obtain ⟨c, hc, hc0⟩ := hne
    exact ⟨hammingWt c, Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hc0⟩, rfl⟩⟩
  refine ⟨W.min' hWne, ?_, ?_⟩
  · intro c hc hc0
    exact Finset.min'_le W (hammingWt c)
      (Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hc0⟩, rfl⟩)
  · obtain ⟨c, hc_mem, hc_eq⟩ := Finset.mem_image.mp (Finset.min'_mem W hWne)
    obtain ⟨_, hc, hc0⟩ := Finset.mem_filter.mp hc_mem
    exact ⟨c, hc, hc0, hc_eq⟩

-- Theorem 12 (thm-dim3c) proof!
theorem biUnion_card_m3_d3 {q : ℕ} (hq : 3 ≤ q) :
    ((Finset.Ico 1 (q ^ 3 - q ^ 2 - q - 2)).biUnion (qCoset q 3)).card + 7 = q ^ 3 - 1 - 1 := by
  set n := q ^ 3 - 1
  set d := q ^ 3 - q ^ 2 - q - 2
  have hq2 : 2 ≤ q := by omega
  have hd2_eq : delta2 q 3 = d + 1 := by
    unfold delta2
    have h1 : (q - 1) * q ^ 2 = q ^ 3 - q ^ 2 := by
      have : (q - 1) * q ^ 2 + q ^ 2 = q ^ 3 := by
        rw [← add_one_mul, Nat.sub_add_cancel (by omega)]; ring
      omega
    have h2 : q ^ 2 + q + 2 ≤ q ^ 3 := by nlinarith
    simp only [Nat.reduceSub, Nat.reduceDiv, pow_one]
    omega
  have hq3_ge : q ^ 2 + q + 3 ≤ q ^ 3 := by
    have : q ^ 3 = q * q ^ 2 := by ring
    nlinarith
  have hd_pos : 1 ≤ d := by omega
  have hd_lt : d < n := by omega
  have hd_mul : (d * q) % n = d := by
    have hfact : d = (q - 2) * (q ^ 2 + q + 1) := by
      have h1 : (q - 2) * (q ^ 2 + q + 1) + 2 * (q ^ 2 + q + 1) = q * (q ^ 2 + q + 1) := by
        rw [← add_mul, Nat.sub_add_cancel (by omega)]
      have h2 : q * (q ^ 2 + q + 1) = q ^ 3 + q ^ 2 + q := by ring
      have h3 : q ^ 2 + q + 2 ≤ q ^ 3 := by nlinarith
      omega
    have hn_fact : n = (q - 1) * (q ^ 2 + q + 1) := by
      have h1 : (q - 1) * (q ^ 2 + q + 1) + (q ^ 2 + q + 1) = q * (q ^ 2 + q + 1) := by
        rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
      have h2 : q * (q ^ 2 + q + 1) = q ^ 3 + q ^ 2 + q := by ring
      have h3 : 1 ≤ q ^ 3 := by nlinarith
      omega
    have heq : d * q = (q - 2) * n + d := by
      rw [hfact, hn_fact]
      have : (q - 2) * (q ^ 2 + q + 1) * q = (q - 2) * ((q - 1) * (q ^ 2 + q + 1)) + (q - 2) * (q ^ 2 + q + 1) := by
        have hq1 : (q - 1) + 1 = q := by omega
        calc (q - 2) * (q ^ 2 + q + 1) * q
            = (q - 2) * (q ^ 2 + q + 1) * ((q - 1) + 1) := by rw [hq1]
          _ = (q - 2) * ((q - 1) * (q ^ 2 + q + 1)) + (q - 2) * (q ^ 2 + q + 1) := by ring
      exact this
    rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hd_lt]
  have hCd : qCoset q 3 d = {d} := by
    ext x
    simp only [qCoset, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hjpow : ∀ t, (d * q ^ t) % n = d := by
        intro t
        induction t with
        | zero => simp [Nat.mod_eq_of_lt hd_lt]
        | succ t ih =>
          calc (d * q ^ (t + 1)) % n = (d * q ^ t * q) % n := by rw [pow_succ, mul_assoc]
            _ = ((d * q ^ t) % n * q) % n := (Nat.mod_mul_mod _ _ _).symm
            _ = (d * q) % n := by rw [ih]
            _ = d := hd_mul
      exact hjpow j
    · rintro rfl
      exact ⟨0, by omega, by simp [n, Nat.mod_eq_of_lt hd_lt]⟩
  have hbi : (Finset.Ico 1 (delta2 q 3)).biUnion (qCoset q 3) =
      (Finset.Ico 1 d).biUnion (qCoset q 3) ∪ {d} := by
    rw [hd2_eq, Nat.Ico_succ_right_eq_insert_Ico hd_pos, Finset.biUnion_insert, hCd, Finset.union_comm]
  have hnotmem : d ∉ (Finset.Ico 1 d).biUnion (qCoset q 3) := by
    rw [mem_biUnion_qCoset_iff hq2 (by omega) (le_of_lt hd_lt) hd_pos hd_lt]
    have hlead : isCosetLeader q 3 d := ⟨hd_lt, by intro x hx; rw [hCd, Finset.mem_singleton] at hx; omega⟩
    rw [cosetLeaderOf_eq_of_isLeader (by omega) hlead]
    omega
  have hcard1 := biUnion_card_delta2 hq2 (by omega : 2 ≤ 3) (by omega)
  have hcard2 : (qCoset q 3 (delta2 q 3)).card = 3 := (lemma3_full hq2 (by omega)).2.2.2.1 ⟨1, rfl⟩
  rw [hbi, Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hnotmem),
    Finset.card_singleton, hcard2] at hcard1
  omega

def claim_12 : Prop :=
  ∀ (q : ℕ) (hq2 : 2 < q) (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] (α : K),
    Fintype.card F = q → Module.finrank F K = 3 → IsPrimitiveRoot α (q ^ 3 - 1) →
    (Module.finrank F (tildeBchCode F α (q ^ 3 - 1) (q ^ 3 - q ^ 2 - q - 2)) = 7 ∧
      ∃ d, hasMinDist (tildeBchCode F α (q ^ 3 - 1) (q ^ 3 - q ^ 2 - q - 2)) d ∧
        q ^ 3 - q ^ 2 - q - 1 ≤ d) ∧
    (Module.finrank F (bchCode F α (q ^ 3 - 1) (q ^ 3 - q ^ 2 - q - 2)) = 8 ∧
      ∃ d, hasMinDist (bchCode F α (q ^ 3 - 1) (q ^ 3 - q ^ 2 - q - 2)) d ∧
        q ^ 3 - q ^ 2 - q - 2 ≤ d)

theorem prove_claim_12 : claim_12 := by
  intro q hq2 F K _ _ _ _ _ α hq hm hα
  set δ := q ^ 3 - q ^ 2 - q - 2
  have hq3 : 3 ≤ q := by omega
  have hq3_ge : q ^ 2 + q + 3 ≤ q ^ 3 := by
    have : q ^ 3 = q * q ^ 2 := by ring
    nlinarith
  have hδ1 : 1 ≤ δ := by omega
  have hδn : δ ≤ q ^ 3 - 1 := by omega
  have hcard : ((Finset.Ico 1 δ).biUnion (qCoset q 3)).card + 7 = q ^ 3 - 1 - 1 :=
    biUnion_card_m3_d3 hq3
  have hdim_t : Module.finrank F (tildeBchCode F α (q ^ 3 - 1) δ) = 7 := by
    rw [finrank_tildeBchCode hq hm (by omega) hα hδn]
    omega
  have hdim : Module.finrank F (bchCode F α (q ^ 3 - 1) δ) = 8 := by
    rw [finrank_bchCode hq hm (by omega) hα δ]
    have : 2 < q ^ 3 - 1 := two_lt_pow_sub_one (by omega) (by omega)
    omega
  refine ⟨⟨hdim_t, ?_⟩, ⟨hdim, ?_⟩⟩
  · obtain ⟨d, hd⟩ := exists_hasMinDist_of_finrank_pos (tildeBchCode F α (q ^ 3 - 1) δ) (by omega)
    obtain ⟨c, hc, hc0, hwt⟩ := hd.2
    have hge := bch_bound_tildeBchCode hq hm (by omega) hα hδ1 hδn hc hc0
    have hδp : q ^ 3 - q ^ 2 - q - 1 = δ + 1 := by omega
    exact ⟨d, hd, by omega⟩
  · obtain ⟨d, hd⟩ := exists_hasMinDist_of_finrank_pos (bchCode F α (q ^ 3 - 1) δ) (by omega)
    obtain ⟨c, hc, hc0, hwt⟩ := hd.2
    have hge := bch_bound_bchCode hq hm (by omega) hα hδ1 hc hc0
    exact ⟨d, hd, by omega⟩

-- Trace representation lemmas (Delsarte)
theorem sum_primRoot_pow_eq_zero {K : Type} [Field K] {n : ℕ} {α : K}
    (hα : IsPrimitiveRoot α n) {k : ℕ} (hndvd : ¬ n ∣ k) :
    ∑ j : Fin n, α ^ (k * (j : ℕ)) = 0 := by
  set w : K := α ^ k
  have hw1 : w ≠ 1 := by
    intro h1
    exact hndvd (hα.dvd_of_pow_eq_one k h1)
  have hgeom : (w - 1) * ∑ j : Fin n, w ^ (j : ℕ) = w ^ n - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => w ^ j), mul_comm]
    exact geom_sum_mul w n
  have hwn : w ^ n = 1 := by
    show (α ^ k) ^ n = 1
    rw [← pow_mul, mul_comm, pow_mul, hα.pow_eq_one, one_pow]
  rw [hwn, sub_self] at hgeom
  have hsum0 : ∑ j : Fin n, w ^ (j : ℕ) = 0 := (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hw1)
  convert hsum0 using 1
  congr 1; ext j; simp [w, ← pow_mul]

theorem aeval_traceVec_eq_zero {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] {q m : ℕ} (hq : Fintype.card F = q) (hm : Module.finrank F K = m)
    (hm2 : 2 ≤ m) {α : K} (hα : IsPrimitiveRoot α (q ^ m - 1))
    {e i : ℕ} (hi : i < q ^ m - 1) (a : K)
    (hnot : ∀ t < m, ¬ (q ^ m - 1) ∣ (i + e * q ^ t)) :
    Polynomial.aeval (α ^ i)
      (vecToPoly (fun j : Fin (q ^ m - 1) => Algebra.trace F K (a * (α ^ (j : ℕ)) ^ e))) = 0 := by
  set n := q ^ m - 1
  rw [aeval_vecToPoly]
  have htr : ∀ x : K, algebraMap F K (Algebra.trace F K x) =
      ∑ t ∈ Finset.range m, x ^ (q ^ t) := by
    intro x
    rw [FiniteField.algebraMap_trace_eq_sum_pow, hm, Nat.card_eq_fintype_card, hq]
  simp_rw [htr, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro t ht
  have ht' := Finset.mem_range.mp ht
  have hfactor : ∑ j : Fin n, (a * (α ^ (j : ℕ)) ^ e) ^ (q ^ t) * (α ^ i) ^ (j : ℕ) =
      a ^ (q ^ t) * ∑ j : Fin n, α ^ ((i + e * q ^ t) * (j : ℕ)) := by
    rw [Finset.mul_sum]
    congr 1; ext j
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
    congr 2; ring
  rw [hfactor, sum_primRoot_pow_eq_zero hα (hnot t ht'), mul_zero]

theorem trace_nondegenerate {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] {a : K} (ha : ∀ x : K, Algebra.trace F K (a * x) = 0) : a = 0 := by
  have hnd := (traceForm_nondegenerate F K).1 a
  apply hnd
  intro x
  rw [Algebra.traceForm_apply]
  exact ha x

theorem trace_surjective {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] {a : K} (ha : a ≠ 0) :
    Function.Surjective (fun x : K => Algebra.trace F K (a * x)) := by
  have hex : ∃ x : K, Algebra.trace F K (a * x) ≠ 0 := by
    by_contra hall; push Not at hall
    exact ha (trace_nondegenerate hall)
  obtain ⟨x0, hx0⟩ := hex
  intro y
  refine ⟨algebraMap F K (y * (Algebra.trace F K (a * x0))⁻¹) * x0, ?_⟩
  dsimp only
  have h1 : a * (algebraMap F K (y * (Algebra.trace F K (a * x0))⁻¹) * x0) =
      (y * (Algebra.trace F K (a * x0))⁻¹) • (a * x0) := by
    rw [Algebra.smul_def]; ring
  rw [h1, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx0, mul_one]

theorem card_trace_eq {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] {q m : ℕ} (hq : Fintype.card F = q) (hm : Module.finrank F K = m)
    (hm1 : 1 ≤ m) {a : K} (ha : a ≠ 0) (c : F) :
    letI := Classical.decEq F
    (Finset.univ.filter (fun x : K => Algebra.trace F K (a * x) = c)).card = q ^ (m - 1) := by
  classical
  let L : K →ₗ[F] F := (Algebra.trace F K).comp (LinearMap.mulLeft F a)
  have hsurj : Function.Surjective L := trace_surjective ha
  obtain ⟨x0, hx0⟩ := hsurj c
  have hfilt : (Finset.univ.filter (fun x : K => L x = c)).card =
      (Finset.univ.filter (fun x : K => L x = 0)).card := by
    refine Finset.card_bij (fun x _ => x - x0) ?_ ?_ ?_
    · intro x hx
      have hLx : L x = c := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [map_sub, hLx, hx0, sub_self]
    · intro x1 _ x2 _ heq; exact sub_left_injective heq
    · intro y hy
      have hLy : L y = 0 := (Finset.mem_filter.mp hy).2
      refine ⟨y + x0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ring⟩
      rw [map_add, hLy, hx0, zero_add]
  have hker_card : (Finset.univ.filter (fun x : K => L x = 0)).card = Fintype.card (LinearMap.ker L) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨x, hx⟩ => ⟨x, (Finset.mem_filter.mp hx).2⟩
        invFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  have hker_dim : Module.finrank F (LinearMap.ker L) = m - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hrg : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hsurj
    rw [hrg, finrank_top, Module.finrank_self, hm] at hrn
    omega
  have hcard_ker : Fintype.card (LinearMap.ker L) = q ^ (m - 1) := by
    have h := Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker L)
    rw [hq, hker_dim] at h
    exact h
  show (Finset.univ.filter (fun x : K => L x = c)).card = q ^ (m - 1)
  rw [hfilt, hker_card, hcard_ker]

noncomputable def primRootEquiv {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] {q m : ℕ} (hq : Fintype.card F = q) (hm : Module.finrank F K = m)
    (hm2 : 2 ≤ m) {α : K} (hα : IsPrimitiveRoot α (q ^ m - 1)) :
    Fin (q ^ m - 1) ≃ {x : K // x ≠ 0} := by
  classical
  have hq2 : 2 ≤ q := q_ge_two_of_card hq
  have hn : 2 < q ^ m - 1 := two_lt_pow_sub_one hq2 hm2
  let f : Fin (q ^ m - 1) → {x : K // x ≠ 0} :=
    fun j => ⟨α ^ (j : ℕ), pow_ne_zero _ (hα.ne_zero (by omega))⟩
  have hinj : Function.Injective f := by
    intro j1 j2 heq
    have h1 : α ^ (j1 : ℕ) = α ^ (j2 : ℕ) := congrArg Subtype.val heq
    exact Fin.ext (hα.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr j1.2))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr j2.2)) h1)
  have hcard : Fintype.card (Fin (q ^ m - 1)) = Fintype.card {x : K // x ≠ 0} := by
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq, card_K_eq hq hm]
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)

noncomputable def traceMap1 (F K : Type) [Field F] [Field K] [Algebra F K]
    (α : K) (n : ℕ) : K →ₗ[F] (Fin n → F) where
  toFun a j := Algebra.trace F K (a * α ^ (j : ℕ))
  map_add' a b := by ext j; simp [add_mul, map_add]
  map_smul' r a := by ext j; simp [smul_mul_assoc, map_smul]

noncomputable def traceMap1Const (F K : Type) [Field F] [Field K] [Algebra F K]
    (α : K) (n : ℕ) : (K × F) →ₗ[F] (Fin n → F) where
  toFun p j := Algebra.trace F K (p.1 * α ^ (j : ℕ)) + p.2
  map_add' p1 p2 := by ext j; simp [add_mul, map_add]; ring
  map_smul' r p := by ext j; simp [smul_mul_assoc, map_smul, mul_add]

theorem tildeBchCode_delta1_eq_trace {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] {q m : ℕ} (hq : Fintype.card F = q) (hm : Module.finrank F K = m)
    (hm2 : 2 ≤ m) {α : K} (hα : IsPrimitiveRoot α (q ^ m - 1)) :
    LinearMap.range (traceMap1 F K α (q ^ m - 1)) = tildeBchCode F α (q ^ m - 1) (delta1 q m) ∧
    Function.Injective (traceMap1 F K α (q ^ m - 1)) := by
  have hq2 : 2 ≤ q := q_ge_two_of_card hq
  have hn : 2 < q ^ m - 1 := two_lt_pow_sub_one hq2 hm2
  obtain ⟨hd1_pos, hd1_lt⟩ := delta1_bounds hq2 hm2
  have hle : LinearMap.range (traceMap1 F K α (q ^ m - 1)) ≤ tildeBchCode F α (q ^ m - 1) (delta1 q m) := by
    rintro _ ⟨a, rfl⟩
    rw [mem_tildeBchCode_iff hq hm hm2 hα hd1_pos (le_of_lt hd1_lt)]
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have htr := aeval_traceVec_eq_zero (e := 1) hq hm hm2 hα (by omega : i < q ^ m - 1) a ?_
    · simpa [traceMap1] using htr
    · intro t ht hdvd
      have hqt_lt : q ^ t < q ^ m - 1 := by
        have h1 : q ^ t ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : q * q ^ (m - 1) = q ^ m := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        have h3 : 2 ≤ q ^ (m - 1) := by
          calc 2 ≤ q := hq2
            _ = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hn1 : (q ^ m - 1) + 1 = q ^ m := by omega
        nlinarith
      obtain ⟨k, hk⟩ := hdvd
      have hk1 : k = 1 := by
        have hpos : 0 < i + 1 * q ^ t := by have := Nat.one_le_pow t q (by omega); omega
        nlinarith
      rw [hk1, mul_one, one_mul] at hk
      have hcd1 : q ^ m - 1 - delta1 q m = q ^ (m - 1) := comp_delta1 hq2 hm2
      have hqt_le : q ^ t ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  have hinj : Function.Injective (traceMap1 F K α (q ^ m - 1)) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    apply trace_nondegenerate (F := F)
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · set e := primRootEquiv hq hm hm2 hα
      have hx_eq : α ^ ((e.symm ⟨x, hx⟩ : Fin (q ^ m - 1)) : ℕ) = x :=
        congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
      have hj := congrFun ha (e.symm ⟨x, hx⟩)
      simpa [traceMap1, hx_eq] using hj
  have hdim_range : Module.finrank F (LinearMap.range (traceMap1 F K α (q ^ m - 1))) = m := by
    rw [LinearMap.finrank_range_of_inj hinj, hm]
  have hdim_code : Module.finrank F (tildeBchCode F α (q ^ m - 1) (delta1 q m)) = m := by
    rw [finrank_tildeBchCode hq hm hm2 hα (le_of_lt hd1_lt)]
    have hcard := biUnion_card_delta1 hq2 hm2
    omega
  exact ⟨Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim_range, hdim_code]), hinj⟩

theorem bchCode_delta1_eq_trace {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] {q m : ℕ} (hq : Fintype.card F = q) (hm : Module.finrank F K = m)
    (hm2 : 2 ≤ m) {α : K} (hα : IsPrimitiveRoot α (q ^ m - 1)) :
    LinearMap.range (traceMap1Const F K α (q ^ m - 1)) = bchCode F α (q ^ m - 1) (delta1 q m) ∧
    Function.Injective (traceMap1Const F K α (q ^ m - 1)) := by
  have hq2 : 2 ≤ q := q_ge_two_of_card hq
  have hn : 2 < q ^ m - 1 := two_lt_pow_sub_one hq2 hm2
  obtain ⟨hd1_pos, hd1_lt⟩ := delta1_bounds hq2 hm2
  have hle : LinearMap.range (traceMap1Const F K α (q ^ m - 1)) ≤ bchCode F α (q ^ m - 1) (delta1 q m) := by
    rintro _ ⟨⟨a, c⟩, rfl⟩
    rw [mem_bchCode_iff hq hm hm2 hα]
    intro i hi
    have hi' := Finset.mem_Ico.mp hi
    have hadd : vecToPoly (traceMap1Const F K α (q ^ m - 1) (a, c)) =
        vecToPoly (traceMap1 F K α (q ^ m - 1) a) +
        vecToPoly (fun _ : Fin (q ^ m - 1) => c) := by
      unfold vecToPoly; rw [← Finset.sum_add_distrib]; congr 1; ext j
      simp [traceMap1Const, traceMap1, add_mul]
    rw [hadd, map_add]
    have h1 : Polynomial.aeval (α ^ i) (vecToPoly (traceMap1 F K α (q ^ m - 1) a)) = 0 := by
      have hmem : traceMap1 F K α (q ^ m - 1) a ∈ tildeBchCode F α (q ^ m - 1) (delta1 q m) := by
        rw [← (tildeBchCode_delta1_eq_trace hq hm hm2 hα).1]
        exact ⟨a, rfl⟩
      exact (mem_tildeBchCode_iff hq hm hm2 hα hd1_pos (le_of_lt hd1_lt) _).mp hmem i (Finset.mem_range.mpr hi'.2)
    have h2 : Polynomial.aeval (α ^ i) (vecToPoly (fun _ : Fin (q ^ m - 1) => c)) = 0 := by
      rw [aeval_vecToPoly, ← Finset.mul_sum]
      have hndvd : ¬ (q ^ m - 1) ∣ i := Nat.not_dvd_of_pos_of_lt hi'.1 (by omega)
      have hsum : ∑ j : Fin (q ^ m - 1), (α ^ i) ^ (j : ℕ) = 0 := by
        convert sum_primRoot_pow_eq_zero hα hndvd using 1
        congr 1; ext j; rw [← pow_mul]
      rw [hsum, mul_zero]
    rw [h1, h2, add_zero]
  have hinj : Function.Injective (traceMap1Const F K α (q ^ m - 1)) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, c⟩ h0
    have ha0 : a = 0 := by
      by_contra ha
      have hcnt := card_trace_eq hq hm (by omega) ha (-c)
      have hall : ∀ x : K, x ≠ 0 → Algebra.trace F K (a * x) = -c := by
        intro x hx
        set e := primRootEquiv hq hm hm2 hα
        have hx_eq : α ^ ((e.symm ⟨x, hx⟩ : Fin (q ^ m - 1)) : ℕ) = x :=
          congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
        have hj := congrFun h0 (e.symm ⟨x, hx⟩)
        simp only [traceMap1Const, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, hx_eq] at hj
        exact eq_neg_of_add_eq_zero_left hj
      classical
      have hsub : (Finset.univ.erase (0 : K)) ⊆ Finset.univ.filter (fun x : K => Algebra.trace F K (a * x) = -c) := by
        intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall x (Finset.ne_of_mem_erase hx)⟩
      have hle_card := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_K_eq hq hm, hcnt] at hle_card
      have hqm : 2 * q ^ (m - 1) ≤ q ^ m := by
        calc 2 * q ^ (m - 1) ≤ q * q ^ (m - 1) := Nat.mul_le_mul_right _ hq2
          _ = q ^ m := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hpow2 : 2 ≤ q ^ (m - 1) := by
        calc 2 ≤ q := hq2
          _ = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    subst ha0
    have hc0 : c = 0 := by
      have hj := congrFun h0 ⟨0, by omega⟩
      simpa [traceMap1Const] using hj
    subst hc0; rfl
  have hdim_range : Module.finrank F (LinearMap.range (traceMap1Const F K α (q ^ m - 1))) = m + 1 := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, hm, Module.finrank_self]
  have hdim_code : Module.finrank F (bchCode F α (q ^ m - 1) (delta1 q m)) = m + 1 := by
    rw [finrank_bchCode hq hm hm2 hα (delta1 q m)]
    have hcard := biUnion_card_delta1 hq2 hm2
    omega
  exact ⟨Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim_range, hdim_code]), hinj⟩

-- Griesmer bound sums for Theorem 2
theorem meetsGriesmer_delta1_tilde {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) :
    meetsGriesmer q (q ^ m - 1) m (delta1 q m + 1) := by
  unfold meetsGriesmer
  have hd1p : delta1 q m + 1 = (q - 1) * q ^ (m - 1) := by
    unfold delta1
    have h1 : 1 ≤ q - 1 := by omega
    have h2 : 1 ≤ q ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
    have : 1 ≤ (q - 1) * q ^ (m - 1) := by nlinarith
    omega
  rw [hd1p]
  have hterm : ∀ i ∈ Finset.range m,
      Nat.ceil ((((q - 1) * q ^ (m - 1) : ℕ) : ℚ) / ((q ^ i : ℕ) : ℚ)) = (q - 1) * q ^ (m - 1 - i) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hq0 : ((q ^ i : ℕ) : ℚ) ≠ 0 := by positivity
    have hdiv : (((q - 1) * q ^ (m - 1) : ℕ) : ℚ) / ((q ^ i : ℕ) : ℚ) =
        (((q - 1) * q ^ (m - 1 - i) : ℕ) : ℚ) := by
      rw [div_eq_iff hq0]
      norm_cast
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hdiv, Nat.ceil_natCast]
  rw [Finset.sum_congr rfl hterm]
  -- Telescoping sum: ∑ i ∈ range m, (q - 1) * q ^ (m - 1 - i) = q ^ m - 1
  have hsum : ∑ i ∈ Finset.range m, (q - 1) * q ^ (m - 1 - i) =
      ∑ j ∈ Finset.range m, (q - 1) * q ^ j := by
    refine Finset.sum_bij (fun i _ => m - 1 - i) ?_ ?_ ?_ ?_
    · intro i hi; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)
    · intro i1 hi1 i2 hi2 heq
      have := Finset.mem_range.mp hi1; have := Finset.mem_range.mp hi2; omega
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      exact ⟨m - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  rw [hsum]
  have htele : ∀ k : ℕ, ∑ j ∈ Finset.range k, (q - 1) * q ^ j = q ^ k - 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
      have h2 : (q - 1) * q ^ k + q ^ k = q ^ (k + 1) := by
        rw [← add_one_mul, Nat.sub_add_cancel (by omega), pow_succ']
      omega
  exact (htele m).symm

theorem meetsGriesmer_delta1 {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) :
    meetsGriesmer q (q ^ m - 1) (m + 1) (delta1 q m) := by
  unfold meetsGriesmer
  have hd1_pos : 0 < delta1 q m := (delta1_bounds hq hm).1
  have hd1_lt : delta1 q m < q ^ m - 1 := (delta1_bounds hq hm).2
  have hmid : ∀ i ∈ Finset.range (m - 1),
      Nat.ceil ((delta1 q m : ℚ) / ((q ^ (i + 1) : ℕ) : ℚ)) = (q - 1) * q ^ (m - 1 - (i + 1)) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    set k := (q - 1) * q ^ (m - 1 - (i + 1))
    have hk_pos : 1 ≤ k := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega))
    rw [Nat.ceil_eq_iff (by omega)]
    have hpos : (0 : ℚ) < ((q ^ (i + 1) : ℕ) : ℚ) := by positivity
    have hprod : k * q ^ (i + 1) = (q - 1) * q ^ (m - 1) := by
      show (q - 1) * q ^ (m - 1 - (i + 1)) * q ^ (i + 1) = (q - 1) * q ^ (m - 1)
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
    have hd1_eq : delta1 q m + 1 = k * q ^ (i + 1) := by
      unfold delta1
      have : 1 ≤ k * q ^ (i + 1) := Nat.mul_pos hk_pos (Nat.one_le_pow _ _ (by omega))
      omega
    have hqi : 2 ≤ q ^ (i + 1) := by
      calc 2 ≤ q := hq
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ (i + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    constructor
    · rw [lt_div_iff₀ hpos]
      have hcast : ((k - 1 : ℕ) : ℚ) * ((q ^ (i + 1) : ℕ) : ℚ) < (delta1 q m : ℚ) := by
        norm_cast
        have : (k - 1) * q ^ (i + 1) + q ^ (i + 1) = k * q ^ (i + 1) := by
          rw [← add_one_mul, Nat.sub_add_cancel hk_pos]
        omega
      simpa [Nat.cast_sub hk_pos] using hcast
    · rw [div_le_iff₀ hpos]
      norm_cast; omega
  have hsum_mid : ∑ i ∈ Finset.range (m - 1), Nat.ceil ((delta1 q m : ℚ) / ((q ^ (i + 1) : ℕ) : ℚ)) =
      ∑ i ∈ Finset.range (m - 1), (q - 1) * q ^ (m - 1 - (i + 1)) :=
    Finset.sum_congr rfl hmid
  -- Compare with meetsGriesmer_delta1_tilde!
  have htilde := meetsGriesmer_delta1_tilde hq hm
  unfold meetsGriesmer at htilde
  have hm_eq : m = (m - 1) + 1 := by omega
  have hsum_eq : ∑ i ∈ Finset.range m, Nat.ceil (((delta1 q m + 1 : ℕ) : ℚ) / ((q ^ i : ℕ) : ℚ)) =
      (delta1 q m + 1) + ∑ i ∈ Finset.range (m - 1), (q - 1) * q ^ (m - 1 - (i + 1)) := by
    have hsplit : ∑ i ∈ Finset.range m, Nat.ceil (((delta1 q m + 1 : ℕ) : ℚ) / ((q ^ i : ℕ) : ℚ)) =
        (∑ i ∈ Finset.range (m - 1), Nat.ceil (((delta1 q m + 1 : ℕ) : ℚ) / ((q ^ (i + 1) : ℕ) : ℚ))) +
        Nat.ceil (((delta1 q m + 1 : ℕ) : ℚ) / ((q ^ 0 : ℕ) : ℚ)) := by
      have hs := Finset.sum_range_succ' (fun i => Nat.ceil (((delta1 q m + 1 : ℕ) : ℚ) / ((q ^ i : ℕ) : ℚ))) (m - 1)
      rwa [show m - 1 + 1 = m by omega] at hs
    rw [hsplit, add_comm]
    congr 1
    · simp only [pow_zero, Nat.cast_one, div_one, Nat.ceil_natCast]
    · apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hd1p : delta1 q m + 1 = (q - 1) * q ^ (m - 1) := by
        unfold delta1
        have : 1 ≤ (q - 1) * q ^ (m - 1) := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega))
        omega
      rw [hd1p]
      have hq0 : ((q ^ (i + 1) : ℕ) : ℚ) ≠ 0 := by positivity
      have hdiv : (((q - 1) * q ^ (m - 1) : ℕ) : ℚ) / ((q ^ (i + 1) : ℕ) : ℚ) =
          (((q - 1) * q ^ (m - 1 - (i + 1)) : ℕ) : ℚ) := by
        rw [div_eq_iff hq0]; norm_cast
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hdiv, Nat.ceil_natCast]
  have hsplit2 : ∑ i ∈ Finset.range (m + 1), Nat.ceil ((delta1 q m : ℚ) / ((q ^ i : ℕ) : ℚ)) =
      (∑ i ∈ Finset.range (m - 1), Nat.ceil ((delta1 q m : ℚ) / ((q ^ (i + 1) : ℕ) : ℚ))) +
      Nat.ceil ((delta1 q m : ℚ) / ((q ^ 0 : ℕ) : ℚ)) +
      Nat.ceil ((delta1 q m : ℚ) / ((q ^ m : ℕ) : ℚ)) := by
    rw [Finset.sum_range_succ]
    congr 1
    have hs := Finset.sum_range_succ' (fun i => Nat.ceil ((delta1 q m : ℚ) / ((q ^ i : ℕ) : ℚ))) (m - 1)
    rwa [show m - 1 + 1 = m by omega] at hs
  have h0 : Nat.ceil ((delta1 q m : ℚ) / ((q ^ 0 : ℕ) : ℚ)) = delta1 q m := by
    simp only [pow_zero, Nat.cast_one, div_one, Nat.ceil_natCast]
  have hm_term : Nat.ceil ((delta1 q m : ℚ) / ((q ^ m : ℕ) : ℚ)) = 1 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    have hpos : (0 : ℚ) < (q ^ m : ℚ) := by positivity
    constructor
    · norm_num
      exact div_pos (Nat.cast_pos.mpr hd1_pos) hpos
    · push_cast
      rw [div_le_one hpos]
      exact_mod_cast (show delta1 q m ≤ q ^ m by omega)
  rw [hsplit2, h0, hm_term, hsum_mid]
  omega

def claim_3 : Prop :=
  ∀ (q m : ℕ) (hm : 1 < m) (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] (α : K),
    Fintype.card F = q → Module.finrank F K = m → IsPrimitiveRoot α (q ^ m - 1) →
    hasParams (tildeBchCode F α (q ^ m - 1) (delta1 q m)) m (delta1 q m + 1) ∧
    meetsGriesmer q (q ^ m - 1) m (delta1 q m + 1) ∧
    hasParams (bchCode F α (q ^ m - 1) (delta1 q m)) (m + 1) (delta1 q m) ∧
    meetsGriesmer q (q ^ m - 1) (m + 1) (delta1 q m)

theorem prove_claim_3 : claim_3 := by
  classical
  intro q m hm F K _ _ _ _ _ α hq hdeg hα
  have hq2 : 2 ≤ q := q_ge_two_of_card hq
  have hn : 2 < q ^ m - 1 := two_lt_pow_sub_one hq2 hm
  obtain ⟨hd1_pos, hd1_lt⟩ := delta1_bounds hq2 hm
  have hcd1 : q ^ m - 1 - delta1 q m = q ^ (m - 1) := comp_delta1 hq2 hm
  obtain ⟨hL1_eq, hL1_inj⟩ := tildeBchCode_delta1_eq_trace hq hdeg hm hα
  obtain ⟨hL2_eq, hL2_inj⟩ := bchCode_delta1_eq_trace hq hdeg hm hα
  have hwt_tr : ∀ (a : K) (c : F), a ≠ 0 →
      hammingWt (fun j : Fin (q ^ m - 1) => Algebra.trace F K (a * α ^ (j : ℕ)) + c) =
        if c = 0 then delta1 q m + 1 else delta1 q m := by
    intro a c ha
    set e := primRootEquiv hq hdeg hm hα
    have hbij : hammingWt (fun j : Fin (q ^ m - 1) => Algebra.trace F K (a * α ^ (j : ℕ)) + c) =
        (Finset.univ.filter (fun x : {x : K // x ≠ 0} => Algebra.trace F K (a * x.1) + c ≠ 0)).card := by
      unfold hammingWt
      refine Finset.card_bij (fun j _ => e j) ?_ ?_ ?_
      · intro j hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact (Finset.mem_filter.mp hj).2
      · intro j1 _ j2 _ h; exact e.injective h
      · intro x hx
        refine ⟨e.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply x⟩
        have hval : (e (e.symm x)).1 = x.1 := congrArg Subtype.val (e.apply_symm_apply x)
        have hx' : Algebra.trace F K (a * x.1) + c ≠ 0 := (Finset.mem_filter.mp hx).2
        show Algebra.trace F K (a * (e (e.symm x)).1) + c ≠ 0
        rw [hval]; exact hx'
    rw [hbij]
    have hcomp : (Finset.univ.filter (fun x : {x : K // x ≠ 0} => Algebra.trace F K (a * x.1) + c ≠ 0)).card +
        (Finset.univ.filter (fun x : {x : K // x ≠ 0} => Algebra.trace F K (a * x.1) = -c)).card = q ^ m - 1 := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset {x : K // x ≠ 0}))
        (p := fun x : {x : K // x ≠ 0} => Algebra.trace F K (a * x.1) + c ≠ 0)
      have hcard_u : (Finset.univ : Finset {x : K // x ≠ 0}).card = q ^ m - 1 := by
        rw [Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_subtype_eq, card_K_eq hq hdeg]
      rw [hcard_u] at hpart
      convert hpart using 2
      congr 1; ext x; simp [add_eq_zero_iff_eq_neg]
    have hcnt := card_trace_eq hq hdeg (by omega) ha (-c)
    have hnz_cnt : (Finset.univ.filter (fun x : {x : K // x ≠ 0} => Algebra.trace F K (a * x.1) = -c)).card =
        if c = 0 then q ^ (m - 1) - 1 else q ^ (m - 1) := by
      have hbij2 : (Finset.univ.filter (fun x : {x : K // x ≠ 0} => Algebra.trace F K (a * x.1) = -c)).card =
          ((Finset.univ.filter (fun x : K => Algebra.trace F K (a * x) = -c)).erase 0).card := by
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx
          exact Finset.mem_erase.mpr ⟨x.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩⟩
        · intro x1 _ x2 _ h; exact Subtype.ext h
        · intro x hx
          obtain ⟨hx0, hxf⟩ := Finset.mem_erase.mp hx
          exact ⟨⟨x, hx0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxf).2⟩, rfl⟩
      rw [hbij2]
      split_ifs with hc0
      · subst hc0
        have h0mem : (0 : K) ∈ Finset.univ.filter (fun x : K => Algebra.trace F K (a * x) = -0) := by
          simp
        rw [Finset.card_erase_of_mem h0mem, hcnt]
      · have h0not : (0 : K) ∉ Finset.univ.filter (fun x : K => Algebra.trace F K (a * x) = -c) := by
          simp [hc0]
        rw [Finset.erase_eq_of_notMem h0not, hcnt]
    rw [hnz_cnt] at hcomp
    split_ifs at hcomp ⊢
    · have : 1 ≤ q ^ (m - 1) := Nat.one_le_pow _ _ (by omega); omega
    · omega
  refine ⟨⟨?_, ?_, ?_⟩, meetsGriesmer_delta1_tilde hq2 hm, ⟨?_, ?_, ?_⟩, meetsGriesmer_delta1 hq2 hm⟩
  · rw [← hL1_eq, LinearMap.finrank_range_of_inj hL1_inj, hdeg]
  · intro c hc hc0
    rw [← hL1_eq] at hc
    obtain ⟨a, rfl⟩ := hc
    have ha : a ≠ 0 := by intro h0; apply hc0; ext j; simp [traceMap1, h0]
    have hw := hwt_tr a 0 ha
    simp only [add_zero] at hw
    change delta1 q m + 1 ≤ hammingWt (fun j : Fin (q ^ m - 1) => Algebra.trace F K (a * α ^ (j : ℕ)))
    rw [hw]; simp
  · refine ⟨traceMap1 F K α (q ^ m - 1) 1, ?_, ?_, ?_⟩
    · rw [← hL1_eq]; exact ⟨1, rfl⟩
    · intro h0; exact one_ne_zero (hL1_inj (by rw [h0, map_zero]))
    · have hw := hwt_tr 1 0 one_ne_zero
      simpa [traceMap1] using hw
  · rw [← hL2_eq, LinearMap.finrank_range_of_inj hL2_inj, Module.finrank_prod, hdeg, Module.finrank_self]
  · intro c hc hc0
    rw [← hL2_eq] at hc
    obtain ⟨⟨a, d⟩, rfl⟩ := hc
    by_cases ha : a = 0
    · subst ha
      have hd0 : d ≠ 0 := by intro h; apply hc0; ext j; simp [traceMap1Const, h]
      have hfun : traceMap1Const F K α (q ^ m - 1) (0, d) = fun _ => d := by
        ext j; simp [traceMap1Const]
      rw [hfun]
      unfold hammingWt; simp [hd0]; omega
    · have hw := hwt_tr a d ha
      change delta1 q m ≤ hammingWt (fun j : Fin (q ^ m - 1) => Algebra.trace F K (a * α ^ (j : ℕ)) + d)
      rw [hw]; split_ifs <;> omega
  · refine ⟨traceMap1Const F K α (q ^ m - 1) (1, 1), ?_, ?_, ?_⟩
    · rw [← hL2_eq]; exact ⟨(1, 1), rfl⟩
    · intro h0
      have h10 : ((1 : K), (1 : F)) = (0 : K × F) := hL2_inj (by rw [h0, map_zero])
      exact one_ne_zero (congrArg Prod.fst h10)
    · have hw := hwt_tr 1 1 one_ne_zero
      simpa [traceMap1Const, one_ne_zero] using hw


-- =========================================================================
-- Block C2: Trace Representation for delta2 and Theorem 6 (claim_7)
-- =========================================================================

theorem trace_frob_eq {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] {q m : ℕ} (hq : Fintype.card F = q) (hm : Module.finrank F K = m)
    (x : K) : Algebra.trace F K (x ^ q) = Algebra.trace F K x := by
  apply RingHom.injective (algebraMap F K)
  rw [FiniteField.algebraMap_trace_eq_sum_pow, FiniteField.algebraMap_trace_eq_sum_pow,
    hm, Nat.card_eq_fintype_card, hq]
  have hm1 : 1 ≤ m := by rw [← hm]; exact Module.finrank_pos
  have hxqm : x ^ (q ^ m) = x := by
    rw [← card_K_eq hq hm]; exact FiniteField.pow_card x
  have h1 : ∑ i ∈ Finset.range m, (x ^ q) ^ (q ^ i) =
      ∑ i ∈ Finset.range m, x ^ (q ^ (i + 1)) := by
    apply Finset.sum_congr rfl; intro i _; rw [← pow_mul, ← pow_succ']
  rw [h1]
  have h2 := Finset.sum_range_succ (fun i => x ^ (q ^ i)) m
  have h3 := Finset.sum_range_succ' (fun i => x ^ (q ^ i)) m
  rw [hxqm] at h2
  rw [pow_zero, pow_one] at h3
  have : ∑ i ∈ Finset.range m, x ^ (q ^ (i + 1)) + x = ∑ i ∈ Finset.range m, x ^ (q ^ i) + x := by
    rw [← h3, ← h2]
  exact add_right_cancel this

theorem trace_frob_pow_eq {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] {q m : ℕ} (hq : Fintype.card F = q) (hm : Module.finrank F K = m)
    (x : K) (k : ℕ) : Algebra.trace F K (x ^ (q ^ k)) = Algebra.trace F K x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, trace_frob_eq hq hm, ih]

theorem pow_card_add {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K]
    {q : ℕ} (hq : Fintype.card F = q) (x y : K) :
    (x + y) ^ q = x ^ q + y ^ q := by
  let p := ringChar F
  haveI : CharP F p := ringChar.charP F
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  haveI : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  obtain ⟨n, _, hcard⟩ := FiniteField.card F p
  rw [← hq, hcard]
  have hstep : ∀ (k : ℕ) (u v : K), (u + v) ^ (p ^ k) = u ^ (p ^ k) + v ^ (p ^ k) := by
    intro k
    induction k with
    | zero => intro u v; simp
    | succ k ih =>
      intro u v
      rw [pow_succ, pow_mul, pow_mul, pow_mul, ih]
      simpa only [frobenius_def] using map_add (frobenius K p) (u ^ (p ^ k)) (v ^ (p ^ k))
  exact hstep (n : ℕ) x y

theorem pow_card_sub {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K]
    {q : ℕ} (hq : Fintype.card F = q) (x y : K) :
    (x - y) ^ q = x ^ q - y ^ q := by
  apply eq_sub_of_add_eq
  rw [← pow_card_add hq (x - y) y, sub_add_cancel]

theorem pow_card_pow_add {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K]
    {q : ℕ} (hq : Fintype.card F = q) (k : ℕ) (x y : K) :
    (x + y) ^ (q ^ k) = x ^ (q ^ k) + y ^ (q ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, pow_card_add hq]

theorem pow_card_pow_sub {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K]
    {q : ℕ} (hq : Fintype.card F = q) (k : ℕ) (x y : K) :
    (x - y) ^ (q ^ k) = x ^ (q ^ k) - y ^ (q ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, pow_card_sub hq]

noncomputable def traceMap2 (F K : Type) [Field F] [Field K] [Algebra F K]
    (α : K) (q m : ℕ) : (K × K) →ₗ[F] (Fin (q ^ m - 1) → F) where
  toFun p j :=
    Algebra.trace F K (p.1 * (α ^ (j : ℕ)) ^ (1 + q ^ ((m - 1) / 2 + 1)) + p.2 * α ^ (j : ℕ))
  map_add' p1 p2 := by
    ext j; simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
    rw [← map_add]; congr 1; ring
  map_smul' r p := by
    ext j; simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
    rw [← map_smul]; congr 1; simp [Algebra.smul_def]; ring

theorem trace_bilin_delta2 {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] {q m : ℕ} (hq : Fintype.card F = q) (hm : Module.finrank F K = m)
    (hm2 : 2 ≤ m) (a x y : K) :
    let h := (m - 1) / 2 + 1
    Algebra.trace F K (a * (x + y) ^ (1 + q ^ h)) -
      Algebra.trace F K (a * x ^ (1 + q ^ h)) -
      Algebra.trace F K (a * y ^ (1 + q ^ h)) =
      Algebra.trace F K (x ^ (q ^ h) * (a ^ (q ^ h) * y ^ (q ^ (2 * h)) + a * y)) := by
  intro h
  have hexp : (x + y) ^ (1 + q ^ h) =
      x ^ (1 + q ^ h) + y ^ (1 + q ^ h) + x * y ^ (q ^ h) + x ^ (q ^ h) * y := by
    rw [pow_add, pow_one, pow_card_pow_add hq h x y]; ring
  rw [hexp]
  have hsplit : a * (x ^ (1 + q ^ h) + y ^ (1 + q ^ h) + x * y ^ (q ^ h) + x ^ (q ^ h) * y) =
      a * x ^ (1 + q ^ h) + a * y ^ (1 + q ^ h) + (a * x * y ^ (q ^ h) + a * x ^ (q ^ h) * y) := by ring
  rw [hsplit, map_add, map_add, map_add]
  have hsub : Algebra.trace F K (a * x ^ (1 + q ^ h)) + Algebra.trace F K (a * y ^ (1 + q ^ h)) +
      (Algebra.trace F K (a * x * y ^ (q ^ h)) + Algebra.trace F K (a * x ^ (q ^ h) * y)) -
      Algebra.trace F K (a * x ^ (1 + q ^ h)) - Algebra.trace F K (a * y ^ (1 + q ^ h)) =
      Algebra.trace F K (a * x * y ^ (q ^ h)) + Algebra.trace F K (a * x ^ (q ^ h) * y) := by ring
  rw [hsub]
  have hfrob : Algebra.trace F K (a * x * y ^ (q ^ h)) =
      Algebra.trace F K (x ^ (q ^ h) * (a ^ (q ^ h) * y ^ (q ^ (2 * h)))) := by
    rw [← trace_frob_pow_eq hq hm (a * x * y ^ (q ^ h)) h]
    congr 1
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_add, show h + h = 2 * h by omega]
    ring
  rw [hfrob, ← map_add]
  congr 1; ring

theorem tildeBchCode_delta2_eq_trace {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] {q m : ℕ} (hq : Fintype.card F = q) (hm : Module.finrank F K = m)
    (hm2 : 2 ≤ m) {α : K} (hα : IsPrimitiveRoot α (q ^ m - 1)) (hd2_pos : 1 ≤ delta2 q m) :
    LinearMap.range (traceMap2 F K α q m) = tildeBchCode F α (q ^ m - 1) (delta2 q m) ∧
    (Odd m → Function.Injective (traceMap2 F K α q m)) := by
  have hq2 : 2 ≤ q := q_ge_two_of_card hq
  have hn : 2 < q ^ m - 1 := two_lt_pow_sub_one hq2 hm2
  set h := (m - 1) / 2 + 1
  obtain ⟨hd2_lead, hd2_lt_d1, _, hcard_odd, hcard_even⟩ := lemma3_full hq2 hm2
  have hd2_lt : delta2 q m < q ^ m - 1 := lt_trans hd2_lt_d1 (delta1_bounds hq2 hm2).2
  have hle : LinearMap.range (traceMap2 F K α q m) ≤ tildeBchCode F α (q ^ m - 1) (delta2 q m) := by
    rintro _ ⟨⟨a, b⟩, rfl⟩
    rw [mem_tildeBchCode_iff hq hm hm2 hα hd2_pos (le_of_lt hd2_lt)]
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hadd : vecToPoly (traceMap2 F K α q m (a, b)) =
        vecToPoly (fun j : Fin (q ^ m - 1) => Algebra.trace F K (a * (α ^ (j : ℕ)) ^ (1 + q ^ h))) +
        vecToPoly (traceMap1 F K α (q ^ m - 1) b) := by
      unfold vecToPoly; rw [← Finset.sum_add_distrib]; congr 1; ext j
      simp [traceMap2, traceMap1, h, map_add, add_mul]
    rw [hadd, map_add]
    have h2 : Polynomial.aeval (α ^ i) (vecToPoly (traceMap1 F K α (q ^ m - 1) b)) = 0 := by
      have hmem : traceMap1 F K α (q ^ m - 1) b ∈ tildeBchCode F α (q ^ m - 1) (delta1 q m) := by
        rw [← (tildeBchCode_delta1_eq_trace hq hm hm2 hα).1]; exact ⟨b, rfl⟩
      exact (mem_tildeBchCode_iff hq hm hm2 hα (delta1_bounds hq2 hm2).1
        (le_of_lt (delta1_bounds hq2 hm2).2) _).mp hmem i (Finset.mem_range.mpr (by omega))
    have h1 : Polynomial.aeval (α ^ i)
        (vecToPoly (fun j : Fin (q ^ m - 1) => Algebra.trace F K (a * (α ^ (j : ℕ)) ^ (1 + q ^ h)))) = 0 := by
      apply aeval_traceVec_eq_zero (e := 1 + q ^ h) hq hm hm2 hα (by omega : i < q ^ m - 1) a
      intro t ht hdvd
      set n := q ^ m - 1
      have hcomp := comp_delta2 hq2 hm2
      -- (1 + q^h) * q^t ≡ (n - delta2 q m) * q^(t + 1) [MOD n]
      have hmeq : ((1 + q ^ h) * q ^ t) % n = ((n - delta2 q m) * q ^ ((t + 1) % m)) % n := by
        have hstep1 : ((n - delta2 q m) * q) % n = (1 + q ^ h) % n := by
          have hm1 : m - 1 + 1 = m := by omega
          rw [hcomp, add_mul, ← pow_succ, ← pow_succ, hm1,
            show (m - 1) / 2 + 1 = h from rfl, Nat.add_mod,
            show q ^ m % n = 1 from pow_mod_n_eq_one hq2 hm2]
          conv_rhs => rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n)]
        have hstep2 : ((n - delta2 q m) * q ^ (t + 1)) % n = ((1 + q ^ h) * q ^ t) % n := by
          rw [pow_succ', ← mul_assoc, Nat.mul_mod, hstep1, ← Nat.mul_mod]
        rw [← hstep2]
        by_cases htm : t + 1 < m
        · rw [Nat.mod_eq_of_lt htm]
        · have hteq : t + 1 = m := by omega
          rw [hteq, Nat.mod_self, pow_zero, mul_one]
          have := pow_add_mul_mod (a := n - delta2 q m) (j := 0) hq2 hm2
          simpa using this
      have hmax := (isCosetLeader_iff_comp_max hq2 hm2 hd2_pos hd2_lt).mp hd2_lead
        ((t + 1) % m) (Nat.mod_lt _ (by omega))
      have hpos := mul_pow_mod_pos (j := (t + 1) % m) hq2 hm2 (by omega : 0 < n - delta2 q m) (by omega)
      have hz_lt : ((1 + q ^ h) * q ^ t) % n ≤ n - delta2 q m := by rw [hmeq]; exact hmax
      have hz_pos : 0 < ((1 + q ^ h) * q ^ t) % n := by rw [hmeq]; exact hpos
      have hmod0 : (i + ((1 + q ^ h) * q ^ t) % n) % n = 0 := by
        have h1' : (i + (1 + q ^ h) * q ^ t) % n = 0 := Nat.mod_eq_zero_of_dvd hdvd
        rw [Nat.add_mod] at h1' ⊢
        simpa [Nat.mod_mod] using h1'
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod0
      have hsum_lt : i + ((1 + q ^ h) * q ^ t) % n < 2 * n := by omega
      have hk1 : k = 1 := by nlinarith
      rw [hk1, mul_one] at hk
      omega
    rw [h1, h2, add_zero]
  -- Characterize kernel of traceMap2
  have hker_char : ∀ a b : K, traceMap2 F K α q m (a, b) = 0 →
      (∀ y : K, a ^ (q ^ h) * y ^ (q ^ (2 * h)) + a * y = 0) ∧
      (∀ x : K, Algebra.trace F K (a * x ^ (1 + q ^ h) + b * x) = 0) := by
    intro a b h0
    have hall : ∀ x : K, Algebra.trace F K (a * x ^ (1 + q ^ h) + b * x) = 0 := by
      intro x
      by_cases hx : x = 0
      · simp [hx]
      · set e := primRootEquiv hq hm hm2 hα
        have hx_eq : α ^ ((e.symm ⟨x, hx⟩ : Fin (q ^ m - 1)) : ℕ) = x :=
          congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
        have hj := congrFun h0 (e.symm ⟨x, hx⟩)
        simpa [traceMap2, h, hx_eq] using hj
    refine ⟨?_, hall⟩
    intro y
    apply trace_nondegenerate (F := F)
    intro z
    -- Surjectivity of x ↦ x^(q^h) on finite field K!
    have hsurj_frob : Function.Surjective (fun x : K => x ^ (q ^ h)) := by
      apply Finite.injective_iff_surjective.mp
      intro x1 x2 heq
      have hsub0 : (x1 - x2) ^ (q ^ h) = 0 := by
        rw [pow_card_pow_sub hq h x1 x2]; exact sub_eq_zero.mpr heq
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub0)
    obtain ⟨x, rfl⟩ := hsurj_frob z
    rw [mul_comm]
    have hbil := trace_bilin_delta2 hq hm hm2 a x y
    dsimp only at hbil
    rw [← hbil]
    have hxy := hall (x + y)
    have hx := hall x
    have hy := hall y
    have hl : Algebra.trace F K (b * (x + y)) - Algebra.trace F K (b * x) - Algebra.trace F K (b * y) = 0 := by
      rw [mul_add, map_add]; ring
    rw [map_add] at hxy hx hy
    linear_combination hxy - hx - hy - hl
  have hodd_inj : Odd m → Function.Injective (traceMap2 F K α q m) := by
    intro hodd
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ h0
    obtain ⟨hlin, hall⟩ := hker_char a b h0
    have h2h : 2 * h = m + 1 := by obtain ⟨t, ht⟩ := hodd; omega
    have hlin' : ∀ y : K, a ^ (q ^ h) * y ^ q + a * y = 0 := by
      intro y
      have hy := hlin y
      have hpow : y ^ (q ^ (2 * h)) = y ^ q := by
        rw [h2h, pow_succ, pow_mul, ← card_K_eq hq hm, FiniteField.pow_card]
      rwa [hpow] at hy
    have hy1 := hlin' 1
    rw [one_pow, mul_one, mul_one] at hy1
    have ha0 : a = 0 := by
      -- Pick y ∈ K with y^q ≠ y (exists since card K = q^m > q = card F)
      have hex : ∃ y : K, y ^ q ≠ y := by
        classical
        by_contra hno; push Not at hno
        have hsub : (Finset.univ : Finset K) ⊆ Finset.univ.image (algebraMap F K) := by
          intro y _
          obtain ⟨r, hr⟩ := fixed_by_frob_mem_range hq y (hno y)
          exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hr⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_univ, card_K_eq hq hm,
          Finset.card_image_of_injective _ (RingHom.injective (algebraMap F K)),
          Finset.card_univ, hq] at hcard
        have hlt : q < q ^ m := by
          calc q = q ^ 1 := (pow_one q).symm
            _ < q ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      obtain ⟨y, hy⟩ := hex
      have hly := hlin' y
      have ha_eq : a ^ (q ^ h) = -a := eq_neg_of_add_eq_zero_left hy1
      rw [ha_eq] at hly
      have hfac : a * (y - y ^ q) = 0 := by linear_combination hly
      exact (mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr hy.symm)
    subst ha0
    have hb0 : b = 0 := by
      apply trace_nondegenerate (F := F)
      intro x; simpa using hall x
    subst hb0; rfl
  refine ⟨?_, hodd_inj⟩
  rcases Nat.even_or_odd m with heven | hodd
  · -- Even m: upper bound |ker| ≤ q^(m/2) so finrank(range) ≥ 3m/2 = finrank(tildeBchCode)
    have h2h : 2 * h = m := by obtain ⟨t, ht⟩ := heven; omega
    have hker_sub : ∀ p ∈ LinearMap.ker (traceMap2 F K α q m),
        p.1 ^ (q ^ h) + p.1 = 0 ∧ p.2 = 0 := by
      rintro ⟨a, b⟩ hp
      rw [LinearMap.mem_ker] at hp
      obtain ⟨hlin, hall⟩ := hker_char a b hp
      have ha_eq : a ^ (q ^ h) + a = 0 := by
        have h1 := hlin 1
        simpa [one_pow] using h1
      have htr_a0 : ∀ x : K, Algebra.trace F K (a * x ^ (1 + q ^ h)) = 0 := by
        intro x
        -- Write Tr_{K/F}(a * x^(1+q^h)) via Frobenius: (a * x^(1+q^h))^(q^h) = a^(q^h) * x^(1+q^h) = -a * x^(1+q^h)
        -- Actually even for char 2: Tr(z) = ∑_{i < h} (z^(q^i) + z^(q^(i+h))) = ∑_{i < h} (z + z^(q^h))^(q^i) = 0!
        apply RingHom.injective (algebraMap F K)
        rw [map_zero, FiniteField.algebraMap_trace_eq_sum_pow, hm, Nat.card_eq_fintype_card, hq]
        have hsplit : ∑ i ∈ Finset.range m, (a * x ^ (1 + q ^ h)) ^ (q ^ i) =
            ∑ i ∈ Finset.range h, ((a * x ^ (1 + q ^ h)) ^ (q ^ i) + (a * x ^ (1 + q ^ h)) ^ (q ^ (i + h))) := by
          rw [show m = h + h by omega, Finset.sum_range_add, Finset.sum_add_distrib]
          congr 1; apply Finset.sum_congr rfl; intro i _; congr 2; omega
        rw [hsplit]
        apply Finset.sum_eq_zero
        intro i _
        have hpow_z : (a * x ^ (1 + q ^ h)) ^ (q ^ h) = a ^ (q ^ h) * x ^ (1 + q ^ h) := by
          have hxpow : (x ^ (1 + q ^ h)) ^ (q ^ h) = x ^ (1 + q ^ h) := by
            rw [pow_add, pow_one, mul_pow, ← pow_mul, ← pow_add q h h, show h + h = m by omega,
              ← card_K_eq hq hm, FiniteField.pow_card, mul_comm]
          rw [mul_pow, hxpow]
        have hstep : (a * x ^ (1 + q ^ h)) ^ (q ^ (i + h)) = (a ^ (q ^ h) * x ^ (1 + q ^ h)) ^ (q ^ i) := by
          rw [show i + h = h + i by omega, pow_add q h i, pow_mul, hpow_z]
        rw [hstep, ← pow_card_pow_add hq i, ← add_mul, add_comm a, ha_eq, zero_mul,
          zero_pow (by positivity)]
      have hb0 : b = 0 := by
        apply trace_nondegenerate (F := F)
        intro x
        have hx := hall x
        rw [map_add, htr_a0 x, zero_add] at hx
        exact hx
      exact ⟨ha_eq, hb0⟩
    classical
    have hker_card_le : Fintype.card (LinearMap.ker (traceMap2 F K α q m)) ≤ q ^ h := by
      set P : Polynomial K := Polynomial.X ^ (q ^ h) + Polynomial.X
      have hqh2 : 2 ≤ q ^ h := by
        calc 2 ≤ q := hq2
          _ = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ h := Nat.pow_le_pow_right (by omega) (by omega)
      have hP0 : P ≠ 0 := by
        intro h0
        have hc := congrArg (fun p : Polynomial K => p.coeff (q ^ h)) h0
        simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_X, show q ^ h ≠ 1 by omega, show 1 ≠ q ^ h by omega] at hc
      have hinj_fst : Function.Injective (fun p : LinearMap.ker (traceMap2 F K α q m) => p.1.1) := by
        intro p1 p2 heq
        ext
        · exact heq
        · rw [(hker_sub p1.1 p1.2).2, (hker_sub p2.1 p2.2).2]
      have hsubR : (Finset.univ : Finset (LinearMap.ker (traceMap2 F K α q m))).image (fun p => p.1.1) ⊆
          P.roots.toFinset := by
        intro a ha
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ha
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
        simp [P, (hker_sub p.1 p.2).1]
      calc Fintype.card (LinearMap.ker (traceMap2 F K α q m))
          = ((Finset.univ : Finset (LinearMap.ker (traceMap2 F K α q m))).image (fun p => p.1.1)).card :=
            (Finset.card_image_of_injective _ hinj_fst).symm
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hsubR
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ ≤ q ^ h := by
            refine le_trans (Polynomial.natDegree_add_le _ _) ?_
            simp [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]; omega
    have hker_dim_le : Module.finrank F (LinearMap.ker (traceMap2 F K α q m)) ≤ h := by
      have hcard_eq := Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker (traceMap2 F K α q m))
      rw [hq] at hcard_eq
      rw [hcard_eq] at hker_card_le
      exact (Nat.pow_le_pow_iff_right (by omega : 1 < q)).mp hker_card_le
    have hrn := LinearMap.finrank_range_add_finrank_ker (traceMap2 F K α q m)
    rw [Module.finrank_prod, hm] at hrn
    have hdim_code : Module.finrank F (tildeBchCode F α (q ^ m - 1) (delta2 q m)) = 3 * m / 2 := by
      rw [finrank_tildeBchCode hq hm hm2 hα (le_of_lt hd2_lt)]
      have hc := biUnion_card_delta2 hq2 hm2 hd2_pos
      rw [hcard_even heven] at hc
      obtain ⟨t, ht⟩ := heven; omega
    have hdim_le : Module.finrank F (LinearMap.range (traceMap2 F K α q m)) ≤ 3 * m / 2 := by
      rw [← hdim_code]; exact Submodule.finrank_mono hle
    have hdim_eq : Module.finrank F (LinearMap.range (traceMap2 F K α q m)) = 3 * m / 2 := by
      obtain ⟨t, ht⟩ := heven; omega
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim_eq, hdim_code])
  · -- Odd m: injective, so finrank(range) = 2m = finrank(tildeBchCode)
    have hdim_range : Module.finrank F (LinearMap.range (traceMap2 F K α q m)) = 2 * m := by
      rw [LinearMap.finrank_range_of_inj (hodd_inj hodd), Module.finrank_prod, hm]; omega
    have hdim_code : Module.finrank F (tildeBchCode F α (q ^ m - 1) (delta2 q m)) = 2 * m := by
      rw [finrank_tildeBchCode hq hm hm2 hα (le_of_lt hd2_lt)]
      have hc := biUnion_card_delta2 hq2 hm2 hd2_pos
      rw [hcard_odd hodd] at hc
      omega
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim_range, hdim_code])

-- Dual characterization of tildeBchCode at delta2!
theorem mem_dual_tildeBchCode_delta2_iff {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] {q m : ℕ} (hq : Fintype.card F = q) (hm : Module.finrank F K = m)
    (hm2 : 2 ≤ m) {α : K} (hα : IsPrimitiveRoot α (q ^ m - 1)) (hd2_pos : 1 ≤ delta2 q m)
    (v : Fin (q ^ m - 1) → F) :
    v ∈ dualCode (tildeBchCode F α (q ^ m - 1) (delta2 q m)) ↔
      (∑ j : Fin (q ^ m - 1), algebraMap F K (v j) * α ^ (j : ℕ) = 0) ∧
      (∑ j : Fin (q ^ m - 1), algebraMap F K (v j) * (α ^ (j : ℕ)) ^ (1 + q ^ ((m - 1) / 2 + 1)) = 0) := by
  set h := (m - 1) / 2 + 1
  have htr_eq := (tildeBchCode_delta2_eq_trace hq hm hm2 hα hd2_pos).1
  have hmem : v ∈ dualCode (tildeBchCode F α (q ^ m - 1) (delta2 q m)) ↔
      ∀ a b : K, ∑ j : Fin (q ^ m - 1), v j *
        Algebra.trace F K (a * (α ^ (j : ℕ)) ^ (1 + q ^ h) + b * α ^ (j : ℕ)) = 0 := by
    change (∀ c ∈ tildeBchCode F α (q ^ m - 1) (delta2 q m), _) ↔ _
    rw [← htr_eq]
    constructor
    · intro hv a b; exact hv _ ⟨(a, b), rfl⟩
    · rintro hv _ ⟨⟨a, b⟩, rfl⟩; exact hv a b
  rw [hmem]
  have hlin : ∀ a b : K,
      ∑ j : Fin (q ^ m - 1), v j *
        Algebra.trace F K (a * (α ^ (j : ℕ)) ^ (1 + q ^ h) + b * α ^ (j : ℕ)) =
      Algebra.trace F K (a * (∑ j : Fin (q ^ m - 1), algebraMap F K (v j) * (α ^ (j : ℕ)) ^ (1 + q ^ h)) +
        b * (∑ j : Fin (q ^ m - 1), algebraMap F K (v j) * α ^ (j : ℕ))) := by
    intro a b
    rw [map_add, Finset.mul_sum, Finset.mul_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← map_add, ← smul_eq_mul, ← map_smul]
    congr 1; simp only [Algebra.smul_def]; ring
  simp_rw [hlin]
  constructor
  · intro hv
    constructor
    · apply trace_nondegenerate (F := F)
      intro b
      have := hv 0 b
      simpa [mul_comm] using this
    · apply trace_nondegenerate (F := F)
      intro a
      have := hv a 0
      simpa [mul_comm] using this
  · rintro ⟨h1, h2⟩ a b
    rw [h1, h2, mul_zero, mul_zero, add_zero, map_zero]

-- Theorem 6 (claim_7): Dual minimum distance of tildeBchCode at q = 2, delta2
def claim_7 : Prop :=
  ∀ (m : ℕ) (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] (α : K),
    Fintype.card F = 2 → Module.finrank F K = m → IsPrimitiveRoot α (2 ^ m - 1) →
    (Odd m → 5 ≤ m → hasMinDist (dualCode (tildeBchCode F α (2 ^ m - 1) (delta2 2 m))) 5) ∧
    (Even m → 4 ≤ m → hasMinDist (dualCode (tildeBchCode F α (2 ^ m - 1) (delta2 2 m))) 3)

theorem char2_add_self {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K]
    (hq : Fintype.card F = 2) (x : K) : x + x = 0 := by
  have h2F : (2 : F) = 0 := by
    rw [show (2 : F) = ((2 : ℕ) : F) by norm_num, ← hq]
    exact FiniteField.cast_card_eq_zero F
  have h2K : (2 : K) = 0 := by rw [← map_ofNat (algebraMap F K) 2, h2F, map_zero]
  rw [← two_mul, h2K, zero_mul]

theorem eq_one_of_card_two_ne_zero {F : Type} [Field F] [Fintype F]
    (hq : Fintype.card F = 2) {a : F} (ha : a ≠ 0) : a = 1 := by
  classical
  have hsub : ({0, 1} : Finset F) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair zero_ne_one, hq]
  have hmem : a ∈ ({0, 1} : Finset F) := hsub ▸ Finset.mem_univ a
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  exact hmem.resolve_left ha

theorem prove_claim_7 : claim_7 := by
  classical
  intro m F K _ _ _ _ _ α hq hm hα
  have h2K : ∀ x : K, x + x = 0 := char2_add_self hq
  have hneg : ∀ x : K, -x = x := fun x => by
    have := h2K x; exact (eq_neg_of_add_eq_zero_left this).symm
  have hsq : ∀ x y : K, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
    have h1 := pow_card_pow_add hq 1 x y; simpa using h1
  -- Support characterization for binary dual codewords
  have hdual_supp : ∀ (hm4 : 4 ≤ m) (v : Fin (2 ^ m - 1) → F),
      v ∈ dualCode (tildeBchCode F α (2 ^ m - 1) (delta2 2 m)) ↔
        (∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ m - 1) => v j ≠ 0), α ^ (j : ℕ) = 0) ∧
        (∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ m - 1) => v j ≠ 0),
          (α ^ (j : ℕ)) ^ (1 + 2 ^ ((m - 1) / 2 + 1)) = 0) := by
    intro hm4 v
    have hd2_pos : 1 ≤ delta2 2 m := by
      unfold delta2
      have h1 : 2 ^ ((m - 1) / 2) * 2 ≤ 2 ^ (m - 1) := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 ≤ 2 ^ ((m - 1) / 2) := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ ((m - 1) / 2) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [mem_dual_tildeBchCode_delta2_iff hq hm (by omega) hα hd2_pos v]
    have hsum_eq : ∀ f : Fin (2 ^ m - 1) → K,
        ∑ j : Fin (2 ^ m - 1), algebraMap F K (v j) * f j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ m - 1) => v j ≠ 0), f j := by
      intro f
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun j => v j ≠ 0)]
      have hz : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ m - 1) => ¬ v j ≠ 0),
          algebraMap F K (v j) * f j = 0 := by
        apply Finset.sum_eq_zero; intro j hj
        have hv0 : v j = 0 := not_not.mp (Finset.mem_filter.mp hj).2
        simp [hv0]
      rw [hz, add_zero]
      apply Finset.sum_congr rfl; intro j hj
      rw [eq_one_of_card_two_ne_zero hq (Finset.mem_filter.mp hj).2, map_one, one_mul]
    rw [hsum_eq, hsum_eq]
  -- Helper: from a Finset S ⊆ K \ {0} with ∑ x = 0 and ∑ x^(1+2^h) = 0, get dual codeword of weight S.card
  have hcodeword_of_set : ∀ (hm4 : 4 ≤ m) (S : Finset K),
      (0 : K) ∉ S → S.Nonempty →
      (∑ x ∈ S, x = 0) → (∑ x ∈ S, x ^ (1 + 2 ^ ((m - 1) / 2 + 1)) = 0) →
      ∃ v ∈ dualCode (tildeBchCode F α (2 ^ m - 1) (delta2 2 m)), v ≠ 0 ∧ hammingWt v = S.card := by
    intro hm4 S h0S hSne hs1 hs2
    set e := primRootEquiv hq hm (by omega) hα
    let v : Fin (2 ^ m - 1) → F := fun j => if (e j).1 ∈ S then 1 else 0
    have hsupp : Finset.univ.filter (fun j : Fin (2 ^ m - 1) => v j ≠ 0) =
        S.attach.image (fun x => e.symm ⟨x.1, fun h0 => h0S (h0 ▸ x.2)⟩) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, v, ne_eq, ite_eq_right_iff,
        one_ne_zero, imp_false, not_not, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · intro hj
        refine ⟨(e j).1, hj, ?_⟩
        exact e.symm_apply_apply j
      · rintro ⟨x, hx, rfl⟩
        have hval : (e (e.symm ⟨x, fun h0 => h0S (h0 ▸ hx)⟩)).1 = x :=
          congrArg Subtype.val (e.apply_symm_apply _)
        rwa [hval]
    have hsum_img : ∀ g : K → K,
        ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ m - 1) => v j ≠ 0), g (α ^ (j : ℕ)) = ∑ x ∈ S, g x := by
      intro g
      rw [hsupp, Finset.sum_image]
      · rw [← Finset.sum_attach S]
        apply Finset.sum_congr rfl; intro x _
        have hval : α ^ ((e.symm ⟨x.1, fun h0 => h0S (h0 ▸ x.2)⟩ : Fin (2 ^ m - 1)) : ℕ) = x.1 :=
          congrArg Subtype.val (e.apply_symm_apply _)
        rw [hval]
      · intro a _ b _ heq
        have hval : (a : K) = (b : K) :=
          congrArg (Subtype.val : {x : K // x ≠ 0} → K) (e.symm.injective heq)
        exact Subtype.ext hval
    have hv_mem : v ∈ dualCode (tildeBchCode F α (2 ^ m - 1) (delta2 2 m)) := by
      rw [hdual_supp hm4 v]
      exact ⟨by rw [hsum_img (fun x => x)]; exact hs1,
        by rw [hsum_img (fun x => x ^ (1 + 2 ^ ((m - 1) / 2 + 1)))]; exact hs2⟩
    have hv_wt : hammingWt v = S.card := by
      have hcard_eq : hammingWt v =
          (S.attach.image (fun x => e.symm ⟨x.1, fun h0 => h0S (h0 ▸ x.2)⟩)).card := by
        unfold hammingWt
        rw [← hsupp]
      rw [hcard_eq, Finset.card_image_of_injective, Finset.card_attach]
      intro a b heq
      have hval : (a : K) = (b : K) :=
        congrArg (Subtype.val : {x : K // x ≠ 0} → K) (e.symm.injective heq)
      exact Subtype.ext hval
    have hv0 : v ≠ 0 := by
      intro h0
      have hw0 : hammingWt v = 0 := by rw [h0]; unfold hammingWt; simp
      have hpos : 0 < S.card := Finset.card_pos.mpr hSne
      omega
    exact ⟨v, hv_mem, hv0, hv_wt⟩
  -- Helper: no dual codeword of weight 1 or 2
  have hwt_ge3 : ∀ (hm4 : 4 ≤ m) (v : Fin (2 ^ m - 1) → F),
      v ∈ dualCode (tildeBchCode F α (2 ^ m - 1) (delta2 2 m)) → v ≠ 0 → 3 ≤ hammingWt v := by
    intro hm4 v hv hv0
    obtain ⟨hs1, _⟩ := (hdual_supp hm4 v).mp hv
    set S := Finset.univ.filter (fun j : Fin (2 ^ m - 1) => v j ≠ 0)
    have hwt : hammingWt v = S.card := by unfold hammingWt; rfl
    rw [hwt]
    have hpos : 1 ≤ S.card := by
      by_contra h0
      have hemp : S = ∅ := Finset.card_eq_zero.mp (by omega)
      apply hv0; ext j; by_contra hne
      have : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      rw [hemp] at this; exact Finset.notMem_empty _ this
    by_contra hlt
    have hcases : S.card = 1 ∨ S.card = 2 := by omega
    rcases hcases with h1 | h2
    · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
      rw [hj, Finset.sum_singleton] at hs1
      have hn : 2 < 2 ^ m - 1 := two_lt_pow_sub_one (by omega) (by omega)
      exact pow_ne_zero _ (hα.ne_zero (by omega)) hs1
    · obtain ⟨j1, j2, hne, hj⟩ := Finset.card_eq_two.mp h2
      rw [hj, Finset.sum_pair hne] at hs1
      have heq : α ^ (j1 : ℕ) = α ^ (j2 : ℕ) := by
        rw [← hneg (α ^ (j2 : ℕ))]; exact eq_neg_of_add_eq_zero_left hs1
      have hj_eq : j1 = j2 := Fin.ext (hα.injOn_pow
        (Finset.mem_coe.mpr (Finset.mem_range.mpr j1.2))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr j2.2)) heq)
      exact hne hj_eq
  constructor
  · -- Odd m ≥ 5: hasMinDist = 5
    intro hodd hm5
    set h := (m - 1) / 2 + 1
    have h2h : 2 * h = m + 1 := by obtain ⟨t, ht⟩ := hodd; omega
    -- Key APN lemma: z^(2^h) = z -> z = 0 ∨ z = 1
    have hfrob_fix : ∀ z : K, z ^ (2 ^ h) = z → z = 0 ∨ z = 1 := by
      intro z hz
      have hsqz : z ^ 2 = z := by
        have h1 : z ^ (2 ^ (2 * h)) = z := by
          rw [show 2 ^ (2 * h) = 2 ^ h * 2 ^ h by rw [← pow_add, show h + h = 2 * h by omega],
            pow_mul, hz, hz]
        have h2 : z ^ (2 ^ (2 * h)) = z ^ 2 := by
          rw [h2h, pow_succ, pow_mul, ← card_K_eq hq hm, FiniteField.pow_card]
        rw [← h2, h1]
      have hfac : z * (z - 1) = 0 := by linear_combination hsqz
      rcases mul_eq_zero.mp hfac with hz0 | hz1
      · exact Or.inl hz0
      · exact Or.inr (sub_eq_zero.mp hz1)
    have hwt_ge5 : ∀ v ∈ dualCode (tildeBchCode F α (2 ^ m - 1) (delta2 2 m)),
        v ≠ 0 → 5 ≤ hammingWt v := by
      intro v hv hv0
      have hge3 := hwt_ge3 (by omega) v hv hv0
      obtain ⟨hs1, hs2⟩ := (hdual_supp (by omega) v).mp hv
      set S := Finset.univ.filter (fun j : Fin (2 ^ m - 1) => v j ≠ 0)
      have hwt : hammingWt v = S.card := by unfold hammingWt; rfl
      rw [hwt] at hge3 ⊢
      have hn : 2 < 2 ^ m - 1 := two_lt_pow_sub_one (by omega) (by omega)
      have hα_inj : ∀ j1 j2 : Fin (2 ^ m - 1), α ^ (j1 : ℕ) = α ^ (j2 : ℕ) → j1 = j2 :=
        fun j1 j2 heq => Fin.ext (hα.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr j1.2))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr j2.2)) heq)
      by_contra hlt5
      have hcases : S.card = 3 ∨ S.card = 4 := by omega
      rcases hcases with h3 | h4
      · -- Weight 3 impossible
        obtain ⟨j1, j2, j3, h12, h13, h23, hS⟩ := Finset.card_eq_three.mp h3
        rw [hS, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at hs1 hs2
        set x1 := α ^ (j1 : ℕ); set x2 := α ^ (j2 : ℕ); set x3 := α ^ (j3 : ℕ)
        have hx1 : x1 ≠ 0 := pow_ne_zero _ (hα.ne_zero (by omega))
        have hx2 : x2 ≠ 0 := pow_ne_zero _ (hα.ne_zero (by omega))
        have hx3_eq : x3 = x1 + x2 := by
          have := add_eq_zero_iff_eq_neg.mp (show (x1 + x2) + x3 = 0 by linear_combination hs1)
          rw [hneg] at this; exact this.symm
        rw [hx3_eq] at hs2
        have hexp : (x1 + x2) ^ (1 + 2 ^ h) =
            x1 ^ (1 + 2 ^ h) + x2 ^ (1 + 2 ^ h) + x1 * x2 ^ (2 ^ h) + x1 ^ (2 ^ h) * x2 := by
          rw [pow_add, pow_one, pow_card_pow_add hq h x1 x2]; ring
        rw [hexp] at hs2
        have hcross : x1 * x2 ^ (2 ^ h) + x1 ^ (2 ^ h) * x2 = 0 := by
          have h1 := h2K (x1 ^ (1 + 2 ^ h))
          have h2 := h2K (x2 ^ (1 + 2 ^ h))
          linear_combination hs2 - h1 - h2
        have hdiv : (x1 / x2) ^ (2 ^ h) = x1 / x2 := by
          rw [div_pow, div_eq_div_iff (pow_ne_zero _ hx2) hx2]
          have := eq_neg_of_add_eq_zero_left hcross
          rw [hneg] at this; linear_combination this.symm
        rcases hfrob_fix (x1 / x2) hdiv with hz0 | hz1
        · exact hx1 (div_eq_zero_iff.mp hz0 |>.resolve_right hx2)
        · exact h12 (hα_inj j1 j2 ((div_eq_one_iff_eq hx2).mp hz1))
      · -- Weight 4 impossible
        obtain ⟨j1, S3, hj1, hS_eq, hS3_card⟩ := Finset.card_eq_succ.mp h4
        obtain ⟨j2, j3, j4, h23, h24, h34, hS3⟩ := Finset.card_eq_three.mp hS3_card
        have h12 : j1 ≠ j2 := fun h => hj1 (hS3 ▸ by simp [h])
        have h13 : j1 ≠ j3 := fun h => hj1 (hS3 ▸ by simp [h])
        have h14 : j1 ≠ j4 := fun h => hj1 (hS3 ▸ by simp [h])
        rw [← hS_eq, Finset.sum_insert hj1, hS3, Finset.sum_insert (by simp [h23, h24]),
          Finset.sum_pair h34] at hs1 hs2
        set x1 := α ^ (j1 : ℕ); set x2 := α ^ (j2 : ℕ); set x3 := α ^ (j3 : ℕ); set x4 := α ^ (j4 : ℕ)
        set a := x1 + x2
        have ha0 : a ≠ 0 := by
          intro h0
          have heq : x1 = x2 := by rw [← hneg x2]; exact eq_neg_of_add_eq_zero_left h0
          exact h12 (hα_inj j1 j2 heq)
        have hx2_eq : x2 = x1 + a := by have := h2K x1; simp only [a]; linear_combination -this
        have hx4_eq : x4 = x3 + a := by
          have h4' : a + x3 + x4 = 0 := by simp only [a]; linear_combination hs1
          have := eq_neg_of_add_eq_zero_left (show x4 + (x3 + a) = 0 by linear_combination h4')
          rw [hneg] at this; exact this
        rw [hx2_eq, hx4_eq] at hs2
        have hexp : ∀ z : K, (z + a) ^ (1 + 2 ^ h) =
            z ^ (1 + 2 ^ h) + a ^ (1 + 2 ^ h) + z * a ^ (2 ^ h) + z ^ (2 ^ h) * a := fun z => by
          rw [pow_add, pow_one, pow_card_pow_add hq h z a]; ring
        rw [hexp x1, hexp x3] at hs2
        set u := x1 + x3
        have hu0 : u ≠ 0 := by
          intro h0
          have heq : x1 = x3 := by rw [← hneg x3]; exact eq_neg_of_add_eq_zero_left h0
          exact h13 (hα_inj j1 j3 heq)
        have hcross : u * a ^ (2 ^ h) + u ^ (2 ^ h) * a = 0 := by
          have h1 := h2K (x1 ^ (1 + 2 ^ h))
          have h2 := h2K (x3 ^ (1 + 2 ^ h))
          have h3 := h2K (a ^ (1 + 2 ^ h))
          have hu_pow : u ^ (2 ^ h) = x1 ^ (2 ^ h) + x3 ^ (2 ^ h) := pow_card_pow_add hq h x1 x3
          linear_combination hs2 - h1 - h2 - h3 + a * hu_pow
        have hdiv : (u / a) ^ (2 ^ h) = u / a := by
          rw [div_pow, div_eq_div_iff (pow_ne_zero _ ha0) ha0]
          have := eq_neg_of_add_eq_zero_left hcross
          rw [hneg] at this; linear_combination this.symm
        rcases hfrob_fix (u / a) hdiv with hz0 | hz1
        · exact hu0 (div_eq_zero_iff.mp hz0 |>.resolve_right ha0)
        · have hua : u = a := (div_eq_one_iff_eq ha0).mp hz1
          have hx32 : x3 = x2 := by simp only [u, a] at hua; linear_combination hua
          exact h23 (hα_inj j2 j3 hx32.symm)
    refine ⟨hwt_ge5, ?_⟩
    -- Construct a weight-5 dual codeword!
    have hex_x2 : ∃ x2 : K, x2 ≠ 0 ∧ x2 ≠ 1 := by
      have hcard : 2 < (Finset.univ : Finset K).card := by
        rw [Finset.card_univ, card_K_eq hq hm]
        have : 2 ^ 5 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm5; omega
      have hlt : ({0, 1} : Finset K).card < (Finset.univ : Finset K).card := by
        rw [Finset.card_pair zero_ne_one]; exact hcard
      obtain ⟨x2, _, hx2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx2
      exact ⟨x2, hx2⟩
    obtain ⟨x2, hx2_0, hx2_1⟩ := hex_x2
    set w2 := x2 ^ (2 ^ h) + x2 ^ (2 ^ (m - h))
    have hw2_0 : w2 ≠ 0 := by
      intro h0
      have heq : x2 ^ (2 ^ h) = x2 ^ (2 ^ (m - h)) := by
        rw [← hneg (x2 ^ (2 ^ (m - h)))]; exact eq_neg_of_add_eq_zero_left h0
      have hsq2 : x2 ^ 2 = x2 := by
        have h1 := congrArg (· ^ (2 ^ h)) heq
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, show h + h = m + 1 by omega,
          show m - h + h = m by omega, pow_succ, pow_mul, ← card_K_eq hq hm,
          FiniteField.pow_card] at h1
        exact h1
      have hfac : x2 * (x2 - 1) = 0 := by linear_combination hsq2
      rcases mul_eq_zero.mp hfac with h | h
      · exact hx2_0 h
      · exact hx2_1 (sub_eq_zero.mp h)
    -- Hyperplane {x1 : K | Tr(w2 * x1) = 0} has size 2^(m-1) >= 16 > 4
    have hcard_hyp : (Finset.univ.filter (fun x : K => Algebra.trace F K (w2 * x) = 0)).card = 2 ^ (m - 1) :=
      card_trace_eq hq hm (by omega) hw2_0 0
    set forb : Finset K := {0, 1, x2, x2 + 1}
    have hforb_lt : forb.card < (Finset.univ.filter (fun x : K => Algebra.trace F K (w2 * x) = 0)).card := by
      rw [hcard_hyp]
      have hle4 : forb.card ≤ 4 := by
        calc forb.card ≤ ({1, x2, x2 + 1} : Finset K).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({x2, x2 + 1} : Finset K).card + 1 + 1 := by linarith [Finset.card_insert_le (1 : K) {x2, x2 + 1}]
          _ ≤ ({x2 + 1} : Finset K).card + 1 + 1 + 1 := by linarith [Finset.card_insert_le x2 {x2 + 1}]
          _ = 4 := by simp
      have hge16 : 16 ≤ 2 ^ (m - 1) := by
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    obtain ⟨x1, hx1_hyp, hx1_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hforb_lt
    have hx1_tr : Algebra.trace F K (w2 * x1) = 0 := (Finset.mem_filter.mp hx1_hyp).2
    simp only [forb, Finset.mem_insert, Finset.mem_singleton, not_or] at hx1_not
    obtain ⟨hx1_0, hx1_1, hx1_x2, hx1_x21⟩ := hx1_not
    set x3 := 1 + x1 + x2
    set rhs := 1 + x1 ^ (1 + 2 ^ h) + x2 ^ (1 + 2 ^ h) + x3 ^ (1 + 2 ^ h)
    have hrhs_eq : rhs = (x1 + x1 ^ (2 ^ h)) + (x2 + x2 ^ (2 ^ h)) +
        (x1 * x2 ^ (2 ^ h) + x1 ^ (2 ^ h) * x2) := by
      have hexp3 : x3 ^ (1 + 2 ^ h) = (1 + x1 + x2) * (1 + x1 ^ (2 ^ h) + x2 ^ (2 ^ h)) := by
        rw [pow_add, pow_one, pow_card_pow_add hq h, pow_card_pow_add hq h, one_pow]
      have h1 := h2K (1 : K)
      have h2 := h2K (x1 ^ (1 + 2 ^ h))
      have h3 := h2K (x2 ^ (1 + 2 ^ h))
      have hx1p : x1 ^ (1 + 2 ^ h) = x1 * x1 ^ (2 ^ h) := by rw [pow_add, pow_one]
      have hx2p : x2 ^ (1 + 2 ^ h) = x2 * x2 ^ (2 ^ h) := by rw [pow_add, pow_one]
      simp only [x3] at hexp3
      simp only [rhs, x3]
      linear_combination hexp3 + h1 + h2 + h3 - hx1p - hx2p
    have htr_rhs : Algebra.trace F K rhs = 0 := by
      rw [hrhs_eq, map_add, map_add, map_add, map_add, map_add]
      have ht1 : Algebra.trace F K (x1 ^ (2 ^ h)) = Algebra.trace F K x1 := trace_frob_pow_eq hq hm x1 h
      have ht2 : Algebra.trace F K (x2 ^ (2 ^ h)) = Algebra.trace F K x2 := trace_frob_pow_eq hq hm x2 h
      have ht3 : Algebra.trace F K (x1 ^ (2 ^ h) * x2) = Algebra.trace F K (x1 * x2 ^ (2 ^ (m - h))) := by
        rw [← trace_frob_pow_eq hq hm (x1 ^ (2 ^ h) * x2) (m - h)]
        congr 1
        rw [mul_pow, ← pow_mul, ← pow_add, show h + (m - h) = m by omega,
          ← card_K_eq hq hm, FiniteField.pow_card]
      rw [ht1, ht2, ht3, ← map_add (Algebra.trace F K) (x1 * x2 ^ (2 ^ h))]
      have hw : x1 * x2 ^ (2 ^ h) + x1 * x2 ^ (2 ^ (m - h)) = w2 * x1 := by simp only [w2]; ring
      rw [hw, hx1_tr, add_zero]
      have h2F : ∀ c : F, c + c = 0 := fun c => by
        have h2c : (2 : F) = 0 := by
          rw [show (2 : F) = ((2 : ℕ) : F) by norm_num, ← hq]
          exact FiniteField.cast_card_eq_zero F
        rw [← two_mul, h2c, zero_mul]
      rw [h2F, h2F, add_zero]
    -- Show rhs = x4^(2^h) + x4 for some x4 : K (since φ(z) = z^(2^h) + z has range = ker Tr)
    let φ : K →ₗ[F] K :=
      { toFun := fun z => z ^ (2 ^ h) + z
        map_add' := fun u v => by rw [pow_card_pow_add hq h u v]; ring
        map_smul' := fun r z => by
          simp only [RingHom.id_apply, Algebra.smul_def, mul_pow, ← map_pow, ← hq,
            FiniteField.pow_card_pow, mul_add] }
    have hφ_le : LinearMap.range φ ≤ LinearMap.ker (Algebra.trace F K) := by
      rintro _ ⟨z, rfl⟩
      rw [LinearMap.mem_ker]
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, map_add, trace_frob_pow_eq hq hm z h]
      have h2F : (2 : F) = 0 := by
        rw [show (2 : F) = ((2 : ℕ) : F) by norm_num, ← hq]
        exact FiniteField.cast_card_eq_zero F
      rw [← two_mul, h2F, zero_mul]
    have hker_φ_card : Fintype.card (LinearMap.ker φ) ≤ 2 := by
      have hsub : (Finset.univ : Finset (LinearMap.ker φ)).image Subtype.val ⊆ {0, 1} := by
        intro z hz
        obtain ⟨⟨z, hzk⟩, _, rfl⟩ := Finset.mem_image.mp hz
        rw [LinearMap.mem_ker] at hzk
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at hzk
        have hzeq : z ^ (2 ^ h) = z := by
          have h1 := eq_neg_of_add_eq_zero_left hzk
          rwa [hneg] at h1
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hfrob_fix z hzeq
      calc Fintype.card (LinearMap.ker φ)
          = ((Finset.univ : Finset (LinearMap.ker φ)).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ ({0, 1} : Finset K).card := Finset.card_le_card hsub
        _ = 2 := Finset.card_pair zero_ne_one
    have hker_φ_dim : Module.finrank F (LinearMap.ker φ) ≤ 1 := by
      have hc := Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker φ)
      rw [hq] at hc; rw [hc] at hker_φ_card
      exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp (by simpa using hker_φ_card)
    have hker_tr_dim : Module.finrank F (LinearMap.ker (Algebra.trace F K)) = m - 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (Algebra.trace F K)
      have hsurj : Function.Surjective (Algebra.trace F K) := by
        have := trace_surjective (F := F) (K := K) (a := 1) one_ne_zero
        simpa using this
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hm] at hrn
      omega
    have hφ_eq : LinearMap.range φ = LinearMap.ker (Algebra.trace F K) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      rw [hm] at hrn
      have hle_dim : Module.finrank F (LinearMap.range φ) ≤ m - 1 := by
        rw [← hker_tr_dim]; exact Submodule.finrank_mono hφ_le
      exact Submodule.eq_of_le_of_finrank_eq hφ_le (by omega)
    have hrhs_mem : rhs ∈ LinearMap.range φ := by
      rw [hφ_eq, LinearMap.mem_ker]; exact htr_rhs
    obtain ⟨x4, hx4⟩ := hrhs_mem
    set x5 := x4 + 1
    -- Show 1, x1, x2, x3, x4, x5 give a 5-element set S = {x1, x2, x3, x4, x5} with ∑ = 0, ∑ x^(1+2^h) = 0!
    -- Wait: check ∑ over {x1, x2, x3, x4, x5}:
    -- x1 + x2 + x3 = 1, and x4 + x5 = 1, so sum = 1 + 1 = 0!
    -- Sum of (1+2^h)-powers: x1^p + x2^p + x3^p = rhs + 1, and x4^p + (x4+1)^p = 1 + x4 + x4^(2^h) = 1 + rhs!
    -- Total = (rhs + 1) + (1 + rhs) = 0!
    have hsum1_5 : x1 + x2 + x3 + x4 + x5 = 0 := by
      have h1 := h2K (1 : K); have h2 := h2K x1; have h3 := h2K x2; have h4 := h2K x4
      simp only [x3, x5]
      linear_combination h1 + h2 + h3 + h4
    have hsum2_5 : x1 ^ (1 + 2 ^ h) + x2 ^ (1 + 2 ^ h) + x3 ^ (1 + 2 ^ h) +
        x4 ^ (1 + 2 ^ h) + x5 ^ (1 + 2 ^ h) = 0 := by
      have hexp5 : x5 ^ (1 + 2 ^ h) = x4 ^ (1 + 2 ^ h) + x4 ^ (2 ^ h) + x4 + 1 := by
        simp only [x5]
        rw [pow_add, pow_one, pow_card_pow_add hq h, one_pow]; ring
      have hφ4 : x4 ^ (2 ^ h) + x4 = rhs := hx4
      have h2 := h2K (x4 ^ (1 + 2 ^ h)); have h3 := h2K rhs
      have hrhs_def : rhs = 1 + x1 ^ (1 + 2 ^ h) + x2 ^ (1 + 2 ^ h) + x3 ^ (1 + 2 ^ h) := rfl
      linear_combination hexp5 + hφ4 - hrhs_def + h2 + h3
    -- Note: x1, x2, x3 are pairwise distinct and nonzero!
    have hx3_0 : x3 ≠ 0 := by
      intro h0
      apply hx1_x21
      have h1 := h2K x2; have h2 := h2K (1 : K)
      simp only [x3] at h0
      linear_combination h0 - h1 - h2
    have hx1_x3 : x1 ≠ x3 := by
      intro h0; apply hx2_1
      have h2 := h2K (1 : K)
      simp only [x3] at h0
      linear_combination -h0 - h2
    have hx2_x3 : x2 ≠ x3 := by
      intro h0; apply hx1_1
      have h2 := h2K (1 : K)
      simp only [x3] at h0
      linear_combination -h0 - h2
    have hx1_0' : x1 ≠ 0 := hx1_0
    have hx1_1' : x1 ≠ 1 := hx1_1
    have hx1_x2' : x1 ≠ x2 := hx1_x2
    -- Use symmetric difference (mod 2 indicator) on [x1, x2, x3, x4, x5] -> any zero or duplicate
    -- would yield a nonempty set T ⊆ K \ {0} of size ≤ 4 with ∑ = 0 and ∑ x^(1+2^h) = 0, contradicting hwt_ge5!
    -- Even cleaner: directly check x4 ∉ {0, 1, x1, x2, x3} and x5 ∉ {0, 1, x1, x2, x3, x4}!
    have hno_small : ∀ (T : Finset K), (0 : K) ∉ T → T.Nonempty →
        (∑ x ∈ T, x = 0) → (∑ x ∈ T, x ^ (1 + 2 ^ h) = 0) → 5 ≤ T.card := by
      intro T h0T hTne ht1 ht2
      obtain ⟨v, hv, hv0, hvw⟩ := hcodeword_of_set (by omega) T h0T hTne ht1 ht2
      rw [← hvw]; exact hwt_ge5 v hv hv0
    have hx4_0 : x4 ≠ 0 := by
      intro h0
      have hx5_1 : x5 = 1 := by simp [x5, h0]
      set T : Finset K := {1, x1, x2, x3}
      have h0T : (0 : K) ∉ T := by simp [T, zero_ne_one, hx1_0'.symm, hx2_0.symm, hx3_0.symm]
      have hx3_1 : x3 ≠ 1 := by
        intro h1; apply hx1_x2'
        have h3 := h2K x2
        simp only [x3] at h1
        linear_combination h1 - h3
      have ht1 : ∑ x ∈ T, x = 0 := by
        rw [Finset.sum_insert (by simp [hx1_1'.symm, hx2_1.symm, hx3_1.symm]),
          Finset.sum_insert (by simp [hx1_x2', hx1_x3]), Finset.sum_pair hx2_x3]
        rw [h0, hx5_1] at hsum1_5; linear_combination hsum1_5
      have ht2 : ∑ x ∈ T, x ^ (1 + 2 ^ h) = 0 := by
        rw [Finset.sum_insert (by simp [hx1_1'.symm, hx2_1.symm, hx3_1.symm]),
          Finset.sum_insert (by simp [hx1_x2', hx1_x3]), Finset.sum_pair hx2_x3]
        rw [h0, hx5_1, zero_pow (by positivity)] at hsum2_5; linear_combination hsum2_5
      have hcard4 : T.card ≤ 4 := by
        calc T.card ≤ ({x1, x2, x3} : Finset K).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({x2, x3} : Finset K).card + 1 + 1 := by linarith [Finset.card_insert_le x1 {x2, x3}]
          _ ≤ ({x3} : Finset K).card + 1 + 1 + 1 := by linarith [Finset.card_insert_le x2 {x3}]
          _ = 4 := by simp
      have hge := hno_small T h0T ⟨1, by simp [T]⟩ ht1 ht2
      omega
    have hx5_0 : x5 ≠ 0 := by
      intro h0
      have hx4_1 : x4 = 1 := by have := h2K (1 : K); simp only [x5] at h0; linear_combination h0 - this
      set T : Finset K := {1, x1, x2, x3}
      have h0T : (0 : K) ∉ T := by simp [T, zero_ne_one, hx1_0'.symm, hx2_0.symm, hx3_0.symm]
      have hx3_1 : x3 ≠ 1 := by
        intro h1; apply hx1_x2'
        have h3 := h2K x2
        simp only [x3] at h1
        linear_combination h1 - h3
      have ht1 : ∑ x ∈ T, x = 0 := by
        rw [Finset.sum_insert (by simp [hx1_1'.symm, hx2_1.symm, hx3_1.symm]),
          Finset.sum_insert (by simp [hx1_x2', hx1_x3]), Finset.sum_pair hx2_x3]
        rw [h0, hx4_1] at hsum1_5; linear_combination hsum1_5
      have ht2 : ∑ x ∈ T, x ^ (1 + 2 ^ h) = 0 := by
        rw [Finset.sum_insert (by simp [hx1_1'.symm, hx2_1.symm, hx3_1.symm]),
          Finset.sum_insert (by simp [hx1_x2', hx1_x3]), Finset.sum_pair hx2_x3]
        rw [h0, hx4_1, zero_pow (by positivity)] at hsum2_5; linear_combination hsum2_5
      have hcard4 : T.card ≤ 4 := by
        calc T.card ≤ ({x1, x2, x3} : Finset K).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({x2, x3} : Finset K).card + 1 + 1 := by linarith [Finset.card_insert_le x1 {x2, x3}]
          _ ≤ ({x3} : Finset K).card + 1 + 1 + 1 := by linarith [Finset.card_insert_le x2 {x3}]
          _ = 4 := by simp
      have hge := hno_small T h0T ⟨1, by simp [T]⟩ ht1 ht2
      omega
    have hx4_x5 : x4 ≠ x5 := by
      intro h0; simp only [x5] at h0; exact one_ne_zero (show (1 : K) = 0 by linear_combination h0.symm)
    -- Helper: if any a ∈ {x4, x5} equals any b ∈ {x1, x2, x3}, the remaining 3 elements form a 3-element T!
    have hno_coll : ∀ (a b c d e' : K),
        a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → e' ≠ 0 →
        b ≠ c → b ≠ d → c ≠ d →
        a + b + c + d + e' = 0 →
        a ^ (1 + 2 ^ h) + b ^ (1 + 2 ^ h) + c ^ (1 + 2 ^ h) + d ^ (1 + 2 ^ h) + e' ^ (1 + 2 ^ h) = 0 →
        a ≠ b := by
      intro a b c d e' _ hb0 hc0 hd0 he0 hbc hbd hcd hs1' hs2' hab
      subst hab
      have h1 := h2K a; have h2 := h2K (a ^ (1 + 2 ^ h))
      have hcd_e : c + d + e' = 0 := by linear_combination hs1' - h1
      have hcd_e2 : c ^ (1 + 2 ^ h) + d ^ (1 + 2 ^ h) + e' ^ (1 + 2 ^ h) = 0 := by
        linear_combination hs2' - h2
      have hce : c ≠ e' := by
        intro h; subst h; exact hd0 (by linear_combination hcd_e - h2K c)
      have hde : d ≠ e' := by
        intro h; subst h; exact hc0 (by linear_combination hcd_e - h2K d)
      set T : Finset K := {c, d, e'}
      have h0T : (0 : K) ∉ T := by simp [T, hc0.symm, hd0.symm, he0.symm]
      have ht1 : ∑ x ∈ T, x = 0 := by
        rw [Finset.sum_insert (by simp [hcd, hce]), Finset.sum_pair hde]; linear_combination hcd_e
      have ht2 : ∑ x ∈ T, x ^ (1 + 2 ^ h) = 0 := by
        rw [Finset.sum_insert (by simp [hcd, hce]), Finset.sum_pair hde]; linear_combination hcd_e2
      have hcard3 : T.card ≤ 3 := by
        calc T.card ≤ ({d, e'} : Finset K).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({e'} : Finset K).card + 1 + 1 := by linarith [Finset.card_insert_le d {e'}]
          _ = 3 := by simp
      have hge := hno_small T h0T ⟨c, by simp [T]⟩ ht1 ht2
      omega
    have hx4_x1 : x4 ≠ x1 := hno_coll x4 x1 x2 x3 x5 hx4_0 hx1_0' hx2_0 hx3_0 hx5_0 hx1_x2' hx1_x3 hx2_x3
      (by linear_combination hsum1_5) (by linear_combination hsum2_5)
    have hx4_x2 : x4 ≠ x2 := hno_coll x4 x2 x1 x3 x5 hx4_0 hx2_0 hx1_0' hx3_0 hx5_0 hx1_x2'.symm hx2_x3 hx1_x3
      (by linear_combination hsum1_5) (by linear_combination hsum2_5)
    have hx4_x3 : x4 ≠ x3 := hno_coll x4 x3 x1 x2 x5 hx4_0 hx3_0 hx1_0' hx2_0 hx5_0 hx1_x3.symm hx2_x3.symm hx1_x2'
      (by linear_combination hsum1_5) (by linear_combination hsum2_5)
    have hx5_x1 : x5 ≠ x1 := hno_coll x5 x1 x2 x3 x4 hx5_0 hx1_0' hx2_0 hx3_0 hx4_0 hx1_x2' hx1_x3 hx2_x3
      (by linear_combination hsum1_5) (by linear_combination hsum2_5)
    have hx5_x2 : x5 ≠ x2 := hno_coll x5 x2 x1 x3 x4 hx5_0 hx2_0 hx1_0' hx3_0 hx4_0 hx1_x2'.symm hx2_x3 hx1_x3
      (by linear_combination hsum1_5) (by linear_combination hsum2_5)
    have hx5_x3 : x5 ≠ x3 := hno_coll x5 x3 x1 x2 x4 hx5_0 hx3_0 hx1_0' hx2_0 hx4_0 hx1_x3.symm hx2_x3.symm hx1_x2'
      (by linear_combination hsum1_5) (by linear_combination hsum2_5)
    set S5 : Finset K := {x1, x2, x3, x4, x5}
    have h0S5 : (0 : K) ∉ S5 := by simp [S5, hx1_0'.symm, hx2_0.symm, hx3_0.symm, hx4_0.symm, hx5_0.symm]
    have hS5_card : S5.card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [hx1_x2', hx1_x3, hx4_x1.symm, hx5_x1.symm]),
        Finset.card_insert_of_notMem (by simp [hx2_x3, hx4_x2.symm, hx5_x2.symm]),
        Finset.card_insert_of_notMem (by simp [hx4_x3.symm, hx5_x3.symm]),
        Finset.card_pair hx4_x5]
    have hS5_s1 : ∑ x ∈ S5, x = 0 := by
      rw [Finset.sum_insert (by simp [hx1_x2', hx1_x3, hx4_x1.symm, hx5_x1.symm]),
        Finset.sum_insert (by simp [hx2_x3, hx4_x2.symm, hx5_x2.symm]),
        Finset.sum_insert (by simp [hx4_x3.symm, hx5_x3.symm]),
        Finset.sum_pair hx4_x5]
      linear_combination hsum1_5
    have hS5_s2 : ∑ x ∈ S5, x ^ (1 + 2 ^ h) = 0 := by
      rw [Finset.sum_insert (by simp [hx1_x2', hx1_x3, hx4_x1.symm, hx5_x1.symm]),
        Finset.sum_insert (by simp [hx2_x3, hx4_x2.symm, hx5_x2.symm]),
        Finset.sum_insert (by simp [hx4_x3.symm, hx5_x3.symm]),
        Finset.sum_pair hx4_x5]
      linear_combination hsum2_5
    obtain ⟨v, hv, hv0, hvw⟩ := hcodeword_of_set (by omega) S5 h0S5 ⟨x1, by simp [S5]⟩ hS5_s1 hS5_s2
    exact ⟨v, hv, hv0, hvw.trans hS5_card⟩
  · -- Even m ≥ 4: hasMinDist = 3
    intro heven hm4
    refine ⟨fun v hv hv0 => hwt_ge3 hm4 v hv hv0, ?_⟩
    set h := (m - 1) / 2 + 1
    have h2h : 2 * h = m := by obtain ⟨t, ht⟩ := heven; omega
    have hh2 : 2 ≤ h := by omega
    set d := 2 ^ h + 1
    have hd_lt : d < 2 ^ m - 1 := by
      have h2m : 2 ^ m = 2 ^ h * 2 ^ h := by rw [← pow_add, show h + h = m by omega]
      have h2h4 : 4 ≤ 2 ^ h := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hh2
      have hmul4 : 4 * 2 ^ h ≤ 2 ^ m := by rw [h2m]; nlinarith
      show 2 ^ h + 1 < 2 ^ m - 1
      omega
    set β : K := α ^ d
    have hβ_0 : β ≠ 0 := pow_ne_zero _ (hα.ne_zero (by have := two_lt_pow_sub_one (by omega : 2 ≤ 2) (by omega : 2 ≤ m); omega))
    have hβ_1 : β ≠ 1 := by
      intro h1
      have heq : α ^ d = α ^ 0 := by simpa [β] using h1
      have hd0 := hα.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr hd_lt))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by have := two_lt_pow_sub_one (by omega : 2 ≤ 2) (by omega : 2 ≤ m); omega))) heq
      have hd_pos : 0 < d := by positivity
      omega
    have hβ_frob : β ^ (2 ^ h) = β := by
      have hmul : d * (2 ^ h - 1) = 2 ^ m - 1 := by
        have h2m : 2 ^ m = 2 ^ h * 2 ^ h := by rw [← pow_add, show h + h = m by omega]
        have h1 : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by omega)
        have h2 : (2 ^ h + 1) * (2 ^ h - 1) + (2 ^ h + 1) = (2 ^ h + 1) * 2 ^ h := by
          rw [← mul_add_one, Nat.sub_add_cancel h1]
        have h3 : (2 ^ h + 1) * 2 ^ h = 2 ^ m + 2 ^ h := by rw [h2m]; ring
        show (2 ^ h + 1) * (2 ^ h - 1) = 2 ^ m - 1
        omega
      have hpow1 : β ^ (2 ^ h - 1) = 1 := by
        show (α ^ d) ^ (2 ^ h - 1) = 1
        rw [← pow_mul, hmul, hα.pow_eq_one]
      have h1 : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by omega)
      calc β ^ (2 ^ h) = β ^ (2 ^ h - 1 + 1) := by rw [Nat.sub_add_cancel h1]
        _ = β ^ (2 ^ h - 1) * β := pow_succ _ _
        _ = β := by rw [hpow1, one_mul]
    set S3 : Finset K := {1, β, 1 + β}
    have h1β_0 : 1 + β ≠ 0 := by
      intro h0; apply hβ_1
      have := eq_neg_of_add_eq_zero_left h0; rw [hneg] at this; exact this.symm
    have h1_1β : (1 : K) ≠ 1 + β := by
      intro h0; exact hβ_0 (by linear_combination h0.symm)
    have hβ_1β : β ≠ 1 + β := by
      intro h0; exact one_ne_zero (show (1 : K) = 0 by linear_combination h0.symm)
    have h0S3 : (0 : K) ∉ S3 := by simp [S3, zero_ne_one, hβ_0.symm, h1β_0.symm]
    have hS3_card : S3.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hβ_1.symm, h1_1β]), Finset.card_pair hβ_1β]
    have hS3_s1 : ∑ x ∈ S3, x = 0 := by
      rw [Finset.sum_insert (by simp [hβ_1.symm, h1_1β]), Finset.sum_pair hβ_1β]
      have h1 := h2K (1 : K); have h2 := h2K β; linear_combination h1 + h2
    have hS3_s2 : ∑ x ∈ S3, x ^ (1 + 2 ^ h) = 0 := by
      rw [Finset.sum_insert (by simp [hβ_1.symm, h1_1β]), Finset.sum_pair hβ_1β]
      have hp1 : (1 : K) ^ (1 + 2 ^ h) = 1 := one_pow _
      have hpβ : β ^ (1 + 2 ^ h) = β ^ 2 := by rw [pow_add, pow_one, hβ_frob, sq]
      have hp1β : (1 + β) ^ (1 + 2 ^ h) = (1 + β) ^ 2 := by
        rw [pow_add, pow_one, pow_card_pow_add hq h, one_pow, hβ_frob, sq]
      rw [hp1, hpβ, hp1β, hsq, one_pow]
      have h1 := h2K (1 : K); have h2 := h2K (β ^ 2); linear_combination h1 + h2
    obtain ⟨v, hv, hv0, hvw⟩ := hcodeword_of_set hm4 S3 h0S3 ⟨1, by simp [S3]⟩ hS3_s1 hS3_s2
    exact ⟨v, hv, hv0, hvw.trans hS3_card⟩


-- Block D: Theorems 4 and 7 (elementary Pless moments and quadratic weight spectrum)

noncomputable def traceMap2Const (F K : Type) [Field F] [Field K] [Algebra F K]
    (α : K) (q m : ℕ) : (K × K × F) →ₗ[F] (Fin (q ^ m - 1) → F) where
  toFun p j :=
    Algebra.trace F K (p.1 * (α ^ (j : ℕ)) ^ (1 + q ^ ((m - 1) / 2 + 1)) + p.2.1 * α ^ (j : ℕ)) + p.2.2
  map_add' p1 p2 := by
    ext j; simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
    rw [show (p1.1 + p2.1) * (α ^ (j : ℕ)) ^ (1 + q ^ ((m - 1) / 2 + 1)) + (p1.2.1 + p2.2.1) * α ^ (j : ℕ) =
      (p1.1 * (α ^ (j : ℕ)) ^ (1 + q ^ ((m - 1) / 2 + 1)) + p1.2.1 * α ^ (j : ℕ)) +
      (p2.1 * (α ^ (j : ℕ)) ^ (1 + q ^ ((m - 1) / 2 + 1)) + p2.2.1 * α ^ (j : ℕ)) by ring, map_add]
    ring
  map_smul' r p := by
    ext j; simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]
    rw [show (r • p.1) * (α ^ (j : ℕ)) ^ (1 + q ^ ((m - 1) / 2 + 1)) + (r • p.2.1) * α ^ (j : ℕ) =
      r • (p.1 * (α ^ (j : ℕ)) ^ (1 + q ^ ((m - 1) / 2 + 1)) + p.2.1 * α ^ (j : ℕ)) by
        simp [Algebra.smul_def]; ring, map_smul, smul_eq_mul]
    ring

theorem bchCode_delta2_eq_trace {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] {q m : ℕ} (hq : Fintype.card F = q) (hm : Module.finrank F K = m)
    (hm2 : 2 ≤ m) {α : K} (hα : IsPrimitiveRoot α (q ^ m - 1)) (hd2_pos : 1 ≤ delta2 q m) :
    LinearMap.range (traceMap2Const F K α q m) = bchCode F α (q ^ m - 1) (delta2 q m) := by
  have hq2 : 2 ≤ q := q_ge_two_of_card hq
  have hn : 2 < q ^ m - 1 := two_lt_pow_sub_one hq2 hm2
  obtain ⟨_, hd2_lt_d1, _, _, _⟩ := lemma3_full hq2 hm2
  have hd2_lt : delta2 q m < q ^ m - 1 := lt_trans hd2_lt_d1 (delta1_bounds hq2 hm2).2
  have hle : LinearMap.range (traceMap2Const F K α q m) ≤ bchCode F α (q ^ m - 1) (delta2 q m) := by
    rintro _ ⟨⟨a, b, c⟩, rfl⟩
    have hsplit : traceMap2Const F K α q m (a, b, c) =
        traceMap2 F K α q m (a, b) + (fun _ => c) := by
      ext j; rfl
    rw [hsplit]
    apply Submodule.add_mem
    · have hmem : traceMap2 F K α q m (a, b) ∈ tildeBchCode F α (q ^ m - 1) (delta2 q m) := by
        rw [← (tildeBchCode_delta2_eq_trace hq hm hm2 hα hd2_pos).1]; exact ⟨(a, b), rfl⟩
      exact dvd_trans (dvd_mul_left _ _) hmem
    · rw [mem_bchCode_iff hq hm hm2 hα]
      intro i hi
      have hi' := Finset.mem_Ico.mp hi
      have hconst : vecToPoly (fun _ : Fin (q ^ m - 1) => c) =
          Polynomial.C c * ∑ j : Fin (q ^ m - 1), Polynomial.X ^ (j : ℕ) := by
        unfold vecToPoly; rw [Finset.mul_sum]
      rw [hconst, map_mul, map_sum, Polynomial.aeval_C]
      have hsum : ∑ j : Fin (q ^ m - 1), (Polynomial.aeval (α ^ i)) ((Polynomial.X : Polynomial F) ^ (j : ℕ)) =
          ∑ j : Fin (q ^ m - 1), α ^ (i * (j : ℕ)) := by
        congr 1; ext j; simp [← pow_mul]
      rw [hsum, sum_primRoot_pow_eq_zero hα (by
        intro hdvd; exact Nat.not_lt.mpr (Nat.le_of_dvd (by omega) hdvd) (by omega)), mul_zero]
  have htilde_le : tildeBchCode F α (q ^ m - 1) (delta2 q m) ≤
      LinearMap.range (traceMap2Const F K α q m) := by
    rw [← (tildeBchCode_delta2_eq_trace hq hm hm2 hα hd2_pos).1]
    rintro _ ⟨⟨a, b⟩, rfl⟩
    refine ⟨(a, b, 0), ?_⟩
    ext j; simp [traceMap2Const, traceMap2]
  have hone_mem : (fun _ : Fin (q ^ m - 1) => (1 : F)) ∈ LinearMap.range (traceMap2Const F K α q m) :=
    ⟨(0, 0, 1), by ext j; simp [traceMap2Const]⟩
  have hone_not : (fun _ : Fin (q ^ m - 1) => (1 : F)) ∉ tildeBchCode F α (q ^ m - 1) (delta2 q m) := by
    intro hmem
    have h0 := (mem_tildeBchCode_iff hq hm hm2 hα hd2_pos (le_of_lt hd2_lt) _).mp hmem 0
      (Finset.mem_range.mpr (by omega))
    rw [pow_zero] at h0
    have heval : Polynomial.aeval (1 : K) (vecToPoly (fun _ : Fin (q ^ m - 1) => (1 : F))) =
        algebraMap F K ((q ^ m - 1 : ℕ) : F) := by
      unfold vecToPoly
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [heval] at h0
    have hcard0 : ((q ^ m - 1 : ℕ) : F) = 0 :=
      (map_eq_zero_iff (algebraMap F K) (algebraMap F K).injective).mp h0
    have hqm0 : ((q ^ m : ℕ) : F) = 0 := by
      rw [Nat.cast_pow, ← hq, FiniteField.cast_card_eq_zero F, zero_pow (by omega)]
    have hsub1 : ((q ^ m - 1 : ℕ) : F) + 1 = ((q ^ m : ℕ) : F) := by
      have h1 : ((q ^ m - 1 + 1 : ℕ) : F) = ((q ^ m : ℕ) : F) :=
        congrArg Nat.cast (Nat.sub_add_cancel (by omega : 1 ≤ q ^ m))
      simpa using h1
    rw [hcard0, hqm0, zero_add] at hsub1
    exact one_ne_zero hsub1
  have hlt_dim : Module.finrank F (tildeBchCode F α (q ^ m - 1) (delta2 q m)) <
      Module.finrank F (LinearMap.range (traceMap2Const F K α q m)) := by
    apply Submodule.finrank_lt_finrank_of_lt
    exact lt_of_le_of_ne htilde_le (fun heq => hone_not (heq ▸ hone_mem))
  have hle_dim : Module.finrank F (LinearMap.range (traceMap2Const F K α q m)) ≤
      Module.finrank F (bchCode F α (q ^ m - 1) (delta2 q m)) :=
    Submodule.finrank_mono hle
  have hdim_diff : Module.finrank F (bchCode F α (q ^ m - 1) (delta2 q m)) =
      Module.finrank F (tildeBchCode F α (q ^ m - 1) (delta2 q m)) + 1 := by
    rw [finrank_bchCode hq hm hm2 hα (delta2 q m),
      finrank_tildeBchCode hq hm hm2 hα (le_of_lt hd2_lt)]
    have hbound : ((Finset.Ico 1 (delta2 q m)).biUnion (qCoset q m)).card < q ^ m - 1 := by
      have h0 : 0 ∉ (Finset.Ico 1 (delta2 q m)).biUnion (qCoset q m) := by
        intro hmem
        obtain ⟨i, hi, h0i⟩ := Finset.mem_biUnion.mp hmem
        have hi' := Finset.mem_Ico.mp hi
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h0i
        have hpos := mul_pow_mod_pos (y := i) (j := j) hq2 hm2 (by omega) (by omega)
        omega
      have hsub : (Finset.Ico 1 (delta2 q m)).biUnion (qCoset q m) ⊂ Finset.range (q ^ m - 1) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq => h0 (heq ▸ Finset.mem_range.mpr (by omega))⟩
        intro x hx
        obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxi
        exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
      simpa using Finset.card_lt_card hsub
    omega
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

theorem dual_tildeBchCode_delta2_ge_3 {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] {q m : ℕ} (hq : Fintype.card F = q) (hm : Module.finrank F K = m)
    (hm2 : 2 ≤ m) {α : K} (hα : IsPrimitiveRoot α (q ^ m - 1)) (hd2_pos : 1 ≤ delta2 q m)
    (v : Fin (q ^ m - 1) → F) (hv : v ∈ dualCode (tildeBchCode F α (q ^ m - 1) (delta2 q m)))
    (hv0 : v ≠ 0) : 3 ≤ hammingWt v := by
  classical
  have hq2 : 2 ≤ q := q_ge_two_of_card hq
  have hn : 2 < q ^ m - 1 := two_lt_pow_sub_one hq2 hm2
  set h := (m - 1) / 2 + 1
  obtain ⟨hs1, hs2⟩ := (mem_dual_tildeBchCode_delta2_iff hq hm hm2 hα hd2_pos v).mp hv
  set S := Finset.univ.filter (fun j : Fin (q ^ m - 1) => v j ≠ 0)
  have hwt : hammingWt v = S.card := by unfold hammingWt; congr 1
  rw [hwt]
  have hsum_S : ∀ g : Fin (q ^ m - 1) → K,
      ∑ j : Fin (q ^ m - 1), algebraMap F K (v j) * g j = ∑ j ∈ S, algebraMap F K (v j) * g j := by
    intro g
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun j => v j ≠ 0)]
    have hz : ∑ j ∈ Finset.univ.filter (fun j : Fin (q ^ m - 1) => ¬ v j ≠ 0),
        algebraMap F K (v j) * g j = 0 := by
      apply Finset.sum_eq_zero; intro j hj
      have h0 : v j = 0 := not_not.mp (Finset.mem_filter.mp hj).2
      simp [h0]
    rw [hz, add_zero]
  rw [hsum_S] at hs1 hs2
  have hpos : 1 ≤ S.card := by
    have : ∃ j, v j ≠ 0 := by by_contra hall; push Not at hall; exact hv0 (funext hall)
    obtain ⟨j, hj⟩ := this
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  by_contra hlt
  have hcases : S.card = 1 ∨ S.card = 2 := by omega
  rcases hcases with h1 | h2
  · obtain ⟨j1, hS⟩ := Finset.card_eq_one.mp h1
    rw [hS, Finset.sum_singleton] at hs1
    have h1m : j1 ∈ S := hS ▸ Finset.mem_singleton_self j1
    have hj1 : v j1 ≠ 0 := (Finset.mem_filter.mp (show j1 ∈ Finset.univ.filter _ from h1m)).2
    have hα0 : α ^ (j1 : ℕ) ≠ 0 := pow_ne_zero _ (hα.ne_zero (by omega))
    have hv1 : algebraMap F K (v j1) ≠ 0 := by
      intro h0; exact hj1 ((map_eq_zero_iff (algebraMap F K) (algebraMap F K).injective).mp h0)
    exact mul_ne_zero hv1 hα0 hs1
  · obtain ⟨j1, j2, hne, hS⟩ := Finset.card_eq_two.mp h2
    rw [hS, Finset.sum_pair hne] at hs1 hs2
    have h1m : j1 ∈ S := hS ▸ Finset.mem_insert_self j1 {j2}
    have h2m : j2 ∈ S := hS ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j2)
    have hj1 : v j1 ≠ 0 := (Finset.mem_filter.mp (show j1 ∈ Finset.univ.filter _ from h1m)).2
    have hj2 : v j2 ≠ 0 := (Finset.mem_filter.mp (show j2 ∈ Finset.univ.filter _ from h2m)).2
    set x1 : K := α ^ (j1 : ℕ)
    set x2 : K := α ^ (j2 : ℕ)
    have hx1 : x1 ≠ 0 := pow_ne_zero _ (hα.ne_zero (by omega))
    have hxne : x1 ≠ x2 := by
      intro heq
      exact hne (Fin.ext (hα.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr j1.2))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr j2.2)) heq))
    set r : F := -(v j1 / v j2)
    have hr0 : r ≠ 0 := neg_ne_zero.mpr (div_ne_zero hj1 hj2)
    have hv1_eq : v j1 = -(v j2 * r) := by
      simp only [r]; field_simp [hj2]
    have hx2_eq : x2 = algebraMap F K r * x1 := by
      have h1 : algebraMap F K (v j2) * x2 = algebraMap F K (v j2) * (algebraMap F K r * x1) := by
        have h2 : algebraMap F K (v j1) = -(algebraMap F K (v j2) * algebraMap F K r) := by
          rw [hv1_eq, map_neg, map_mul]
        linear_combination hs1 - x1 * h2
      have hv2K : algebraMap F K (v j2) ≠ 0 := by
        intro h0; exact hj2 ((map_eq_zero_iff (algebraMap F K) (algebraMap F K).injective).mp h0)
      exact mul_left_cancel₀ hv2K h1
    have hr1 : r ≠ 1 := by
      intro h1; apply hxne
      rw [hx2_eq, h1, map_one, one_mul]
    have hr_pow : (algebraMap F K r) ^ (1 + q ^ h) = algebraMap F K (r ^ 2) := by
      rw [pow_add, pow_one, ← map_pow, ← hq, FiniteField.pow_card_pow, ← map_mul, sq]
    rw [hx2_eq, mul_pow, hr_pow] at hs2
    have hfac : algebraMap F K (v j2 * r * (r - 1)) * x1 ^ (1 + q ^ h) = 0 := by
      have h2 : algebraMap F K (v j1) = -(algebraMap F K (v j2) * algebraMap F K r) := by
        rw [hv1_eq, map_neg, map_mul]
      rw [map_mul, map_mul, map_sub, map_one]
      have hsq : algebraMap F K (r ^ 2) = algebraMap F K r * algebraMap F K r := by rw [sq, map_mul]
      linear_combination hs2 - x1 ^ (1 + q ^ h) * h2 - algebraMap F K (v j2) * x1 ^ (1 + q ^ h) * hsq
    have hcoef0 : algebraMap F K (v j2 * r * (r - 1)) = 0 :=
      (mul_eq_zero.mp hfac).resolve_right (pow_ne_zero _ hx1)
    have hprod0 : v j2 * r * (r - 1) = 0 :=
      (map_eq_zero_iff (algebraMap F K) (algebraMap F K).injective).mp hcoef0
    exact mul_ne_zero (mul_ne_zero hj2 hr0) (sub_ne_zero.mpr hr1) hprod0

theorem pless_three_weights {F : Type} [Field F] [Fintype F] {n q k w1 w2 w3 : ℕ}
    (hq : Fintype.card F = q) (hq2 : 2 ≤ q) (C : Submodule F (Fin n → F))
    (hk : Module.finrank F C = k) (hk2 : 2 ≤ k)
    (hdual : ∀ v ∈ dualCode C, v ≠ 0 → 3 ≤ hammingWt v)
    (hw1 : 0 < w1) (hw12 : w1 < w2) (hw23 : w2 < w3)
    (hspec : ∀ c ∈ C, c ≠ 0 → hammingWt c = w1 ∨ hammingWt c = w2 ∨ hammingWt c = w3) :
    let M0 : ℚ := (q : ℚ) ^ k - 1
    let M1 : ℚ := (n : ℚ) * ((q : ℚ) - 1) * (q : ℚ) ^ (k - 1)
    let M2 : ℚ := (n : ℚ) * ((q : ℚ) - 1) * (q : ℚ) ^ (k - 2) * ((q : ℚ) + ((n : ℚ) - 1) * ((q : ℚ) - 1))
    (weightCount C 0 : ℚ) = 1 ∧
    (weightCount C w1 : ℚ) = ((w2 : ℚ) * (w3 : ℚ) * M0 - ((w2 : ℚ) + (w3 : ℚ)) * M1 + M2) /
      (((w2 : ℚ) - (w1 : ℚ)) * ((w3 : ℚ) - (w1 : ℚ))) ∧
    (weightCount C w2 : ℚ) = (-(w1 : ℚ) * (w3 : ℚ) * M0 + ((w1 : ℚ) + (w3 : ℚ)) * M1 - M2) /
      (((w2 : ℚ) - (w1 : ℚ)) * ((w3 : ℚ) - (w2 : ℚ))) ∧
    (weightCount C w3 : ℚ) = ((w1 : ℚ) * (w2 : ℚ) * M0 - ((w1 : ℚ) + (w2 : ℚ)) * M1 + M2) /
      (((w3 : ℚ) - (w1 : ℚ)) * ((w3 : ℚ) - (w2 : ℚ))) ∧
    (∀ w : ℕ, w ≠ 0 → w ≠ w1 → w ≠ w2 → w ≠ w3 → weightCount C w = 0) := by
  classical
  dsimp only
  have hcardC : Fintype.card C = q ^ k := by
    have h := Module.card_eq_pow_finrank (K := F) (V := C)
    rw [hq, hk] at h; exact h
  -- Coordinate evaluation is surjective
  have heval1_surj : ∀ i : Fin n, Function.Surjective (fun c : C => c.1 i) := by
    intro i
    let L : C →ₗ[F] F :=
      { toFun := fun c => c.1 i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hne : L ≠ 0 := by
      intro h0
      let v : Fin n → F := fun j => if j = i then 1 else 0
      have hv_mem : v ∈ dualCode C := by
        intro c hc
        have hci : c i = 0 := congrArg (fun f : C →ₗ[F] F => f ⟨c, hc⟩) h0
        show ∑ j : Fin n, (if j = i then (1 : F) else 0) * c j = 0
        simp [hci]
      have hv0 : v ≠ 0 := fun h => one_ne_zero (α := F) (by simpa [v] using congrFun h i)
      have hwt : hammingWt v = 1 := by
        unfold hammingWt
        have hf : Finset.univ.filter (fun j : Fin n => v j ≠ 0) = {i} := by
          ext j; simp [v]
        rw [hf, Finset.card_singleton]
      have := hdual v hv_mem hv0
      omega
    have hex : ∃ c : C, L c ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (LinearMap.ext hall)
    obtain ⟨c0, hc0⟩ := hex
    intro y
    refine ⟨(y * (L c0)⁻¹) • c0, ?_⟩
    show L ((y * (L c0)⁻¹) • c0) = y
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
  -- Pair evaluation is surjective for i ≠ j
  have heval2_surj : ∀ i j : Fin n, i ≠ j → Function.Surjective (fun c : C => (c.1 i, c.1 j)) := by
    intro i j hij
    let L : C →ₗ[F] (F × F) :=
      { toFun := fun c => (c.1 i, c.1 j)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have htop : LinearMap.range L = ⊤ := by
      by_contra hntop
      have hdim_lt : Module.finrank F (LinearMap.range L) < 2 := by
        have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hntop)
        rw [finrank_top, Module.finrank_prod, Module.finrank_self] at hlt
        exact hlt
      have hex_ab : ∃ a b : F, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ c : C, a * c.1 i + b * c.1 j = 0 := by
        by_cases h0 : LinearMap.range L = ⊥
        · refine ⟨1, 0, Or.inl one_ne_zero, fun c => ?_⟩
          have hmem : L c ∈ (⊥ : Submodule F (F × F)) := h0 ▸ ⟨c, rfl⟩
          rw [Submodule.mem_bot] at hmem
          have hi0 : c.1 i = 0 := congrArg Prod.fst hmem
          simp [hi0]
        · obtain ⟨⟨u, w⟩, hmem, hne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
          have hdim_eq : Module.finrank F (LinearMap.range L) = 1 := by
            have hpos : 0 < Module.finrank F (LinearMap.range L) := by
              have hle : Submodule.span F {(u, w)} ≤ LinearMap.range L :=
                Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
              have h1 := Submodule.finrank_mono hle
              rw [finrank_span_singleton hne0] at h1
              omega
            omega
          have hspan_le : Submodule.span F {(u, w)} ≤ LinearMap.range L :=
            Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
          have hspan_dim : Module.finrank F (Submodule.span F {(u, w)}) = 1 :=
            finrank_span_singleton hne0
          have hspan_eq : Submodule.span F {(u, w)} = LinearMap.range L :=
            Submodule.eq_of_le_of_finrank_eq hspan_le (by omega)
          refine ⟨w, -u, ?_, fun c => ?_⟩
          · by_contra hboth; push Not at hboth
            exact hne0 (Prod.ext (neg_eq_zero.mp hboth.2) hboth.1)
          · have hcm : L c ∈ Submodule.span F {(u, w)} := hspan_eq ▸ ⟨c, rfl⟩
            obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hcm
            have hci : c.1 i = r * u := by simpa [L] using (congrArg Prod.fst hr).symm
            have hcj : c.1 j = r * w := by simpa [L] using (congrArg Prod.snd hr).symm
            rw [hci, hcj]; ring
      obtain ⟨a, b, hab, hvan⟩ := hex_ab
      let v : Fin n → F := fun t => if t = i then a else if t = j then b else 0
      have hv_mem : v ∈ dualCode C := by
        intro c hc
        have hsum : ∑ t : Fin n, v t * c t = a * c i + b * c j := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
          have hz : ∑ t ∈ (Finset.univ.erase i).erase j, v t * c t = 0 := by
            apply Finset.sum_eq_zero; intro t ht
            have htj : t ≠ j := (Finset.mem_erase.mp ht).1
            have hti : t ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
            simp [v, hti, htj]
          rw [hz, add_zero]; simp [v, hij.symm]
        rw [hsum]; exact hvan ⟨c, hc⟩
      have hv0 : v ≠ 0 := by
        intro h0
        rcases hab with ha | hb
        · exact ha (by simpa [v] using congrFun h0 i)
        · exact hb (by simpa [v, hij.symm] using congrFun h0 j)
      have hwt : hammingWt v ≤ 2 := by
        unfold hammingWt
        have hsub : Finset.univ.filter (fun t : Fin n => v t ≠ 0) ⊆ {i, j} := by
          intro t ht
          have hvt := (Finset.mem_filter.mp ht).2
          by_contra hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          exact hvt (by simp [v, hnot.1, hnot.2])
        calc (Finset.univ.filter (fun t : Fin n => v t ≠ 0)).card
            ≤ ({i, j} : Finset (Fin n)).card := Finset.card_le_card hsub
          _ = 2 := Finset.card_pair hij
      have := hdual v hv_mem hv0
      omega
    intro y
    have hmem : y ∈ LinearMap.range L := htop ▸ Submodule.mem_top
    exact hmem
  -- Count codewords nonzero at coordinate i
  have hcnt1 : ∀ i : Fin n, (Finset.univ.filter (fun c : C => c.1 i ≠ 0)).card = (q - 1) * q ^ (k - 1) := by
    intro i
    let L : C →ₗ[F] F :=
      { toFun := fun c => c.1 i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hker_dim : Module.finrank F (LinearMap.ker L) = k - 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker L
      rw [LinearMap.range_eq_top.mpr (heval1_surj i), finrank_top, Module.finrank_self, hk] at hrn
      omega
    have hker_card : (Finset.univ.filter (fun c : C => c.1 i = 0)).card = q ^ (k - 1) := by
      have hc := Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker L)
      rw [hq, hker_dim] at hc
      have hbij : (Finset.univ.filter (fun c : C => c.1 i = 0)).card = Fintype.card (LinearMap.ker L) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun c hc => ⟨c, (Finset.mem_filter.mp hc).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun ⟨c, hc⟩ _ => ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩)
      rw [hbij, hc]
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset C)) (p := fun c => c.1 i = 0)
    rw [Finset.card_univ, hcardC, hker_card] at htot
    simp only [← ne_eq] at htot
    have hqm : q ^ k = q * q ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
    have hmul : (q - 1) * q ^ (k - 1) + q ^ (k - 1) = q ^ k := by
      rw [hqm, ← add_one_mul, Nat.sub_add_cancel (by omega)]
    omega
  -- Count codewords nonzero at both coordinates i and j (i ≠ j)
  have hcnt2 : ∀ i j : Fin n, i ≠ j →
      (Finset.univ.filter (fun c : C => c.1 i ≠ 0 ∧ c.1 j ≠ 0)).card = (q - 1) ^ 2 * q ^ (k - 2) := by
    intro i j hij
    let L : C →ₗ[F] (F × F) :=
      { toFun := fun c => (c.1 i, c.1 j)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hsurj := heval2_surj i j hij
    have hker_dim : Module.finrank F (LinearMap.ker L) = k - 2 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker L
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_prod, Module.finrank_self, hk] at hrn
      omega
    have hker_card : Fintype.card (LinearMap.ker L) = q ^ (k - 2) := by
      have hc := Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker L)
      rw [hq, hker_dim] at hc; exact hc
    have hfiber : ∀ y : F × F, (Finset.univ.filter (fun c : C => L c = y)).card = q ^ (k - 2) := by
      intro y
      obtain ⟨c0, hc0⟩ := hsurj y
      have hc0' : L c0 = y := hc0
      have hbij : (Finset.univ.filter (fun c : C => L c = y)).card = Fintype.card (LinearMap.ker L) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun c hc => ⟨c - c0, by
            rw [LinearMap.mem_ker, map_sub, (Finset.mem_filter.mp hc).2, hc0', sub_self]⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => sub_left_injective (congrArg Subtype.val h))
          (fun ⟨z, hz⟩ _ => ⟨z + c0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [map_add, LinearMap.mem_ker.mp hz, zero_add, hc0']⟩, by simp⟩)
      rw [hbij, hker_card]
    set S2 : Finset (F × F) := Finset.univ.filter (fun y : F × F => y.1 ≠ 0 ∧ y.2 ≠ 0)
    have hS2_card : S2.card = (q - 1) ^ 2 := by
      have hprod : S2 = (Finset.univ.filter (fun a : F => a ≠ 0)) ×ˢ (Finset.univ.filter (fun b : F => b ≠ 0)) := by
        ext ⟨a, b⟩; simp [S2]
      rw [hprod, Finset.card_product]
      have h1 : (Finset.univ.filter (fun a : F => a ≠ 0)).card = q - 1 := by
        have ht := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F)) (p := fun a => a = 0)
        have h0 : (Finset.univ.filter (fun a : F => a = 0)).card = 1 := by
          rw [show Finset.univ.filter (fun a : F => a = 0) = {0} by ext; simp, Finset.card_singleton]
        rw [Finset.card_univ, hq, h0] at ht
        simp only [← ne_eq] at ht; omega
      rw [h1, sq]
    have hmaps : Finset.univ.filter (fun c : C => c.1 i ≠ 0 ∧ c.1 j ≠ 0) =
        Finset.univ.filter (fun c : C => L c ∈ S2) := by
      ext c; simp [L, S2]
    have hbi : S2.biUnion (fun y => Finset.univ.filter (fun c : C => L c = y)) =
        Finset.univ.filter (fun c : C => L c ∈ S2) := by
      ext c; simp
    rw [hmaps, ← hbi, Finset.card_biUnion]
    · simp_rw [hfiber, Finset.sum_const, smul_eq_mul, hS2_card]
    · intro y1 _ y2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      exact hne ((Finset.mem_filter.mp hc1).2.symm.trans (Finset.mem_filter.mp hc2).2)
  -- Express weightCount C w via Finset on subtype C
  have hwc_eq : ∀ w : ℕ, weightCount C w = (Finset.univ.filter (fun c : C => hammingWt c.1 = w)).card := by
    intro w
    unfold weightCount
    refine Finset.card_bij (fun c hc => ⟨c, (Finset.mem_filter.mp hc).2.1⟩)
      (fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2.2⟩)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun ⟨c, hc⟩ h => ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, (Finset.mem_filter.mp h).2⟩, rfl⟩)
  -- Weight 0 count = 1
  have hwc0 : weightCount C 0 = 1 := by
    rw [hwc_eq 0]
    have hf : Finset.univ.filter (fun c : C => hammingWt c.1 = 0) = {(0 : C)} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h0
        apply Subtype.ext; ext j
        unfold hammingWt at h0
        have he := Finset.card_eq_zero.mp h0
        by_contra hne
        have : j ∈ Finset.univ.filter (fun i : Fin n => c.1 i ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        rw [he] at this; exact Finset.notMem_empty _ this
      · intro h0; subst h0; unfold hammingWt; simp
    rw [hf, Finset.card_singleton]
  -- Other weights have count 0
  have hwc_other : ∀ w : ℕ, w ≠ 0 → w ≠ w1 → w ≠ w2 → w ≠ w3 → weightCount C w = 0 := by
    intro w h0 h1 h2 h3
    rw [hwc_eq w, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _ hw
    by_cases hc0 : c.1 = 0
    · have : hammingWt c.1 = 0 := by rw [hc0]; unfold hammingWt; simp
      omega
    · rcases hspec c.1 c.2 hc0 with h | h | h <;> omega
  -- 0th, 1st, 2nd moments in ℕ
  have hsum_pow : ∀ f : ℕ → ℕ, f 0 = 0 →
      ∑ c : C, f (hammingWt c.1) =
        f w1 * weightCount C w1 + f w2 * weightCount C w2 + f w3 * weightCount C w3 := by
    intro f hf0
    have hpart : ∀ c : C, hammingWt c.1 ∈ ({0, w1, w2, w3} : Finset ℕ) := by
      intro c
      by_cases hc0 : c.1 = 0
      · have : hammingWt c.1 = 0 := by rw [hc0]; unfold hammingWt; simp
        simp [this]
      · rcases hspec c.1 c.2 hc0 with h | h | h <;> simp [h]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset C))
      (t := ({0, w1, w2, w3} : Finset ℕ)) (g := fun c : C => hammingWt c.1)
      (f := fun c : C => f (hammingWt c.1)) (fun c _ => hpart c)
    rw [← hfib]
    have hterm : ∀ w ∈ ({0, w1, w2, w3} : Finset ℕ),
        ∑ c ∈ Finset.univ.filter (fun c : C => hammingWt c.1 = w), f (hammingWt c.1) =
          f w * weightCount C w := by
      intro w _
      rw [hwc_eq w, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl; intro c hc; rw [(Finset.mem_filter.mp hc).2]
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_pair (by omega), hf0, zero_mul, zero_add, add_assoc]
  -- Moment 0
  have hM0_nat : 1 + weightCount C w1 + weightCount C w2 + weightCount C w3 = q ^ k := by
    have h1 := hsum_pow (fun w => if w = 0 then 0 else 1) (by simp)
    have hLHS : ∑ c : C, (if hammingWt c.1 = 0 then 0 else 1) = q ^ k - 1 := by
      have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset C))
        (p := fun c : C => hammingWt c.1 = 0) (f := fun _ => (1 : ℕ))
      have htot : (Finset.univ : Finset C).card = q ^ k := by simp [hcardC]
      have hz0 : (Finset.univ.filter (fun c : C => hammingWt c.1 = 0)).card = 1 := by
        rw [← hwc_eq 0, hwc0]
      have hsum_ite : ∑ c : C, (if hammingWt c.1 = 0 then 0 else 1) =
          (Finset.univ.filter (fun c : C => ¬ hammingWt c.1 = 0)).card := by
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one]
      rw [hsum_ite]
      simp only [Finset.sum_const, smul_eq_mul, mul_one, hz0, htot] at hsplit
      omega
    rw [hLHS] at h1
    simp only [show w1 ≠ 0 by omega, show w2 ≠ 0 by omega, show w3 ≠ 0 by omega, ite_false, one_mul] at h1
    have hq_pos : 1 ≤ q ^ k := Nat.one_le_pow _ _ (by omega)
    omega
  -- Moment 1
  have hM1_nat : w1 * weightCount C w1 + w2 * weightCount C w2 + w3 * weightCount C w3 =
      n * (q - 1) * q ^ (k - 1) := by
    rw [← hsum_pow (fun w => w) rfl]
    have hwt_sum : ∀ c : C, hammingWt c.1 = ∑ i : Fin n, if c.1 i ≠ 0 then 1 else 0 := by
      intro c; unfold hammingWt
      rw [Finset.sum_boole]; congr 1
    simp_rw [hwt_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin n, (∑ c : C, if c.1 i ≠ 0 then 1 else 0) = (q - 1) * q ^ (k - 1) := by
      intro i; rw [Finset.sum_boole]; exact_mod_cast hcnt1 i
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
  -- Moment 2
  have hM2_nat : w1 ^ 2 * weightCount C w1 + w2 ^ 2 * weightCount C w2 + w3 ^ 2 * weightCount C w3 =
      n * (q - 1) * q ^ (k - 1) + n * (n - 1) * (q - 1) ^ 2 * q ^ (k - 2) := by
    rw [← hsum_pow (fun w => w ^ 2) (by norm_num)]
    have hwt_sq : ∀ c : C, (hammingWt c.1) ^ 2 =
        (∑ i : Fin n, if c.1 i ≠ 0 then 1 else 0) +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, if c.1 i ≠ 0 ∧ c.1 j ≠ 0 then 1 else 0 := by
      intro c
      have hw : hammingWt c.1 = ∑ i : Fin n, if c.1 i ≠ 0 then 1 else 0 := by
        unfold hammingWt; rw [Finset.sum_boole]; congr 1
      rw [hw, sq, Finset.sum_mul_sum]
      have hdiag : ∀ i : Fin n,
          (∑ j : Fin n, (if c.1 i ≠ 0 then 1 else 0) * (if c.1 j ≠ 0 then 1 else 0)) =
            (if c.1 i ≠ 0 then 1 else 0) +
            ∑ j ∈ Finset.univ.erase i, if c.1 i ≠ 0 ∧ c.1 j ≠ 0 then 1 else 0 := by
        intro i
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        · split_ifs <;> simp
        · apply Finset.sum_congr rfl; intro j _
          split_ifs <;> simp_all
      simp_rw [hdiag, Finset.sum_add_distrib]
    simp_rw [hwt_sq, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      have hinner : ∀ i : Fin n, (∑ c : C, if c.1 i ≠ 0 then 1 else 0) = (q - 1) * q ^ (k - 1) := by
        intro i; rw [Finset.sum_boole]; exact_mod_cast hcnt1 i
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
    · rw [Finset.sum_comm]
      have hinner2 : ∀ i : Fin n,
          (∑ c : C, ∑ j ∈ Finset.univ.erase i, if c.1 i ≠ 0 ∧ c.1 j ≠ 0 then 1 else 0) =
            (n - 1) * (q - 1) ^ 2 * q ^ (k - 2) := by
        intro i
        rw [Finset.sum_comm]
        have hterm : ∀ j ∈ Finset.univ.erase i,
            (∑ c : C, if c.1 i ≠ 0 ∧ c.1 j ≠ 0 then 1 else 0) = (q - 1) ^ 2 * q ^ (k - 2) := by
          intro j hj
          rw [Finset.sum_boole]
          exact_mod_cast hcnt2 i j (Finset.mem_erase.mp hj).1.symm
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
      simp_rw [hinner2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
  -- Solve the 3x3 Vandermonde system in ℚ
  have hM0_q : (weightCount C w1 : ℚ) + (weightCount C w2 : ℚ) + (weightCount C w3 : ℚ) = (q : ℚ) ^ k - 1 := by
    have h : (1 : ℚ) + (weightCount C w1 : ℚ) + (weightCount C w2 : ℚ) + (weightCount C w3 : ℚ) = (q : ℚ) ^ k := by
      exact_mod_cast hM0_nat
    linarith
  have hM1_q : (w1 : ℚ) * (weightCount C w1 : ℚ) + (w2 : ℚ) * (weightCount C w2 : ℚ) +
      (w3 : ℚ) * (weightCount C w3 : ℚ) = (n : ℚ) * ((q : ℚ) - 1) * (q : ℚ) ^ (k - 1) := by
    have h : ((w1 * weightCount C w1 + w2 * weightCount C w2 + w3 * weightCount C w3 : ℕ) : ℚ) =
        ((n * (q - 1) * q ^ (k - 1) : ℕ) : ℚ) := by exact_mod_cast hM1_nat
    push_cast [Nat.cast_sub (by omega : 1 ≤ q)] at h
    exact h
  have hM2_q : (w1 : ℚ) ^ 2 * (weightCount C w1 : ℚ) + (w2 : ℚ) ^ 2 * (weightCount C w2 : ℚ) +
      (w3 : ℚ) ^ 2 * (weightCount C w3 : ℚ) =
      (n : ℚ) * ((q : ℚ) - 1) * (q : ℚ) ^ (k - 2) * ((q : ℚ) + ((n : ℚ) - 1) * ((q : ℚ) - 1)) := by
    by_cases hn0 : n = 0
    · subst hn0
      have h : ((w1 ^ 2 * weightCount C w1 + w2 ^ 2 * weightCount C w2 + w3 ^ 2 * weightCount C w3 : ℕ) : ℚ) = 0 := by
        simpa using (congrArg (Nat.cast (R := ℚ)) hM2_nat)
      push_cast at h; simpa using h
    · have h : ((w1 ^ 2 * weightCount C w1 + w2 ^ 2 * weightCount C w2 + w3 ^ 2 * weightCount C w3 : ℕ) : ℚ) =
          ((n * (q - 1) * q ^ (k - 1) + n * (n - 1) * (q - 1) ^ 2 * q ^ (k - 2) : ℕ) : ℚ) := by
        exact_mod_cast hM2_nat
      push_cast [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 1 ≤ n)] at h
      have hqk : (q : ℚ) ^ (k - 1) = (q : ℚ) * (q : ℚ) ^ (k - 2) := by
        rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
      rw [hqk] at h
      linear_combination h
  have hd12 : ((w2 : ℚ) - (w1 : ℚ)) ≠ 0 := by
    have : (w1 : ℚ) < (w2 : ℚ) := by exact_mod_cast hw12
    linarith
  have hd13 : ((w3 : ℚ) - (w1 : ℚ)) ≠ 0 := by
    have : (w1 : ℚ) < (w3 : ℚ) := by exact_mod_cast lt_trans hw12 hw23
    linarith
  have hd23 : ((w3 : ℚ) - (w2 : ℚ)) ≠ 0 := by
    have : (w2 : ℚ) < (w3 : ℚ) := by exact_mod_cast hw23
    linarith
  refine ⟨by exact_mod_cast hwc0, ?_, ?_, ?_, hwc_other⟩
  · rw [eq_div_iff (mul_ne_zero hd12 hd13)]
    linear_combination (w2 : ℚ) * (w3 : ℚ) * hM0_q - ((w2 : ℚ) + (w3 : ℚ)) * hM1_q + hM2_q
  · rw [eq_div_iff (mul_ne_zero hd12 hd23)]
    linear_combination -(w1 : ℚ) * (w3 : ℚ) * hM0_q + ((w1 : ℚ) + (w3 : ℚ)) * hM1_q - hM2_q
  · rw [eq_div_iff (mul_ne_zero hd13 hd23)]
    linear_combination (w1 : ℚ) * (w2 : ℚ) * hM0_q - ((w1 : ℚ) + (w2 : ℚ)) * hM1_q + hM2_q


-- Even m quadratic trace fiber count (works for ALL q ≥ 2, even m ≥ 2)
theorem even_m_quad_count {F K : Type} [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K]
    [Algebra F K] {q m : ℕ} (hq : Fintype.card F = q) (hm : Module.finrank F K = m)
    (hm2 : 2 ≤ m) (heven : Even m) {α : K} (hα : IsPrimitiveRoot α (q ^ m - 1))
    {a : K} (ha : a ^ (q ^ (m / 2)) + a ≠ 0) :
    let h := m / 2
    (Finset.univ.filter (fun x : K => Algebra.trace F K (a * x ^ (1 + q ^ h)) = 0)).card +
      (q - 1) * q ^ (h - 1) = q ^ (m - 1) ∧
    ∀ c : F, c ≠ 0 →
      (Finset.univ.filter (fun x : K => Algebra.trace F K (a * x ^ (1 + q ^ h)) = c)).card =
        q ^ (m - 1) + q ^ (h - 1) := by
  classical
  intro h
  have hq2 : 2 ≤ q := q_ge_two_of_card hq
  have h2h : 2 * h = m := by obtain ⟨t, ht⟩ := heven; omega
  have hh1 : 1 ≤ h := by omega
  have hqh2 : 2 ≤ q ^ h := by
    calc 2 ≤ q := hq2
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ h := Nat.pow_le_pow_right (by omega) hh1
  have hqm_fac : (q ^ h + 1) * (q ^ h - 1) = q ^ m - 1 := by
    have hqm : q ^ m = q ^ h * q ^ h := by rw [← pow_add, show h + h = m by omega]
    have h1 : (q ^ h + 1) * (q ^ h - 1) + (q ^ h + 1) = (q ^ h + 1) * q ^ h := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ q ^ h)]
    have h2 : (q ^ h + 1) * q ^ h = q ^ m + q ^ h := by rw [hqm]; ring
    omega
  -- Subspace E = {y : K | y^(q^h) = y}
  let E : Submodule F K :=
    { carrier := { y : K | y ^ (q ^ h) = y }
      add_mem' := by
        intro u v hu hv
        change (u + v) ^ (q ^ h) = u + v
        rw [pow_card_pow_add hq h u v, hu, hv]
      zero_mem' := by
        change (0 : K) ^ (q ^ h) = 0
        exact zero_pow (by positivity)
      smul_mem' := by
        intro r y hy
        change (r • y) ^ (q ^ h) = r • y
        have hrf : (algebraMap F K r) ^ (q ^ h) = algebraMap F K r := by
          rw [← map_pow, ← hq, FiniteField.pow_card_pow]
        rw [Algebra.smul_def, mul_pow, hrf, hy] }
  -- Show Fintype.card E = q ^ h
  have hE_le : Fintype.card E ≤ q ^ h := by
    set P : Polynomial K := Polynomial.X ^ (q ^ h) - Polynomial.X
    have hP0 : P ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : Polynomial K => p.coeff (q ^ h)) h0
      simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_X, show q ^ h ≠ 1 by omega, show 1 ≠ q ^ h by omega] at hc
    have hsub : (Finset.univ : Finset E).image Subtype.val ⊆ P.roots.toFinset := by
      intro y hy
      obtain ⟨⟨y, hyE⟩, _, rfl⟩ := Finset.mem_image.mp hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
      simp [P, sub_eq_zero.mpr hyE]
    calc Fintype.card E
        = ((Finset.univ : Finset E).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ q ^ h := by
          refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
          simp [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]; omega
  -- Explicit nonzero elements y_r = α^((q^h + 1) * r) for r < q^h - 1
  have hy_mem : ∀ r : Fin (q ^ h - 1), α ^ ((q ^ h + 1) * (r : ℕ)) ∈ E := by
    intro r
    change (α ^ ((q ^ h + 1) * (r : ℕ))) ^ (q ^ h) = α ^ ((q ^ h + 1) * (r : ℕ))
    have hpow1 : (α ^ ((q ^ h + 1) * (r : ℕ))) ^ (q ^ h - 1) = 1 := by
      rw [← pow_mul, show (q ^ h + 1) * (r : ℕ) * (q ^ h - 1) = (q ^ m - 1) * (r : ℕ) by
        rw [← hqm_fac]; ring, pow_mul, hα.pow_eq_one, one_pow]
    calc (α ^ ((q ^ h + 1) * (r : ℕ))) ^ (q ^ h)
        = (α ^ ((q ^ h + 1) * (r : ℕ))) ^ (q ^ h - 1 + 1) := by rw [Nat.sub_add_cancel (by omega)]
      _ = (α ^ ((q ^ h + 1) * (r : ℕ))) ^ (q ^ h - 1) * α ^ ((q ^ h + 1) * (r : ℕ)) := pow_succ _ _
      _ = α ^ ((q ^ h + 1) * (r : ℕ)) := by rw [hpow1, one_mul]
  have hy_ne0 : ∀ r : Fin (q ^ h - 1), α ^ ((q ^ h + 1) * (r : ℕ)) ≠ 0 := fun r =>
    pow_ne_zero _ (hα.ne_zero (by have := two_lt_pow_sub_one hq2 hm2; omega))
  have hy_inj : Function.Injective (fun r : Fin (q ^ h - 1) => (⟨α ^ ((q ^ h + 1) * (r : ℕ)), hy_mem r⟩ : E)) := by
    intro r1 r2 heq
    have hval : α ^ ((q ^ h + 1) * (r1 : ℕ)) = α ^ ((q ^ h + 1) * (r2 : ℕ)) := congrArg Subtype.val heq
    have hlt1 : (q ^ h + 1) * (r1 : ℕ) < q ^ m - 1 := by
      rw [← hqm_fac]; exact Nat.mul_lt_mul_of_pos_left r1.2 (by positivity)
    have hlt2 : (q ^ h + 1) * (r2 : ℕ) < q ^ m - 1 := by
      rw [← hqm_fac]; exact Nat.mul_lt_mul_of_pos_left r2.2 (by positivity)
    have hmul := hα.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt1))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt2)) hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by positivity) hmul)
  have hE_ge : q ^ h ≤ Fintype.card E := by
    set S : Finset E := Finset.univ.image (fun r : Fin (q ^ h - 1) => (⟨α ^ ((q ^ h + 1) * (r : ℕ)), hy_mem r⟩ : E))
    have h0S : (0 : E) ∉ S := by
      intro hmem
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hmem
      exact hy_ne0 r (congrArg Subtype.val hr)
    have hcard_ins : (insert (0 : E) S).card = q ^ h := by
      rw [Finset.card_insert_of_notMem h0S, Finset.card_image_of_injective _ hy_inj,
        Finset.card_univ, Fintype.card_fin]
      omega
    calc q ^ h = (insert (0 : E) S).card := hcard_ins.symm
      _ ≤ (Finset.univ : Finset E).card := Finset.card_le_univ _
      _ = Fintype.card E := Finset.card_univ
  have hE_card : Fintype.card E = q ^ h := le_antisymm hE_le hE_ge
  have hE_dim : Module.finrank F E = h := by
    have hc := Module.card_eq_pow_finrank (K := F) (V := E)
    rw [hq, hE_card] at hc
    exact Nat.pow_right_injective (by omega : 1 < q) hc.symm
  -- Every nonzero element of E is y_r for a unique r
  have hE_nz_eq : Finset.univ.filter (fun y : E => y ≠ 0) =
      Finset.univ.image (fun r : Fin (q ^ h - 1) => (⟨α ^ ((q ^ h + 1) * (r : ℕ)), hy_mem r⟩ : E)) := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => by
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy
        exact hy_ne0 r (congrArg Subtype.val h0)⟩
    · rw [Finset.card_image_of_injective _ hy_inj, Finset.card_univ, Fintype.card_fin]
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset E)) (p := fun y => y = 0)
      have h0 : (Finset.univ.filter (fun y : E => y = 0)).card = 1 := by
        rw [show Finset.univ.filter (fun y : E => y = 0) = {0} by ext; simp, Finset.card_singleton]
      rw [Finset.card_univ, hE_card, h0] at htot
      simp only [← ne_eq] at htot; omega
  -- Linear map L : E →ₗ[F] F, y ↦ Tr(a * y) is surjective
  let L : E →ₗ[F] F :=
    { toFun := fun y => Algebra.trace F K (a * y.1)
      map_add' := fun u v => by simp [mul_add]
      map_smul' := fun r y => by
        show Algebra.trace F K (a * (r • y.1)) = r * Algebra.trace F K (a * y.1)
        rw [mul_smul_comm, map_smul, smul_eq_mul] }
  have hL_ne0 : L ≠ 0 := by
    intro h0
    set s : K := a ^ (q ^ h) + a
    have hs0 : s ≠ 0 := ha
    set P : Polynomial K := ∑ i ∈ Finset.range h, Polynomial.C (s ^ (q ^ i)) * Polynomial.X ^ (q ^ i)
    have hP0 : P ≠ 0 := by
      intro hP
      have hc := congrArg (fun p : Polynomial K => p.coeff (q ^ (h - 1))) hP
      rw [Polynomial.coeff_zero] at hc
      have hcoeff : P.coeff (q ^ (h - 1)) = s ^ (q ^ (h - 1)) := by
        change (Polynomial.lcoeff K (q ^ (h - 1))) (∑ i ∈ Finset.range h, Polynomial.C (s ^ (q ^ i)) * Polynomial.X ^ (q ^ i)) = _
        rw [map_sum]
        have hterm : ∀ i ∈ Finset.range h,
            (Polynomial.lcoeff K (q ^ (h - 1))) (Polynomial.C (s ^ (q ^ i)) * Polynomial.X ^ (q ^ i)) =
              if i = h - 1 then s ^ (q ^ (h - 1)) else 0 := by
          intro i hi
          change (Polynomial.C (s ^ (q ^ i)) * Polynomial.X ^ (q ^ i)).coeff (q ^ (h - 1)) = _
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          split_ifs with h1 h2 h2
          · subst h2; ring
          · exact absurd (Nat.pow_right_injective (by omega : 1 < q) h1).symm h2
          · subst h2; exact absurd rfl h1
          · ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        simp [Finset.mem_range.mpr (by omega : h - 1 < h)]
      rw [hcoeff] at hc
      exact pow_ne_zero _ hs0 hc
    have hP_deg : P.natDegree ≤ q ^ (h - 1) := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_)
      have hi' := Finset.mem_range.mp hi
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      rw [Polynomial.natDegree_X_pow]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hsub : (Finset.univ : Finset E).image Subtype.val ⊆ P.roots.toFinset := by
      intro y hy
      obtain ⟨⟨y, hyE⟩, _, rfl⟩ := Finset.mem_image.mp hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
      have hLy0 : Algebra.trace F K (a * y) = 0 := congrArg (fun f : E →ₗ[F] F => f ⟨y, hyE⟩) h0
      have halg0 : algebraMap F K (Algebra.trace F K (a * y)) = 0 := by rw [hLy0, map_zero]
      rw [FiniteField.algebraMap_trace_eq_sum_pow, hm, Nat.card_eq_fintype_card, hq] at halg0
      have heval : P.eval y = ∑ i ∈ Finset.range m, (a * y) ^ (q ^ i) := by
        change (Polynomial.evalRingHom y) (∑ i ∈ Finset.range h, Polynomial.C (s ^ (q ^ i)) * Polynomial.X ^ (q ^ i)) = _
        rw [map_sum]
        rw [show m = h + h by omega, Finset.sum_range_add, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        change (Polynomial.C (s ^ (q ^ i)) * Polynomial.X ^ (q ^ i)).eval y = _
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        have hyf : y ^ (q ^ h) = y := hyE
        have hstep : (a * y) ^ (q ^ (h + i)) = (a ^ (q ^ h) * y) ^ (q ^ i) := by
          rw [pow_add q h i, pow_mul, mul_pow, hyf]
        rw [hstep, ← pow_card_pow_add hq i, ← add_mul, mul_pow, add_comm a]
      rw [heval]; exact halg0
    have hcard_le : q ^ h ≤ q ^ (h - 1) := by
      calc q ^ h = Fintype.card E := hE_card.symm
        _ = ((Finset.univ : Finset E).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ ≤ q ^ (h - 1) := hP_deg
    have hlt : q ^ (h - 1) < q ^ h := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hL_surj : Function.Surjective L := by
    have hex : ∃ y : E, L y ≠ 0 := by
      by_contra hall; push Not at hall; exact hL_ne0 (LinearMap.ext hall)
    obtain ⟨y0, hy0⟩ := hex
    intro c
    refine ⟨(c * (L y0)⁻¹) • y0, ?_⟩
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hy0, mul_one]
  have hL_fiber : ∀ c : F, (Finset.univ.filter (fun y : E => L y = c)).card = q ^ (h - 1) := by
    intro c
    have hker_dim : Module.finrank F (LinearMap.ker L) = h - 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker L
      rw [LinearMap.range_eq_top.mpr hL_surj, finrank_top, Module.finrank_self, hE_dim] at hrn
      omega
    have hker_card : Fintype.card (LinearMap.ker L) = q ^ (h - 1) := by
      have hc := Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker L)
      rw [hq, hker_dim] at hc; exact hc
    obtain ⟨y0, hy0⟩ := hL_surj c
    have hbij : (Finset.univ.filter (fun y : E => L y = c)).card = Fintype.card (LinearMap.ker L) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun y hy => ⟨y - y0, by
          rw [LinearMap.mem_ker, map_sub, (Finset.mem_filter.mp hy).2, hy0, sub_self]⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun u _ v _ heq => sub_left_injective (congrArg Subtype.val heq))
        (fun ⟨z, hz⟩ _ => ⟨z + y0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [map_add, LinearMap.mem_ker.mp hz, zero_add, hy0]⟩, by simp⟩)
    rw [hbij, hker_card]
  -- Norm map x ↦ x^(1 + q^h) maps K \ {0} to E \ {0} with every fiber of size q^h + 1
  have hnorm_mem : ∀ x : K, x ^ (1 + q ^ h) ∈ E := by
    intro x
    change (x ^ (1 + q ^ h)) ^ (q ^ h) = x ^ (1 + q ^ h)
    rw [pow_add, pow_one, mul_pow, ← pow_mul, ← pow_add q h h, show h + h = m by omega,
      ← card_K_eq hq hm, FiniteField.pow_card, mul_comm]
  have hnorm_fiber : ∀ y : E, y ≠ 0 →
      (Finset.univ.filter (fun x : K => x ≠ 0 ∧ x ^ (1 + q ^ h) = y.1)).card = q ^ h + 1 := by
    intro y hy0
    have hy_in : y ∈ Finset.univ.filter (fun z : E => z ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0⟩
    rw [hE_nz_eq] at hy_in
    obtain ⟨r, _, hr_eq⟩ := Finset.mem_image.mp hy_in
    have hy_val : y.1 = α ^ ((q ^ h + 1) * (r : ℕ)) := congrArg Subtype.val hr_eq.symm
    set e := primRootEquiv hq hm hm2 hα
    have hbij : (Finset.univ.filter (fun x : K => x ≠ 0 ∧ x ^ (1 + q ^ h) = y.1)).card =
        (Finset.univ : Finset (Fin (q ^ h + 1))).card := by
      refine Finset.card_bij
        (fun x hx => ⟨((e.symm ⟨x, (Finset.mem_filter.mp hx).2.1⟩ : Fin (q ^ m - 1)) : ℕ) / (q ^ h - 1), ?_⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · have hj : ((e.symm ⟨x, (Finset.mem_filter.mp hx).2.1⟩ : Fin (q ^ m - 1)) : ℕ) < (q ^ h + 1) * (q ^ h - 1) :=
          hqm_fac.symm ▸ (e.symm ⟨x, (Finset.mem_filter.mp hx).2.1⟩).2
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      · intro x1 hx1 x2 hx2 hdiv
        have h1 := (Finset.mem_filter.mp hx1).2
        have h2 := (Finset.mem_filter.mp hx2).2
        set j1 := e.symm ⟨x1, h1.1⟩
        set j2 := e.symm ⟨x2, h2.1⟩
        have hx1_eq : α ^ (j1 : ℕ) = x1 := congrArg Subtype.val (e.apply_symm_apply _)
        have hx2_eq : α ^ (j2 : ℕ) = x2 := congrArg Subtype.val (e.apply_symm_apply _)
        have hmod_eq : ∀ (j : Fin (q ^ m - 1)), (α ^ (j : ℕ)) ^ (1 + q ^ h) = α ^ ((q ^ h + 1) * (r : ℕ)) →
            (j : ℕ) % (q ^ h - 1) = (r : ℕ) := by
          intro j hj_pow
          rw [← pow_mul, mul_comm (j : ℕ), add_comm 1 (q ^ h)] at hj_pow
          have h1' : α ^ ((q ^ h + 1) * ((j : ℕ) % (q ^ h - 1))) = α ^ ((q ^ h + 1) * (r : ℕ)) := by
            have hdivmod : (q ^ h + 1) * (j : ℕ) =
                (q ^ m - 1) * ((j : ℕ) / (q ^ h - 1)) + (q ^ h + 1) * ((j : ℕ) % (q ^ h - 1)) := by
              have hdm := Nat.div_add_mod (j : ℕ) (q ^ h - 1)
              calc (q ^ h + 1) * (j : ℕ)
                  = (q ^ h + 1) * ((q ^ h - 1) * ((j : ℕ) / (q ^ h - 1)) + (j : ℕ) % (q ^ h - 1)) := by rw [hdm]
                _ = (q ^ h + 1) * (q ^ h - 1) * ((j : ℕ) / (q ^ h - 1)) + (q ^ h + 1) * ((j : ℕ) % (q ^ h - 1)) := by ring
                _ = (q ^ m - 1) * ((j : ℕ) / (q ^ h - 1)) + (q ^ h + 1) * ((j : ℕ) % (q ^ h - 1)) := by rw [hqm_fac]
            rw [hdivmod, pow_add, pow_mul, hα.pow_eq_one, one_pow, one_mul] at hj_pow
            exact hj_pow
          have hlt_l : (q ^ h + 1) * ((j : ℕ) % (q ^ h - 1)) < q ^ m - 1 :=
            calc (q ^ h + 1) * ((j : ℕ) % (q ^ h - 1))
                < (q ^ h + 1) * (q ^ h - 1) := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (by omega)) (by positivity)
              _ = q ^ m - 1 := hqm_fac
          have hlt_r : (q ^ h + 1) * (r : ℕ) < q ^ m - 1 :=
            calc (q ^ h + 1) * (r : ℕ)
                < (q ^ h + 1) * (q ^ h - 1) := Nat.mul_lt_mul_of_pos_left r.2 (by positivity)
              _ = q ^ m - 1 := hqm_fac
          have hmul := hα.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt_l))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt_r)) h1'
          exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
        have hm1 := hmod_eq j1 (by rw [hx1_eq, h1.2, hy_val])
        have hm2' := hmod_eq j2 (by rw [hx2_eq, h2.2, hy_val])
        have hq_eq : (j1 : ℕ) / (q ^ h - 1) = (j2 : ℕ) / (q ^ h - 1) := congrArg Fin.val hdiv
        have hj_eq : (j1 : ℕ) = (j2 : ℕ) := by
          rw [← Nat.div_add_mod (j1 : ℕ) (q ^ h - 1), ← Nat.div_add_mod (j2 : ℕ) (q ^ h - 1), hq_eq, hm1, hm2']
        rw [← hx1_eq, ← hx2_eq, hj_eq]
      · intro t _
        set j_nat := (t : ℕ) * (q ^ h - 1) + (r : ℕ)
        have hj_lt : j_nat < q ^ m - 1 := by
          have h1 : (t : ℕ) + 1 ≤ q ^ h + 1 := t.2
          have h2 : (t : ℕ) * (q ^ h - 1) + (q ^ h - 1) ≤ (q ^ h + 1) * (q ^ h - 1) := by
            rw [← add_one_mul]; exact Nat.mul_le_mul_right _ h1
          have hr_lt : (r : ℕ) < q ^ h - 1 := r.2
          omega
        set x := α ^ j_nat
        have hx0 : x ≠ 0 := pow_ne_zero _ (hα.ne_zero (by have := two_lt_pow_sub_one hq2 hm2; omega))
        have hx_pow : x ^ (1 + q ^ h) = y.1 := by
          rw [hy_val]
          change (α ^ j_nat) ^ (1 + q ^ h) = α ^ ((q ^ h + 1) * (r : ℕ))
          rw [← pow_mul, show j_nat * (1 + q ^ h) = (q ^ m - 1) * (t : ℕ) + (q ^ h + 1) * (r : ℕ) by
            simp only [j_nat]; rw [← hqm_fac]; ring, pow_add, pow_mul, hα.pow_eq_one, one_pow, one_mul]
        refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0, hx_pow⟩, ?_⟩
        apply Fin.ext
        have he_eq : (e.symm ⟨x, hx0⟩ : Fin (q ^ m - 1)) = ⟨j_nat, hj_lt⟩ := by
          apply e.injective
          rw [e.apply_symm_apply]
          rfl
        rw [he_eq]
        change ((t : ℕ) * (q ^ h - 1) + (r : ℕ)) / (q ^ h - 1) = (t : ℕ)
        rw [mul_comm (t : ℕ), Nat.mul_add_div (by omega : 0 < q ^ h - 1), Nat.div_eq_of_lt r.2, add_zero]
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  -- Count nonzero solutions by summing fibers over E \ {0}
  have hnz_count : ∀ c : F,
      (Finset.univ.filter (fun x : K => x ≠ 0 ∧ Algebra.trace F K (a * x ^ (1 + q ^ h)) = c)).card =
        (q ^ h + 1) * (Finset.univ.filter (fun y : E => y ≠ 0 ∧ L y = c)).card := by
    intro c
    set S_E := Finset.univ.filter (fun y : E => y ≠ 0 ∧ L y = c)
    have hbi : Finset.univ.filter (fun x : K => x ≠ 0 ∧ Algebra.trace F K (a * x ^ (1 + q ^ h)) = c) =
        S_E.biUnion (fun y => Finset.univ.filter (fun x : K => x ≠ 0 ∧ x ^ (1 + q ^ h) = y.1)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S_E]
      constructor
      · rintro ⟨hx0, htr⟩
        refine ⟨⟨x ^ (1 + q ^ h), hnorm_mem x⟩, ⟨?_, htr⟩, hx0, rfl⟩
        intro h0; exact pow_ne_zero _ hx0 (congrArg Subtype.val h0)
      · rintro ⟨y, ⟨_, hLy⟩, hx0, hxy⟩
        exact ⟨hx0, by rw [hxy]; exact hLy⟩
    rw [hbi, Finset.card_biUnion]
    · have hterm : ∀ y ∈ S_E, (Finset.univ.filter (fun x : K => x ≠ 0 ∧ x ^ (1 + q ^ h) = y.1)).card = q ^ h + 1 :=
        fun y hy => hnorm_fiber y (Finset.mem_filter.mp hy).2.1
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro y1 _ y2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne (Subtype.ext ((Finset.mem_filter.mp hx1).2.2.symm.trans (Finset.mem_filter.mp hx2).2.2))
  -- Assemble c = 0 and c ≠ 0
  have hpow_mul : q ^ h * q ^ (h - 1) = q ^ (m - 1) := by
    rw [← pow_add]; congr 1; omega
  constructor
  · have hsplit : Finset.univ.filter (fun x : K => Algebra.trace F K (a * x ^ (1 + q ^ h)) = 0) =
        insert (0 : K) (Finset.univ.filter (fun x : K => x ≠ 0 ∧ Algebra.trace F K (a * x ^ (1 + q ^ h)) = 0)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hx : x = 0
      · subst hx; simp [zero_pow (by positivity)]
      · simp [hx]
    rw [hsplit, Finset.card_insert_of_notMem (by simp), hnz_count 0]
    have hE0 : (Finset.univ.filter (fun y : E => y ≠ 0 ∧ L y = 0)).card + 1 = q ^ (h - 1) := by
      have hsp : Finset.univ.filter (fun y : E => L y = 0) =
          insert (0 : E) (Finset.univ.filter (fun y : E => y ≠ 0 ∧ L y = 0)) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hy : y = 0
        · subst hy; simp
        · simp [hy]
      have hcard := hL_fiber 0
      rw [hsp, Finset.card_insert_of_notMem (by simp)] at hcard
      omega
    have hmul_id : (q ^ h + 1) * (Finset.univ.filter (fun y : E => y ≠ 0 ∧ L y = 0)).card + (q ^ h + 1) =
        (q ^ h + 1) * q ^ (h - 1) := by
      rw [← mul_add_one, hE0]
    have hmul_rhs : (q ^ h + 1) * q ^ (h - 1) = q ^ (m - 1) + q ^ (h - 1) := by
      rw [add_mul, one_mul, hpow_mul]
    have hqh_eq : q ^ h = q * q ^ (h - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hh1, pow_succ']
    have hq1_eq : (q - 1) * q ^ (h - 1) + q ^ (h - 1) = q ^ h := by
      rw [hqh_eq, ← add_one_mul, Nat.sub_add_cancel (by omega)]
    omega
  · intro c hc0
    have heq : Finset.univ.filter (fun x : K => Algebra.trace F K (a * x ^ (1 + q ^ h)) = c) =
        Finset.univ.filter (fun x : K => x ≠ 0 ∧ Algebra.trace F K (a * x ^ (1 + q ^ h)) = c) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro htr; refine ⟨?_, htr⟩
        intro hx; subst hx; simp [zero_pow (by positivity)] at htr; exact hc0 htr.symm
      · exact And.right
    have hE_eq : Finset.univ.filter (fun y : E => y ≠ 0 ∧ L y = c) =
        Finset.univ.filter (fun y : E => L y = c) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact And.right
      · intro hLy; refine ⟨?_, hLy⟩
        intro hy; subst hy; simp at hLy; exact hc0 hLy.symm
    rw [heq, hnz_count c, hE_eq, hL_fiber c, add_mul, one_mul, hpow_mul]

-- Odd m, q = 2 weight spectrum (elementary Z-sum square)
theorem odd_m_q2_wt_spec {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] {m : ℕ} (hq : Fintype.card F = 2) (hm : Module.finrank F K = m)
    (hm3 : 3 ≤ m) (hodd : Odd m) {α : K} (hα : IsPrimitiveRoot α (2 ^ m - 1)) :
    ∀ c ∈ tildeBchCode F α (2 ^ m - 1) (delta2 2 m), c ≠ 0 →
      hammingWt c = 2 ^ (m - 1) - 2 ^ ((m - 1) / 2) ∨
      hammingWt c = 2 ^ (m - 1) ∨
      hammingWt c = 2 ^ (m - 1) + 2 ^ ((m - 1) / 2) := by
  classical
  have hd2_pos : 1 ≤ delta2 2 m := by
    unfold delta2
    have h1 : 2 ^ ((m - 1) / 2) * 2 ≤ 2 ^ (m - 1) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ≤ 2 ^ ((m - 1) / 2) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ ((m - 1) / 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  intro c hc hc0
  rw [← (tildeBchCode_delta2_eq_trace hq hm (by omega) hα hd2_pos).1] at hc
  obtain ⟨⟨a, b⟩, rfl⟩ := hc
  set h := (m - 1) / 2 + 1
  have h2h : 2 * h = m + 1 := by obtain ⟨t, ht⟩ := hodd; omega
  set f : K → F := fun x => Algebra.trace F K (a * x ^ (1 + 2 ^ h) + b * x)
  have hf0 : f 0 = 0 := by simp [f, zero_pow (Nat.succ_ne_zero _)]
  -- Express hammingWt in terms of |{x : K | f x ≠ 0}|
  set e := primRootEquiv hq hm (by omega) hα
  have hwt_eq : hammingWt (traceMap2 F K α 2 m (a, b)) =
      (Finset.univ.filter (fun x : K => f x ≠ 0)).card := by
    unfold hammingWt
    refine Finset.card_bij (fun j _ => (e j).1) ?_ ?_ ?_
    · intro j hj
      have hne := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    · intro j1 _ j2 _ heq
      exact e.injective (Subtype.ext heq)
    · intro x hx
      have hfx := (Finset.mem_filter.mp hx).2
      have hx0 : x ≠ 0 := fun h0 => hfx (h0 ▸ hf0)
      refine ⟨e.symm ⟨x, hx0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hval : α ^ ((e.symm ⟨x, hx0⟩ : Fin (2 ^ m - 1)) : ℕ) = x :=
          congrArg Subtype.val (e.apply_symm_apply _)
        simpa [traceMap2, f, h, hval] using hfx
      · exact congrArg Subtype.val (e.apply_symm_apply _)
  rw [hwt_eq]
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      intro hb0; subst ha; subst hb0
      exact hc0 (by ext j; simp [traceMap2])
    have hf_eq : ∀ x : K, f x = Algebra.trace F K (b * x) := fun x => by simp [f, ha]
    have hz := card_trace_eq hq hm (by omega) hb 0
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K)) (p := fun x => f x = 0)
    rw [Finset.card_univ, card_K_eq hq hm] at htot
    have hz' : (Finset.univ.filter (fun x : K => f x = 0)).card = 2 ^ (m - 1) := by
      simp_rw [hf_eq]; exact hz
    rw [hz'] at htot
    simp only [← ne_eq] at htot
    have h2m : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
      have h1 : 2 ^ m = 2 ^ (m - 1 + 1) := by congr 1; omega
      rw [h1, pow_succ]; ring
    exact Or.inr (Or.inl (by omega))
  · -- a ≠ 0: use S = ∑_{x : K} chi (f x) in ℤ
    let chi : F → ℤ := fun u => if u = 0 then 1 else -1
    have hchi_add : ∀ u v : F, chi (u + v) = chi u * chi v := by
      intro u v
      by_cases hu : u = 0
      · subst hu; simp [chi]
      · have hu1 := eq_one_of_card_two_ne_zero hq hu
        by_cases hv : v = 0
        · subst hv; simp [chi]
        · have hv1 := eq_one_of_card_two_ne_zero hq hv
          subst hu1; subst hv1
          have h11 : (1 : F) + 1 = 0 := by
            rw [← two_mul, show (2 : F) = ((2 : ℕ) : F) by norm_num, ← hq,
              FiniteField.cast_card_eq_zero F, zero_mul]
          simp [chi, h11]
    have hchi_sum_tr : ∀ w : K, ∑ x : K, chi (Algebra.trace F K (w * x)) = if w = 0 then (2 ^ m : ℤ) else 0 := by
      intro w
      split_ifs with hw
      · subst hw; simp [chi, card_K_eq hq hm]
      · have hz := card_trace_eq hq hm (by omega) hw 0
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K))
          (p := fun x => Algebra.trace F K (w * x) = 0)
        rw [Finset.card_univ, card_K_eq hq hm, hz] at htot
        have h2m : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
          have h1 : 2 ^ m = 2 ^ (m - 1 + 1) := by congr 1; omega
          rw [h1, pow_succ]; ring
        have hnz : (Finset.univ.filter (fun x : K => ¬ Algebra.trace F K (w * x) = 0)).card = 2 ^ (m - 1) := by omega
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
          (p := fun x : K => Algebra.trace F K (w * x) = 0)]
        have hs0 : ∑ x ∈ Finset.univ.filter (fun x : K => Algebra.trace F K (w * x) = 0),
            chi (Algebra.trace F K (w * x)) = (2 ^ (m - 1) : ℤ) := by
          have : ∀ x ∈ Finset.univ.filter (fun x : K => Algebra.trace F K (w * x) = 0),
              chi (Algebra.trace F K (w * x)) = 1 := fun x hx => by simp [chi, (Finset.mem_filter.mp hx).2]
          rw [Finset.sum_congr rfl this, Finset.sum_const, hz]; simp
        have hs1 : ∑ x ∈ Finset.univ.filter (fun x : K => ¬ Algebra.trace F K (w * x) = 0),
            chi (Algebra.trace F K (w * x)) = -(2 ^ (m - 1) : ℤ) := by
          have : ∀ x ∈ Finset.univ.filter (fun x : K => ¬ Algebra.trace F K (w * x) = 0),
              chi (Algebra.trace F K (w * x)) = -1 := fun x hx => by simp [chi, (Finset.mem_filter.mp hx).2]
          rw [Finset.sum_congr rfl this, Finset.sum_const, hnz]; simp
        rw [hs0, hs1, add_neg_cancel]
    set S : ℤ := ∑ x : K, chi (f x)
    set W : ℕ := (Finset.univ.filter (fun x : K => f x ≠ 0)).card
    have hS_W : S + 2 * (W : ℤ) = (2 ^ m : ℤ) := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K)) (p := fun x => f x = 0)
      rw [Finset.card_univ, card_K_eq hq hm] at htot
      have hS_split : S = ((Finset.univ.filter (fun x : K => f x = 0)).card : ℤ) - (W : ℤ) := by
        simp only [S]
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun x => f x = 0)]
        have hs0 : ∑ x ∈ Finset.univ.filter (fun x : K => f x = 0), chi (f x) =
            ((Finset.univ.filter (fun x : K => f x = 0)).card : ℤ) := by
          have : ∀ x ∈ Finset.univ.filter (fun x : K => f x = 0), chi (f x) = 1 :=
            fun x hx => by simp [chi, (Finset.mem_filter.mp hx).2]
          rw [Finset.sum_congr rfl this, Finset.sum_const]; simp
        have hs1 : ∑ x ∈ Finset.univ.filter (fun x : K => ¬ f x = 0), chi (f x) = -(W : ℤ) := by
          have : ∀ x ∈ Finset.univ.filter (fun x : K => ¬ f x = 0), chi (f x) = -1 :=
            fun x hx => by simp [chi, (Finset.mem_filter.mp hx).2]
          rw [Finset.sum_congr rfl this, Finset.sum_const]; simp [W]
        rw [hs0, hs1]; ring
      have htot_z : ((Finset.univ.filter (fun x : K => f x = 0)).card : ℤ) + (W : ℤ) = (2 ^ m : ℤ) := by
        exact_mod_cast htot
      linarith
    -- Compute S^2
    have h2F : ∀ u : F, u + u = 0 := fun u => by
      have h2 : (2 : F) = 0 := by
        rw [show (2 : F) = ((2 : ℕ) : F) by norm_num, ← hq]; exact FiniteField.cast_card_eq_zero F
      rw [← two_mul, h2, zero_mul]
    have hS_sq : S ^ 2 = (2 ^ m : ℤ) * (1 + chi (f (a / a ^ (2 ^ h)))) := by
      have hstep1 : S ^ 2 = ∑ x : K, ∑ y : K, chi (f (x + y) + f x) := by
        rw [sq, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl; intro x _
        have hbij : ∑ y : K, chi (f x) * chi (f y) = ∑ y : K, chi (f x) * chi (f (x + y)) := by
          refine Fintype.sum_equiv (Equiv.addLeft x).symm _ _ (fun y => by simp)
        rw [hbij]
        apply Finset.sum_congr rfl; intro y _
        rw [← hchi_add, add_comm (f x)]
      have hbil : ∀ x y : K, f (x + y) + f x =
          f y + Algebra.trace F K ((a ^ (2 ^ h) * y ^ 2 + a * y) * x ^ (2 ^ h)) := by
        intro x y
        have hb := trace_bilin_delta2 hq hm (by omega) a x y
        dsimp only at hb
        have hpow : y ^ (2 ^ (2 * h)) = y ^ 2 := by
          rw [h2h, pow_succ, pow_mul, ← card_K_eq hq hm, FiniteField.pow_card]
        rw [hpow] at hb
        have hlin : Algebra.trace F K (b * (x + y)) = Algebra.trace F K (b * x) + Algebra.trace F K (b * y) := by
          rw [mul_add, map_add]
        have hfx : f (x + y) - f x - f y = Algebra.trace F K (x ^ (2 ^ h) * (a ^ (2 ^ h) * y ^ 2 + a * y)) := by
          simp only [f, map_add, hlin]
          linear_combination hb
        have hnegF : ∀ u : F, -u = u := fun u => (eq_neg_of_add_eq_zero_left (h2F u)).symm
        rw [sub_eq_add_neg, sub_eq_add_neg, hnegF, hnegF] at hfx
        have h2fy := h2F (f y)
        rw [mul_comm (a ^ (2 ^ h) * y ^ 2 + a * y)]
        linear_combination hfx - h2fy
      have hsurj_frob : Function.Bijective (fun x : K => x ^ (2 ^ h)) := by
        have hinj : Function.Injective (fun x : K => x ^ (2 ^ h)) := by
          intro x1 x2 heq
          have hsub0 : (x1 - x2) ^ (2 ^ h) = 0 := by
            rw [pow_card_pow_sub hq h x1 x2]; exact sub_eq_zero.mpr heq
          exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub0)
        exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
      rw [hstep1, Finset.sum_comm]
      have hinner : ∀ y : K, ∑ x : K, chi (f (x + y) + f x) =
          chi (f y) * if a ^ (2 ^ h) * y ^ 2 + a * y = 0 then (2 ^ m : ℤ) else 0 := by
        intro y
        simp_rw [hbil, hchi_add, ← Finset.mul_sum]
        congr 1
        have hreidx : ∑ x : K, chi (Algebra.trace F K ((a ^ (2 ^ h) * y ^ 2 + a * y) * x ^ (2 ^ h))) =
            ∑ z : K, chi (Algebra.trace F K ((a ^ (2 ^ h) * y ^ 2 + a * y) * z)) :=
          Fintype.sum_bijective (fun x : K => x ^ (2 ^ h)) hsurj_frob _ _ (fun _ => rfl)
        rw [hreidx, hchi_sum_tr]
      simp_rw [hinner]
      set y0 : K := a / a ^ (2 ^ h)
      have hy0_ne : y0 ≠ 0 := div_ne_zero ha (pow_ne_zero _ ha)
      have hroots : ∀ y : K, a ^ (2 ^ h) * y ^ 2 + a * y = 0 ↔ y = 0 ∨ y = y0 := by
        intro y
        have hfac : a ^ (2 ^ h) * y ^ 2 + a * y = y * (a ^ (2 ^ h) * y + a) := by ring
        rw [hfac, mul_eq_zero]
        constructor
        · rintro (rfl | h1)
          · exact Or.inl rfl
          · right
            have hnegK := fun z : K => (eq_neg_of_add_eq_zero_left (char2_add_self hq z)).symm
            have h2 := eq_neg_of_add_eq_zero_left h1
            rw [hnegK] at h2
            exact eq_div_of_mul_eq (pow_ne_zero _ ha) (by linear_combination h2)
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · right
            have hmul : a ^ (2 ^ h) * y0 = a := mul_div_cancel₀ a (pow_ne_zero _ ha)
            rw [hmul]; exact char2_add_self hq a
      rw [Finset.sum_eq_add 0 y0 hy0_ne.symm]
      · simp only [hf0, hroots, true_or, or_true, ite_true]
        simp only [chi, ite_true, one_mul, y0]
        ring
      · intro y _ hy_ne
        have hnot : a ^ (2 ^ h) * y ^ 2 + a * y ≠ 0 := by
          rw [ne_eq, hroots]; push Not; exact hy_ne
        simp [hnot]
      · intro hnot; exact absurd (Finset.mem_univ 0) hnot
      · intro hnot; exact absurd (Finset.mem_univ y0) hnot
    -- Conclude S ∈ {0, ±2^((m+1)/2)}
    have hchi_cases : chi (f (a / a ^ (2 ^ h))) = 1 ∨ chi (f (a / a ^ (2 ^ h))) = -1 := by
      dsimp only [chi]; split_ifs <;> simp
    have h2m_z : (2 ^ m : ℤ) = 2 * (2 ^ (m - 1) : ℤ) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ']
    rcases hchi_cases with h1 | hm1
    · rw [h1] at hS_sq
      have hsq_eq : S ^ 2 = ((2 ^ ((m + 1) / 2) : ℤ)) ^ 2 := by
        rw [hS_sq, ← pow_mul, show (m + 1) / 2 * 2 = m + 1 by obtain ⟨t, ht⟩ := hodd; omega,
          pow_succ]; ring
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hS_pos | hS_neg
      · left
        have hhalf : (2 ^ ((m + 1) / 2) : ℤ) = 2 * (2 ^ ((m - 1) / 2) : ℤ) := by
          rw [show (m + 1) / 2 = (m - 1) / 2 + 1 by obtain ⟨t, ht⟩ := hodd; omega, pow_succ']
        have hW : (W : ℤ) = (2 ^ (m - 1) : ℤ) - (2 ^ ((m - 1) / 2) : ℤ) := by linarith
        have hle : 2 ^ ((m - 1) / 2) ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hW_nat : (W : ℤ) = ((2 ^ (m - 1) - 2 ^ ((m - 1) / 2) : ℕ) : ℤ) := by
          rw [Nat.cast_sub hle]; exact_mod_cast hW
        exact_mod_cast hW_nat
      · right; right
        have hhalf : (2 ^ ((m + 1) / 2) : ℤ) = 2 * (2 ^ ((m - 1) / 2) : ℤ) := by
          rw [show (m + 1) / 2 = (m - 1) / 2 + 1 by obtain ⟨t, ht⟩ := hodd; omega, pow_succ']
        have hW : (W : ℤ) = (2 ^ (m - 1) : ℤ) + (2 ^ ((m - 1) / 2) : ℤ) := by linarith
        exact_mod_cast hW
    · rw [hm1] at hS_sq
      have hS0 : S = 0 := by
        have : S ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp this
      right; left
      have hW : (W : ℤ) = (2 ^ (m - 1) : ℤ) := by linarith
      exact_mod_cast hW

-- 4-line prime descent lemma for odd m, odd prime q!
theorem prime_mul_sq_add_sq_eq_pow_even {q : ℕ} (hq : Nat.Prime q) (k : ℕ) :
    ∀ t d : ℤ, (q : ℤ) * t ^ 2 + d ^ 2 = (q : ℤ) ^ (2 * k) →
      t = 0 ∧ d ^ 2 = (q : ℤ) ^ (2 * k) := by
  have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hq2 : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq.two_le
  have hq0 : (q : ℤ) ≠ 0 := by linarith
  induction k with
  | zero =>
    intro t d h
    simp only [mul_zero, pow_zero] at h
    have ht0 : t = 0 := by nlinarith [sq_nonneg t, sq_nonneg d]
    subst ht0
    exact ⟨rfl, by rw [mul_zero, pow_zero]; linear_combination h⟩
  | succ k ih =>
    intro t d h
    have hdvd_d2 : (q : ℤ) ∣ d ^ 2 := by
      refine ⟨(q : ℤ) ^ (2 * k + 1) - t ^ 2, ?_⟩
      have hpow : (q : ℤ) ^ (2 * (k + 1)) = (q : ℤ) * (q : ℤ) ^ (2 * k + 1) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ']
      linear_combination h + hpow
    have hdvd_d : (q : ℤ) ∣ d := hqp.dvd_of_dvd_pow hdvd_d2
    obtain ⟨d', rfl⟩ := hdvd_d
    have h1 : t ^ 2 + (q : ℤ) * d' ^ 2 = (q : ℤ) ^ (2 * k + 1) := by
      have hpow : (q : ℤ) ^ (2 * (k + 1)) = (q : ℤ) * (q : ℤ) ^ (2 * k + 1) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ']
      have hmul : (q : ℤ) * (t ^ 2 + (q : ℤ) * d' ^ 2) = (q : ℤ) * (q : ℤ) ^ (2 * k + 1) := by
        linear_combination h + hpow
      exact mul_left_cancel₀ hq0 hmul
    have hdvd_t2 : (q : ℤ) ∣ t ^ 2 := by
      refine ⟨(q : ℤ) ^ (2 * k) - d' ^ 2, ?_⟩
      have hpow : (q : ℤ) ^ (2 * k + 1) = (q : ℤ) * (q : ℤ) ^ (2 * k) := by rw [pow_succ']
      linear_combination h1 + hpow
    have hdvd_t : (q : ℤ) ∣ t := hqp.dvd_of_dvd_pow hdvd_t2
    obtain ⟨t', rfl⟩ := hdvd_t
    have h2 : (q : ℤ) * t' ^ 2 + d' ^ 2 = (q : ℤ) ^ (2 * k) := by
      have hpow : (q : ℤ) ^ (2 * k + 1) = (q : ℤ) * (q : ℤ) ^ (2 * k) := by rw [pow_succ']
      have hmul : (q : ℤ) * ((q : ℤ) * t' ^ 2 + d' ^ 2) = (q : ℤ) * (q : ℤ) ^ (2 * k) := by
        linear_combination h1 + hpow
      exact mul_left_cancel₀ hq0 hmul
    obtain ⟨ht'0, hd'2⟩ := ih t' d' h2
    refine ⟨by rw [ht'0, mul_zero], ?_⟩
    calc ((q : ℤ) * d') ^ 2 = (q : ℤ) ^ 2 * d' ^ 2 := by ring
      _ = (q : ℤ) ^ 2 * (q : ℤ) ^ (2 * k) := by rw [hd'2]
      _ = (q : ℤ) ^ (2 * (k + 1)) := by rw [← pow_add]; congr 1; omega

-- Odd m, odd prime q: bijectivity of L_a and exact quadratic fiber sizes N(c)!
theorem odd_m_odd_prime_quad_count {F K : Type} [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K]
    [Algebra F K] {q m : ℕ} (hq : Fintype.card F = q) (hq_prime : Nat.Prime q) (hq_odd : Odd q)
    (hm : Module.finrank F K = m) (hm3 : 3 ≤ m) (hodd : Odd m)
    {α : K} (hα : IsPrimitiveRoot α (q ^ m - 1)) {a : K} (ha : a ≠ 0) :
    let h := (m - 1) / 2 + 1
    Function.Bijective (fun y : K => a ^ (q ^ h) * y ^ q + a * y) ∧
    (Finset.univ.filter (fun x : K => Algebra.trace F K (a * x ^ (1 + q ^ h)) = 0)).card = q ^ (m - 1) ∧
    (∀ c : F, c ≠ 0 →
      (Finset.univ.filter (fun x : K => Algebra.trace F K (a * x ^ (1 + q ^ h)) = c)).card + q ^ ((m - 1) / 2) =
        q ^ (m - 1) ∨
      (Finset.univ.filter (fun x : K => Algebra.trace F K (a * x ^ (1 + q ^ h)) = c)).card =
        q ^ (m - 1) + q ^ ((m - 1) / 2)) ∧
    (∃ c : F, c ≠ 0 ∧
      (Finset.univ.filter (fun x : K => Algebra.trace F K (a * x ^ (1 + q ^ h)) = c)).card =
        q ^ (m - 1) + q ^ ((m - 1) / 2)) := by
  classical
  intro h
  have hq2 : 2 ≤ q := hq_prime.two_le
  have hq3 : 3 ≤ q := by obtain ⟨r, hr⟩ := hq_odd; omega
  have h2h : 2 * h = m + 1 := by obtain ⟨t, ht⟩ := hodd; omega
  have h2F_ne : (2 : F) ≠ 0 := by
    intro h0
    haveI : CharP F (ringChar F) := ringChar.charP F
    have hchar : ringChar F ∣ 2 :=
      (CharP.cast_eq_zero_iff F (ringChar F) 2).mp (by exact_mod_cast h0)
    have hprime_char := CharP.char_is_prime F (ringChar F)
    have hch2 : ringChar F = 2 := (Nat.prime_dvd_prime_iff_eq hprime_char Nat.prime_two).mp hchar
    obtain ⟨n, _, hcard⟩ := FiniteField.card F (ringChar F)
    rw [hq, hch2] at hcard
    have heven_q : Even q := by
      rw [hcard]; exact even_iff_two_dvd.mpr (dvd_pow_self 2 (by exact PNat.ne_zero n))
    exact Nat.not_even_iff_odd.mpr hq_odd heven_q
  have h2K_ne : (2 : K) ≠ 0 := fun h0 => h2F_ne (by
    have h1 : algebraMap F K (2 : F) = 0 := by rw [map_ofNat]; exact h0
    exact (map_eq_zero_iff (algebraMap F K) (algebraMap F K).injective).mp h1)
  have hneg1_ne : (-1 : K) ≠ 1 := fun h0 => h2K_ne (by linear_combination -h0)
  -- Geometric sum M = ∑_{i < m} q^i satisfies M * (q - 1) = q^m - 1 and Odd M
  set M : ℕ := ∑ i ∈ Finset.range m, q ^ i
  have hM_mul : M * (q - 1) = q ^ m - 1 := by
    have h1 : M * q = M + q ^ m - 1 := by
      have hs : ∑ i ∈ Finset.range m, q ^ (i + 1) = ∑ i ∈ Finset.range m, q ^ i + q ^ m - 1 := by
        have h0 := Finset.sum_range_succ' (fun i => q ^ i) m
        have h1' := Finset.sum_range_succ (fun i => q ^ i) m
        rw [pow_zero] at h0
        have hge : 1 ≤ q ^ m := Nat.one_le_pow _ _ (by omega)
        omega
      have hmul : M * q = ∑ i ∈ Finset.range m, q ^ (i + 1) := by
        simp only [M, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; rw [pow_succ]
      rw [hmul, hs]
    have hM_le : M * (q - 1) + M = M * q := by rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
    have hqm1 : 1 ≤ q ^ m := Nat.one_le_pow _ _ (by omega)
    have hM1 : 1 ≤ M := by
      have : q ^ 0 ≤ M := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      simpa using this
    omega
  have hM_odd : Odd M := by
    have hmod_gen : ∀ n : ℕ, (∑ i ∈ Finset.range n, q ^ i) % 2 = n % 2 := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Nat.add_mod, ih]
        have hqk : q ^ k % 2 = 1 := by
          obtain ⟨r, hr⟩ := hq_odd.pow (n := k); omega
        rw [hqk]; omega
    rw [Nat.odd_iff, show M % 2 = m % 2 from hmod_gen m]
    exact Nat.odd_iff.mp hodd
  -- Step 1: L_a(y) = a^(q^h) * y^q + a * y is bijective
  set La : K → K := fun y => a ^ (q ^ h) * y ^ q + a * y
  have hLa_inj : Function.Injective La := by
    intro y1 y2 heq
    have hdiff : La (y1 - y2) = 0 := by
      simp only [La, pow_card_sub hq y1 y2]
      linear_combination heq
    by_contra hne
    set y := y1 - y2
    have hy0 : y ≠ 0 := sub_ne_zero.mpr hne
    have h1 : a ^ (q ^ h) * y ^ q = -(a * y) := eq_neg_of_add_eq_zero_left hdiff
    have h2 : a ^ (q ^ h - 1) * y ^ (q - 1) = -1 := by
      have hqh1 : 1 ≤ q ^ h := Nat.one_le_pow _ _ (by omega)
      have hmul : a * y * (a ^ (q ^ h - 1) * y ^ (q - 1)) = a * y * (-1) := by
        have ha_p : a * a ^ (q ^ h - 1) = a ^ (q ^ h) := by
          rw [← pow_succ', Nat.sub_add_cancel hqh1]
        have hy_p : y * y ^ (q - 1) = y ^ q := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        calc a * y * (a ^ (q ^ h - 1) * y ^ (q - 1))
            = (a * a ^ (q ^ h - 1)) * (y * y ^ (q - 1)) := by ring
          _ = a ^ (q ^ h) * y ^ q := by rw [ha_p, hy_p]
          _ = -(a * y) := h1
          _ = a * y * (-1) := by ring
      exact mul_left_cancel₀ (mul_ne_zero ha hy0) hmul
    have hpowM := congrArg (· ^ M) h2
    rw [mul_pow, ← pow_mul, ← pow_mul] at hpowM
    have hyM : y ^ ((q - 1) * M) = 1 := by
      rw [mul_comm, hM_mul, ← card_K_eq hq hm]
      exact FiniteField.pow_card_sub_one_eq_one y hy0
    have haM : a ^ ((q ^ h - 1) * M) = 1 := by
      set Mh : ℕ := ∑ i ∈ Finset.range h, q ^ i
      have hMh_mul : Mh * (q - 1) = q ^ h - 1 := by
        have h1' : Mh * q = Mh + q ^ h - 1 := by
          have hs : ∑ i ∈ Finset.range h, q ^ (i + 1) = ∑ i ∈ Finset.range h, q ^ i + q ^ h - 1 := by
            have h0' := Finset.sum_range_succ' (fun i => q ^ i) h
            have h1'' := Finset.sum_range_succ (fun i => q ^ i) h
            rw [pow_zero] at h0'
            have hge : 1 ≤ q ^ h := Nat.one_le_pow _ _ (by omega)
            omega
          have hmul : Mh * q = ∑ i ∈ Finset.range h, q ^ (i + 1) := by
            simp only [Mh, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; rw [pow_succ]
          rw [hmul, hs]
        have hMh_le : Mh * (q - 1) + Mh = Mh * q := by rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
        have hqh1 : 1 ≤ q ^ h := Nat.one_le_pow _ _ (by omega)
        have hMh1 : 1 ≤ Mh := by
          have : q ^ 0 ≤ Mh := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
          simpa using this
        omega
      rw [← hMh_mul, show Mh * (q - 1) * M = (q ^ m - 1) * Mh by rw [← hM_mul]; ring,
        pow_mul, ← card_K_eq hq hm, FiniteField.pow_card_sub_one_eq_one a ha, one_pow]
    rw [haM, hyM, mul_one, hM_odd.neg_one_pow] at hpowM
    exact hneg1_ne hpowM.symm
  have hLa_bij : Function.Bijective La := ⟨hLa_inj, Finite.injective_iff_surjective.mp hLa_inj⟩
  -- Step 2: Compute ∑_{c : F} N(c)^2 = q^(2m-1) + (q - 1) * q^(m - 1)
  set Q : K → F := fun x => Algebra.trace F K (a * x ^ (1 + q ^ h))
  set N : F → ℕ := fun c => (Finset.univ.filter (fun x : K => Q x = c)).card
  have hsum_N : ∑ c : F, N c = q ^ m := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset K)) (t := (Finset.univ : Finset F))
      (f := Q) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, card_K_eq hq hm] at h
    exact h.symm
  have hsum_N2 : ∑ c : F, (N c) ^ 2 = q ^ (2 * m - 1) + (q - 1) * q ^ (m - 1) := by
    have hsq_eq : ∑ c : F, (N c) ^ 2 =
        (Finset.univ.filter (fun p : K × K => Q p.1 = Q p.2)).card := by
      have hpart : Finset.univ.filter (fun p : K × K => Q p.1 = Q p.2) =
          Finset.univ.biUnion (fun c : F =>
            (Finset.univ.filter (fun x : K => Q x = c)) ×ˢ (Finset.univ.filter (fun y : K => Q y = c))) := by
        ext ⟨x, y⟩; simp [eq_comm]
      rw [hpart, Finset.card_biUnion]
      · apply Finset.sum_congr rfl; intro c _
        rw [Finset.card_product, sq]
      · intro c1 _ c2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        rintro ⟨x, y⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.1.symm.trans h2.1)
    have hshift : (Finset.univ.filter (fun p : K × K => Q p.1 = Q p.2)).card =
        (Finset.univ.filter (fun p : K × K => Q (p.1 + p.2) = Q p.1)).card := by
      refine Finset.card_bij (fun p _ => (p.1, p.2 - p.1)) ?_ ?_ ?_
      · intro ⟨x, z⟩ h
        have hxz : Q x = Q z := (Finset.mem_filter.mp h).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hxz]⟩
      · intro ⟨x1, z1⟩ _ ⟨x2, z2⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext heq.1 (by linear_combination heq.2 + heq.1)
      · intro ⟨x, y⟩ h
        have hxy : Q (x + y) = Q x := (Finset.mem_filter.mp h).2
        refine ⟨(x, x + y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩, by simp⟩
    have hfiber_y : (Finset.univ.filter (fun p : K × K => Q (p.1 + p.2) = Q p.1)).card =
        ∑ y : K, (Finset.univ.filter (fun x : K => Q (x + y) = Q x)).card := by
      have hbi : Finset.univ.filter (fun p : K × K => Q (p.1 + p.2) = Q p.1) =
          Finset.univ.biUnion (fun y : K =>
            (Finset.univ.filter (fun x : K => Q (x + y) = Q x)).image (fun x => (x, y))) := by
        ext ⟨x, y⟩; simp
      rw [hbi, Finset.card_biUnion]
      · apply Finset.sum_congr rfl; intro y _
        rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
      · intro y1 _ y2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        rintro ⟨x, y⟩ h1 h2
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at h1 h2
        obtain ⟨_, _, _, rfl⟩ := h1
        obtain ⟨_, _, _, hy⟩ := h2
        exact hne hy.symm
    have hsurj_frob : Function.Bijective (fun x : K => x ^ (q ^ h)) := by
      have hinj : Function.Injective (fun x : K => x ^ (q ^ h)) := by
        intro x1 x2 heq
        have hsub0 : (x1 - x2) ^ (q ^ h) = 0 := by
          rw [pow_card_pow_sub hq h x1 x2]; exact sub_eq_zero.mpr heq
        exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub0)
      exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
    have hcount_y : ∀ y : K, (Finset.univ.filter (fun x : K => Q (x + y) = Q x)).card =
        if y = 0 then q ^ m else q ^ (m - 1) := by
      intro y
      split_ifs with hy0
      · subst hy0; simp [card_K_eq hq hm]
      · have hLa_ne : La y ≠ 0 := by
          intro h0; exact hy0 (hLa_inj (by rw [h0]; simp [La, zero_pow (by positivity)]))
        have hiff : ∀ x : K, Q (x + y) = Q x ↔ Algebra.trace F K (La y * x ^ (q ^ h)) = -(Q y) := by
          intro x
          have hbil := trace_bilin_delta2 hq hm (by omega) a x y
          dsimp only at hbil
          have hpow : y ^ (q ^ (2 * h)) = y ^ q := by
            rw [h2h, pow_succ, pow_mul, ← card_K_eq hq hm, FiniteField.pow_card]
          rw [hpow, mul_comm (x ^ (q ^ h))] at hbil
          change Q (x + y) - Q x - Q y = Algebra.trace F K (La y * x ^ (q ^ h)) at hbil
          constructor
          · intro heq; rw [← hbil, heq]; ring
          · intro heq; linear_combination hbil + heq
        have hfilt : (Finset.univ.filter (fun x : K => Q (x + y) = Q x)).card =
            (Finset.univ.filter (fun z : K => Algebra.trace F K (La y * z) = -(Q y))).card := by
          refine Finset.card_bij (fun x _ => x ^ (q ^ h)) ?_ ?_ ?_
          · intro x hx
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff x).mp (Finset.mem_filter.mp hx).2⟩
          · intro x1 _ x2 _ heq; exact hsurj_frob.1 heq
          · intro z hz
            obtain ⟨x, rfl⟩ := hsurj_frob.2 z
            exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff x).mpr (Finset.mem_filter.mp hz).2⟩, rfl⟩
        rw [hfilt]
        convert card_trace_eq hq hm (by omega) hLa_ne (-(Q y))
    rw [hsq_eq, hshift, hfiber_y]
    simp_rw [hcount_y]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have h0card : (Finset.univ.filter (fun y : K => y = 0)).card = 1 := by
      rw [show Finset.univ.filter (fun y : K => y = 0) = {0} by ext; simp, Finset.card_singleton]
    have hnzcard : (Finset.univ.filter (fun y : K => ¬ y = 0)).card = q ^ m - 1 := by
      have ht := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K)) (p := fun y => y = 0)
      rw [Finset.card_univ, card_K_eq hq hm, h0card] at ht; omega
    rw [h0card, hnzcard, one_mul]
    have hqm_split : q ^ m = q * q ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ']
    have hq2m : q ^ m * q ^ (m - 1) = q ^ (2 * m - 1) := by
      rw [← pow_add]; congr 1; omega
    have hmul : (q ^ m - 1) * q ^ (m - 1) + q ^ (m - 1) = q ^ (2 * m - 1) := by
      rw [← hq2m, ← add_one_mul, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))]
    have hq1 : (q - 1) * q ^ (m - 1) + q ^ (m - 1) = q ^ m := by
      rw [hqm_split, ← add_one_mul, Nat.sub_add_cancel (by omega)]
    omega
  -- Step 3: Scaling symmetry Q(r • x) = r^2 * Q(x)
  have hQ_scale : ∀ (r : F) (x : K), Q (algebraMap F K r * x) = r ^ 2 * Q x := by
    intro r x
    have hr_pow : (algebraMap F K r) ^ (1 + q ^ h) = algebraMap F K (r ^ 2) := by
      rw [pow_add, pow_one, ← map_pow, ← hq, FiniteField.pow_card_pow, ← map_mul, sq]
    simp only [Q, mul_pow, hr_pow]
    have h1 : a * (algebraMap F K (r ^ 2) * x ^ (1 + q ^ h)) = (r ^ 2) • (a * x ^ (1 + q ^ h)) := by
      rw [Algebra.smul_def]; ring
    rw [h1, map_smul, smul_eq_mul]
  -- (q - 1) ∣ (N 0 - 1) using α^M ∈ algebraMap F K '' Fˣ
  have hαM_in_F : ∃ r0 : F, r0 ≠ 0 ∧ algebraMap F K r0 = α ^ M := by
    have hfrob : (α ^ M) ^ q = α ^ M := by
      have h1 : (α ^ M) ^ (q - 1) = 1 := by rw [← pow_mul, hM_mul, hα.pow_eq_one]
      calc (α ^ M) ^ q = (α ^ M) ^ (q - 1 + 1) := by rw [Nat.sub_add_cancel (by omega)]
        _ = (α ^ M) ^ (q - 1) * α ^ M := pow_succ _ _
        _ = α ^ M := by rw [h1, one_mul]
    obtain ⟨r0, hr0⟩ := fixed_by_frob_mem_range hq (α ^ M) hfrob
    refine ⟨r0, ?_, hr0⟩
    intro h0; subst h0; rw [map_zero] at hr0
    exact pow_ne_zero M (hα.ne_zero (by have := two_lt_pow_sub_one hq2 (by omega : 2 ≤ m); omega)) hr0.symm
  obtain ⟨r0, hr0_ne, hr0_eq⟩ := hαM_in_F
  have hN0_ge1 : 1 ≤ N 0 := by
    have h0 : (0 : K) ∈ Finset.univ.filter (fun x : K => Q x = 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Q, zero_pow (by positivity)]⟩
    exact Finset.card_pos.mpr ⟨0, h0⟩
  have hN0_dvd : (q - 1) ∣ (N 0 - 1) := by
    have hnz : N 0 - 1 = (Finset.univ.filter (fun x : K => x ≠ 0 ∧ Q x = 0)).card := by
      have hsp : Finset.univ.filter (fun x : K => Q x = 0) =
          insert (0 : K) (Finset.univ.filter (fun x : K => x ≠ 0 ∧ Q x = 0)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hx : x = 0
        · subst hx; simp [Q, zero_pow (by positivity)]
        · simp [hx]
      have hcard : N 0 = (Finset.univ.filter (fun x : K => x ≠ 0 ∧ Q x = 0)).card + 1 := by
        change (Finset.univ.filter (fun x : K => Q x = 0)).card = _
        rw [hsp, Finset.card_insert_of_notMem (by simp)]
      omega
    rw [hnz]
    set e := primRootEquiv hq hm (by omega) hα
    set S_M := Finset.univ.filter (fun r : Fin M => Q (α ^ (r : ℕ)) = 0)
    have hM_pos : 0 < M := by
      have : 0 < q ^ m - 1 := by have := two_lt_pow_sub_one hq2 (by omega : 2 ≤ m); omega
      nlinarith
    have hbij : (Finset.univ.filter (fun x : K => x ≠ 0 ∧ Q x = 0)).card =
        (S_M ×ˢ (Finset.univ : Finset (Fin (q - 1)))).card := by
      refine Finset.card_bij
        (fun x hx => (⟨((e.symm ⟨x, (Finset.mem_filter.mp hx).2.1⟩ : Fin (q ^ m - 1)) : ℕ) % M,
            Nat.mod_lt _ hM_pos⟩,
          ⟨((e.symm ⟨x, (Finset.mem_filter.mp hx).2.1⟩ : Fin (q ^ m - 1)) : ℕ) / M, by
            have hj : ((e.symm ⟨x, (Finset.mem_filter.mp hx).2.1⟩ : Fin (q ^ m - 1)) : ℕ) < M * (q - 1) :=
              hM_mul.symm ▸ (e.symm ⟨x, (Finset.mem_filter.mp hx).2.1⟩).2
            exact Nat.div_lt_of_lt_mul hj⟩))
        ?_ ?_ ?_
      · intro x hx
        have h1 := (Finset.mem_filter.mp hx).2
        set j := e.symm ⟨x, h1.1⟩
        have hx_eq : x = α ^ (j : ℕ) := (congrArg Subtype.val (e.apply_symm_apply ⟨x, h1.1⟩)).symm
        have hdm : (j : ℕ) = M * ((j : ℕ) / M) + (j : ℕ) % M := (Nat.div_add_mod (j : ℕ) M).symm
        have hfac : x = algebraMap F K (r0 ^ ((j : ℕ) / M)) * α ^ ((j : ℕ) % M) := by
          calc x = α ^ (j : ℕ) := hx_eq
            _ = α ^ (M * ((j : ℕ) / M) + (j : ℕ) % M) := by rw [← hdm]
            _ = (α ^ M) ^ ((j : ℕ) / M) * α ^ ((j : ℕ) % M) := by rw [pow_add, pow_mul]
            _ = algebraMap F K (r0 ^ ((j : ℕ) / M)) * α ^ ((j : ℕ) % M) := by rw [← hr0_eq, map_pow]
        have hQx : Q x = (r0 ^ ((j : ℕ) / M)) ^ 2 * Q (α ^ ((j : ℕ) % M)) := by
          rw [hfac, hQ_scale]
        rw [h1.2] at hQx
        have hQr0 : Q (α ^ ((j : ℕ) % M)) = 0 :=
          (mul_eq_zero.mp hQx.symm).resolve_left (pow_ne_zero 2 (pow_ne_zero _ hr0_ne))
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQr0⟩, Finset.mem_univ _⟩
      · intro x1 hx1 x2 hx2 heq
        have h1 := (Finset.mem_filter.mp hx1).2
        have h2 := (Finset.mem_filter.mp hx2).2
        set j1 := e.symm ⟨x1, h1.1⟩
        set j2 := e.symm ⟨x2, h2.1⟩
        have hm' : (j1 : ℕ) % M = (j2 : ℕ) % M := congrArg (fun p => (p.1 : ℕ)) heq
        have hd' : (j1 : ℕ) / M = (j2 : ℕ) / M := congrArg (fun p => (p.2 : ℕ)) heq
        have hj_eq : (j1 : ℕ) = (j2 : ℕ) := by
          rw [← Nat.div_add_mod (j1 : ℕ) M, ← Nat.div_add_mod (j2 : ℕ) M, hd', hm']
        have hx1_eq : x1 = α ^ (j1 : ℕ) := (congrArg Subtype.val (e.apply_symm_apply ⟨x1, h1.1⟩)).symm
        have hx2_eq : x2 = α ^ (j2 : ℕ) := (congrArg Subtype.val (e.apply_symm_apply ⟨x2, h2.1⟩)).symm
        rw [hx1_eq, hx2_eq, hj_eq]
      · intro ⟨r, t⟩ hrt
        have hr0' : Q (α ^ (r : ℕ)) = 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hrt).1).2
        set j_nat := (t : ℕ) * M + (r : ℕ)
        have hj_lt : j_nat < q ^ m - 1 := by
          have ht1 : (t : ℕ) + 1 ≤ q - 1 := t.2
          have h2 : (t : ℕ) * M + M ≤ (q - 1) * M := by
            rw [← add_one_mul]; exact Nat.mul_le_mul_right _ ht1
          have hr_lt : (r : ℕ) < M := r.2
          rw [mul_comm (q - 1) M, hM_mul] at h2
          show (t : ℕ) * M + (r : ℕ) < q ^ m - 1
          omega
        set x := α ^ j_nat
        have hx0 : x ≠ 0 := pow_ne_zero _ (hα.ne_zero (by have := two_lt_pow_sub_one hq2 (by omega : 2 ≤ m); omega))
        have hQx0 : Q x = 0 := by
          have hfac : x = algebraMap F K (r0 ^ (t : ℕ)) * α ^ (r : ℕ) := by
            simp only [x, j_nat, pow_add, mul_comm (t : ℕ) M, pow_mul, ← hr0_eq, map_pow]
          rw [hfac, hQ_scale, hr0', mul_zero]
        refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0, hQx0⟩, ?_⟩
        have he_eq : (e.symm ⟨x, hx0⟩ : Fin (q ^ m - 1)) = ⟨j_nat, hj_lt⟩ := by
          apply e.injective; rw [e.apply_symm_apply]; rfl
        ext
        · rw [he_eq]; change ((t : ℕ) * M + (r : ℕ)) % M = (r : ℕ)
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.2]
        · rw [he_eq]; change ((t : ℕ) * M + (r : ℕ)) / M = (t : ℕ)
          rw [mul_comm (t : ℕ) M, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt r.2, add_zero]
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact dvd_mul_left (q - 1) S_M.card
  -- Step 4: Partition F* into Sq (nonzero squares) and Nsq (nonsquares), each of size (q - 1)/2
  set Fnz : Finset F := Finset.univ.filter (fun c : F => c ≠ 0)
  have hFnz_card : Fnz.card = q - 1 := by
    have ht := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F)) (p := fun c => c = 0)
    have h0 : (Finset.univ.filter (fun c : F => c = 0)).card = 1 := by
      rw [show Finset.univ.filter (fun c : F => c = 0) = {0} by ext; simp, Finset.card_singleton]
    rw [Finset.card_univ, hq, h0] at ht
    have heq : Fnz = Finset.univ.filter (fun c : F => ¬ c = 0) := rfl
    rw [heq]; omega
  set Sq : Finset F := Fnz.image (fun r : F => r ^ 2)
  have hSq_sub : Sq ⊆ Fnz := by
    intro c hc
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, pow_ne_zero 2 (Finset.mem_filter.mp hr).2⟩
  have hSq_card : 2 * Sq.card = q - 1 := by
    have hfib : Fnz.card = ∑ s ∈ Sq, (Fnz.filter (fun r => r ^ 2 = s)).card :=
      Finset.card_eq_sum_card_fiberwise (fun r hr => Finset.mem_image_of_mem _ hr)
    have h2 : ∀ s ∈ Sq, (Fnz.filter (fun r => r ^ 2 = s)).card = 2 := by
      intro s hs
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
      have hr0 : r ≠ 0 := (Finset.mem_filter.mp hr).2
      have hr_neg : r ≠ -r := fun h0 => h2F_ne (by
        have h1 : (2 : F) * r = 0 := by linear_combination h0
        exact (mul_eq_zero.mp h1).resolve_right hr0)
      have hf : Fnz.filter (fun u => u ^ 2 = r ^ 2) = {r, -r} := by
        ext u
        simp only [Finset.mem_filter, Fnz, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hu2⟩; exact sq_eq_sq_iff_eq_or_eq_neg.mp hu2
        · rintro (rfl | rfl)
          · exact ⟨hr0, rfl⟩
          · exact ⟨neg_ne_zero.mpr hr0, neg_sq r⟩
      rw [hf, Finset.card_pair hr_neg]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, hFnz_card] at hfib
    linarith
  set Nsq : Finset F := Fnz \ Sq
  have hNsq_card : 2 * Nsq.card = q - 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSq_sub, hFnz_card]
    omega
  have hNsq_ne : Nsq.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨d0, hd0_mem⟩ := hNsq_ne
  have hd0_ne0 : d0 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hd0_mem).1).2
  have hd0_nsq : d0 ∉ Sq := (Finset.mem_sdiff.mp hd0_mem).2
  have hN_scale : ∀ (r : F), r ≠ 0 → ∀ c : F, N (r ^ 2 * c) = N c := by
    intro r hr0 c
    symm
    refine Finset.card_bij (fun x _ => algebraMap F K r * x) ?_ ?_ ?_
    · intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hQ_scale, (Finset.mem_filter.mp hx).2]
    · intro x1 _ x2 _ heq
      have hrK : algebraMap F K r ≠ 0 := fun h0 =>
        hr0 ((map_eq_zero_iff (algebraMap F K) (algebraMap F K).injective).mp h0)
      exact mul_left_cancel₀ hrK heq
    · intro y hy
      have hrK : algebraMap F K r ≠ 0 := fun h0 =>
        hr0 ((map_eq_zero_iff (algebraMap F K) (algebraMap F K).injective).mp h0)
      refine ⟨(algebraMap F K r)⁻¹ * y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, mul_inv_cancel_left₀ hrK y⟩
      have h1 := hQ_scale r ((algebraMap F K r)⁻¹ * y)
      rw [mul_inv_cancel_left₀ hrK y, (Finset.mem_filter.mp hy).2] at h1
      exact mul_left_cancel₀ (pow_ne_zero 2 hr0) h1.symm
  have hN_on_Sq : ∀ c ∈ Sq, N c = N 1 := by
    intro c hc
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hc
    have := hN_scale r (Finset.mem_filter.mp hr).2 1
    simpa using this
  have hNsq_eq : Nsq = Sq.image (fun s => d0 * s) := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro c hc
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
      have hr0 := (Finset.mem_filter.mp hr).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        mul_ne_zero hd0_ne0 (pow_ne_zero 2 hr0)⟩, ?_⟩
      intro hsq
      obtain ⟨u, hu, hu2⟩ := Finset.mem_image.mp hsq
      have hu0 := (Finset.mem_filter.mp hu).2
      apply hd0_nsq
      refine Finset.mem_image.mpr ⟨u / r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, div_ne_zero hu0 hr0⟩, ?_⟩
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hr0)]; linear_combination hu2
    · rw [Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ hd0_ne0 h)]
      omega
  have hN_on_Nsq : ∀ c ∈ Nsq, N c = N d0 := by
    intro c hc
    rw [hNsq_eq] at hc
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
    rw [mul_comm]
    exact hN_scale r (Finset.mem_filter.mp hr).2 d0
  -- Step 5: Set up the 2-equation Diophantine system in ℤ and invoke prime_mul_sq_add_sq_eq_pow_even!
  have hsplit_sum : ∀ g : ℕ → ℕ, ∑ c : F, g (N c) =
      g (N 0) + Sq.card * g (N 1) + Nsq.card * g (N d0) := by
    intro g
    have hF_part : (Finset.univ : Finset F) = insert 0 Fnz := by
      ext c; simp [Fnz, eq_comm, or_comm, em]
    rw [hF_part, Finset.sum_insert (by simp [Fnz])]
    have hFnz_part : Fnz = Sq ∪ Nsq := by rw [Finset.union_sdiff_of_subset hSq_sub]
    rw [hFnz_part, Finset.sum_union Finset.disjoint_sdiff]
    have hs1 : ∑ c ∈ Sq, g (N c) = Sq.card * g (N 1) := by
      rw [Finset.sum_congr rfl (fun c hc => by rw [hN_on_Sq c hc]), Finset.sum_const, smul_eq_mul]
    have hs2 : ∑ c ∈ Nsq, g (N c) = Nsq.card * g (N d0) := by
      rw [Finset.sum_congr rfl (fun c hc => by rw [hN_on_Nsq c hc]), Finset.sum_const, smul_eq_mul]
    rw [hs1, hs2, add_assoc]
  have hlin_nat := hsplit_sum (fun x => x)
  rw [hsum_N] at hlin_nat
  have hquad_nat := hsplit_sum (fun x => x ^ 2)
  rw [hsum_N2] at hquad_nat
  -- Convert to ℤ
  set A : ℤ := (N 0 : ℤ)
  set B : ℤ := (N 1 : ℤ)
  set C : ℤ := (N d0 : ℤ)
  set qz : ℤ := (q : ℤ)
  have hlin_z : 2 * A + (qz - 1) * (B + C) = 2 * qz ^ m := by
    have h1 : (2 : ℤ) * (q ^ m : ℕ) = (2 : ℤ) * (N 0 : ℕ) +
        (2 * Sq.card : ℕ) * (N 1 : ℕ) + (2 * Nsq.card : ℕ) * (N d0 : ℕ) := by
      have : 2 * q ^ m = 2 * N 0 + (2 * Sq.card) * N 1 + (2 * Nsq.card) * N d0 := by linarith
      exact_mod_cast this
    rw [hSq_card, hNsq_card] at h1
    push_cast [Nat.cast_sub (by omega : 1 ≤ q)] at h1
    simp only [A, B, C, qz]
    linarith
  have hquad_z : 2 * A ^ 2 + (qz - 1) * (B ^ 2 + C ^ 2) = 2 * qz ^ (2 * m - 1) + 2 * (qz - 1) * qz ^ (m - 1) := by
    have h1 : (2 : ℤ) * (q ^ (2 * m - 1) + (q - 1) * q ^ (m - 1) : ℕ) =
        (2 : ℤ) * ((N 0) ^ 2 : ℕ) + (2 * Sq.card : ℕ) * ((N 1) ^ 2 : ℕ) +
        (2 * Nsq.card : ℕ) * ((N d0) ^ 2 : ℕ) := by
      have : 2 * (q ^ (2 * m - 1) + (q - 1) * q ^ (m - 1)) =
          2 * (N 0) ^ 2 + (2 * Sq.card) * (N 1) ^ 2 + (2 * Nsq.card) * (N d0) ^ 2 := by
        linarith
      exact_mod_cast this
    rw [hSq_card, hNsq_card] at h1
    push_cast [Nat.cast_sub (by omega : 1 ≤ q)] at h1
    simp only [A, B, C, qz]
    linarith
  -- (qz - 1) ∣ (A - qz^(m-1))
  have hdvd_A : (qz - 1) ∣ (A - qz ^ (m - 1)) := by
    have hd1 : (qz - 1) ∣ (A - 1) := by
      obtain ⟨k, hk⟩ := hN0_dvd
      refine ⟨(k : ℤ), ?_⟩
      have : (N 0 : ℤ) - 1 = ((q - 1 : ℕ) : ℤ) * (k : ℤ) := by
        have h' : (N 0 - 1 : ℕ) = (q - 1) * k := hk
        have h'' : ((N 0 - 1 : ℕ) : ℤ) = (((q - 1) * k : ℕ) : ℤ) := by exact_mod_cast h'
        push_cast [Nat.cast_sub hN0_ge1] at h''
        exact h''
      push_cast [Nat.cast_sub (by omega : 1 ≤ q)] at this
      exact this
    have hd2 : (qz - 1) ∣ (qz ^ (m - 1) - 1) := by
      simpa using sub_dvd_pow_sub_pow qz 1 (m - 1)
    have hsub := dvd_sub hd1 hd2
    simpa [sub_sub_sub_cancel_right] using hsub
  obtain ⟨t, ht⟩ := hdvd_A
  have hA_eq : A = qz ^ (m - 1) + (qz - 1) * t := by linarith
  have hBC_sum : B + C = 2 * qz ^ (m - 1) - 2 * t := by
    have hqm : qz ^ m = qz * qz ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ']
    have hmul : (qz - 1) * (B + C) = (qz - 1) * (2 * qz ^ (m - 1) - 2 * t) := by
      linear_combination hlin_z - 2 * hA_eq + 2 * hqm
    have hq1_ne : qz - 1 ≠ 0 := by simp only [qz]; omega
    exact mul_left_cancel₀ hq1_ne hmul
  have hBC_even : (2 : ℤ) ∣ (B - C) := by
    refine ⟨B - qz ^ (m - 1) + t, ?_⟩
    linarith
  obtain ⟨d, hd⟩ := hBC_even
  have hB_eq : B = qz ^ (m - 1) - t + d := by linarith
  have hC_eq : C = qz ^ (m - 1) - t - d := by linarith
  have hdioph : qz * t ^ 2 + d ^ 2 = qz ^ (2 * ((m - 1) / 2)) := by
    have h2m_pow : qz ^ (2 * m - 1) = qz * (qz ^ (m - 1)) ^ 2 := by
      rw [← pow_mul, ← pow_succ']; congr 1; omega
    have hmul : 2 * (qz - 1) * (qz * t ^ 2 + d ^ 2) = 2 * (qz - 1) * qz ^ (m - 1) := by
      linear_combination hquad_z - 2 * (A + qz ^ (m - 1) + (qz - 1) * t) * hA_eq
        - (qz - 1) * (B + qz ^ (m - 1) - t + d) * hB_eq
        - (qz - 1) * (C + qz ^ (m - 1) - t - d) * hC_eq + 2 * h2m_pow
    have h2q1_ne : 2 * (qz - 1) ≠ 0 := by simp only [qz]; omega
    have heq := mul_left_cancel₀ h2q1_ne hmul
    rw [show 2 * ((m - 1) / 2) = m - 1 by obtain ⟨k, hk⟩ := hodd; omega]
    exact heq
  obtain ⟨ht0, hd2⟩ := prime_mul_sq_add_sq_eq_pow_even hq_prime ((m - 1) / 2) t d hdioph
  have hd_sq : d ^ 2 = (qz ^ ((m - 1) / 2)) ^ 2 := by
    rw [hd2, ← pow_mul, mul_comm]
  have hd_val : d = qz ^ ((m - 1) / 2) ∨ d = -(qz ^ ((m - 1) / 2)) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hd_sq
  have hA_val : N 0 = q ^ (m - 1) := by
    have h1 : A = qz ^ (m - 1) := by rw [hA_eq, ht0, mul_zero, add_zero]
    simp only [A, qz] at h1
    exact_mod_cast h1
  have hBC_vals : (N 1 = q ^ (m - 1) + q ^ ((m - 1) / 2) ∧ N d0 + q ^ ((m - 1) / 2) = q ^ (m - 1)) ∨
      (N 1 + q ^ ((m - 1) / 2) = q ^ (m - 1) ∧ N d0 = q ^ (m - 1) + q ^ ((m - 1) / 2)) := by
    rcases hd_val with hd_pos | hd_neg
    · left
      have hB' : B = qz ^ (m - 1) + qz ^ ((m - 1) / 2) := by rw [hB_eq, ht0, hd_pos]; ring
      have hC' : C + qz ^ ((m - 1) / 2) = qz ^ (m - 1) := by rw [hC_eq, ht0, hd_pos]; ring
      simp only [B, C, qz] at hB' hC'
      exact ⟨by exact_mod_cast hB', by exact_mod_cast hC'⟩
    · right
      have hB' : B + qz ^ ((m - 1) / 2) = qz ^ (m - 1) := by rw [hB_eq, ht0, hd_neg]; ring
      have hC' : C = qz ^ (m - 1) + qz ^ ((m - 1) / 2) := by rw [hC_eq, ht0, hd_neg]; ring
      simp only [B, C, qz] at hB' hC'
      exact ⟨by exact_mod_cast hB', by exact_mod_cast hC'⟩
  refine ⟨hLa_bij, hA_val, ?_, ?_⟩
  · intro c hc0
    have hc_fnz : c ∈ Fnz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0⟩
    change N c + q ^ ((m - 1) / 2) = q ^ (m - 1) ∨ N c = q ^ (m - 1) + q ^ ((m - 1) / 2)
    by_cases hcsq : c ∈ Sq
    · rw [hN_on_Sq c hcsq]
      rcases hBC_vals with ⟨hB, _⟩ | ⟨hB, _⟩
      · exact Or.inr hB
      · exact Or.inl hB
    · have hcnsq : c ∈ Nsq := Finset.mem_sdiff.mpr ⟨hc_fnz, hcsq⟩
      rw [hN_on_Nsq c hcnsq]
      rcases hBC_vals with ⟨_, hC⟩ | ⟨_, hC⟩
      · exact Or.inl hC
      · exact Or.inr hC
  · rcases hBC_vals with ⟨hB, _⟩ | ⟨_, hC⟩
    · exact ⟨1, one_ne_zero, hB⟩
    · exact ⟨d0, hd0_ne0, hC⟩

-- Weight distribution tables 1-4 (exact printed formulas from Tables 1, 2, 3, 4)
def tab1Rows (m : ℕ) : List (ℕ × ℚ) :=
  [ (0, 1),
    (2 ^ (m - 1) - 2 ^ ((m - 1) / 2), ((2 : ℚ) ^ m - 1) * ((2 : ℚ) ^ ((m - 1) / 2) + 1) * (2 : ℚ) ^ ((m - 3) / 2)),
    (2 ^ (m - 1), ((2 : ℚ) ^ m - 1) * ((2 : ℚ) ^ (m - 1) + 1)),
    (2 ^ (m - 1) + 2 ^ ((m - 1) / 2), ((2 : ℚ) ^ m - 1) * ((2 : ℚ) ^ ((m - 1) / 2) - 1) * (2 : ℚ) ^ ((m - 3) / 2)) ]

def tab2Rows (m : ℕ) : List (ℕ × ℚ) :=
  [ (0, 1),
    (2 ^ (m - 1) - 2 ^ ((m - 2) / 2), ((2 : ℚ) ^ (m / 2) - 1) * ((2 : ℚ) ^ (m - 1) + (2 : ℚ) ^ ((m - 2) / 2))),
    (2 ^ (m - 1), (2 : ℚ) ^ m - 1),
    (2 ^ (m - 1) + 2 ^ ((m - 2) / 2), ((2 : ℚ) ^ (m / 2) - 1) * ((2 : ℚ) ^ (m - 1) - (2 : ℚ) ^ ((m - 2) / 2))) ]

def tab3Rows (q m : ℕ) : List (ℕ × ℚ) :=
  [ (0, 1),
    ((q - 1) * q ^ (m - 1) - q ^ ((m - 1) / 2),
      ((q : ℚ) - 1) * ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) + (q : ℚ) ^ ((m - 1) / 2)) / 2),
    ((q - 1) * q ^ (m - 1), ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) + 1)),
    ((q - 1) * q ^ (m - 1) + q ^ ((m - 1) / 2),
      ((q : ℚ) - 1) * ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) - (q : ℚ) ^ ((m - 1) / 2)) / 2) ]

def tab4Rows (q m : ℕ) : List (ℕ × ℚ) :=
  [ (0, 1),
    ((q - 1) * q ^ (m - 1) - q ^ ((m - 2) / 2),
      ((q : ℚ) - 1) * ((q : ℚ) ^ ((3 * m - 2) / 2) - (q : ℚ) ^ ((m - 2) / 2))),
    ((q - 1) * q ^ (m - 1), (q : ℚ) ^ m - 1),
    ((q - 1) * (q ^ (m - 1) + q ^ ((m - 2) / 2)),
      (q : ℚ) ^ ((m - 2) / 2) * ((q : ℚ) ^ m - (q : ℚ) ^ ((m + 2) / 2) + (q : ℚ) - 1)) ]

-- Theorem 4 (claim_5)
def claim_5 : Prop :=
  ∀ (q m : ℕ) (hm : 1 < m) (hd2 : 2 ≤ delta2 q m)
    (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (α : K),
    Fintype.card F = q → Module.finrank F K = m → IsPrimitiveRoot α (q ^ m - 1) →
    let C := tildeBchCode F α (q ^ m - 1) (delta2 q m)
    (∃ d : ℕ, hasParams C (if Odd m then 2 * m else 3 * m / 2) d ∧ delta2 q m + 1 ≤ d) ∧
    (q = 2 → Odd m → hasMinDist C (delta2 2 m + 1) ∧ weightDistIs C (tab1Rows m)) ∧
    (q = 2 → Even m → hasMinDist C (delta2 2 m + 1) ∧ weightDistIs C (tab2Rows m)) ∧
    (Nat.Prime q → Odd q → Odd m → hasMinDist C (delta2 q m + 1) ∧ weightDistIs C (tab3Rows q m)) ∧
    (Nat.Prime q → Odd q → Even m → hasMinDist C (delta2 q m + 1) ∧ weightDistIs C (tab4Rows q m))

theorem prove_claim_5 : claim_5 := by
  classical
  intro q m hm hd2 F K _ _ _ _ _ α hq hdeg hα
  dsimp only
  set C := tildeBchCode F α (q ^ m - 1) (delta2 q m)
  have hq2 : 2 ≤ q := q_ge_two_of_card hq
  have hm2 : 2 ≤ m := by omega
  have hd2_pos : 1 ≤ delta2 q m := by omega
  obtain ⟨_, hd2_lt_d1, _, hcard_odd, hcard_even⟩ := lemma3_full hq2 hm2
  have hd2_lt : delta2 q m < q ^ m - 1 := lt_trans hd2_lt_d1 (delta1_bounds hq2 hm2).2
  have hdim : Module.finrank F C = if Odd m then 2 * m else 3 * m / 2 := by
    rw [finrank_tildeBchCode hq hdeg hm2 hα (le_of_lt hd2_lt)]
    have hc := biUnion_card_delta2 hq2 hm2 hd2_pos
    split_ifs with hodd
    · rw [hcard_odd hodd] at hc; omega
    · have heven : Even m := Nat.not_odd_iff_even.mp hodd
      rw [hcard_even heven] at hc
      obtain ⟨t, ht⟩ := heven; omega
  have hdim_pos : 0 < Module.finrank F C := by
    rw [hdim]; split_ifs <;> omega
  have hdual3 : ∀ v ∈ dualCode C, v ≠ 0 → 3 ≤ hammingWt v :=
    dual_tildeBchCode_delta2_ge_3 hq hdeg hm2 hα hd2_pos
  -- Helper: from weightDistIs with 4 rows and A_{w1} > 0, deduce hasMinDist C w1
  have hmin_of_wd : ∀ (w1 w2 w3 : ℕ) (a1 a2 a3 : ℚ),
      0 < w1 → w1 < w2 → w2 < w3 → 0 < a1 →
      weightDistIs C [(0, 1), (w1, a1), (w2, a2), (w3, a3)] → hasMinDist C w1 := by
    intro w1 w2 w3 a1 a2 a3 hw1 hw12 hw23 ha1 ⟨hrows, hzero⟩
    constructor
    · intro c hc hc0
      by_contra hlt
      have hne0 : hammingWt c ≠ 0 := by
        intro h0
        apply hc0; ext j
        unfold hammingWt at h0
        have he := Finset.card_eq_zero.mp h0
        by_contra hj
        have : j ∈ Finset.univ.filter (fun i : Fin (q ^ m - 1) => c i ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        rw [he] at this; exact Finset.notMem_empty _ this
      have hnot_in : hammingWt c ∉ [(0, (1 : ℚ)), (w1, a1), (w2, a2), (w3, a3)].map Prod.fst := by
        simp; omega
      have hwc0 := hzero (hammingWt c) hnot_in
      unfold weightCount at hwc0
      have hmem : c ∈ Finset.univ.filter (fun x : Fin (q ^ m - 1) → F => x ∈ C ∧ hammingWt x = hammingWt c) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, rfl⟩
      have hpos := Finset.card_pos.mpr ⟨c, hmem⟩
      omega
    · have hc1 : (weightCount C w1 : ℚ) = a1 := hrows (w1, a1) (by simp)
      have hpos : 0 < weightCount C w1 := by
        have : (0 : ℚ) < (weightCount C w1 : ℚ) := by linarith
        exact_mod_cast this
      unfold weightCount at hpos
      obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
      have ⟨hcC, hcw⟩ := (Finset.mem_filter.mp hc).2
      have hc0 : c ≠ 0 := by
        intro h0; subst h0; unfold hammingWt at hcw; simp at hcw; omega
      exact ⟨c, hcC, hc0, hcw⟩
  -- Helper: even m weight spectrum for any q ≥ 2
  have heven_spec : Even m → ∀ c ∈ C, c ≠ 0 →
      hammingWt c = (q - 1) * q ^ (m - 1) - q ^ ((m - 2) / 2) ∨
      hammingWt c = (q - 1) * q ^ (m - 1) ∨
      hammingWt c = (q - 1) * (q ^ (m - 1) + q ^ ((m - 2) / 2)) := by
    intro heven c hc hc0
    change c ∈ tildeBchCode F α (q ^ m - 1) (delta2 q m) at hc
    rw [← (tildeBchCode_delta2_eq_trace hq hdeg hm2 hα hd2_pos).1] at hc
    obtain ⟨⟨a, b⟩, rfl⟩ := hc
    set h := m / 2
    have h2h : 2 * h = m := by obtain ⟨t, ht⟩ := heven; omega
    have hh_eq : (m - 1) / 2 + 1 = h := by obtain ⟨t, ht⟩ := heven; omega
    have hm2_eq : (m - 2) / 2 = h - 1 := by obtain ⟨t, ht⟩ := heven; omega
    set f : K → F := fun x => Algebra.trace F K (a * x ^ (1 + q ^ h) + b * x)
    have hf0 : f 0 = 0 := by simp [f, zero_pow (by positivity)]
    set e := primRootEquiv hq hdeg hm2 hα
    have hwt_eq : hammingWt (traceMap2 F K α q m (a, b)) =
        (Finset.univ.filter (fun x : K => f x ≠ 0)).card := by
      unfold hammingWt
      refine Finset.card_bij (fun j _ => (e j).1)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change f (α ^ (j : ℕ)) ≠ 0
          simpa [traceMap2, f, hh_eq] using (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ heq => e.injective (Subtype.ext heq))
        (fun x hx => by
          have hfx := (Finset.mem_filter.mp hx).2
          have hx0 : x ≠ 0 := fun h0 => hfx (h0 ▸ hf0)
          refine ⟨e.symm ⟨x, hx0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            congrArg Subtype.val (e.apply_symm_apply _)⟩
          have hval : α ^ ((e.symm ⟨x, hx0⟩ : Fin (q ^ m - 1)) : ℕ) = x :=
            congrArg Subtype.val (e.apply_symm_apply _)
          simpa [traceMap2, f, hh_eq, hval] using hfx)
    rw [hwt_eq]
    by_cases ha : a ^ (q ^ h) + a = 0
    · -- Tr(a * x^(1+q^h)) = 0 for all x!
      have htr_a0 : ∀ x : K, Algebra.trace F K (a * x ^ (1 + q ^ h)) = 0 := by
        intro x
        apply (algebraMap F K).injective
        rw [map_zero, FiniteField.algebraMap_trace_eq_sum_pow, hdeg, Nat.card_eq_fintype_card, hq]
        have hsplit : ∑ i ∈ Finset.range m, (a * x ^ (1 + q ^ h)) ^ (q ^ i) =
            ∑ i ∈ Finset.range h, ((a * x ^ (1 + q ^ h)) ^ (q ^ i) + (a * x ^ (1 + q ^ h)) ^ (q ^ (i + h))) := by
          rw [show m = h + h by omega, Finset.sum_range_add, Finset.sum_add_distrib]
          congr 1; apply Finset.sum_congr rfl; intro i _; congr 2; omega
        rw [hsplit]
        apply Finset.sum_eq_zero; intro i _
        have hpow_z : (a * x ^ (1 + q ^ h)) ^ (q ^ h) = a ^ (q ^ h) * x ^ (1 + q ^ h) := by
          have hxpow : (x ^ (1 + q ^ h)) ^ (q ^ h) = x ^ (1 + q ^ h) := by
            rw [pow_add, pow_one, mul_pow, ← pow_mul, ← pow_add q h h, show h + h = m by omega,
              ← card_K_eq hq hdeg, FiniteField.pow_card, mul_comm]
          rw [mul_pow, hxpow]
        have hstep : (a * x ^ (1 + q ^ h)) ^ (q ^ (i + h)) = (a ^ (q ^ h) * x ^ (1 + q ^ h)) ^ (q ^ i) := by
          rw [show i + h = h + i by omega, pow_add q h i, pow_mul, hpow_z]
        rw [hstep, ← pow_card_pow_add hq i, ← add_mul, add_comm a, ha, zero_mul, zero_pow (by positivity)]
      have hf_eq : ∀ x : K, f x = Algebra.trace F K (b * x) := fun x => by simp [f, map_add, htr_a0]
      have hb : b ≠ 0 := by
        intro hb0; subst hb0
        apply hc0; ext j
        have h1 := htr_a0 (α ^ (j : ℕ))
        simpa [traceMap2, hh_eq] using h1
      have hz : (Finset.univ.filter (fun x : K => f x = 0)).card = q ^ (m - 1) := by
        simp_rw [hf_eq]; exact card_trace_eq hq hdeg (by omega) hb 0
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K)) (p := fun x => f x = 0)
      rw [Finset.card_univ, card_K_eq hq hdeg, hz] at htot
      simp only [← ne_eq] at htot
      have hqm : q ^ m = q * q ^ (m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ']
      have hq1 : (q - 1) * q ^ (m - 1) + q ^ (m - 1) = q ^ m := by
        rw [hqm, ← add_one_mul, Nat.sub_add_cancel (by omega)]
      exact Or.inr (Or.inl (by omega))
    · -- a^(q^h) + a ≠ 0: shift by x0 = -(b^(q^h) / (a^(q^h) + a))
      set s := a ^ (q ^ h) + a
      set x0 := -(b ^ (q ^ h) / s)
      set u := f x0
      have hshift : ∀ x : K, f (x + x0) = Algebra.trace F K (a * x ^ (1 + q ^ h)) + u := by
        intro x
        have hbil := trace_bilin_delta2 hq hdeg hm2 a x x0
        dsimp only at hbil
        rw [hh_eq] at hbil
        have hx0_pow : x0 ^ (q ^ (2 * h)) = x0 := by
          rw [h2h, ← card_K_eq hq hdeg, FiniteField.pow_card]
        rw [hx0_pow] at hbil
        have hlin : Algebra.trace F K (b * x) = Algebra.trace F K (x ^ (q ^ h) * b ^ (q ^ h)) := by
          rw [← trace_frob_pow_eq hq hdeg (b * x) h, mul_pow, mul_comm]
        have hcancel : a ^ (q ^ h) * x0 + a * x0 + b ^ (q ^ h) = 0 := by
          have : s * x0 = -(b ^ (q ^ h)) := by simp only [x0]; field_simp [ha]
          simp only [s] at this; linear_combination this
        have htr0 : Algebra.trace F K (x ^ (q ^ h) * (a ^ (q ^ h) * x0 + a * x0)) + Algebra.trace F K (b * x) = 0 := by
          rw [hlin, ← map_add, ← mul_add, hcancel, mul_zero, map_zero]
        have hfx : f (x + x0) = Algebra.trace F K (a * (x + x0) ^ (1 + q ^ h)) +
            Algebra.trace F K (b * x) + Algebra.trace F K (b * x0) := by
          simp only [f, mul_add, map_add]; ring
        have hu_def : u = Algebra.trace F K (a * x0 ^ (1 + q ^ h)) + Algebra.trace F K (b * x0) := by
          simp only [u, f, map_add]
        linear_combination hfx + hbil + htr0 - hu_def
      have hcnt_zero : (Finset.univ.filter (fun x : K => f x = 0)).card =
          (Finset.univ.filter (fun x : K => Algebra.trace F K (a * x ^ (1 + q ^ h)) = -u)).card := by
        refine Finset.card_bij (fun x _ => x - x0) ?_ (fun _ _ _ _ h => sub_left_injective h) ?_
        · intro x hx
          have h0 : f x = 0 := (Finset.mem_filter.mp hx).2
          have hs := hshift (x - x0)
          rw [sub_add_cancel] at hs
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linear_combination h0 - hs⟩
        · intro y hy
          have h1 : Algebra.trace F K (a * y ^ (1 + q ^ h)) = -u := (Finset.mem_filter.mp hy).2
          refine ⟨y + x0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right y x0⟩
          rw [hshift y, h1, neg_add_cancel]
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K)) (p := fun x => f x = 0)
      rw [Finset.card_univ, card_K_eq hq hdeg, hcnt_zero] at htot
      simp only [← ne_eq] at htot
      obtain ⟨hN0_raw, hNnz_raw⟩ := even_m_quad_count hq hdeg hm2 heven hα ha
      have hN0 : (Finset.univ.filter (fun x : K => Algebra.trace F K (a * x ^ (1 + q ^ h)) = 0)).card +
          (q - 1) * q ^ (h - 1) = q ^ (m - 1) := hN0_raw
      have hNnz : ∀ c : F, c ≠ 0 →
          (Finset.univ.filter (fun x : K => Algebra.trace F K (a * x ^ (1 + q ^ h)) = c)).card =
            q ^ (m - 1) + q ^ (h - 1) := hNnz_raw
      have hqm : q ^ m = q * q ^ (m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ']
      have hq1 : (q - 1) * q ^ (m - 1) + q ^ (m - 1) = q ^ m := by
        rw [hqm, ← add_one_mul, Nat.sub_add_cancel (by omega)]
      rw [hm2_eq]
      by_cases hu0 : u = 0
      · right; right
        rw [hu0, neg_zero] at htot
        have hmul : (q - 1) * (q ^ (m - 1) + q ^ (h - 1)) = (q - 1) * q ^ (m - 1) + (q - 1) * q ^ (h - 1) := by ring
        omega
      · left
        rw [hNnz (-u) (neg_ne_zero.mpr hu0)] at htot
        have hpow_le : q ^ (h - 1) ≤ (q - 1) * q ^ (m - 1) := by
          have h1 : q ^ (h - 1) ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have h2 : q ^ (m - 1) ≤ (q - 1) * q ^ (m - 1) := Nat.le_mul_of_pos_left _ (by omega)
          omega
        omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- General params: finrank and BCH bound
    obtain ⟨d, hd⟩ := exists_hasMinDist_of_finrank_pos C hdim_pos
    exact ⟨d, ⟨hdim, hd⟩, by
      obtain ⟨c, hc, hc0, hcw⟩ := hd.2
      rw [← hcw]
      exact bch_bound_tildeBchCode hq hdeg hm2 hα hd2_pos (le_of_lt hd2_lt) hc hc0⟩
  · -- q = 2, odd m: Table 1
    rintro rfl hodd
    have hm3 : 3 ≤ m := by obtain ⟨t, ht⟩ := hodd; omega
    have hdim_eq : Module.finrank F C = 2 * m := by rw [hdim, if_pos hodd]
    set w1 := 2 ^ (m - 1) - 2 ^ ((m - 1) / 2)
    set w2 := 2 ^ (m - 1)
    set w3 := 2 ^ (m - 1) + 2 ^ ((m - 1) / 2)
    have hpow_lt : 2 ^ ((m - 1) / 2) < 2 ^ (m - 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    have hpow_pos : 0 < 2 ^ ((m - 1) / 2) := by positivity
    have hpl := pless_three_weights (n := 2 ^ m - 1) (q := 2) (k := 2 * m) (w1 := w1) (w2 := w2) (w3 := w3)
      hq (by omega) C hdim_eq (by omega) hdual3 (by omega) (by omega) (by omega)
      (odd_m_q2_wt_spec hq hdeg hm3 hodd hα)
    dsimp only at hpl
    obtain ⟨hc0, hc1, hc2, hc3, hco⟩ := hpl
    have hwd : weightDistIs C (tab1Rows m) := by
      have hm_sub : 2 * m - 1 = (m - 1) + m := by omega
      have h2m_sub : 2 * m - 2 = 2 * (m - 1) := by omega
      have hpow_id1 : (2 : ℚ) ^ (m - 1) = (2 : ℚ) ^ ((m - 1) / 2) * (2 : ℚ) ^ ((m - 1) / 2) := by
        rw [← pow_add]; congr 1; obtain ⟨t, ht⟩ := hodd; omega
      have hpow_id2 : (2 : ℚ) ^ ((m - 1) / 2) = 2 * (2 : ℚ) ^ ((m - 3) / 2) := by
        rw [← pow_succ']; congr 1; obtain ⟨t, ht⟩ := hodd; omega
      have hpow_m : (2 : ℚ) ^ m = 2 * (2 : ℚ) ^ (m - 1) := by
        rw [← pow_succ']; congr 1; omega
      have hpow_2m : (2 : ℚ) ^ (2 * m) = (2 : ℚ) ^ m * (2 : ℚ) ^ m := by
        rw [← pow_add]; congr 1; omega
      have hpow_2m1 : (2 : ℚ) ^ (2 * m - 1) = (2 : ℚ) ^ m * (2 : ℚ) ^ (m - 1) := by
        rw [← pow_add]; congr 1; omega
      have hpow_2m2 : (2 : ℚ) ^ (2 * m - 2) = (2 : ℚ) ^ (m - 1) * (2 : ℚ) ^ (m - 1) := by
        rw [← pow_add]; congr 1; omega
      have hn_q : ((2 ^ m - 1 : ℕ) : ℚ) = (2 : ℚ) ^ m - 1 := by
        rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]; norm_num
      have hw1_q : (w1 : ℚ) = (2 : ℚ) ^ (m - 1) - (2 : ℚ) ^ ((m - 1) / 2) := by
        simp only [w1]; rw [Nat.cast_sub (le_of_lt hpow_lt)]; norm_num
      have hw2_q : (w2 : ℚ) = (2 : ℚ) ^ (m - 1) := by simp only [w2]; norm_num
      have hw3_q : (w3 : ℚ) = (2 : ℚ) ^ (m - 1) + (2 : ℚ) ^ ((m - 1) / 2) := by simp only [w3]; norm_num
      have hne_p : (2 : ℚ) ^ ((m - 1) / 2) ≠ 0 := by positivity
      have ha1 : (weightCount C w1 : ℚ) =
          ((2 : ℚ) ^ m - 1) * ((2 : ℚ) ^ ((m - 1) / 2) + 1) * (2 : ℚ) ^ ((m - 3) / 2) := by
        rw [hc1, hw1_q, hw2_q, hw3_q, hn_q]; push_cast
        rw [hpow_2m, hpow_2m1, hpow_2m2]
        field_simp [hne_p]; rw [hpow_m, hpow_id1, hpow_id2]; ring
      have ha2 : (weightCount C w2 : ℚ) = ((2 : ℚ) ^ m - 1) * ((2 : ℚ) ^ (m - 1) + 1) := by
        rw [hc2, hw1_q, hw2_q, hw3_q, hn_q]; push_cast
        rw [hpow_2m, hpow_2m1, hpow_2m2]
        field_simp [hne_p]; rw [hpow_m, hpow_id1]; ring
      have ha3 : (weightCount C w3 : ℚ) =
          ((2 : ℚ) ^ m - 1) * ((2 : ℚ) ^ ((m - 1) / 2) - 1) * (2 : ℚ) ^ ((m - 3) / 2) := by
        rw [hc3, hw1_q, hw2_q, hw3_q, hn_q]; push_cast
        rw [hpow_2m, hpow_2m1, hpow_2m2]
        field_simp [hne_p]; rw [hpow_m, hpow_id1, hpow_id2]; ring
      refine ⟨?_, ?_⟩
      · intro p hp
        simp only [tab1Rows, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact hc0
        · exact ha1
        · exact ha2
        · exact ha3
      · intro w hw
        simp only [tab1Rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
        exact hco w hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
    refine ⟨?_, hwd⟩
    have hd2_eq : delta2 2 m + 1 = w1 := by
      unfold delta2; simp only [w1]
      have : 2 ^ ((m - 1) / 2) + 1 ≤ 2 ^ (m - 1) := by omega
      omega
    rw [hd2_eq]
    have ha1_pos : (0 : ℚ) < ((2 : ℚ) ^ m - 1) * ((2 : ℚ) ^ ((m - 1) / 2) + 1) * (2 : ℚ) ^ ((m - 3) / 2) := by
      have h1 : (1 : ℚ) < (2 : ℚ) ^ m := by
        have : 1 < 2 ^ m := by have := two_lt_pow_sub_one (by omega : 2 ≤ 2) hm2; omega
        exact_mod_cast this
      positivity
    exact hmin_of_wd w1 w2 w3 _ _ _ (by omega) (by omega) (by omega) ha1_pos hwd
  · -- q = 2, even m: Table 2
    rintro rfl heven
    have hm4 : 4 ≤ m := by
      obtain ⟨t, ht⟩ := heven
      by_contra hlt
      have hm2' : m = 2 := by omega
      subst hm2'; simp [delta2] at hd2
    have hdim_eq : Module.finrank F C = 3 * m / 2 := by
      rw [hdim, if_neg (Nat.not_odd_iff_even.mpr heven)]
    set w1 := 2 ^ (m - 1) - 2 ^ ((m - 2) / 2)
    set w2 := 2 ^ (m - 1)
    set w3 := 2 ^ (m - 1) + 2 ^ ((m - 2) / 2)
    have hpow_lt : 2 ^ ((m - 2) / 2) < 2 ^ (m - 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    have hpow_pos : 0 < 2 ^ ((m - 2) / 2) := by positivity
    have hspec2 : ∀ c ∈ C, c ≠ 0 → hammingWt c = w1 ∨ hammingWt c = w2 ∨ hammingWt c = w3 := by
      intro c hc hc0
      simpa [w1, w2, w3] using heven_spec heven c hc hc0
    have hpl := pless_three_weights (n := 2 ^ m - 1) (q := 2) (k := 3 * m / 2) (w1 := w1) (w2 := w2) (w3 := w3)
      hq (by omega) C hdim_eq (by omega) hdual3 (by omega) (by omega) (by omega) hspec2
    dsimp only at hpl
    obtain ⟨hc0, hc1, hc2, hc3, hco⟩ := hpl
    have hwd : weightDistIs C (tab2Rows m) := by
      set t := (m - 2) / 2
      have hm_eq : m = 2 * t + 2 := by obtain ⟨r, hr⟩ := heven; omega
      have hpow_m2 : (2 : ℚ) ^ (m / 2) = 2 * (2 : ℚ) ^ t := by rw [← pow_succ']; congr 1; omega
      have hpow_m1 : (2 : ℚ) ^ (m - 1) = 2 * (2 : ℚ) ^ t * (2 : ℚ) ^ t := by
        rw [show (2 : ℚ) * (2 : ℚ) ^ t * (2 : ℚ) ^ t = (2 : ℚ) ^ (1 + t + t) by rw [pow_add, pow_add, pow_one]]
        congr 1; omega
      have hpow_m : (2 : ℚ) ^ m = 4 * (2 : ℚ) ^ t * (2 : ℚ) ^ t := by
        rw [show (4 : ℚ) * (2 : ℚ) ^ t * (2 : ℚ) ^ t = (2 : ℚ) ^ (2 + t + t) by
          rw [pow_add, pow_add]; norm_num]
        congr 1; omega
      have hpow_k : (2 : ℚ) ^ (3 * m / 2) = 8 * (2 : ℚ) ^ t * (2 : ℚ) ^ t * (2 : ℚ) ^ t := by
        rw [show (8 : ℚ) * (2 : ℚ) ^ t * (2 : ℚ) ^ t * (2 : ℚ) ^ t = (2 : ℚ) ^ (3 + t + t + t) by
          rw [pow_add, pow_add, pow_add]; norm_num]
        congr 1; omega
      have hpow_k1 : (2 : ℚ) ^ (3 * m / 2 - 1) = 4 * (2 : ℚ) ^ t * (2 : ℚ) ^ t * (2 : ℚ) ^ t := by
        rw [show (4 : ℚ) * (2 : ℚ) ^ t * (2 : ℚ) ^ t * (2 : ℚ) ^ t = (2 : ℚ) ^ (2 + t + t + t) by
          rw [pow_add, pow_add, pow_add]; norm_num]
        congr 1; omega
      have hpow_k2 : (2 : ℚ) ^ (3 * m / 2 - 2) = 2 * (2 : ℚ) ^ t * (2 : ℚ) ^ t * (2 : ℚ) ^ t := by
        rw [show (2 : ℚ) * (2 : ℚ) ^ t * (2 : ℚ) ^ t * (2 : ℚ) ^ t = (2 : ℚ) ^ (1 + t + t + t) by
          rw [pow_add, pow_add, pow_add, pow_one]]
        congr 1; omega
      have hn_q : ((2 ^ m - 1 : ℕ) : ℚ) = (2 : ℚ) ^ m - 1 := by
        rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]; norm_num
      have hw1_q : (w1 : ℚ) = (2 : ℚ) ^ (m - 1) - (2 : ℚ) ^ t := by
        simp only [w1, t]; rw [Nat.cast_sub (le_of_lt hpow_lt)]; push_cast; rfl
      have hw2_q : (w2 : ℚ) = (2 : ℚ) ^ (m - 1) := by simp only [w2]; push_cast; rfl
      have hw3_q : (w3 : ℚ) = (2 : ℚ) ^ (m - 1) + (2 : ℚ) ^ t := by simp only [w3, t]; push_cast; rfl
      have hne_t : (2 : ℚ) ^ t ≠ 0 := by positivity
      have ha1 : (weightCount C w1 : ℚ) = ((2 : ℚ) ^ (m / 2) - 1) * ((2 : ℚ) ^ (m - 1) + (2 : ℚ) ^ t) := by
        rw [hc1, hw1_q, hw2_q, hw3_q, hn_q]; push_cast
        rw [hpow_k, hpow_k1, hpow_k2, hpow_m2, hpow_m1, hpow_m]
        field_simp [hne_t]; ring
      have ha2 : (weightCount C w2 : ℚ) = (2 : ℚ) ^ m - 1 := by
        rw [hc2, hw1_q, hw2_q, hw3_q, hn_q]; push_cast
        rw [hpow_k, hpow_k1, hpow_k2, hpow_m1, hpow_m]
        field_simp [hne_t]; ring
      have ha3 : (weightCount C w3 : ℚ) = ((2 : ℚ) ^ (m / 2) - 1) * ((2 : ℚ) ^ (m - 1) - (2 : ℚ) ^ t) := by
        rw [hc3, hw1_q, hw2_q, hw3_q, hn_q]; push_cast
        rw [hpow_k, hpow_k1, hpow_k2, hpow_m2, hpow_m1, hpow_m]
        field_simp [hne_t]; ring
      refine ⟨?_, ?_⟩
      · intro p hp
        simp only [tab2Rows, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact hc0
        · exact ha1
        · exact ha2
        · exact ha3
      · intro w hw
        simp only [tab2Rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
        exact hco w hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
    refine ⟨?_, hwd⟩
    have hd2_eq : delta2 2 m + 1 = w1 := by
      unfold delta2; simp only [w1]
      have hdiv : (m - 1) / 2 = (m - 2) / 2 := by obtain ⟨r, hr⟩ := heven; omega
      rw [hdiv]; omega
    rw [hd2_eq]
    have ha1_pos : (0 : ℚ) < ((2 : ℚ) ^ (m / 2) - 1) * ((2 : ℚ) ^ (m - 1) + (2 : ℚ) ^ ((m - 2) / 2)) := by
      have h1 : (1 : ℚ) < (2 : ℚ) ^ (m / 2) := by
        have : 1 < 2 ^ (m / 2) := by
          calc 1 < 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (m / 2) := Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast this
      positivity
    exact hmin_of_wd w1 w2 w3 _ _ _ (by omega) (by omega) (by omega) ha1_pos hwd
  · -- Odd prime q, odd m: Table 3
    intro hq_prime hq_odd hodd
    have hm3 : 3 ≤ m := by obtain ⟨t, ht⟩ := hodd; omega
    have hq3 : 3 ≤ q := by obtain ⟨r, hr⟩ := hq_odd; omega
    have hdim_eq : Module.finrank F C = 2 * m := by rw [hdim, if_pos hodd]
    set w1 := (q - 1) * q ^ (m - 1) - q ^ ((m - 1) / 2)
    set w2 := (q - 1) * q ^ (m - 1)
    set w3 := (q - 1) * q ^ (m - 1) + q ^ ((m - 1) / 2)
    have hpow_lt : q ^ ((m - 1) / 2) < q ^ (m - 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    have hpow_pos : 0 < q ^ ((m - 1) / 2) := by positivity
    have hw2_ge : q ^ (m - 1) ≤ w2 := by
      simp only [w2]; exact Nat.le_mul_of_pos_left _ (by omega)
    have hspec3 : ∀ c ∈ C, c ≠ 0 → hammingWt c = w1 ∨ hammingWt c = w2 ∨ hammingWt c = w3 := by
      intro c hc hc0
      change c ∈ tildeBchCode F α (q ^ m - 1) (delta2 q m) at hc
      rw [← (tildeBchCode_delta2_eq_trace hq hdeg hm2 hα hd2_pos).1] at hc
      obtain ⟨⟨a, b⟩, rfl⟩ := hc
      set h := (m - 1) / 2 + 1
      have h2h : 2 * h = m + 1 := by obtain ⟨t, ht⟩ := hodd; omega
      set f : K → F := fun x => Algebra.trace F K (a * x ^ (1 + q ^ h) + b * x)
      have hf0 : f 0 = 0 := by simp [f, zero_pow (by positivity)]
      set e := primRootEquiv hq hdeg hm2 hα
      have hwt_eq : hammingWt (traceMap2 F K α q m (a, b)) =
          (Finset.univ.filter (fun x : K => f x ≠ 0)).card := by
        unfold hammingWt
        refine Finset.card_bij (fun j _ => (e j).1)
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ heq => e.injective (Subtype.ext heq))
          (fun x hx => by
            have hfx := (Finset.mem_filter.mp hx).2
            have hx0 : x ≠ 0 := fun h0 => hfx (h0 ▸ hf0)
            refine ⟨e.symm ⟨x, hx0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              congrArg Subtype.val (e.apply_symm_apply _)⟩
            have hval : α ^ ((e.symm ⟨x, hx0⟩ : Fin (q ^ m - 1)) : ℕ) = x :=
              congrArg Subtype.val (e.apply_symm_apply _)
            simpa [traceMap2, f, h, hval] using hfx)
      rw [hwt_eq]
      have hqm : q ^ m = q * q ^ (m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ']
      have hq1 : (q - 1) * q ^ (m - 1) + q ^ (m - 1) = q ^ m := by
        rw [hqm, ← add_one_mul, Nat.sub_add_cancel (by omega)]
      by_cases ha : a = 0
      · have hb : b ≠ 0 := by
          intro hb0; subst ha; subst hb0; exact hc0 (by ext j; simp [traceMap2])
        have hf_eq : ∀ x : K, f x = Algebra.trace F K (b * x) := fun x => by simp [f, ha]
        have hz : (Finset.univ.filter (fun x : K => f x = 0)).card = q ^ (m - 1) := by
          simp_rw [hf_eq]; exact card_trace_eq hq hdeg (by omega) hb 0
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K)) (p := fun x => f x = 0)
        rw [Finset.card_univ, card_K_eq hq hdeg, hz] at htot
        simp only [← ne_eq] at htot
        exact Or.inr (Or.inl (by omega))
      · obtain ⟨hLa_bij, hN0_raw, hNnz_raw, _⟩ := odd_m_odd_prime_quad_count hq hq_prime hq_odd hdeg hm3 hodd hα ha
        have hN0 : (Finset.univ.filter (fun x : K => Algebra.trace F K (a * x ^ (1 + q ^ h)) = 0)).card =
            q ^ (m - 1) := hN0_raw
        have hNnz : ∀ c : F, c ≠ 0 →
            (Finset.univ.filter (fun x : K => Algebra.trace F K (a * x ^ (1 + q ^ h)) = c)).card + q ^ ((m - 1) / 2) =
              q ^ (m - 1) ∨
            (Finset.univ.filter (fun x : K => Algebra.trace F K (a * x ^ (1 + q ^ h)) = c)).card =
              q ^ (m - 1) + q ^ ((m - 1) / 2) := hNnz_raw
        obtain ⟨x0, hx0⟩ := hLa_bij.2 (-(b ^ (q ^ h)))
        have hx0' : a ^ (q ^ h) * x0 ^ q + a * x0 = -(b ^ (q ^ h)) := hx0
        set u := f x0
        have hshift : ∀ x : K, f (x + x0) = Algebra.trace F K (a * x ^ (1 + q ^ h)) + u := by
          intro x
          have hbil := trace_bilin_delta2 hq hdeg hm2 a x x0
          dsimp only at hbil
          have hx0_pow : x0 ^ (q ^ (2 * h)) = x0 ^ q := by
            rw [h2h, pow_succ, pow_mul, ← card_K_eq hq hdeg, FiniteField.pow_card]
          rw [hx0_pow] at hbil
          have hlin : Algebra.trace F K (b * x) = Algebra.trace F K (x ^ (q ^ h) * b ^ (q ^ h)) := by
            rw [← trace_frob_pow_eq hq hdeg (b * x) h, mul_pow, mul_comm]
          have htr0 : Algebra.trace F K (x ^ (q ^ h) * (a ^ (q ^ h) * x0 ^ q + a * x0)) +
              Algebra.trace F K (b * x) = 0 := by
            rw [hlin, ← map_add, ← mul_add, hx0', neg_add_cancel, mul_zero, map_zero]
          have hfx : f (x + x0) = Algebra.trace F K (a * (x + x0) ^ (1 + q ^ h)) +
              Algebra.trace F K (b * x) + Algebra.trace F K (b * x0) := by
            simp only [f, mul_add, map_add]; ring
          have hu_def : u = Algebra.trace F K (a * x0 ^ (1 + q ^ h)) + Algebra.trace F K (b * x0) := by
            simp only [u, f, map_add]
          linear_combination hfx + hbil + htr0 - hu_def
        have hcnt_zero : (Finset.univ.filter (fun x : K => f x = 0)).card =
            (Finset.univ.filter (fun x : K => Algebra.trace F K (a * x ^ (1 + q ^ h)) = -u)).card := by
          refine Finset.card_bij (fun x _ => x - x0) ?_ (fun _ _ _ _ h => sub_left_injective h) ?_
          · intro x hx
            have h0 : f x = 0 := (Finset.mem_filter.mp hx).2
            have hs := hshift (x - x0)
            rw [sub_add_cancel] at hs
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linear_combination h0 - hs⟩
          · intro y hy
            have h1 : Algebra.trace F K (a * y ^ (1 + q ^ h)) = -u := (Finset.mem_filter.mp hy).2
            refine ⟨y + x0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right y x0⟩
            rw [hshift y, h1, neg_add_cancel]
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K)) (p := fun x => f x = 0)
        rw [Finset.card_univ, card_K_eq hq hdeg, hcnt_zero] at htot
        simp only [← ne_eq] at htot
        by_cases hu0 : u = 0
        · rw [hu0, neg_zero, hN0] at htot
          exact Or.inr (Or.inl (by simp only [w2]; omega))
        · rcases hNnz (-u) (neg_ne_zero.mpr hu0) with hminus | hplus
          · exact Or.inr (Or.inr (by simp only [w3]; omega))
          · exact Or.inl (by simp only [w1]; omega)
    have hpl := pless_three_weights (n := q ^ m - 1) (q := q) (k := 2 * m) (w1 := w1) (w2 := w2) (w3 := w3)
      hq hq2 C hdim_eq (by omega) hdual3 (by omega) (by omega) (by omega) hspec3
    dsimp only at hpl
    obtain ⟨hc0, hc1, hc2, hc3, hco⟩ := hpl
    have hwd : weightDistIs C (tab3Rows q m) := by
      set t := (m - 1) / 2
      have hqt_pos : (q : ℚ) ^ t ≠ 0 := by positivity
      have hpow_m1 : (q : ℚ) ^ (m - 1) = (q : ℚ) ^ t * (q : ℚ) ^ t := by
        rw [← pow_add]; congr 1; obtain ⟨r, hr⟩ := hodd; omega
      have hpow_m : (q : ℚ) ^ m = (q : ℚ) * (q : ℚ) ^ (m - 1) := by
        rw [← pow_succ']; congr 1; omega
      have hpow_2m : (q : ℚ) ^ (2 * m) = (q : ℚ) ^ m * (q : ℚ) ^ m := by
        rw [← pow_add]; congr 1; omega
      have hpow_2m1 : (q : ℚ) ^ (2 * m - 1) = (q : ℚ) ^ m * (q : ℚ) ^ (m - 1) := by
        rw [← pow_add]; congr 1; omega
      have hpow_2m2 : (q : ℚ) ^ (2 * m - 2) = (q : ℚ) ^ (m - 1) * (q : ℚ) ^ (m - 1) := by
        rw [← pow_add]; congr 1; omega
      have hn_q : ((q ^ m - 1 : ℕ) : ℚ) = (q : ℚ) ^ m - 1 := by
        rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]; norm_num
      have hw1_q : (w1 : ℚ) = ((q : ℚ) - 1) * (q : ℚ) ^ (m - 1) - (q : ℚ) ^ t := by
        simp only [w1, t]
        have hle1 : q ^ ((m - 1) / 2) ≤ (q - 1) * q ^ (m - 1) := le_trans (le_of_lt hpow_lt) hw2_ge
        rw [Nat.cast_sub hle1, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q)]
        push_cast; rfl
      have hw2_q : (w2 : ℚ) = ((q : ℚ) - 1) * (q : ℚ) ^ (m - 1) := by
        simp only [w2]; rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q)]; push_cast; rfl
      have hw3_q : (w3 : ℚ) = ((q : ℚ) - 1) * (q : ℚ) ^ (m - 1) + (q : ℚ) ^ t := by
        simp only [w3, t]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q)]; push_cast; rfl
      have ha1 : (weightCount C w1 : ℚ) =
          ((q : ℚ) - 1) * ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) + (q : ℚ) ^ t) / 2 := by
        rw [hc1, hw1_q, hw2_q, hw3_q, hn_q, hpow_2m, hpow_2m1, hpow_2m2]
        field_simp [hqt_pos]; rw [hpow_m, hpow_m1]; ring
      have ha2 : (weightCount C w2 : ℚ) = ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) + 1) := by
        rw [hc2, hw1_q, hw2_q, hw3_q, hn_q, hpow_2m, hpow_2m1, hpow_2m2]
        field_simp [hqt_pos]; rw [hpow_m, hpow_m1]; ring
      have ha3 : (weightCount C w3 : ℚ) =
          ((q : ℚ) - 1) * ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) - (q : ℚ) ^ t) / 2 := by
        rw [hc3, hw1_q, hw2_q, hw3_q, hn_q, hpow_2m, hpow_2m1, hpow_2m2]
        field_simp [hqt_pos]; rw [hpow_m, hpow_m1]; ring
      refine ⟨?_, ?_⟩
      · intro p hp
        simp only [tab3Rows, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact hc0
        · exact ha1
        · exact ha2
        · exact ha3
      · intro w hw
        simp only [tab3Rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
        exact hco w hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
    refine ⟨?_, hwd⟩
    have hd2_eq : delta2 q m + 1 = w1 := by unfold delta2; simp only [w1]; omega
    rw [hd2_eq]
    have ha1_pos : (0 : ℚ) < ((q : ℚ) - 1) * ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) + (q : ℚ) ^ ((m - 1) / 2)) / 2 := by
      have h1 : (1 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 1 < q)
      have h2 : (1 : ℚ) < (q : ℚ) ^ m := by
        have : 1 < q ^ m := by have := two_lt_pow_sub_one hq2 hm2; omega
        exact_mod_cast this
      have h3 : (0 : ℚ) < (q : ℚ) - 1 := by linarith
      have h4 : (0 : ℚ) < (q : ℚ) ^ m - 1 := by linarith
      positivity
    exact hmin_of_wd w1 w2 w3 _ _ _ (by omega) (by omega) (by omega) ha1_pos hwd
  · -- Odd prime q, even m: Table 4
    intro hq_prime hq_odd heven
    have hq3 : 3 ≤ q := by obtain ⟨r, hr⟩ := hq_odd; omega
    have hdim_eq : Module.finrank F C = 3 * m / 2 := by
      rw [hdim, if_neg (Nat.not_odd_iff_even.mpr heven)]
    set w1 := (q - 1) * q ^ (m - 1) - q ^ ((m - 2) / 2)
    set w2 := (q - 1) * q ^ (m - 1)
    set w3 := (q - 1) * (q ^ (m - 1) + q ^ ((m - 2) / 2))
    have hpow_lt : q ^ ((m - 2) / 2) < q ^ (m - 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    have hpow_pos : 0 < q ^ ((m - 2) / 2) := by positivity
    have hw2_ge : q ^ (m - 1) ≤ w2 := by
      simp only [w2]; exact Nat.le_mul_of_pos_left _ (by omega)
    have hw2_lt_w3 : w2 < w3 := by
      simp only [w2, w3]; rw [mul_add]
      have : 0 < (q - 1) * q ^ ((m - 2) / 2) := Nat.mul_pos (by omega) hpow_pos
      omega
    have hpl := pless_three_weights (n := q ^ m - 1) (q := q) (k := 3 * m / 2) (w1 := w1) (w2 := w2) (w3 := w3)
      hq hq2 C hdim_eq (by omega) hdual3 (by omega) (by omega) hw2_lt_w3 (heven_spec heven)
    dsimp only at hpl
    obtain ⟨hc0, hc1, hc2, hc3, hco⟩ := hpl
    have hwd : weightDistIs C (tab4Rows q m) := by
      set t := (m - 2) / 2
      have hm_eq : m = 2 * t + 2 := by obtain ⟨r, hr⟩ := heven; omega
      have hqt_pos : (q : ℚ) ^ t ≠ 0 := by positivity
      have hq1_ne : (q : ℚ) - 1 ≠ 0 := by
        have : (3 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq3
        linarith
      have hq_ne : (q : ℚ) ≠ 0 := by positivity
      have hpow_m1 : (q : ℚ) ^ (m - 1) = (q : ℚ) * (q : ℚ) ^ t * (q : ℚ) ^ t := by
        rw [show (q : ℚ) * (q : ℚ) ^ t * (q : ℚ) ^ t = (q : ℚ) ^ (1 + t + t) by
          rw [pow_add, pow_add, pow_one]]
        congr 1; omega
      have hpow_m : (q : ℚ) ^ m = (q : ℚ) ^ 2 * (q : ℚ) ^ t * (q : ℚ) ^ t := by
        rw [show (q : ℚ) ^ 2 * (q : ℚ) ^ t * (q : ℚ) ^ t = (q : ℚ) ^ (2 + t + t) by
          rw [pow_add, pow_add]]
        congr 1; omega
      have hpow_m2 : (q : ℚ) ^ ((m + 2) / 2) = (q : ℚ) ^ 2 * (q : ℚ) ^ t := by
        rw [show (q : ℚ) ^ 2 * (q : ℚ) ^ t = (q : ℚ) ^ (2 + t) by rw [pow_add]]
        congr 1; omega
      have hpow_3m2 : (q : ℚ) ^ ((3 * m - 2) / 2) = (q : ℚ) ^ 2 * (q : ℚ) ^ t * (q : ℚ) ^ t * (q : ℚ) ^ t := by
        rw [show (q : ℚ) ^ 2 * (q : ℚ) ^ t * (q : ℚ) ^ t * (q : ℚ) ^ t = (q : ℚ) ^ (2 + t + t + t) by
          rw [pow_add, pow_add, pow_add]]
        congr 1; omega
      have hpow_k : (q : ℚ) ^ (3 * m / 2) = (q : ℚ) ^ 3 * (q : ℚ) ^ t * (q : ℚ) ^ t * (q : ℚ) ^ t := by
        rw [show (q : ℚ) ^ 3 * (q : ℚ) ^ t * (q : ℚ) ^ t * (q : ℚ) ^ t = (q : ℚ) ^ (3 + t + t + t) by
          rw [pow_add, pow_add, pow_add]]
        congr 1; omega
      have hpow_k1 : (q : ℚ) ^ (3 * m / 2 - 1) = (q : ℚ) ^ 2 * (q : ℚ) ^ t * (q : ℚ) ^ t * (q : ℚ) ^ t := by
        rw [show (q : ℚ) ^ 2 * (q : ℚ) ^ t * (q : ℚ) ^ t * (q : ℚ) ^ t = (q : ℚ) ^ (2 + t + t + t) by
          rw [pow_add, pow_add, pow_add]]
        congr 1; omega
      have hpow_k2 : (q : ℚ) ^ (3 * m / 2 - 2) = (q : ℚ) * (q : ℚ) ^ t * (q : ℚ) ^ t * (q : ℚ) ^ t := by
        rw [show (q : ℚ) * (q : ℚ) ^ t * (q : ℚ) ^ t * (q : ℚ) ^ t = (q : ℚ) ^ (1 + t + t + t) by
          rw [pow_add, pow_add, pow_add, pow_one]]
        congr 1; omega
      have hn_q : ((q ^ m - 1 : ℕ) : ℚ) = (q : ℚ) ^ m - 1 := by
        rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]; norm_num
      have hw1_q : (w1 : ℚ) = ((q : ℚ) - 1) * (q : ℚ) ^ (m - 1) - (q : ℚ) ^ t := by
        simp only [w1, t]
        have hle1 : q ^ ((m - 2) / 2) ≤ (q - 1) * q ^ (m - 1) := le_trans (le_of_lt hpow_lt) hw2_ge
        rw [Nat.cast_sub hle1, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q)]
        push_cast; rfl
      have hw2_q : (w2 : ℚ) = ((q : ℚ) - 1) * (q : ℚ) ^ (m - 1) := by
        simp only [w2]; rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q)]; push_cast; rfl
      have hw3_q : (w3 : ℚ) = ((q : ℚ) - 1) * ((q : ℚ) ^ (m - 1) + (q : ℚ) ^ t) := by
        simp only [w3, t]; rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ q)]; push_cast; rfl
      have hden1 : ((w2 : ℚ) - (w1 : ℚ)) * ((w3 : ℚ) - (w1 : ℚ)) = (q : ℚ) * ((q : ℚ) ^ t) ^ 2 := by
        rw [hw1_q, hw2_q, hw3_q]; ring
      have hden2 : ((w2 : ℚ) - (w1 : ℚ)) * ((w3 : ℚ) - (w2 : ℚ)) = ((q : ℚ) - 1) * ((q : ℚ) ^ t) ^ 2 := by
        rw [hw1_q, hw2_q, hw3_q]; ring
      have hden3 : ((w3 : ℚ) - (w1 : ℚ)) * ((w3 : ℚ) - (w2 : ℚ)) = (q : ℚ) * ((q : ℚ) - 1) * ((q : ℚ) ^ t) ^ 2 := by
        rw [hw1_q, hw2_q, hw3_q]; ring
      have ha1 : (weightCount C w1 : ℚ) =
          ((q : ℚ) - 1) * ((q : ℚ) ^ ((3 * m - 2) / 2) - (q : ℚ) ^ t) := by
        rw [hc1, hden1, hw2_q, hw3_q, hn_q, hpow_k, hpow_k1, hpow_k2, hpow_3m2, hpow_m1, hpow_m]
        field_simp [hqt_pos, hq_ne]; ring
      have ha2 : (weightCount C w2 : ℚ) = (q : ℚ) ^ m - 1 := by
        rw [hc2, hden2, hw1_q, hw3_q, hn_q, hpow_k, hpow_k1, hpow_k2, hpow_m1, hpow_m]
        field_simp [hqt_pos, hq1_ne]; ring
      have ha3 : (weightCount C w3 : ℚ) =
          (q : ℚ) ^ t * ((q : ℚ) ^ m - (q : ℚ) ^ ((m + 2) / 2) + (q : ℚ) - 1) := by
        rw [hc3, hden3, hw1_q, hw2_q, hn_q, hpow_k, hpow_k1, hpow_k2, hpow_m2, hpow_m1, hpow_m]
        field_simp [hqt_pos, hq1_ne, hq_ne]; ring
      refine ⟨?_, ?_⟩
      · intro p hp
        simp only [tab4Rows, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact hc0
        · exact ha1
        · exact ha2
        · exact ha3
      · intro w hw
        simp only [tab4Rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
        exact hco w hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
    refine ⟨?_, hwd⟩
    have hd2_eq : delta2 q m + 1 = w1 := by
      unfold delta2; simp only [w1]
      have hdiv : (m - 1) / 2 = (m - 2) / 2 := by obtain ⟨r, hr⟩ := heven; omega
      rw [hdiv]; omega
    rw [hd2_eq]
    have ha1_pos : (0 : ℚ) < ((q : ℚ) - 1) * ((q : ℚ) ^ ((3 * m - 2) / 2) - (q : ℚ) ^ ((m - 2) / 2)) := by
      have h1 : (1 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 1 < q)
      have h2 : (q : ℚ) ^ ((m - 2) / 2) < (q : ℚ) ^ ((3 * m - 2) / 2) := by
        have : q ^ ((m - 2) / 2) < q ^ ((3 * m - 2) / 2) := Nat.pow_lt_pow_right (by omega) (by omega)
        exact_mod_cast this
      have h3 : (0 : ℚ) < (q : ℚ) - 1 := by linarith
      have h4 : (0 : ℚ) < (q : ℚ) ^ ((3 * m - 2) / 2) - (q : ℚ) ^ ((m - 2) / 2) := by linarith
      positivity
    exact hmin_of_wd w1 w2 w3 _ _ _ (by omega) (by omega) hw2_lt_w3 ha1_pos hwd

-- Theorem 7 (claim_8)
def claim_8 : Prop :=
  ∀ (q m : ℕ) (hm : 1 < m) (hd2 : 2 ≤ delta2 q m)
    (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (α : K),
    Fintype.card F = q → Module.finrank F K = m → IsPrimitiveRoot α (q ^ m - 1) →
    let C := bchCode F α (q ^ m - 1) (delta2 q m)
    (∃ d : ℕ, hasParams C (if Odd m then 2 * m + 1 else 3 * m / 2 + 1) d ∧ delta2 q m ≤ d) ∧
    (Nat.Prime q → hasMinDist C (delta2 q m))

theorem prove_claim_8 : claim_8 := by
  classical
  intro q m hm hd2 F K _ _ _ _ _ α hq hdeg hα
  dsimp only
  set C := bchCode F α (q ^ m - 1) (delta2 q m)
  have hq2 : 2 ≤ q := q_ge_two_of_card hq
  have hm2 : 2 ≤ m := by omega
  have hd2_pos : 1 ≤ delta2 q m := by omega
  obtain ⟨_, hd2_lt_d1, _, hcard_odd, hcard_even⟩ := lemma3_full hq2 hm2
  have hd2_lt : delta2 q m < q ^ m - 1 := lt_trans hd2_lt_d1 (delta1_bounds hq2 hm2).2
  have hdim : Module.finrank F C = if Odd m then 2 * m + 1 else 3 * m / 2 + 1 := by
    rw [finrank_bchCode hq hdeg hm2 hα (delta2 q m)]
    have hc := biUnion_card_delta2 hq2 hm2 hd2_pos
    split_ifs with hodd
    · rw [hcard_odd hodd] at hc; omega
    · have heven : Even m := Nat.not_odd_iff_even.mp hodd
      rw [hcard_even heven] at hc
      obtain ⟨t, ht⟩ := heven; omega
  have hdim_pos : 0 < Module.finrank F C := by rw [hdim]; split_ifs <;> omega
  have hbch_lb : ∀ c ∈ C, c ≠ 0 → delta2 q m ≤ hammingWt c :=
    fun c hc hc0 => bch_bound_bchCode hq hdeg hm2 hα hd2_pos hc hc0
  refine ⟨?_, ?_⟩
  · obtain ⟨d, hd⟩ := exists_hasMinDist_of_finrank_pos C hdim_pos
    exact ⟨d, ⟨hdim, hd⟩, by obtain ⟨c, hc, hc0, hcw⟩ := hd.2; rw [← hcw]; exact hbch_lb c hc hc0⟩
  · intro hq_prime
    refine ⟨hbch_lb, ?_⟩
    set e := primRootEquiv hq hdeg hm2 hα
    have hqm : q ^ m = q * q ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ']
    have hq1 : (q - 1) * q ^ (m - 1) + q ^ (m - 1) = q ^ m := by
      rw [hqm, ← add_one_mul, Nat.sub_add_cancel (by omega)]
    rcases Nat.even_or_odd m with heven | hodd
    · -- Even m (works for ALL q ≥ 2!): pick a with a^(q^h) + a ≠ 0, b = 0, c = -1
      set h := m / 2
      have h2h : 2 * h = m := by obtain ⟨t, ht⟩ := heven; omega
      have hh_eq : (m - 1) / 2 + 1 = h := by obtain ⟨t, ht⟩ := heven; omega
      have hex_a : ∃ a : K, a ^ (q ^ h) + a ≠ 0 := by
        set P : Polynomial K := Polynomial.X ^ (q ^ h) + Polynomial.X
        have hqh2 : 2 ≤ q ^ h := by
          calc 2 ≤ q := hq2
            _ = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ h := Nat.pow_le_pow_right (by omega) (by omega)
        have hP0 : P ≠ 0 := by
          intro h0
          have hc := congrArg (fun p : Polynomial K => p.coeff (q ^ h)) h0
          simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_X, show q ^ h ≠ 1 by omega, show 1 ≠ q ^ h by omega] at hc
        have hlt : P.roots.toFinset.card < (Finset.univ : Finset K).card := by
          rw [Finset.card_univ, card_K_eq hq hdeg]
          have hdegP : P.natDegree ≤ q ^ h := by
            refine le_trans (Polynomial.natDegree_add_le _ _) ?_
            simp [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]; omega
          have h1 : P.roots.toFinset.card ≤ q ^ h :=
            le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' P) hdegP)
          have h2 : q ^ h < q ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
          omega
        obtain ⟨a, _, ha_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        refine ⟨a, fun h0 => ha_not ?_⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
        simp [P, h0]
      obtain ⟨a, ha⟩ := hex_a
      set cw := traceMap2Const F K α q m (a, 0, -1)
      have hcw_mem : cw ∈ C := by
        change cw ∈ bchCode F α (q ^ m - 1) (delta2 q m)
        rw [← bchCode_delta2_eq_trace hq hdeg hm2 hα hd2_pos]; exact ⟨(a, 0, -1), rfl⟩
      have hcw_wt : hammingWt cw = delta2 q m := by
        have hzeros : (Finset.univ.filter (fun j : Fin (q ^ m - 1) => cw j = 0)).card =
            (Finset.univ.filter (fun x : K => Algebra.trace F K (a * x ^ (1 + q ^ h)) = 1)).card := by
          refine Finset.card_bij (fun j _ => (e j).1) ?_ (fun _ _ _ _ heq => e.injective (Subtype.ext heq)) ?_
          · intro j hj
            have h0 := (Finset.mem_filter.mp hj).2
            simp only [cw, traceMap2Const, LinearMap.coe_mk, AddHom.coe_mk, zero_mul, add_zero, hh_eq] at h0
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            change Algebra.trace F K (a * (α ^ (j : ℕ)) ^ (1 + q ^ h)) = 1
            linear_combination h0
          · intro x hx
            have h1 : Algebra.trace F K (a * x ^ (1 + q ^ h)) = 1 := (Finset.mem_filter.mp hx).2
            have hx0 : x ≠ 0 := fun h0 => by subst h0; simp [zero_pow (by positivity)] at h1
            refine ⟨e.symm ⟨x, hx0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              congrArg Subtype.val (e.apply_symm_apply _)⟩
            have hval : α ^ ((e.symm ⟨x, hx0⟩ : Fin (q ^ m - 1)) : ℕ) = x :=
              congrArg Subtype.val (e.apply_symm_apply _)
            simp only [cw, traceMap2Const, LinearMap.coe_mk, AddHom.coe_mk, zero_mul, add_zero, hh_eq, hval, h1]
            ring
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (q ^ m - 1))))
          (p := fun j => cw j = 0)
        rw [Finset.card_univ, Fintype.card_fin, hzeros] at htot
        have hN1 : (Finset.univ.filter (fun x : K => Algebra.trace F K (a * x ^ (1 + q ^ h)) = 1)).card =
            q ^ (m - 1) + q ^ (h - 1) := (even_m_quad_count hq hdeg hm2 heven hα ha).2 1 one_ne_zero
        rw [hN1] at htot
        have hwt_eq : hammingWt cw = (Finset.univ.filter (fun j : Fin (q ^ m - 1) => ¬ cw j = 0)).card := by
          unfold hammingWt; congr 1
        rw [hwt_eq]
        have hdiv : (m - 1) / 2 = h - 1 := by obtain ⟨t, ht⟩ := heven; omega
        unfold delta2 at hd2 ⊢
        rw [hdiv] at hd2 ⊢
        omega
      have hcw_ne0 : cw ≠ 0 := by
        intro h0; rw [h0] at hcw_wt; unfold hammingWt at hcw_wt; simp at hcw_wt; omega
      exact ⟨cw, hcw_mem, hcw_ne0, hcw_wt⟩
    · -- Odd m
      have hm3 : 3 ≤ m := by obtain ⟨t, ht⟩ := hodd; omega
      rcases hq_prime.eq_two_or_odd' with rfl | hq_odd
      · -- q = 2, odd m: pick weight-w3 codeword from Table 1, add all-1s vector!
        have hthm4 := (prove_claim_5 2 m hm hd2 F K α hq hdeg hα).2.1 rfl hodd
        set w3 := 2 ^ (m - 1) + 2 ^ ((m - 1) / 2)
        have ha3 : (weightCount (tildeBchCode F α (2 ^ m - 1) (delta2 2 m)) w3 : ℚ) =
            ((2 : ℚ) ^ m - 1) * ((2 : ℚ) ^ ((m - 1) / 2) - 1) * (2 : ℚ) ^ ((m - 3) / 2) :=
          hthm4.2.1 (w3, _) (by simp [tab1Rows, w3])
        have ha3_pos : 0 < weightCount (tildeBchCode F α (2 ^ m - 1) (delta2 2 m)) w3 := by
          have h1 : (1 : ℚ) < (2 : ℚ) ^ m := by
            have : 1 < 2 ^ m := by have := two_lt_pow_sub_one (by omega : 2 ≤ 2) hm2; omega
            exact_mod_cast this
          have h2 : (1 : ℚ) < (2 : ℚ) ^ ((m - 1) / 2) := by
            have : 1 < 2 ^ ((m - 1) / 2) := by
              calc 1 < 2 ^ 1 := by norm_num
                _ ≤ 2 ^ ((m - 1) / 2) := Nat.pow_le_pow_right (by omega) (by omega)
            exact_mod_cast this
          have hpos_q : (0 : ℚ) < ((2 : ℚ) ^ m - 1) * ((2 : ℚ) ^ ((m - 1) / 2) - 1) * (2 : ℚ) ^ ((m - 3) / 2) := by
            have : (0 : ℚ) < (2 : ℚ) ^ m - 1 := by linarith
            have : (0 : ℚ) < (2 : ℚ) ^ ((m - 1) / 2) - 1 := by linarith
            positivity
          have : (0 : ℚ) < (weightCount (tildeBchCode F α (2 ^ m - 1) (delta2 2 m)) w3 : ℚ) := by linarith
          exact_mod_cast this
        unfold weightCount at ha3_pos
        obtain ⟨u, hu⟩ := Finset.card_pos.mp ha3_pos
        have ⟨huC, huw⟩ := (Finset.mem_filter.mp hu).2
        have hone_mem : (fun _ : Fin (2 ^ m - 1) => (1 : F)) ∈ C := by
          change (fun _ : Fin (2 ^ m - 1) => (1 : F)) ∈ bchCode F α (2 ^ m - 1) (delta2 2 m)
          rw [← bchCode_delta2_eq_trace hq hdeg hm2 hα hd2_pos]; exact ⟨(0, 0, 1), by ext j; simp [traceMap2Const]⟩
        have hu_mem : u ∈ C := dvd_trans (dvd_mul_left _ _) huC
        set cw := u + (fun _ : Fin (2 ^ m - 1) => (1 : F))
        have hcw_mem : cw ∈ C := C.add_mem hu_mem hone_mem
        have hcw_wt : hammingWt cw = delta2 2 m := by
          have hcomp : Finset.univ.filter (fun j : Fin (2 ^ m - 1) => cw j ≠ 0) =
              Finset.univ.filter (fun j : Fin (2 ^ m - 1) => ¬ u j ≠ 0) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, cw, Pi.add_apply]
            by_cases huj : u j = 0
            · simp [huj]
            · have h1 := eq_one_of_card_two_ne_zero hq huj
              have h11 : (1 : F) + 1 = 0 := by
                rw [← two_mul, show (2 : F) = ((2 : ℕ) : F) by norm_num, ← hq,
                  FiniteField.cast_card_eq_zero F, zero_mul]
              simp [h1, h11]
          have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 ^ m - 1))))
            (p := fun j => u j ≠ 0)
          rw [Finset.card_univ, Fintype.card_fin] at htot
          have huw' : (Finset.univ.filter (fun j : Fin (2 ^ m - 1) => u j ≠ 0)).card = w3 := by
            unfold hammingWt at huw; exact huw
          have hcw' : hammingWt cw = (Finset.univ.filter (fun j : Fin (2 ^ m - 1) => ¬ u j ≠ 0)).card := by
            unfold hammingWt; rw [← hcomp]
          rw [hcw']
          unfold delta2; simp only [w3] at huw'; omega
        have hcw_ne0 : cw ≠ 0 := by
          intro h0; rw [h0] at hcw_wt; unfold hammingWt at hcw_wt; simp at hcw_wt; omega
        exact ⟨cw, hcw_mem, hcw_ne0, hcw_wt⟩
      · -- Odd prime q, odd m: pick c0 ≠ 0 with N(c0) = q^(m-1) + q^((m-1)/2) for a = 1!
        obtain ⟨_, _, _, ⟨c0, hc0_ne, hNc0⟩⟩ :=
          odd_m_odd_prime_quad_count hq hq_prime hq_odd hdeg hm3 hodd hα (a := 1) one_ne_zero
        set cw := traceMap2Const F K α q m (1, 0, -c0)
        have hcw_mem : cw ∈ C := by
          change cw ∈ bchCode F α (q ^ m - 1) (delta2 q m)
          rw [← bchCode_delta2_eq_trace hq hdeg hm2 hα hd2_pos]; exact ⟨(1, 0, -c0), rfl⟩
        have hcw_wt : hammingWt cw = delta2 q m := by
          have hzeros : (Finset.univ.filter (fun j : Fin (q ^ m - 1) => cw j = 0)).card =
              (Finset.univ.filter (fun x : K => Algebra.trace F K (1 * x ^ (1 + q ^ ((m - 1) / 2 + 1))) = c0)).card := by
            refine Finset.card_bij (fun j _ => (e j).1) ?_ (fun _ _ _ _ heq => e.injective (Subtype.ext heq)) ?_
            · intro j hj
              have h0 := (Finset.mem_filter.mp hj).2
              simp only [cw, traceMap2Const, LinearMap.coe_mk, AddHom.coe_mk, zero_mul, add_zero] at h0
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              change Algebra.trace F K (1 * (α ^ (j : ℕ)) ^ (1 + q ^ ((m - 1) / 2 + 1))) = c0
              linear_combination h0
            · intro x hx
              have h1 := (Finset.mem_filter.mp hx).2
              have hx0 : x ≠ 0 := fun h0 => by
                subst h0; simp [zero_pow (by positivity)] at h1; exact hc0_ne h1.symm
              refine ⟨e.symm ⟨x, hx0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                congrArg Subtype.val (e.apply_symm_apply _)⟩
              have hval : α ^ ((e.symm ⟨x, hx0⟩ : Fin (q ^ m - 1)) : ℕ) = x :=
                congrArg Subtype.val (e.apply_symm_apply _)
              simp only [cw, traceMap2Const, LinearMap.coe_mk, AddHom.coe_mk, zero_mul, add_zero, hval, h1]
              ring
          have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (q ^ m - 1))))
            (p := fun j => cw j = 0)
          rw [Finset.card_univ, Fintype.card_fin, hzeros, hNc0] at htot
          have hwt_eq : hammingWt cw = (Finset.univ.filter (fun j : Fin (q ^ m - 1) => ¬ cw j = 0)).card := by
            unfold hammingWt; congr 1
          rw [hwt_eq]
          unfold delta2; omega
        have hcw_ne0 : cw ≠ 0 := by
          intro h0; rw [h0] at hcw_wt; unfold hammingWt at hcw_wt; simp at hcw_wt; omega
        exact ⟨cw, hcw_mem, hcw_ne0, hcw_wt⟩


-- Block E: Open claims (Theorems 9, 10, 11, 13)

def tab7Rows (m : ℕ) : List (ℕ × ℚ) :=
  [ (0, 1),
    (2 ^ (m - 1) - 2 ^ ((m + 1) / 2),
      ((2 : ℚ) ^ m - 1) * (2 : ℚ) ^ ((m - 5) / 2) * ((2 : ℚ) ^ ((m - 3) / 2) + 1) * ((2 : ℚ) ^ (m - 1) - 1) / 3),
    (2 ^ (m - 1) - 2 ^ ((m - 1) / 2),
      ((2 : ℚ) ^ m - 1) * (2 : ℚ) ^ ((m - 3) / 2) * ((2 : ℚ) ^ ((m - 1) / 2) + 1) * (5 * (2 : ℚ) ^ (m - 1) + 4) / 3),
    (2 ^ (m - 1),
      ((2 : ℚ) ^ m - 1) * (9 * (2 : ℚ) ^ (2 * m - 4) + 3 * (2 : ℚ) ^ (m - 3) + 1)),
    (2 ^ (m - 1) + 2 ^ ((m - 1) / 2),
      ((2 : ℚ) ^ m - 1) * (2 : ℚ) ^ ((m - 3) / 2) * ((2 : ℚ) ^ ((m - 1) / 2) - 1) * (5 * (2 : ℚ) ^ (m - 1) + 4) / 3),
    (2 ^ (m - 1) + 2 ^ ((m + 1) / 2),
      ((2 : ℚ) ^ m - 1) * (2 : ℚ) ^ ((m - 5) / 2) * ((2 : ℚ) ^ ((m - 3) / 2) - 1) * ((2 : ℚ) ^ (m - 1) - 1) / 3) ]

def tab8Rows (m : ℕ) : List (ℕ × ℚ) :=
  [ (0, 1),
    (2 ^ (m - 1) - 2 ^ (m / 2),
      ((2 : ℚ) ^ (m / 2) - 1) * ((2 : ℚ) ^ (m - 3) + (2 : ℚ) ^ ((m - 4) / 2)) * ((2 : ℚ) ^ (m + 1) + (2 : ℚ) ^ (m / 2) - 1) / 3),
    (2 ^ (m - 1) - 2 ^ ((m - 2) / 2),
      ((2 : ℚ) ^ (m / 2) - 1) * ((2 : ℚ) ^ (m - 1) + (2 : ℚ) ^ ((m - 2) / 2)) * ((2 : ℚ) ^ m + (2 : ℚ) ^ ((m + 2) / 2) + 4) / 3),
    (2 ^ (m - 1),
      ((2 : ℚ) ^ (m / 2) - 1) * ((2 : ℚ) ^ (2 * m - 1) + (2 : ℚ) ^ ((3 * m - 4) / 2) - (2 : ℚ) ^ (m - 2) + (2 : ℚ) ^ (m / 2) + 1)),
    (2 ^ (m - 1) + 2 ^ ((m - 2) / 2),
      ((2 : ℚ) ^ (m / 2) - 1) * ((2 : ℚ) ^ (m - 1) - (2 : ℚ) ^ ((m - 2) / 2)) * ((2 : ℚ) ^ m + (2 : ℚ) ^ ((m + 2) / 2) + 4) / 3),
    (2 ^ (m - 1) + 2 ^ (m / 2),
      ((2 : ℚ) ^ (m / 2) - 1) * ((2 : ℚ) ^ (m - 3) - (2 : ℚ) ^ ((m - 4) / 2)) * ((2 : ℚ) ^ (m + 1) + (2 : ℚ) ^ (m / 2) - 1) / 3) ]

def tab9Rows (q m : ℕ) : List (ℕ × ℚ) :=
  [ (0, 1),
    ((q - 1) * q ^ (m - 1) - q ^ (m / 2),
      ((q : ℚ) ^ m - 1) * (((q : ℚ) ^ 2 - 1) * ((q : ℚ) ^ ((3 * m - 6) / 2) + (q : ℚ) ^ (m - 2)) +
        2 * ((q : ℚ) ^ ((m - 2) / 2) - 1) * ((q : ℚ) ^ (m - 3) + (q : ℚ) ^ ((m - 4) / 2))) / (2 * ((q : ℚ) + 1))),
    ((q - 1) * (q ^ (m - 1) - q ^ ((m - 2) / 2)),
      (q : ℚ) * ((q : ℚ) ^ (m / 2) + 1) * ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) + ((q : ℚ) - 1) * (q : ℚ) ^ ((m - 2) / 2)) / (2 * ((q : ℚ) + 1))),
    ((q - 1) * q ^ (m - 1) - q ^ ((m - 2) / 2),
      ((q : ℚ) ^ (m + 1) - 2 * (q : ℚ) ^ m + (q : ℚ)) * ((q : ℚ) ^ (m / 2) - 1) * ((q : ℚ) ^ (m - 1) + (q : ℚ) ^ ((m - 2) / 2)) / 2),
    ((q - 1) * q ^ (m - 1),
      ((q : ℚ) ^ m - 1) * (1 + (q : ℚ) ^ ((3 * m - 2) / 2) - (q : ℚ) ^ ((3 * m - 4) / 2) + 2 * (q : ℚ) ^ ((3 * m - 6) / 2) - (q : ℚ) ^ (m - 2))),
    ((q - 1) * q ^ (m - 1) + q ^ ((m - 2) / 2),
      (q : ℚ) * ((q : ℚ) ^ (m / 2) + 1) * ((q : ℚ) ^ m - 1) * ((q : ℚ) - 1) * ((q : ℚ) ^ (m - 1) - (q : ℚ) ^ ((m - 2) / 2)) / (2 * ((q : ℚ) + 1))),
    ((q - 1) * (q ^ (m - 1) + q ^ ((m - 2) / 2)),
      ((q : ℚ) ^ (m + 1) - 2 * (q : ℚ) ^ m + (q : ℚ)) * ((q : ℚ) ^ (m / 2) - 1) * ((q : ℚ) ^ (m - 1) - ((q : ℚ) - 1) * (q : ℚ) ^ ((m - 2) / 2)) / (2 * ((q : ℚ) - 1))),
    ((q - 1) * q ^ (m - 1) + q ^ (m / 2),
      (q : ℚ) ^ ((m - 2) / 2) * ((q : ℚ) ^ m - 1) * ((q : ℚ) - 1) * ((q : ℚ) ^ (m - 2) - (q : ℚ) ^ ((m - 2) / 2)) / 2),
    ((q - 1) * (q ^ (m - 1) + q ^ (m / 2)),
      ((q : ℚ) ^ ((m - 2) / 2) - 1) * ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 3) - ((q : ℚ) - 1) * (q : ℚ) ^ ((m - 4) / 2)) / ((q : ℚ) ^ 2 - 1)) ]

def tab10Rows (q m : ℕ) : List (ℕ × ℚ) :=
  [ (0, 1),
    ((q - 1) * q ^ (m - 1) - q ^ ((m + 1) / 2),
      ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 3) + (q : ℚ) ^ ((m - 3) / 2)) * ((q : ℚ) ^ (m - 1) - 1) / (2 * ((q : ℚ) + 1))),
    ((q - 1) * (q ^ (m - 1) - q ^ ((m - 1) / 2)),
      ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) + (q : ℚ) ^ ((m - 1) / 2)) * ((q : ℚ) ^ (m - 2) + ((q : ℚ) - 1) * (q : ℚ) ^ ((m - 3) / 2)) / 2),
    ((q - 1) * q ^ (m - 1) - q ^ ((m - 1) / 2),
      ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 2) + (q : ℚ) ^ ((m - 3) / 2)) *
        ((q : ℚ) ^ (m + 3) - (q : ℚ) ^ (m + 2) - (q : ℚ) ^ (m - 1) - (q : ℚ) ^ ((m + 3) / 2) + (q : ℚ) ^ ((m - 1) / 2) + (q : ℚ) ^ 3) / (2 * ((q : ℚ) + 1))),
    ((q - 1) * q ^ (m - 1),
      ((q : ℚ) ^ m - 1) * (1 + ((q : ℚ) ^ 2 - (q : ℚ) + 1) * (q : ℚ) ^ (m - 3) + ((q : ℚ) - 1) * (q : ℚ) ^ (2 * m - 4) +
        ((q : ℚ) - 2) * (q : ℚ) ^ (2 * m - 2) + (q : ℚ) ^ (2 * m - 1))),
    ((q - 1) * q ^ (m - 1) + q ^ ((m - 1) / 2),
      ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 2) - (q : ℚ) ^ ((m - 3) / 2)) *
        ((q : ℚ) ^ (m + 3) - (q : ℚ) ^ (m + 2) - (q : ℚ) ^ (m - 1) + (q : ℚ) ^ ((m + 3) / 2) - (q : ℚ) ^ ((m - 1) / 2) + (q : ℚ) ^ 3) / (2 * ((q : ℚ) + 1))),
    ((q - 1) * (q ^ (m - 1) + q ^ ((m - 1) / 2)),
      ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) - (q : ℚ) ^ ((m - 1) / 2)) * ((q : ℚ) ^ (m - 2) - ((q : ℚ) - 1) * (q : ℚ) ^ ((m - 3) / 2)) / 2),
    ((q - 1) * q ^ (m - 1) + q ^ ((m + 1) / 2),
      ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 3) - (q : ℚ) ^ ((m - 3) / 2)) * ((q : ℚ) ^ (m - 1) - 1) / (2 * ((q : ℚ) + 1))) ]

-- Theorem 9 (claim_9, open)
def claim_9 : Prop :=
  ∀ (q m : ℕ) (hm : 4 ≤ m)
    (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (α : K),
    Fintype.card F = q → Module.finrank F K = m → IsPrimitiveRoot α (q ^ m - 1) →
    let C := tildeBchCode F α (q ^ m - 1) (delta3 q m)
    (∃ d : ℕ, hasParams C (if Odd m then 3 * m else 5 * m / 2) d ∧ delta3 q m + 1 ≤ d) ∧
    (q = 2 → Odd m → hasMinDist C (delta3 2 m + 1) ∧ weightDistIs C (tab7Rows m)) ∧
    (q = 2 → Even m → hasMinDist C (delta3 2 m + 1) ∧ weightDistIs C (tab8Rows m)) ∧
    (Nat.Prime q → Odd q → Even m → hasMinDist C (delta3 q m + 1) ∧ weightDistIs C (tab9Rows q m)) ∧
    (Nat.Prime q → Odd q → Odd m → 5 ≤ m → hasMinDist C (delta3 q m + 1) ∧ weightDistIs C (tab10Rows q m))

-- Theorem 10 (claim_10, open)
def claim_10 : Prop :=
  ∀ (m : ℕ) (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (α : K),
    Fintype.card F = 2 → Module.finrank F K = m → IsPrimitiveRoot α (2 ^ m - 1) →
    (Odd m → 5 ≤ m → hasMinDist (dualCode (tildeBchCode F α (2 ^ m - 1) (delta3 2 m))) 7) ∧
    (Even m → 6 ≤ m → hasMinDist (dualCode (tildeBchCode F α (2 ^ m - 1) (delta3 2 m))) 5)

-- Theorem 11 (claim_11, open)
def claim_11 : Prop :=
  ∀ (q m : ℕ) (hm : 4 ≤ m)
    (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (α : K),
    Fintype.card F = q → Module.finrank F K = m → IsPrimitiveRoot α (q ^ m - 1) →
    hasParams (bchCode F α (q ^ m - 1) (delta3 q m))
      (if Odd m then 3 * m + 1 else 5 * m / 2 + 1) (delta3 q m)

-- Theorem 13 (claim_13, open)
def claim_13 : Prop :=
  ∀ (m : ℕ) (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (α : K),
    Fintype.card F = 2 → Module.finrank F K = m → IsPrimitiveRoot α (2 ^ m - 1) →
    (Odd m → 5 ≤ m → hasMinDist (dualCode (bchCode F α (2 ^ m - 1) (delta3 2 m))) 8) ∧
    (Even m → 6 ≤ m → hasMinDist (dualCode (bchCode F α (2 ^ m - 1) (delta3 2 m))) 6)

-- Block F: 3 Refutations (Section 1 coset claim, Theorem 5, Section 5 secret sharing Eq. 12)

-- Section 1 coset claim (claim_1, FALSE)
def claim_1 : Prop :=
  ∀ (q m δ δ' : ℕ) (hm : 1 < m) (hδ1 : 2 ≤ δ) (hδ2 : δ < q ^ m - 1)
    (hδ'1 : 2 ≤ δ') (hδ'2 : δ' < q ^ m - 1) (hne : δ ≠ δ') (hcos : δ' ∈ qCoset q m δ)
    (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (α : K),
    Fintype.card F = q → Module.finrank F K = m → IsPrimitiveRoot α (q ^ m - 1) →
    bchCode F α (q ^ m - 1) δ = bchCode F α (q ^ m - 1) δ'

theorem refute_claim_1 : ¬ claim_1 := by
  intro hclaim
  let p : Polynomial (ZMod 2) := Polynomial.X ^ 3 + Polynomial.X + 1
  have hz2 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  have hp_deg : p.natDegree = 3 := by
    have h1 : (Polynomial.X ^ 3 : Polynomial (ZMod 2)).natDegree = 3 := Polynomial.natDegree_X_pow 3
    have h2 : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree < 3 := by
      refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) ?_
      simp [Polynomial.natDegree_X]
    rw [show p = Polynomial.X ^ 3 + (Polynomial.X + 1) by ring,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
  have hp_mon : p.Monic := by
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hp_deg]
    simp [p, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  have hp_no_root : ∀ x : ZMod 2, p.eval x ≠ 0 := by
    intro x
    rcases hz2 x with rfl | rfl <;>
      (dsimp only [p]; simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]; decide)
  have hp_irr : Irreducible p := by
    refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
    intro f g hfg
    have hne0 : p ≠ 0 := hp_mon.ne_zero
    have hf0 : f ≠ 0 := fun h => hne0 (by rw [hfg, h, zero_mul])
    have hg0 : g ≠ 0 := fun h => hne0 (by rw [hfg, h, mul_zero])
    have hdeg : f.natDegree + g.natDegree = 3 := by
      rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, hp_deg]
    by_cases hf1 : f.natDegree = 0
    · left
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hf0, hf1]; rfl
    · by_cases hg1 : g.natDegree = 0
      · right
        rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hg0, hg1]; rfl
      · exfalso
        have hone : f.natDegree = 1 ∨ g.natDegree = 1 := by omega
        have hroot_of_deg1 : ∀ r : Polynomial (ZMod 2), r ∣ p → r.natDegree = 1 → False := by
          intro r hr hr1
          set c0 : ZMod 2 := r.coeff 0
          have hr_eq : r = Polynomial.C (r.coeff 1) * Polynomial.X + Polynomial.C c0 :=
            Polynomial.eq_X_add_C_of_natDegree_le_one (by omega)
          have hc1 : r.coeff 1 ≠ 0 := by
            intro h0
            have hlc0 : r.leadingCoeff = 0 := by
              change r.coeff r.natDegree = 0; rw [hr1]; exact h0
            have hr0 := Polynomial.leadingCoeff_eq_zero.mp hlc0
            rw [hr0] at hr1; simp at hr1
          have hc1_one : r.coeff 1 = 1 := by
            have : ∀ u : ZMod 2, u ≠ 0 → u = 1 := by decide
            exact this (r.coeff 1) hc1
          have hxr : r.eval c0 = 0 := by
            rw [hr_eq, hc1_one]
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, one_mul]
            have : ∀ u : ZMod 2, u + u = 0 := by decide
            exact this c0
          obtain ⟨q', hq'⟩ := hr
          have hpr : p.eval c0 = 0 := by rw [hq', Polynomial.eval_mul, hxr, zero_mul]
          exact hp_no_root c0 hpr
        rcases hone with hf | hg
        · exact hroot_of_deg1 f ⟨g, hfg⟩ hf
        · exact hroot_of_deg1 g ⟨f, by rw [hfg, mul_comm]⟩ hg
  letI : Fact (Irreducible p) := ⟨hp_irr⟩
  let K := AdjoinRoot p
  let pb := AdjoinRoot.powerBasis hp_mon.ne_zero
  have hfin : Module.finrank (ZMod 2) K = 3 := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hp_deg]
  letI : Fintype K := Fintype.ofEquiv (Fin pb.dim → ZMod 2) pb.basis.equivFun.symm
  have hcardK : Fintype.card K = 8 := by
    have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
    rw [ZMod.card 2, hfin] at hc; norm_num at hc; exact hc
  let α : K := AdjoinRoot.root p
  have hα_rel : α ^ 3 + α + 1 = 0 := by
    have h : Polynomial.eval₂ (AdjoinRoot.of p) α (Polynomial.X ^ 3 + Polynomial.X + 1) = 0 :=
      AdjoinRoot.eval₂_root p
    simpa [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one] using h
  have h2K : (2 : K) = 0 := by
    have : (2 : ZMod 2) = 0 := by decide
    rw [← map_ofNat (algebraMap (ZMod 2) K) 2, this, map_zero]
  have hα0 : α ≠ 0 := by intro h0; rw [h0] at hα_rel; simp at hα_rel
  have hα1 : α ≠ 1 := by
    intro h1; rw [h1] at hα_rel
    exact one_ne_zero (show (1 : K) = 0 by linear_combination hα_rel - h2K)
  have hα_prim : IsPrimitiveRoot α (2 ^ 3 - 1) := by
    rw [show 2 ^ 3 - 1 = 7 by norm_num]
    have hpow7 : α ^ 7 = 1 := by
      have h := FiniteField.pow_card_sub_one_eq_one α hα0
      rw [hcardK] at h; exact h
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨hpow7, fun l hl => ?_⟩
    have hdvd : orderOf α ∣ 7 := orderOf_dvd_of_pow_eq_one hpow7
    have hord_ne1 : orderOf α ≠ 1 := fun h1 => hα1 (orderOf_eq_one_iff.mp h1)
    have hord7 : orderOf α = 7 := ((Nat.dvd_prime (by norm_num)).mp hdvd).resolve_left hord_ne1
    rw [← hord7]; exact orderOf_dvd_of_pow_eq_one hl
  have hcos : 4 ∈ qCoset 2 3 2 := by
    unfold qCoset; exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), by norm_num⟩
  have heq := hclaim 2 3 2 4 (by omega) (by omega) (by norm_num) (by omega) (by norm_num)
    (by omega) hcos (ZMod 2) K α (ZMod.card 2) hfin hα_prim
  let c : Fin (2 ^ 3 - 1) → ZMod 2 := fun j => p.coeff (j : ℕ)
  have hvec : vecToPoly c = p := by
    ext k
    rw [vecToPoly_coeff]
    split_ifs with hk
    · rfl
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hc_in2 : c ∈ bchCode (ZMod 2) α (2 ^ 3 - 1) 2 := by
    rw [mem_bchCode_iff (ZMod.card 2) hfin (by omega) hα_prim]
    intro i hi
    have hi1 : i = 1 := by have := Finset.mem_Ico.mp hi; omega
    subst hi1; rw [pow_one, hvec]
    simp only [p, map_add, map_one, map_pow, Polynomial.aeval_X]
    exact hα_rel
  have hc_in4 : c ∈ bchCode (ZMod 2) α (2 ^ 3 - 1) 4 := heq ▸ hc_in2
  have hev3 := (mem_bchCode_iff (ZMod.card 2) hfin (by omega) hα_prim c).mp hc_in4 3
    (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  rw [hvec] at hev3
  simp only [p, map_add, map_one, map_pow, Polynomial.aeval_X, ← pow_mul] at hev3
  have hα9 : α ^ (3 * 3) = α ^ 2 := by
    have h7 : α ^ 7 = 1 := by have := hα_prim.pow_eq_one; simpa using this
    calc α ^ (3 * 3) = α ^ 7 * α ^ 2 := by rw [← pow_add]
      _ = α ^ 2 := by rw [h7, one_mul]
  rw [hα9] at hev3
  have hfac : α * (α + 1) = 0 := by linear_combination hev3 - hα_rel + α * h2K
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact hα0 h0
  · apply hα1; linear_combination h1 - h2K

-- Theorem 5 (claim_6, FALSE as printed for q ≡ 3 (mod 4), odd m ≥ 5)
noncomputable def quadChar {E : Type} [Field E] (x : E) : ℂ :=
  letI := Classical.decEq E
  letI := Classical.dec (∃ y : E, y ^ 2 = x)
  if x = 0 then 0 else if ∃ y : E, y ^ 2 = x then 1 else -1

noncomputable def cwWt (F K : Type) [Field F] [Field K] [Fintype K] [Algebra F K]
    (q m : ℕ) (a b : K) : ℕ :=
  letI := Classical.decEq F
  letI := Classical.decEq K
  (Finset.univ.filter (fun x : K =>
    x ≠ 0 ∧ Algebra.trace F K (a * x ^ (1 + q ^ ((m - 1) / 2 + 1)) + b * x) ≠ 0)).card

def claim_6 : Prop :=
  ∀ (q m : ℕ) (hq_prime : Nat.Prime q) (hq_odd : Odd q) (hm : 4 ≤ m)
    (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K],
    Fintype.card F = q → Module.finrank F K = m →
    (Odd m → q % 4 = 1 → ∀ a b : K, cwWt F K q m a b = delta2 q m + 1 ↔
      a * b ≠ 0 ∧ ∃ x0 : K,
        a ^ (q ^ ((m + 1) / 2)) * x0 ^ q + a * x0 + b ^ (q ^ ((m + 1) / 2)) = 0 ∧
        (∀ x : K, a ^ (q ^ ((m + 1) / 2)) * x ^ q + a * x + b ^ (q ^ ((m + 1) / 2)) = 0 → x = x0) ∧
        quadChar (-a) * quadChar (Algebra.trace F K (a * x0 ^ (1 + q ^ ((m + 1) / 2)))) = 1) ∧
    (Odd m → q % 4 = 3 → ∀ a b : K, cwWt F K q m a b = delta2 q m + 1 ↔
      a * b ≠ 0 ∧ ∃ x0 : K,
        a ^ (q ^ ((m + 1) / 2)) * x0 ^ q + a * x0 + b ^ (q ^ ((m + 1) / 2)) = 0 ∧
        (∀ x : K, a ^ (q ^ ((m + 1) / 2)) * x ^ q + a * x + b ^ (q ^ ((m + 1) / 2)) = 0 → x = x0) ∧
        Complex.I ^ (3 * m + 1) * quadChar (-a) *
          quadChar (Algebra.trace F K (a * x0 ^ (1 + q ^ ((m + 1) / 2)))) = 1) ∧
    (Even m → ∀ a b : K, cwWt F K q m a b = delta2 q m + 1 ↔
      a ^ (q ^ (m / 2)) + a ≠ 0 ∧ b ≠ 0 ∧
        Algebra.trace F K (a * b ^ (1 + q ^ (m / 2)) / (a ^ (q ^ (m / 2)) + a) ^ 2) ≠ 0)

private noncomputable def p5_zmod3 : Polynomial (ZMod 3) :=
  Polynomial.X ^ 5 + Polynomial.C 2 * Polynomial.X + 1

private lemma p5_zmod3_deg : p5_zmod3.natDegree = 5 := by
  have h1 : (Polynomial.X ^ 5 : Polynomial (ZMod 3)).natDegree = 5 := Polynomial.natDegree_X_pow 5
  have h2 : (Polynomial.C 2 * Polynomial.X + 1 : Polynomial (ZMod 3)).natDegree < 5 := by
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) ?_
    have h3 : (Polynomial.C (2 : ZMod 3) * Polynomial.X).natDegree ≤ 1 :=
      le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    simp; omega
  rw [show p5_zmod3 = Polynomial.X ^ 5 + (Polynomial.C 2 * Polynomial.X + 1) by unfold p5_zmod3; ring,
    Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]

private lemma p5_zmod3_monic : p5_zmod3.Monic := by
  rw [Polynomial.Monic.def, Polynomial.leadingCoeff, p5_zmod3_deg]
  simp [p5_zmod3, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_one]

private lemma p5_zmod3_irred : Irreducible p5_zmod3 := by
  have hz3 : ∀ u : ZMod 3, u = 0 ∨ u = 1 ∨ u = 2 := by decide
  have hp_deg := p5_zmod3_deg
  have hp_mon := p5_zmod3_monic
  have hp_no_root : ∀ x : ZMod 3, p5_zmod3.eval x ≠ 0 := by
    intro x
    rcases hz3 x with rfl | rfl | rfl <;>
      (unfold p5_zmod3; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]; decide)
  have h3P : (3 : Polynomial (ZMod 3)) = 0 := by
    have : (3 : ZMod 3) = 0 := by decide
    rw [← map_ofNat Polynomial.C 3, this, map_zero]
  have hp_no_quad : ∀ c1 c0 : ZMod 3, ¬ (Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X + Polynomial.C c0 ∣ p5_zmod3) := by
    intro c1 c0 hdvd
    have hrem : ∀ (q r : Polynomial (ZMod 3)),
        p5_zmod3 = (Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X + Polynomial.C c0) * q + r →
        r.natDegree < 2 → r ≠ 0 → False := by
      intro q r hqr hrdeg hr0
      obtain ⟨k, hk⟩ := hdvd
      have hdvd_r : (Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X + Polynomial.C c0) ∣ r := by
        refine ⟨k - q, ?_⟩
        linear_combination hk - hqr
      have hdeg_d : (Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X + Polynomial.C c0).natDegree = 2 := by
        have hlt : (Polynomial.C c1 * Polynomial.X + Polynomial.C c0).natDegree < 2 := by
          refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) ?_
          have h3' : (Polynomial.C c1 * Polynomial.X).natDegree ≤ 1 :=
            le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
          simp; omega
        rw [show Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X + Polynomial.C c0 =
          Polynomial.X ^ 2 + (Polynomial.C c1 * Polynomial.X + Polynomial.C c0) by ring,
          Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hlt), Polynomial.natDegree_X_pow]
      have hle := Polynomial.natDegree_le_of_dvd hdvd_r hr0
      omega
    have hC2 : (Polynomial.C (2 : ZMod 3) : Polynomial (ZMod 3)) = 2 := map_ofNat Polynomial.C 2
    have hC1 : (Polynomial.C (1 : ZMod 3) : Polynomial (ZMod 3)) = 1 := map_one Polynomial.C
    have hC0 : (Polynomial.C (0 : ZMod 3) : Polynomial (ZMod 3)) = 0 := map_zero Polynomial.C
    have hdeg_lin : ∀ a b : ZMod 3, (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree < 2 := fun a b => by
      refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) ?_
      have h3' : (Polynomial.C a * Polynomial.X).natDegree ≤ 1 :=
        le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      simp; omega
    rcases hz3 c1 with rfl | rfl | rfl <;> rcases hz3 c0 with rfl | rfl | rfl
    · exact hrem (Polynomial.X ^ 3) (Polynomial.C 2 * Polynomial.X + Polynomial.C 1)
        (by unfold p5_zmod3; simp only [hC0, hC1, hC2]; ring)
        (hdeg_lin 2 1)
        (fun h => by have := congrArg (Polynomial.eval 0) h; simp at this)
    · exact hrem (Polynomial.X ^ 3 + 2 * Polynomial.X) 1
        (by unfold p5_zmod3; simp only [hC0, hC1, hC2]; linear_combination (-Polynomial.X ^ 3) * h3P)
        (by simp) one_ne_zero
    · exact hrem (Polynomial.X ^ 3 + Polynomial.X) 1
        (by unfold p5_zmod3; simp only [hC0, hC1, hC2]; linear_combination (-Polynomial.X ^ 3) * h3P)
        (by simp) one_ne_zero
    · exact hrem (Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + Polynomial.X + 2) 1
        (by unfold p5_zmod3; simp only [hC0, hC1, hC2]; linear_combination (-Polynomial.X ^ 2 - Polynomial.X ^ 3 - Polynomial.X ^ 4) * h3P)
        (by simp) one_ne_zero
    · exact hrem (Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + 1) Polynomial.X
        (by unfold p5_zmod3; simp only [hC0, hC1, hC2]; linear_combination (-Polynomial.X ^ 2 - Polynomial.X ^ 3 - Polynomial.X ^ 4) * h3P)
        (by simp) Polynomial.X_ne_zero
    · exact hrem (Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X) (Polynomial.C 1 * Polynomial.X + Polynomial.C 1)
        (by unfold p5_zmod3; simp only [hC0, hC1, hC2]; linear_combination (-Polynomial.X - 2 * Polynomial.X ^ 2 - 2 * Polynomial.X ^ 3 - Polynomial.X ^ 4) * h3P)
        (hdeg_lin 1 1)
        (fun h => by have := congrArg (Polynomial.eval 0) h; simp at this)
    · exact hrem (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) 1
        (by unfold p5_zmod3; simp only [hC0, hC1, hC2]; linear_combination (-Polynomial.X ^ 2 - Polynomial.X ^ 3 - Polynomial.X ^ 4) * h3P)
        (by simp) one_ne_zero
    · exact hrem (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 2) (Polynomial.C 1 * Polynomial.X + Polynomial.C 2)
        (by unfold p5_zmod3; simp only [hC0, hC1, hC2]; linear_combination (-1 - Polynomial.X - Polynomial.X ^ 2 - Polynomial.X ^ 3 - Polynomial.X ^ 4) * h3P)
        (hdeg_lin 1 2)
        (fun h => by have := congrArg (Polynomial.eval 0) h; simp at this; revert this; decide)
    · exact hrem (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 2 * Polynomial.X) (Polynomial.C 1 * Polynomial.X + Polynomial.C 1)
        (by unfold p5_zmod3; simp only [hC0, hC1, hC2]; linear_combination (-Polynomial.X - 2 * Polynomial.X ^ 2 - 2 * Polynomial.X ^ 3 - Polynomial.X ^ 4) * h3P)
        (hdeg_lin 1 1)
        (fun h => by have := congrArg (Polynomial.eval 0) h; simp at this)
  refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro f g hfg
  have hne0 : p5_zmod3 ≠ 0 := hp_mon.ne_zero
  have hf0 : f ≠ 0 := fun h => hne0 (by rw [hfg, h, zero_mul])
  have hg0 : g ≠ 0 := fun h => hne0 (by rw [hfg, h, mul_zero])
  have hdeg : f.natDegree + g.natDegree = 5 := by
    rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, hp_deg]
  by_cases hf1 : f.natDegree = 0
  · left; rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hf0, hf1]; rfl
  · by_cases hg1 : g.natDegree = 0
    · right; rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hg0, hg1]; rfl
    · exfalso
      have hsmall : ∀ r : Polynomial (ZMod 3), r ∣ p5_zmod3 → (r.natDegree = 1 ∨ r.natDegree = 2) → False := by
        intro r hr hdeg_r
        have hr0 : r ≠ 0 := fun h0 => hne0 (by obtain ⟨k, hk⟩ := hr; rw [hk, h0, zero_mul])
        set a := r.leadingCoeff
        have ha0 : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hr0
        set rm := Polynomial.C a⁻¹ * r
        have hrm_dvd : rm ∣ p5_zmod3 := by
          obtain ⟨k, hk⟩ := hr; refine ⟨Polynomial.C a * k, ?_⟩
          rw [hk]; simp only [rm]
          have h1 : Polynomial.C a⁻¹ * Polynomial.C a = (1 : Polynomial (ZMod 3)) := by
            rw [← Polynomial.C_mul, inv_mul_cancel₀ ha0, map_one]
          calc r * k = 1 * r * k := by ring
            _ = (Polynomial.C a⁻¹ * Polynomial.C a) * r * k := by rw [h1]
            _ = Polynomial.C a⁻¹ * r * (Polynomial.C a * k) := by ring
        have hrm_mon : rm.Monic := by
          rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ ha0]
        have hrm_deg : rm.natDegree = r.natDegree := by
          rw [Polynomial.natDegree_C_mul (inv_ne_zero ha0)]
        rcases hdeg_r with h1 | h2
        · set c0 := rm.coeff 0
          have hrm_eq : rm = Polynomial.X + Polynomial.C c0 := by
            have h := Polynomial.eq_X_add_C_of_natDegree_le_one (p := rm) (by omega)
            have hc1 : rm.coeff 1 = 1 := by
              have := hrm_mon.leadingCoeff; rw [Polynomial.leadingCoeff, hrm_deg, h1] at this; exact this
            rw [hc1, map_one, one_mul] at h; exact h
          have hroot : rm.eval (-c0) = 0 := by rw [hrm_eq]; simp
          obtain ⟨k, hk⟩ := hrm_dvd
          exact hp_no_root (-c0) (by rw [hk, Polynomial.eval_mul, hroot, zero_mul])
        · have hrm_eq : rm = Polynomial.X ^ 2 + Polynomial.C (rm.coeff 1) * Polynomial.X + Polynomial.C (rm.coeff 0) := by
            ext k
            by_cases hk2 : k = 2
            · subst hk2
              have hc2 : rm.coeff 2 = 1 := by
                have := hrm_mon.leadingCoeff; rw [Polynomial.leadingCoeff, hrm_deg, h2] at this; exact this
              simp [hc2, Polynomial.coeff_X_pow]
            · by_cases hk1 : k = 1
              · subst hk1; simp [Polynomial.coeff_X_pow]
              · by_cases hk0 : k = 0
                · subst hk0; simp [Polynomial.coeff_X_pow]
                · have hgt : rm.natDegree < k := by omega
                  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
                  rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow,
                    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
                  simp [hk2, hk1, hk0, Ne.symm hk2, Ne.symm hk1]
          rw [hrm_eq] at hrm_dvd
          exact hp_no_quad (rm.coeff 1) (rm.coeff 0) hrm_dvd
      have hcases : (f.natDegree = 1 ∨ f.natDegree = 2) ∨ (g.natDegree = 1 ∨ g.natDegree = 2) := by omega
      rcases hcases with hf | hg
      · exact hsmall f ⟨g, hfg⟩ hf
      · exact hsmall g ⟨f, by rw [hfg, mul_comm]⟩ hg

private def Q_std_6 (c : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) : ZMod 3 :=
  2 * c.1 ^ 2 + 2 * c.1 * c.2.2.2.2 + 2 * c.2.1 ^ 2 + 2 * c.2.1 * c.2.2.1 +
  2 * c.2.2.1 * c.2.2.2.1 + 2 * c.2.2.1 * c.2.2.2.2 + 2 * c.2.2.2.1 ^ 2 + 2 * c.2.2.2.2 ^ 2

private lemma Q_std_6_check (x0 x1 x2 x3 x4 : ZMod 3) :
    x0 * (x0 + 2 * x1 + x2 + 2 * x3 + x4) * 2 +
    (x0 * (2 * x1 + x2 + 2 * x3 + 2 * x4) + x1 * (2 * x2 + 2 * x3) +
      x2 * (2 * x1 + x2 + x3 + 2 * x4) + x3 * (x2 + x3 + 2 * x4) +
      x4 * (x0 + 2 * x1 + x2 + 2 * x3 + x4)) +
    (x1 * (2 * x1 + x2 + 2 * x3 + 2 * x4) + x2 * (2 * x2 + 2 * x3) +
      x3 * (2 * x1 + x2 + x3 + 2 * x4) + x4 * (x2 + x3 + 2 * x4)) +
    x4 * (2 * x1 + x2 + 2 * x3 + 2 * x4) =
    2 * x0 ^ 2 + 2 * x0 * x4 + 2 * x1 ^ 2 + 2 * x1 * x2 +
    2 * x2 * x3 + 2 * x2 * x4 + 2 * x3 ^ 2 + 2 * x4 ^ 2 := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  linear_combination (2 * x0 * x1 + x0 * x2 + 2 * x0 * x3 + x0 * x4 + x1 * x2 + 2 * x1 * x3 +
    2 * x1 * x4 + x2 ^ 2 + x2 * x3 + x2 * x4 + 3 * x3 * x4 + x4 ^ 2) * h3

private lemma Q_std_6_count :
    (Finset.univ.filter (fun c : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 => Q_std_6 c = 2)).card = 72 := by
  have hsum : (Finset.univ.filter (fun c : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 => Q_std_6 c = 2)).card =
      ∑ c0 : ZMod 3, ∑ c1 : ZMod 3, ∑ c2 : ZMod 3, ∑ c3 : ZMod 3, ∑ c4 : ZMod 3,
        if Q_std_6 (c0, c1, c2, c3, c4) = 2 then 1 else 0 := by
    rw [Finset.card_filter]
    simp only [Fintype.sum_prod_type]
  rw [hsum]; decide

private noncomputable def phi6 (c : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) : AdjoinRoot p5_zmod3 :=
  algebraMap (ZMod 3) (AdjoinRoot p5_zmod3) c.1 +
  algebraMap (ZMod 3) (AdjoinRoot p5_zmod3) c.2.1 * AdjoinRoot.root p5_zmod3 +
  algebraMap (ZMod 3) (AdjoinRoot p5_zmod3) c.2.2.1 * (AdjoinRoot.root p5_zmod3) ^ 2 +
  algebraMap (ZMod 3) (AdjoinRoot p5_zmod3) c.2.2.2.1 * (AdjoinRoot.root p5_zmod3) ^ 3 +
  algebraMap (ZMod 3) (AdjoinRoot p5_zmod3) c.2.2.2.2 * (AdjoinRoot.root p5_zmod3) ^ 4

private lemma phi6_inj : Function.Injective phi6 := by
  intro c d hcd
  let t : AdjoinRoot p5_zmod3 := AdjoinRoot.root p5_zmod3
  let q : Polynomial (ZMod 3) :=
    Polynomial.C (c.1 - d.1) + Polynomial.C (c.2.1 - d.2.1) * Polynomial.X +
    Polynomial.C (c.2.2.1 - d.2.2.1) * Polynomial.X ^ 2 +
    Polynomial.C (c.2.2.2.1 - d.2.2.2.1) * Polynomial.X ^ 3 +
    Polynomial.C (c.2.2.2.2 - d.2.2.2.2) * Polynomial.X ^ 4
  have hq_ev : Polynomial.aeval t q = 0 := by
    dsimp only [q]
    simp only [map_add, map_mul, map_pow, map_sub, Polynomial.aeval_C, Polynomial.aeval_X]
    have hdiff : phi6 c - phi6 d = 0 := sub_eq_zero.mpr hcd
    simp only [phi6] at hdiff
    linear_combination hdiff
  have hq_dvd : p5_zmod3 ∣ q := by
    rw [← AdjoinRoot.mk_eq_zero]
    have hmk : Polynomial.aeval t q = AdjoinRoot.mk p5_zmod3 q := AdjoinRoot.aeval_eq q
    rw [← hmk, hq_ev]
  have hq_deg : q.natDegree < 5 := by
    have hd : ∀ (a : ZMod 3) (k : ℕ), k < 5 → (Polynomial.C a * Polynomial.X ^ k).natDegree < 5 := fun a k hk =>
      lt_of_le_of_lt (le_trans (Polynomial.natDegree_C_mul_le _ _) (by rw [Polynomial.natDegree_X_pow])) hk
    have hd1 : (Polynomial.C (c.2.1 - d.2.1) * Polynomial.X).natDegree < 5 :=
      lt_of_le_of_lt (le_trans (Polynomial.natDegree_C_mul_le _ _) (by rw [Polynomial.natDegree_X])) (by norm_num)
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ (hd _ 4 (by omega)))
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ (hd _ 3 (by omega)))
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ (hd _ 2 (by omega)))
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ hd1)
    rw [Polynomial.natDegree_C]; omega
  have hq0 : q = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hq_dvd hne
    rw [p5_zmod3_deg] at hle; omega
  have hcoeff : ∀ k : ℕ, q.coeff k = 0 := fun k => by rw [hq0, Polynomial.coeff_zero]
  have hc0 : c.1 = d.1 := sub_eq_zero.mp (by
    have h := hcoeff 0
    dsimp only [q] at h
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at h
    simpa using h)
  have hc1 : c.2.1 = d.2.1 := sub_eq_zero.mp (by
    have h := hcoeff 1
    dsimp only [q] at h
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at h
    simpa using h)
  have hc2 : c.2.2.1 = d.2.2.1 := sub_eq_zero.mp (by
    have h := hcoeff 2
    dsimp only [q] at h
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at h
    simpa using h)
  have hc3 : c.2.2.2.1 = d.2.2.2.1 := sub_eq_zero.mp (by
    have h := hcoeff 3
    dsimp only [q] at h
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at h
    simpa using h)
  have hc4 : c.2.2.2.2 = d.2.2.2.2 := sub_eq_zero.mp (by
    have h := hcoeff 4
    dsimp only [q] at h
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at h
    simpa using h)
  exact Prod.ext hc0 (Prod.ext hc1 (Prod.ext hc2 (Prod.ext hc3 hc4)))

private lemma p5_zmod3_trace_quad [Fact (Irreducible p5_zmod3)] [Fintype (AdjoinRoot p5_zmod3)]
    (hfin : Module.finrank (ZMod 3) (AdjoinRoot p5_zmod3) = 5)
    (hcardK : Fintype.card (AdjoinRoot p5_zmod3) = 243) :
    ∀ c, Algebra.trace (ZMod 3) (AdjoinRoot p5_zmod3) ((phi6 c) ^ 28) = Q_std_6 c := by
  let K := AdjoinRoot p5_zmod3
  set t : K := AdjoinRoot.root p5_zmod3
  have h3K : (3 : K) = 0 := by
    have : (3 : ZMod 3) = 0 := by decide
    rw [← map_ofNat (algebraMap (ZMod 3) K) 3, this, map_zero]
  have ht5 : t ^ 5 = t + 2 := by
    have h : Polynomial.eval₂ (AdjoinRoot.of p5_zmod3) t
        (Polynomial.X ^ 5 + Polynomial.C 2 * Polynomial.X + 1) = 0 := AdjoinRoot.eval₂_root p5_zmod3
    rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_one,
      map_ofNat (AdjoinRoot.of p5_zmod3) 2] at h
    linear_combination h - (t + 1) * h3K
  have htr1 : Algebra.trace (ZMod 3) K (1 : K) = 2 := by
    have h := Algebra.trace_algebraMap (R := ZMod 3) (S := K) (1 : ZMod 3)
    rw [map_one, hfin] at h; rw [h]; decide
  have hfrob3 : ∀ u v : K, (u + v) ^ 3 = u ^ 3 + v ^ 3 := pow_card_add (ZMod.card 3)
  have hfrob27 : ∀ u v : K, (u + v) ^ 27 = u ^ 27 + v ^ 27 := pow_card_pow_add (ZMod.card 3) 3
  have ht6 : t ^ 6 = t ^ 2 + 2 * t := by rw [pow_succ, ht5]; ring
  have ht7 : t ^ 7 = t ^ 3 + 2 * t ^ 2 := by rw [pow_succ, ht6]; ring
  have ht8 : t ^ 8 = t ^ 4 + 2 * t ^ 3 := by rw [pow_succ, ht7]; ring
  have ht9 : t ^ 9 = 2 + t + 2 * t ^ 4 := by
    rw [show t ^ 9 = t ^ 4 * t ^ 5 by ring, ht5]
    linear_combination ht5
  have ht12 : t ^ 12 = t ^ 2 + t ^ 3 + t ^ 4 := by
    rw [show t ^ 12 = t ^ 3 * t ^ 9 by ring, ht9]
    linear_combination 2 * ht7 + (t ^ 2 + t ^ 3) * h3K
  have ht27 : t ^ 27 = 2 + 2 * t ^ 2 + 2 * t ^ 4 := by
    rw [show t ^ 27 = (t ^ 9) ^ 3 by ring, ht9, hfrob3, hfrob3, mul_pow, show (2 : K) ^ 3 = 8 by norm_num,
      ← pow_mul, show 4 * 3 = 12 by norm_num, ht12]
    linear_combination (2 + 2 * t ^ 2 + 3 * t ^ 3 + 2 * t ^ 4) * h3K
  have ht54 : t ^ 54 = 1 + t + t ^ 2 + 2 * t ^ 3 + t ^ 4 := by
    rw [show t ^ 54 = t ^ 27 * t ^ 27 by ring, ht27]
    linear_combination 4 * ht8 + 8 * ht6 + (1 + 5 * t + 5 * t ^ 2 + 2 * t ^ 3 + 5 * t ^ 4) * h3K
  have ht81 : t ^ 81 = 2 + t + t ^ 2 + 2 * t ^ 3 + 2 * t ^ 4 := by
    rw [show t ^ 81 = t ^ 27 * t ^ 54 by ring, ht27, ht54]
    linear_combination 2 * ht8 + 4 * ht7 + 4 * ht6 + 6 * ht5 +
      (4 + 5 * t + 5 * t ^ 2 + 4 * t ^ 3 + 2 * t ^ 4) * h3K
  have ht108 : t ^ 108 = 1 + 2 * t + 2 * t ^ 2 + 2 * t ^ 4 := by
    rw [show t ^ 108 = t ^ 27 * t ^ 81 by ring, ht27, ht81]
    linear_combination 4 * ht8 + 4 * ht7 + 6 * ht6 + 6 * ht5 +
      (5 + 6 * t + 6 * t ^ 2 + 6 * t ^ 3 + 4 * t ^ 4) * h3K
  have htr_sum : ∀ z : K, algebraMap (ZMod 3) K (Algebra.trace (ZMod 3) K z) =
      z + z ^ 3 + z ^ 9 + z ^ 27 + z ^ 81 := by
    intro z
    rw [FiniteField.algebraMap_trace_eq_sum_pow, hfin, Nat.card_eq_fintype_card, ZMod.card 3]
    simp [Finset.sum_range_succ]
  have htr_t1 : Algebra.trace (ZMod 3) K t = 0 := by
    apply (algebraMap (ZMod 3) K).injective
    rw [map_zero, htr_sum, ht9, ht27, ht81]
    linear_combination (2 + t + t ^ 2 + t ^ 3 + 2 * t ^ 4) * h3K
  have htr_t2 : Algebra.trace (ZMod 3) K (t ^ 2) = 0 := by
    apply (algebraMap (ZMod 3) K).injective
    rw [map_zero, htr_sum, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    have ht18 : t ^ (2 * 9) = 2 * t + t ^ 2 + 2 * t ^ 3 := by
      rw [show t ^ (2 * 9) = t ^ 9 * t ^ 9 by ring, ht9]
      linear_combination 4 * ht8 + 4 * ht5 + (4 + 2 * t + 2 * t ^ 3 + 4 * t ^ 4) * h3K
    have ht162 : t ^ (2 * 81) = 2 + t + 2 * t ^ 2 + 2 * t ^ 3 + 2 * t ^ 4 := by
      rw [show t ^ (2 * 81) = t ^ 54 * t ^ 108 by ring, ht54, ht108]
      linear_combination 2 * ht8 + 4 * ht7 + 4 * ht6 + 8 * ht5 +
        (5 + 6 * t + 5 * t ^ 2 + 4 * t ^ 3 + 3 * t ^ 4) * h3K
    rw [show 2 * 3 = 6 by norm_num, show 2 * 27 = 54 by norm_num, ht6, ht18, ht54, ht162]
    linear_combination (1 + 2 * t + 2 * t ^ 2 + 2 * t ^ 3 + t ^ 4) * h3K
  have htr_t3 : Algebra.trace (ZMod 3) K (t ^ 3) = 0 := by
    rw [trace_frob_eq (ZMod.card 3) hfin t]; exact htr_t1
  have htr_t4 : Algebra.trace (ZMod 3) K (t ^ 4) = 1 := by
    apply (algebraMap (ZMod 3) K).injective
    rw [map_one, htr_sum, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    have ht36 : t ^ (4 * 9) = 2 + 2 * t ^ 2 + t ^ 3 := by
      rw [show t ^ (4 * 9) = t ^ 9 * t ^ 27 by ring, ht9, ht27]
      linear_combination 4 * ht8 + 4 * ht6 + 2 * ht5 + (2 + 4 * t + 2 * t ^ 2 + 3 * t ^ 3 + 4 * t ^ 4) * h3K
    have ht324 : t ^ (4 * 81) = 1 + t + t ^ 2 + t ^ 3 + 2 * t ^ 4 := by
      have h243 : t ^ 243 = t := by
        have h := FiniteField.pow_card t; rw [hcardK] at h; exact h
      rw [show t ^ (4 * 81) = t ^ 243 * t ^ 81 by ring, h243, ht81]
      linear_combination 2 * ht5 + (1 + t) * h3K
    rw [show 4 * 3 = 12 by norm_num, show 4 * 27 = 108 by norm_num, ht12, ht36, ht108, ht324]
    linear_combination (1 + t + 2 * t ^ 2 + t ^ 3 + 2 * t ^ 4) * h3K
  have htr_t5 : Algebra.trace (ZMod 3) K (t ^ 5) = 1 := by
    have h2 : (2 : K) = (2 : ZMod 3) • (1 : K) := by rw [Algebra.smul_def, map_ofNat, mul_one]
    rw [ht5, h2, map_add, map_smul, htr_t1, htr1]; decide
  have htr_t6 : Algebra.trace (ZMod 3) K (t ^ 6) = 0 := by
    have h2 : 2 * t = (2 : ZMod 3) • t := by rw [Algebra.smul_def, map_ofNat]
    rw [ht6, h2, map_add, map_smul, htr_t2, htr_t1]; decide
  have htr_t7 : Algebra.trace (ZMod 3) K (t ^ 7) = 0 := by
    have h2 : 2 * t ^ 2 = (2 : ZMod 3) • t ^ 2 := by rw [Algebra.smul_def, map_ofNat]
    rw [ht7, h2, map_add, map_smul, htr_t3, htr_t2]; decide
  have htr_t8 : Algebra.trace (ZMod 3) K (t ^ 8) = 1 := by
    have h2 : 2 * t ^ 3 = (2 : ZMod 3) • t ^ 3 := by rw [Algebra.smul_def, map_ofNat]
    rw [ht8, h2, map_add, map_smul, htr_t4, htr_t3]; decide
  intro ⟨c0, c1, c2, c3, c4⟩
  have hfix : ∀ r : ZMod 3, (algebraMap (ZMod 3) K r) ^ 27 = algebraMap (ZMod 3) K r := fun r => by
    have hr27 : ∀ u : ZMod 3, u ^ 27 = u := by decide
    rw [← map_pow, hr27 r]
  have hφ27 : (phi6 (c0, c1, c2, c3, c4)) ^ 27 =
      algebraMap (ZMod 3) K (c0 + 2 * c1 + c2 + 2 * c3 + c4) +
      algebraMap (ZMod 3) K (c2 + c3 + 2 * c4) * t +
      algebraMap (ZMod 3) K (2 * c1 + c2 + c3 + 2 * c4) * t ^ 2 +
      algebraMap (ZMod 3) K (2 * c2 + 2 * c3) * t ^ 3 +
      algebraMap (ZMod 3) K (2 * c1 + c2 + 2 * c3 + 2 * c4) * t ^ 4 := by
    have hphi_eq : phi6 (c0, c1, c2, c3, c4) =
        algebraMap (ZMod 3) K c0 + algebraMap (ZMod 3) K c1 * t +
        algebraMap (ZMod 3) K c2 * t ^ 2 + algebraMap (ZMod 3) K c3 * t ^ 3 +
        algebraMap (ZMod 3) K c4 * t ^ 4 := rfl
    rw [hphi_eq]
    simp only [hfrob27, mul_pow, hfix, ← pow_mul, show 2 * 27 = 54 by norm_num,
      show 3 * 27 = 81 by norm_num, show 4 * 27 = 108 by norm_num, ht27, ht54, ht81, ht108]
    simp only [map_add, map_mul, map_ofNat]
    ring
  set b0 : ZMod 3 := c0 + 2 * c1 + c2 + 2 * c3 + c4
  set b1 : ZMod 3 := c2 + c3 + 2 * c4
  set b2 : ZMod 3 := 2 * c1 + c2 + c3 + 2 * c4
  set b3 : ZMod 3 := 2 * c2 + 2 * c3
  set b4 : ZMod 3 := 2 * c1 + c2 + 2 * c3 + 2 * c4
  set B0 : ZMod 3 := c0 * b0
  set B1 : ZMod 3 := c0 * b1 + c1 * b0
  set B2 : ZMod 3 := c0 * b2 + c1 * b1 + c2 * b0
  set B3 : ZMod 3 := c0 * b3 + c1 * b2 + c2 * b1 + c3 * b0
  set B4 : ZMod 3 := c0 * b4 + c1 * b3 + c2 * b2 + c3 * b1 + c4 * b0
  set B5 : ZMod 3 := c1 * b4 + c2 * b3 + c3 * b2 + c4 * b1
  set B6 : ZMod 3 := c2 * b4 + c3 * b3 + c4 * b2
  set B7 : ZMod 3 := c3 * b4 + c4 * b3
  set B8 : ZMod 3 := c4 * b4
  have hpow28 : (phi6 (c0, c1, c2, c3, c4)) ^ 28 =
      B0 • (1 : K) + B1 • t + B2 • t ^ 2 + B3 • t ^ 3 + B4 • t ^ 4 +
      B5 • t ^ 5 + B6 • t ^ 6 + B7 • t ^ 7 + B8 • t ^ 8 := by
    rw [show (28 : ℕ) = 1 + 27 by norm_num, pow_add, pow_one, hφ27]
    simp only [phi6, Algebra.smul_def, B0, B1, B2, B3, B4, B5, B6, B7, B8, map_add, map_mul]
    ring
  rw [hpow28, map_add, map_add, map_add, map_add, map_add, map_add, map_add, map_add,
    map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
    htr1, htr_t1, htr_t2, htr_t3, htr_t4, htr_t5, htr_t6, htr_t7, htr_t8]
  simp only [smul_eq_mul, mul_zero, mul_one, add_zero]
  exact Q_std_6_check c0 c1 c2 c3 c4

theorem refute_claim_6 : ¬ claim_6 := by
  classical
  intro hclaim
  letI : Fact (Irreducible p5_zmod3) := ⟨p5_zmod3_irred⟩
  let K := AdjoinRoot p5_zmod3
  let pb := AdjoinRoot.powerBasis p5_zmod3_monic.ne_zero
  have hfin : Module.finrank (ZMod 3) K = 5 := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, p5_zmod3_deg]
  letI : Fintype K := Fintype.ofEquiv (Fin pb.dim → ZMod 3) pb.basis.equivFun.symm
  have hcardK : Fintype.card K = 243 := by
    have hc := Module.card_eq_pow_finrank (K := ZMod 3) (V := K)
    rw [ZMod.card 3, hfin] at hc; norm_num at hc; exact hc
  have h3K : (3 : K) = 0 := by
    have : (3 : ZMod 3) = 0 := by decide
    rw [← map_ofNat (algebraMap (ZMod 3) K) 3, this, map_zero]
  have h2K_ne : (2 : K) ≠ 0 := by
    intro h0
    have h2F : (2 : ZMod 3) = 0 := (map_eq_zero_iff (algebraMap (ZMod 3) K)
      (algebraMap (ZMod 3) K).injective).mp (by rw [map_ofNat]; exact h0)
    revert h2F; decide
  have hneg1_nsq : ¬ ∃ y : K, y ^ 2 = -1 := by
    rintro ⟨y, hy⟩
    have hy0 : y ≠ 0 := fun h0 => by rw [h0, zero_pow (by norm_num)] at hy; exact neg_ne_zero.mpr one_ne_zero hy.symm
    have hpow242 : y ^ 242 = 1 := by
      have h := FiniteField.pow_card_sub_one_eq_one y hy0; rw [hcardK] at h; exact h
    have hpow_neg : y ^ 242 = -1 := by
      rw [show (242 : ℕ) = 2 * 121 by norm_num, pow_mul, hy]
      norm_num
    exact h2K_ne (show (2 : K) = 0 by linear_combination hpow_neg - hpow242)
  have hthm5 := (hclaim 3 5 (by norm_num) ⟨1, by norm_num⟩ (by omega) (ZMod 3) K (ZMod.card 3) hfin).2.1
    ⟨2, by norm_num⟩ (by norm_num) 1 1
  have htr1 : Algebra.trace (ZMod 3) K (1 : K) = 2 := by
    have h := Algebra.trace_algebraMap (R := ZMod 3) (S := K) (1 : ZMod 3)
    rw [map_one, hfin] at h; rw [h]; decide
  have hI16 : Complex.I ^ (3 * 5 + 1) = 1 := by
    rw [show 3 * 5 + 1 = 4 * 4 by norm_num, pow_mul, Complex.I_pow_four, one_pow]
  have hqneg1 : quadChar (-1 : K) = -1 := by
    unfold quadChar
    simp [neg_ne_zero.mpr one_ne_zero, hneg1_nsq]
  have hq2 : quadChar (2 : ZMod 3) = -1 := by
    unfold quadChar
    have h20 : (2 : ZMod 3) ≠ 0 := by decide
    have h2nsq : ¬ ∃ y : ZMod 3, y ^ 2 = 2 := by rintro ⟨y, hy⟩; fin_cases y <;> revert hy <;> decide
    simp [h20, h2nsq]
  have hrhs : (1 : K) * 1 ≠ 0 ∧ ∃ x0 : K,
      (1 : K) ^ (3 ^ ((5 + 1) / 2)) * x0 ^ 3 + 1 * x0 + 1 ^ (3 ^ ((5 + 1) / 2)) = 0 ∧
      (∀ x : K, (1 : K) ^ (3 ^ ((5 + 1) / 2)) * x ^ 3 + 1 * x + 1 ^ (3 ^ ((5 + 1) / 2)) = 0 → x = x0) ∧
      Complex.I ^ (3 * 5 + 1) * quadChar (-(1 : K)) *
        quadChar (Algebra.trace (ZMod 3) K (1 * x0 ^ (1 + 3 ^ ((5 + 1) / 2)))) = 1 := by
    refine ⟨by simp, 1, by simp [one_pow]; linear_combination h3K, ?_, ?_⟩
    · intro x hx
      simp only [one_pow, one_mul] at hx
      set y := x - 1
      have hy3 : y ^ 3 + y = 0 := by
        have hp3 : y ^ 3 = x ^ 3 - 1 := by simpa using pow_card_sub (ZMod.card 3) x 1
        linear_combination hp3 + hx - h3K
      have hfac : y * (y ^ 2 + 1) = 0 := by linear_combination hy3
      rcases mul_eq_zero.mp hfac with hy0 | hsq
      · exact sub_eq_zero.mp hy0
      · exfalso; exact hneg1_nsq ⟨y, by linear_combination hsq⟩
    · simp only [one_pow, one_mul, htr1, hI16, hqneg1, hq2]; norm_num
  have hwt_eq_153 : cwWt (ZMod 3) K 3 5 1 1 = 153 := by
    have h := hthm5.mpr hrhs
    simpa [delta2] using h
  have hfrob27 : ∀ u v : K, (u + v) ^ 27 = u ^ 27 + v ^ 27 := pow_card_pow_add (ZMod.card 3) 3
  have hφ_bij : Function.Bijective phi6 := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨phi6_inj, ?_⟩
    simp only [Fintype.card_prod, ZMod.card 3]
    exact hcardK.symm
  have hQ_eq : ∀ c, Algebra.trace (ZMod 3) K ((phi6 c) ^ 28) = Q_std_6 c :=
    p5_zmod3_trace_quad hfin hcardK
  have hshift : ∀ x : K, Algebra.trace (ZMod 3) K ((x + 1) ^ 28 + (x + 1)) =
      Algebra.trace (ZMod 3) K (x ^ 28) + 1 := by
    intro x
    have hexp : (x + 1) ^ 28 + (x + 1) = x ^ 28 + x ^ 27 + (2 : ZMod 3) • x + (2 : ZMod 3) • (1 : K) := by
      rw [show (28 : ℕ) = 1 + 27 by norm_num, pow_add, pow_one, hfrob27, one_pow]
      simp only [Algebra.smul_def, map_ofNat]; ring
    rw [hexp, map_add, map_add, map_add, map_smul, map_smul,
      show (27 : ℕ) = 3 ^ 3 by norm_num, trace_frob_pow_eq (ZMod.card 3) hfin x 3, htr1]
    have h3F : ∀ u : ZMod 3, u + (2 : ZMod 3) • u = 0 := by decide
    have h22 : (2 : ZMod 3) • (2 : ZMod 3) = 1 := by decide
    rw [add_assoc (Algebra.trace (ZMod 3) K (x ^ 28)), h3F, add_zero, h22]
  have hzeros : (Finset.univ.filter (fun x : K => Algebra.trace (ZMod 3) K (1 * x ^ (1 + 3 ^ ((5 - 1) / 2 + 1)) + 1 * x) = 0)).card = 72 := by
    have h1 : (Finset.univ.filter (fun x : K => Algebra.trace (ZMod 3) K (1 * x ^ (1 + 3 ^ ((5 - 1) / 2 + 1)) + 1 * x) = 0)).card =
        (Finset.univ.filter (fun x : K => Algebra.trace (ZMod 3) K (x ^ 28) = 2)).card := by
      refine Finset.card_bij (fun x _ => x - 1) ?_ (fun _ _ _ _ h => sub_left_injective h) ?_
      · intro x hx
        have h0 : Algebra.trace (ZMod 3) K (x ^ 28 + x) = 0 := by
          simpa [one_mul] using (Finset.mem_filter.mp hx).2
        have hs := hshift (x - 1)
        rw [sub_add_cancel] at hs
        have h2 : Algebra.trace (ZMod 3) K ((x - 1) ^ 28) + 1 = 0 := by rw [← hs, h0]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hu2 : ∀ u : ZMod 3, u + 1 = 0 → u = 2 := by decide
        exact hu2 _ h2
      · intro y hy
        have h2 : Algebra.trace (ZMod 3) K (y ^ 28) = 2 := (Finset.mem_filter.mp hy).2
        refine ⟨y + 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right y 1⟩
        have hs := hshift y
        rw [h2, show (2 : ZMod 3) + 1 = 0 by decide] at hs
        simpa [one_mul] using hs
    have h2 : (Finset.univ.filter (fun x : K => Algebra.trace (ZMod 3) K (x ^ 28) = 2)).card =
        (Finset.univ.filter (fun c : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 => Q_std_6 c = 2)).card := by
      symm
      refine Finset.card_bij (fun c _ => phi6 c) ?_ (fun _ _ _ _ h => phi6_inj h) ?_
      · intro c hc
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hQ_eq c]; exact (Finset.mem_filter.mp hc).2⟩
      · intro x hx
        obtain ⟨c, rfl⟩ := hφ_bij.2 x
        exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hQ_eq c]; exact (Finset.mem_filter.mp hx).2⟩, rfl⟩
    rw [h1, h2, Q_std_6_count]
  have hwt_eq_171 : cwWt (ZMod 3) K 3 5 1 1 = 171 := by
    unfold cwWt
    have hcard_eq : (letI := Classical.decEq (ZMod 3); letI := Classical.decEq K;
        (Finset.univ.filter (fun x : K =>
          x ≠ 0 ∧ Algebra.trace (ZMod 3) K (1 * x ^ (1 + 3 ^ ((5 - 1) / 2 + 1)) + 1 * x) ≠ 0)).card) =
        (Finset.univ.filter (fun x : K => ¬ Algebra.trace (ZMod 3) K (1 * x ^ (1 + 3 ^ ((5 - 1) / 2 + 1)) + 1 * x) = 0)).card := by
      apply congrArg Finset.card
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact And.right
      · intro hne; refine ⟨?_, hne⟩
        intro hx0; subst hx0; simp at hne
    rw [hcard_eq]
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K))
      (p := fun x => Algebra.trace (ZMod 3) K (1 * x ^ (1 + 3 ^ ((5 - 1) / 2 + 1)) + 1 * x) = 0)
    rw [Finset.card_univ, hcardK, hzeros] at htot
    omega
  omega

-- Section 5 secret sharing inequality Eq. 12 (claim_14, FALSE)
def claim_14 : Prop :=
  ∀ (q m : ℕ) (hm : 5 ≤ m)
    (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (α : K),
    Fintype.card F = q → Module.finrank F K = m → IsPrimitiveRoot α (q ^ m - 1) →
    (∀ wmin wmax : ℕ,
      hasMinDist (tildeBchCode F α (q ^ m - 1) (delta2 q m)) wmin →
      hasMaxWt (tildeBchCode F α (q ^ m - 1) (delta2 q m)) wmax →
      ((q : ℚ) - 1) / (q : ℚ) < (wmin : ℚ) / (wmax : ℚ)) ∧
    (∀ wmin wmax : ℕ,
      hasMinDist (tildeBchCode F α (q ^ m - 1) (delta3 q m)) wmin →
      hasMaxWt (tildeBchCode F α (q ^ m - 1) (delta3 q m)) wmax →
      ((q : ℚ) - 1) / (q : ℚ) < (wmin : ℚ) / (wmax : ℚ))

private noncomputable def p5_zmod2 : Polynomial (ZMod 2) :=
  Polynomial.X ^ 5 + Polynomial.X ^ 2 + 1

private lemma p5_zmod2_deg : p5_zmod2.natDegree = 5 := by
  have h1 : (Polynomial.X ^ 5 : Polynomial (ZMod 2)).natDegree = 5 := Polynomial.natDegree_X_pow 5
  have h2 : (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 2)).natDegree < 5 := by
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) ?_
    simp [Polynomial.natDegree_X_pow]
  rw [show p5_zmod2 = Polynomial.X ^ 5 + (Polynomial.X ^ 2 + 1) by unfold p5_zmod2; ring,
    Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]

private lemma p5_zmod2_monic : p5_zmod2.Monic := by
  rw [Polynomial.Monic.def, Polynomial.leadingCoeff, p5_zmod2_deg]
  simp [p5_zmod2, Polynomial.coeff_X_pow, Polynomial.coeff_one]

private lemma p5_zmod2_irred : Irreducible p5_zmod2 := by
  have hz2 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  have hp_deg := p5_zmod2_deg
  have hp_mon := p5_zmod2_monic
  have hp_no_root : ∀ x : ZMod 2, p5_zmod2.eval x ≠ 0 := by
    intro x
    rcases hz2 x with rfl | rfl <;>
      (unfold p5_zmod2; simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]; decide)
  have h2P : (2 : Polynomial (ZMod 2)) = 0 := by
    have : (2 : ZMod 2) = 0 := by decide
    rw [← map_ofNat Polynomial.C 2, this, map_zero]
  refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro f g hfg
  have hne0 : p5_zmod2 ≠ 0 := hp_mon.ne_zero
  have hf0 : f ≠ 0 := fun h => hne0 (by rw [hfg, h, zero_mul])
  have hg0 : g ≠ 0 := fun h => hne0 (by rw [hfg, h, mul_zero])
  have hdeg : f.natDegree + g.natDegree = 5 := by
    rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, hp_deg]
  by_cases hf1 : f.natDegree = 0
  · left; rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hf0, hf1]; rfl
  · by_cases hg1 : g.natDegree = 0
    · right; rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hg0, hg1]; rfl
    · exfalso
      have hsmall : ∀ r : Polynomial (ZMod 2), r ∣ p5_zmod2 → (r.natDegree = 1 ∨ r.natDegree = 2) → False := by
        intro r hr hdeg_r
        have hr0 : r ≠ 0 := fun h0 => hne0 (by obtain ⟨k, hk⟩ := hr; rw [hk, h0, zero_mul])
        have hlc : r.leadingCoeff = 1 := by
          have hne := Polynomial.leadingCoeff_ne_zero.mpr hr0
          have h1 : ∀ u : ZMod 2, u ≠ 0 → u = 1 := by decide
          exact h1 r.leadingCoeff hne
        rcases hdeg_r with h1 | h2
        · set c0 := r.coeff 0
          have hr_eq : r = Polynomial.X + Polynomial.C c0 := by
            have h := Polynomial.eq_X_add_C_of_natDegree_le_one (p := r) (by omega)
            have hc1 : r.coeff 1 = 1 := by rw [Polynomial.leadingCoeff, h1] at hlc; exact hlc
            rw [hc1, map_one, one_mul] at h; exact h
          have hroot : r.eval c0 = 0 := by
            rw [hr_eq]; simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
            have : ∀ u : ZMod 2, u + u = 0 := by decide
            exact this c0
          obtain ⟨k, hk⟩ := hr
          exact hp_no_root c0 (by rw [hk, Polynomial.eval_mul, hroot, zero_mul])
        · have hr_eq : r = Polynomial.X ^ 2 + Polynomial.C (r.coeff 1) * Polynomial.X + Polynomial.C (r.coeff 0) := by
            ext k
            by_cases hk2 : k = 2
            · subst hk2
              have hc2 : r.coeff 2 = 1 := by rw [Polynomial.leadingCoeff, h2] at hlc; exact hlc
              simp [hc2, Polynomial.coeff_X_pow]
            · by_cases hk1 : k = 1
              · subst hk1; simp [Polynomial.coeff_X_pow]
              · by_cases hk0 : k = 0
                · subst hk0; simp [Polynomial.coeff_X_pow]
                · have hgt : r.natDegree < k := by omega
                  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
                  rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow,
                    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
                  simp [hk2, hk1, hk0, Ne.symm hk2, Ne.symm hk1]
          have hrem : ∀ (c1 c0 : ZMod 2), (Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X + Polynomial.C c0) ∣ p5_zmod2 → False := by
            intro c1 c0 hd
            rcases hz2 c1 with rfl | rfl <;> rcases hz2 c0 with rfl | rfl
            · obtain ⟨k, hk⟩ := hd
              exact hp_no_root 0 (by rw [hk, Polynomial.eval_mul]; simp)
            · obtain ⟨k, hk⟩ := hd
              have h1 : (Polynomial.X ^ 2 + Polynomial.C (0 : ZMod 2) * Polynomial.X + Polynomial.C (1 : ZMod 2)).eval 1 = 0 := by
                simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
                  Polynomial.eval_C, Polynomial.eval_X]; decide
              exact hp_no_root 1 (by rw [hk, Polynomial.eval_mul, h1, zero_mul])
            · obtain ⟨k, hk⟩ := hd
              exact hp_no_root 0 (by rw [hk, Polynomial.eval_mul]; simp)
            · obtain ⟨k, hk⟩ := hd
              have hdiv_1 : (Polynomial.X ^ 2 + Polynomial.X + 1) ∣ (1 : Polynomial (ZMod 2)) := by
                refine ⟨k - (Polynomial.X ^ 3 + Polynomial.X ^ 2), ?_⟩
                simp only [p5_zmod2, map_one, one_mul] at hk
                linear_combination hk + (Polynomial.X ^ 4 + Polynomial.X ^ 3) * h2P
              have hdeg1 := Polynomial.natDegree_le_of_dvd hdiv_1 one_ne_zero
              have hdeg_q : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 2 := by
                rw [show Polynomial.X ^ 2 + Polynomial.X + 1 = Polynomial.X ^ 2 + (Polynomial.X + 1) by ring,
                  Polynomial.natDegree_add_eq_left_of_natDegree_lt (by
                    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) ?_; simp),
                  Polynomial.natDegree_X_pow]
              simp only [Polynomial.natDegree_one] at hdeg1; omega
          rw [hr_eq] at hr
          exact hrem (r.coeff 1) (r.coeff 0) hr
      have hcases : (f.natDegree = 1 ∨ f.natDegree = 2) ∨ (g.natDegree = 1 ∨ g.natDegree = 2) := by omega
      rcases hcases with hf | hg
      · exact hsmall f ⟨g, hfg⟩ hf
      · exact hsmall g ⟨f, by rw [hfg, mul_comm]⟩ hg

private def supp8_17 : Finset ℕ := {0, 4, 5, 6, 7, 12, 15, 16}

private def supp24_17 : Finset ℕ :=
  {0, 1, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27}

private noncomputable def f3_17 : Polynomial (ZMod 2) :=
  Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1

private noncomputable def f4_17 : Polynomial (ZMod 2) :=
  Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 2 + Polynomial.X + 1

private noncomputable def q24_17 : Polynomial (ZMod 2) :=
  1 + Polynomial.X + Polynomial.X ^ 3 + Polynomial.X ^ 5 + Polynomial.X ^ 6 +
  Polynomial.X ^ 9 + Polynomial.X ^ 11

private noncomputable def p8_17 : Polynomial (ZMod 2) :=
  1 + Polynomial.X ^ 4 + Polynomial.X ^ 5 + Polynomial.X ^ 6 +
  Polynomial.X ^ 7 + Polynomial.X ^ 12 + Polynomial.X ^ 15 + Polynomial.X ^ 16

private noncomputable def p24_17 : Polynomial (ZMod 2) :=
  1 + Polynomial.X + Polynomial.X ^ 3 + Polynomial.X ^ 4 + Polynomial.X ^ 5 + Polynomial.X ^ 6 +
  Polynomial.X ^ 7 + Polynomial.X ^ 9 + Polynomial.X ^ 10 + Polynomial.X ^ 11 + Polynomial.X ^ 12 +
  Polynomial.X ^ 13 + Polynomial.X ^ 14 + Polynomial.X ^ 17 + Polynomial.X ^ 18 + Polynomial.X ^ 19 +
  Polynomial.X ^ 20 + Polynomial.X ^ 21 + Polynomial.X ^ 22 + Polynomial.X ^ 23 + Polynomial.X ^ 24 +
  Polynomial.X ^ 25 + Polynomial.X ^ 26 + Polynomial.X ^ 27

private lemma p8_17_eq_sum : p8_17 = ∑ e ∈ supp8_17, Polynomial.X ^ e := by
  simp [p8_17, supp8_17]; ring

private lemma p24_17_eq_sum : p24_17 = ∑ e ∈ supp24_17, Polynomial.X ^ e := by
  simp [p24_17, supp24_17]; ring

private lemma p8_17_fac : p8_17 = (Polynomial.X + 1) * p5_zmod2 * f3_17 * f4_17 := by
  have h2P : (2 : Polynomial (ZMod 2)) = 0 := by
    have : (2 : ZMod 2) = 0 := by decide
    rw [← map_ofNat Polynomial.C 2, this, map_zero]
  unfold p8_17 p5_zmod2 f3_17 f4_17
  linear_combination (-Polynomial.X - 2 * Polynomial.X ^ 2 - 3 * Polynomial.X ^ 3 - 4 * Polynomial.X ^ 4 -
    6 * Polynomial.X ^ 5 - 7 * Polynomial.X ^ 6 - 8 * Polynomial.X ^ 7 - 8 * Polynomial.X ^ 8 -
    8 * Polynomial.X ^ 9 - 8 * Polynomial.X ^ 10 - 6 * Polynomial.X ^ 11 - 4 * Polynomial.X ^ 12 -
    3 * Polynomial.X ^ 13 - 2 * Polynomial.X ^ 14 - Polynomial.X ^ 15) * h2P

private lemma p24_17_fac : p24_17 = q24_17 * p8_17 := by
  have h2P : (2 : Polynomial (ZMod 2)) = 0 := by
    have : (2 : ZMod 2) = 0 := by decide
    rw [← map_ofNat Polynomial.C 2, this, map_zero]
  unfold p24_17 q24_17 p8_17
  linear_combination (-Polynomial.X ^ 5 - Polynomial.X ^ 6 - Polynomial.X ^ 7 - Polynomial.X ^ 8 -
    Polynomial.X ^ 9 - Polynomial.X ^ 10 - Polynomial.X ^ 11 - Polynomial.X ^ 12 - Polynomial.X ^ 13 -
    2 * Polynomial.X ^ 15 - 2 * Polynomial.X ^ 16 - Polynomial.X ^ 17 - Polynomial.X ^ 18 - Polynomial.X ^ 21) * h2P

private lemma f3_17_comp : f3_17.comp (Polynomial.X ^ 3) =
    p5_zmod2 * (1 + Polynomial.X ^ 2 + Polynomial.X ^ 4 + Polynomial.X ^ 5 + Polynomial.X ^ 10) := by
  have h2P : (2 : Polynomial (ZMod 2)) = 0 := by
    have : (2 : ZMod 2) = 0 := by decide
    rw [← map_ofNat Polynomial.C 2, this, map_zero]
  unfold f3_17 p5_zmod2
  simp only [Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp, ← pow_mul]
  linear_combination (-Polynomial.X ^ 2 - Polynomial.X ^ 4 - Polynomial.X ^ 5 - Polynomial.X ^ 7 - Polynomial.X ^ 10) * h2P

private lemma f4_17_comp : f4_17.comp (Polynomial.X ^ 5) =
    p5_zmod2 * (1 + Polynomial.X ^ 2 + Polynomial.X ^ 4 + Polynomial.X ^ 6 +
      Polynomial.X ^ 7 + Polynomial.X ^ 8 + Polynomial.X ^ 11 + Polynomial.X ^ 12 +
      Polynomial.X ^ 14 + Polynomial.X ^ 17 + Polynomial.X ^ 20) := by
  have h2P : (2 : Polynomial (ZMod 2)) = 0 := by
    have : (2 : ZMod 2) = 0 := by decide
    rw [← map_ofNat Polynomial.C 2, this, map_zero]
  unfold f4_17 p5_zmod2
  simp only [Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp, ← pow_mul]
  linear_combination (-Polynomial.X ^ 2 - Polynomial.X ^ 4 - Polynomial.X ^ 6 - Polynomial.X ^ 7 -
    Polynomial.X ^ 8 - Polynomial.X ^ 9 - Polynomial.X ^ 11 - Polynomial.X ^ 12 - Polynomial.X ^ 13 -
    Polynomial.X ^ 14 - Polynomial.X ^ 16 - Polynomial.X ^ 17 - Polynomial.X ^ 19 - Polynomial.X ^ 22) * h2P

private lemma vecToPoly_ind_supp (S : Finset ℕ) (hS : ∀ e ∈ S, e < 2 ^ 5 - 1) :
    vecToPoly (fun j : Fin (2 ^ 5 - 1) => if (j : ℕ) ∈ S then (1 : ZMod 2) else 0) =
    ∑ e ∈ S, (Polynomial.X : Polynomial (ZMod 2)) ^ e := by
  have hcoeff_sum : ∀ k : ℕ,
      (∑ e ∈ S, (Polynomial.X : Polynomial (ZMod 2)) ^ e).coeff k = if k ∈ S then 1 else 0 := by
    intro k
    change (Polynomial.lcoeff (ZMod 2) k) (∑ e ∈ S, Polynomial.X ^ e) = _
    rw [map_sum]
    have hterm : ∀ e ∈ S, (Polynomial.lcoeff (ZMod 2) k) ((Polynomial.X : Polynomial (ZMod 2)) ^ e) =
        if e = k then 1 else 0 := by
      intro e _
      change ((Polynomial.X : Polynomial (ZMod 2)) ^ e).coeff k = _
      rw [Polynomial.coeff_X_pow]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  ext k
  rw [vecToPoly_coeff, hcoeff_sum]
  split_ifs with h1 h2 h2
  · rfl
  · rfl
  · exact absurd (hS k h2) h1
  · rfl

private lemma hammingWt_ind_supp (S : Finset ℕ) (hS : ∀ e ∈ S, e < 2 ^ 5 - 1) :
    hammingWt (fun j : Fin (2 ^ 5 - 1) => if (j : ℕ) ∈ S then (1 : ZMod 2) else 0) = S.card := by
  unfold hammingWt
  letI := Classical.decEq (ZMod 2)
  refine Finset.card_bij (fun (j : Fin (2 ^ 5 - 1)) _ => (j : ℕ)) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
  · intro j hj
    have hne : (if (j : ℕ) ∈ S then (1 : ZMod 2) else 0) ≠ 0 := (Finset.mem_filter.mp hj).2
    by_contra hnot
    rw [if_neg hnot] at hne; exact hne rfl
  · intro e he
    refine ⟨⟨e, hS e he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    simp [he]

private lemma exists_hasMaxWt {F : Type} [Field F] [Fintype F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (c0 : Fin n → F) (hc0 : c0 ∈ C) (hne : c0 ≠ 0) :
    ∃ wmax : ℕ, hasMaxWt C wmax := by
  classical
  set S : Finset ℕ := (Finset.univ.filter (fun c : Fin n → F => c ∈ C ∧ c ≠ 0)).image hammingWt
  have hSne : S.Nonempty := ⟨hammingWt c0, Finset.mem_image.mpr
    ⟨c0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0, hne⟩, rfl⟩⟩
  obtain ⟨wmax, hwmax_mem, hwmax_ge⟩ := Finset.exists_max_image S id hSne
  obtain ⟨c, hc, hcw⟩ := Finset.mem_image.mp hwmax_mem
  have ⟨hcC, hc_ne⟩ := (Finset.mem_filter.mp hc).2
  refine ⟨wmax, ?_, c, hcC, hc_ne, hcw⟩
  intro v hv hv0
  exact hwmax_ge (hammingWt v) (Finset.mem_image.mpr
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hv0⟩, rfl⟩)

theorem refute_claim_14 : ¬ claim_14 := by
  classical
  intro hclaim
  letI : Fact (Irreducible p5_zmod2) := ⟨p5_zmod2_irred⟩
  let K := AdjoinRoot p5_zmod2
  let pb := AdjoinRoot.powerBasis p5_zmod2_monic.ne_zero
  have hfin : Module.finrank (ZMod 2) K = 5 := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, p5_zmod2_deg]
  letI : Fintype K := Fintype.ofEquiv (Fin pb.dim → ZMod 2) pb.basis.equivFun.symm
  have hcardK : Fintype.card K = 32 := by
    have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
    rw [ZMod.card 2, hfin] at hc; norm_num at hc; exact hc
  let α : K := AdjoinRoot.root p5_zmod2
  have hα_rel : α ^ 5 + α ^ 2 + 1 = 0 := by
    have h : Polynomial.eval₂ (AdjoinRoot.of p5_zmod2) α (Polynomial.X ^ 5 + Polynomial.X ^ 2 + 1) = 0 :=
      AdjoinRoot.eval₂_root p5_zmod2
    simpa [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one] using h
  have h2K : (2 : K) = 0 := by
    have : (2 : ZMod 2) = 0 := by decide
    rw [← map_ofNat (algebraMap (ZMod 2) K) 2, this, map_zero]
  have hα0 : α ≠ 0 := by intro h0; rw [h0] at hα_rel; simp at hα_rel
  have hα1 : α ≠ 1 := by
    intro h1; rw [h1] at hα_rel
    exact one_ne_zero (show (1 : K) = 0 by linear_combination hα_rel - h2K)
  have hα_prim : IsPrimitiveRoot α (2 ^ 5 - 1) := by
    rw [show 2 ^ 5 - 1 = 31 by norm_num]
    have hpow31 : α ^ 31 = 1 := by
      have h := FiniteField.pow_card_sub_one_eq_one α hα0
      rw [hcardK] at h; exact h
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨hpow31, fun l hl => ?_⟩
    have hdvd : orderOf α ∣ 31 := orderOf_dvd_of_pow_eq_one hpow31
    have hord_ne1 : orderOf α ≠ 1 := fun h1 => hα1 (orderOf_eq_one_iff.mp h1)
    have hord31 : orderOf α = 31 := ((Nat.dvd_prime (by norm_num)).mp hdvd).resolve_left hord_ne1
    rw [← hord31]; exact orderOf_dvd_of_pow_eq_one hl
  have hd3_eq : delta3 2 5 = 7 := by unfold delta3; norm_num
  set C := tildeBchCode (ZMod 2) α (2 ^ 5 - 1) (delta3 2 5)
  let c8 : Fin (2 ^ 5 - 1) → ZMod 2 := fun j => if (j : ℕ) ∈ supp8_17 then 1 else 0
  let c24 : Fin (2 ^ 5 - 1) → ZMod 2 := fun j => if (j : ℕ) ∈ supp24_17 then 1 else 0
  have hS8 : ∀ e ∈ supp8_17, e < 2 ^ 5 - 1 := by decide
  have hS24 : ∀ e ∈ supp24_17, e < 2 ^ 5 - 1 := by decide
  have hvec8 : vecToPoly c8 = p8_17 := by rw [vecToPoly_ind_supp supp8_17 hS8, ← p8_17_eq_sum]
  have hvec24 : vecToPoly c24 = p24_17 := by rw [vecToPoly_ind_supp supp24_17 hS24, ← p24_17_eq_sum]
  have hpα : Polynomial.aeval α p5_zmod2 = 0 := by
    change Polynomial.aeval α (Polynomial.X ^ 5 + Polynomial.X ^ 2 + 1) = 0
    simp only [map_add, map_pow, map_one, Polynomial.aeval_X]; exact hα_rel
  have hf3_root : Polynomial.aeval (α ^ 3) f3_17 = 0 := by
    have hcomp := congrArg (Polynomial.aeval α) f3_17_comp
    rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, map_mul, hpα, zero_mul] at hcomp
    exact hcomp
  have hf4_root : Polynomial.aeval (α ^ 5) f4_17 = 0 := by
    have hcomp := congrArg (Polynomial.aeval α) f4_17_comp
    rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, map_mul, hpα, zero_mul] at hcomp
    exact hcomp
  have haeval_sq : ∀ (x : K) (P : Polynomial (ZMod 2)),
      Polynomial.aeval (x ^ 2) P = (Polynomial.aeval x P) ^ 2 := by
    intro x P
    refine Polynomial.induction_on' P ?_ ?_
    · intro P1 P2 h1 h2
      rw [map_add, map_add, h1, h2, pow_card_add (ZMod.card 2)]
    · intro k r
      have hr2 : ∀ u : ZMod 2, u ^ 2 = u := by decide
      simp only [Polynomial.aeval_monomial, mul_pow, ← map_pow, hr2 r, ← pow_mul, mul_comm 2 k]
  have hc8_mem : c8 ∈ C := by
    change c8 ∈ tildeBchCode (ZMod 2) α (2 ^ 5 - 1) (delta3 2 5)
    rw [mem_tildeBchCode_iff (ZMod.card 2) hfin (by omega) hα_prim (by rw [hd3_eq]; omega) (by rw [hd3_eq]; norm_num)]
    intro i hi
    rw [hd3_eq] at hi
    have hi' := Finset.mem_range.mp hi
    rw [hvec8]
    have h0 : Polynomial.aeval (α ^ 0) p8_17 = 0 := by
      rw [p8_17_fac, pow_zero, map_mul, map_mul, map_mul, map_add, Polynomial.aeval_X, map_one,
        show (1 : K) + 1 = 0 by linear_combination h2K, zero_mul, zero_mul, zero_mul]
    have h1 : Polynomial.aeval (α ^ 1) p8_17 = 0 := by
      rw [p8_17_fac, pow_one, map_mul, map_mul, map_mul, hpα, mul_zero, zero_mul, zero_mul]
    have h3 : Polynomial.aeval (α ^ 3) p8_17 = 0 := by
      rw [p8_17_fac, map_mul, map_mul, map_mul, hf3_root, mul_zero, zero_mul]
    have h5 : Polynomial.aeval (α ^ 5) p8_17 = 0 := by
      rw [p8_17_fac, map_mul, map_mul, map_mul, hf4_root, mul_zero]
    interval_cases i
    · exact h0
    · exact h1
    · rw [show α ^ 2 = (α ^ 1) ^ 2 by ring, haeval_sq, h1, zero_pow (by norm_num)]
    · exact h3
    · rw [show α ^ 4 = ((α ^ 1) ^ 2) ^ 2 by ring, haeval_sq, haeval_sq, h1, zero_pow (by norm_num), zero_pow (by norm_num)]
    · exact h5
    · rw [show α ^ 6 = (α ^ 3) ^ 2 by ring, haeval_sq, h3, zero_pow (by norm_num)]
  have hc24_mem : c24 ∈ C := by
    change tildeBchGenPoly (ZMod 2) α (delta3 2 5) ∣ vecToPoly c24
    have hc8_dvd : tildeBchGenPoly (ZMod 2) α (delta3 2 5) ∣ vecToPoly c8 := hc8_mem
    rw [hvec24, p24_17_fac, ← hvec8]
    exact dvd_mul_of_dvd_right hc8_dvd q24_17
  have hc8_wt : hammingWt c8 = 8 := by
    rw [hammingWt_ind_supp supp8_17 hS8]; decide
  have hc24_wt : hammingWt c24 = 24 := by
    rw [hammingWt_ind_supp supp24_17 hS24]; decide
  have hc8_ne0 : c8 ≠ 0 := by intro h0; rw [h0] at hc8_wt; unfold hammingWt at hc8_wt; simp at hc8_wt
  have hc24_ne0 : c24 ≠ 0 := by intro h0; rw [h0] at hc24_wt; unfold hammingWt at hc24_wt; simp at hc24_wt
  have hdim_pos : 0 < Module.finrank (ZMod 2) C := by
    have hle : Submodule.span (ZMod 2) {c8} ≤ C := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hc8_mem)
    have h1 := Submodule.finrank_mono hle
    rw [finrank_span_singleton hc8_ne0] at h1; omega
  obtain ⟨wmin, hwmin⟩ := exists_hasMinDist_of_finrank_pos C hdim_pos
  obtain ⟨wmax, hwmax⟩ := exists_hasMaxWt C c8 hc8_mem hc8_ne0
  have hineq := (hclaim 2 5 (by omega) (ZMod 2) K α (ZMod.card 2) hfin hα_prim).2 wmin wmax hwmin hwmax
  have hmin_le : wmin ≤ 8 := by rw [← hc8_wt]; exact hwmin.1 c8 hc8_mem hc8_ne0
  have hmax_ge : 24 ≤ wmax := by rw [← hc24_wt]; exact hwmax.1 c24 hc24_mem hc24_ne0
  have hmin_q : (wmin : ℚ) ≤ 8 := by exact_mod_cast hmin_le
  have hmax_q : (24 : ℚ) ≤ (wmax : ℚ) := by exact_mod_cast hmax_ge
  have hmax_pos : (0 : ℚ) < (wmax : ℚ) := by linarith
  have hdiv_le : (wmin : ℚ) / (wmax : ℚ) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ hmax_pos (by norm_num : (0 : ℚ) < 3)]
    linarith
  norm_num at hineq
  linarith

end Audit.A3424
