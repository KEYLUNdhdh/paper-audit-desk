import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

set_option autoImplicit false

namespace Audit.A3234

open scoped BigOperators

/-! ### Shared definitions for 1508.04675 -/

/-- The matching polynomial of K_{d,d} evaluated at `lam` (explicit closed form). -/
def matchPolyKdd (d : ℕ) (lam : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (d + 1),
    ((d.choose m : ℝ) ^ 2 * (Nat.factorial m : ℝ)) * lam ^ m

/-- Linear factor `beta_t = 1 + t * lam`. -/
def betaVal (t : ℤ) (lam : ℝ) : ℝ :=
  1 + (t : ℝ) * lam

/-- Closed-form edge occupancy fraction of `K_{d,d}`. -/
noncomputable def alphaMK (d : ℕ) (lam : ℝ) : ℝ :=
  lam * matchPolyKdd (d - 1) lam / matchPolyKdd d lam

/-- Downward recursion for dual variables `Lambda_{d - 1 - step}` of the matching LP. -/
noncomputable def dualLamDown (d : ℕ) (lam : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 =>
      (lam + ((d - 1 : ℕ) : ℝ) * lam ^ 2 -
        alphaMK d lam * betaVal (d - 1 : ℕ) lam * betaVal d lam) /
        (((d - 1 : ℕ) : ℝ) * lam)
  | m + 2 =>
      let i : ℕ := d - 2 - m
      let lam_i := dualLamDown d lam (m + 1)
      let lam_ip1 := dualLamDown d lam m
      let bi := betaVal i lam
      (lam_i * (((d - 1 - i : ℕ) : ℝ) + (i : ℝ) ^ 2 * lam) -
        lam_ip1 * ((d - 1 - i : ℕ) : ℝ) +
        (i : ℝ) * lam * bi -
        alphaMK d lam * bi * (((d - 1 : ℕ) : ℝ) * bi + (i : ℝ) * lam)) /
        ((i : ℝ) ^ 2 * lam)

/-- Dual variable `Lambda_t` for `0 ≤ t ≤ d - 1`. -/
noncomputable def dualLam (d : ℕ) (lam : ℝ) (t : ℕ) : ℝ :=
  dualLamDown d lam (d - 1 - t)

/-- Function `F_d(t)` from Eq. (11). -/
noncomputable def FdVal (d : ℕ) (lam : ℝ) (t : ℕ) : ℝ :=
  if t = 0 then 0
  else (t : ℝ) * (lam * (1 - (d : ℝ) * alphaMK d lam) + dualLam d lam t - dualLam d lam (t - 1))

/-- Explicit RHS of Claim 2 (Eq. 12). -/
noncomputable def FdExplicit (d : ℕ) (lam : ℝ) (t : ℕ) : ℝ :=
  ((t : ℝ) * ((d - 1 : ℕ) : ℝ) / matchPolyKdd d lam) *
    ∑ l ∈ Finset.Icc (t - 1) (d - 2),
      ((Nat.factorial (d - 1 - t) : ℝ) / (Nat.factorial (l + 1 - t) : ℝ)) *
        lam ^ (d - l) * matchPolyKdd l lam

/-! ### Helper lemmas for `matchPolyKdd`, Claim 2 (`claim_6`), and Claim 3 (`claim_7`) -/

private lemma matchPolyKdd_pos (d : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    0 < matchPolyKdd d lam := by
  unfold matchPolyKdd
  have h0 : 0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.succ_pos d)
  have hterm0 : (0 : ℝ) < ((d.choose 0 : ℝ) ^ 2 * (Nat.factorial 0 : ℝ)) * lam ^ 0 := by
    simp
  have hnonneg : ∀ m ∈ Finset.range (d + 1),
      0 ≤ ((d.choose m : ℝ) ^ 2 * (Nat.factorial m : ℝ)) * lam ^ m := by
    intro m _
    positivity
  calc (0 : ℝ) < ((d.choose 0 : ℝ) ^ 2 * (Nat.factorial 0 : ℝ)) * lam ^ 0 := hterm0
    _ ≤ ∑ m ∈ Finset.range (d + 1), ((d.choose m : ℝ) ^ 2 * (Nat.factorial m : ℝ)) * lam ^ m :=
      Finset.single_le_sum hnonneg h0

private lemma matchPolyKdd_zero (lam : ℝ) : matchPolyKdd 0 lam = 1 := by
  simp [matchPolyKdd]

private lemma matchPolyKdd_one (lam : ℝ) : matchPolyKdd 1 lam = 1 + lam := by
  simp [matchPolyKdd, Finset.sum_range_succ]

private lemma matchPolyKdd_two (lam : ℝ) : matchPolyKdd 2 lam = 1 + 4 * lam + 2 * lam ^ 2 := by
  unfold matchPolyKdd
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose, Nat.factorial]

private lemma nat_choose_abs (n k : ℕ) : (n + 1).choose (k + 1) * (k + 1) = (n + 1) * n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hp1 : (n + 2).choose (k + 2) = (n + 1).choose (k + 1) + (n + 1).choose (k + 2) :=
        Nat.choose_succ_succ (n + 1) (k + 1)
      have hp2 : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) :=
        Nat.choose_succ_succ n k
      have h1 := ih (k + 1)
      have h2 := ih k
      rw [hp1, add_mul, mul_add]
      nlinarith [hp2, h1, h2]

/-- Coefficient helper for Laguerre identity:
    `C(d, m)^2 * m! = C(d-1, m)^2 * m! + (2d-1) C(d-1, m-1)^2 (m-1)! - (d-1)^2 C(d-2, m-2)^2 (m-2)!` -/
private lemma laguerre_coeff_id (d m : ℕ) (hd : 2 ≤ d) :
    ((d.choose m : ℝ) ^ 2 * (Nat.factorial m : ℝ)) =
      (( (d - 1).choose m : ℝ) ^ 2 * (Nat.factorial m : ℝ)) +
      (if 1 ≤ m then
        ((2 * d - 1 : ℕ) : ℝ) * (((d - 1).choose (m - 1) : ℝ) ^ 2 * (Nat.factorial (m - 1) : ℝ))
      else 0) -
      (if 2 ≤ m then
        (((d - 1 : ℕ) : ℝ) ^ 2) * (((d - 2).choose (m - 2) : ℝ) ^ 2 * (Nat.factorial (m - 2) : ℝ))
      else 0) := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
  cases m with
  | zero => simp
  | succ m1 =>
    cases m1 with
    | zero =>
      have hsub1 : d' + 2 - 1 = d' + 1 := by omega
      have h1 : ((2 * (d' + 2) - 1 : ℕ) : ℝ) = 2 * (d' : ℝ) + 3 := by
        have : 2 * (d' + 2) - 1 = 2 * d' + 3 := by omega
        rw [this]; push_cast; ring
      simp [hsub1, h1, Nat.choose_one_right]
      ring
    | succ m2 =>
      simp only [show 1 ≤ m2 + 2 by omega, ↓reduceIte, show 2 ≤ m2 + 2 by omega]
      have hsub1 : d' + 2 - 1 = d' + 1 := by omega
      have hsub2 : d' + 2 - 2 = d' := by omega
      have hm1 : m2 + 2 - 1 = m2 + 1 := by omega
      have hm2 : m2 + 2 - 2 = m2 := by omega
      have h2d : ((2 * (d' + 2) - 1 : ℕ) : ℝ) = 2 * (d' : ℝ) + 3 := by
        have : 2 * (d' + 2) - 1 = 2 * d' + 3 := by omega
        rw [this]; push_cast; ring
      rw [hsub1, hsub2, hm1, hm2, h2d]
      have hc1 : ((d' + 2).choose (m2 + 2) : ℝ) =
          ((d' + 1).choose (m2 + 2) : ℝ) + ((d' + 1).choose (m2 + 1) : ℝ) := by
        have hnat : (d' + 2).choose (m2 + 2) = (d' + 1).choose (m2 + 2) + (d' + 1).choose (m2 + 1) := by
          rw [Nat.choose_succ_succ (d' + 1) (m2 + 1), add_comm]
        exact_mod_cast hnat
      have hAB : ((d' + 1).choose (m2 + 2) : ℝ) * ((m2 : ℝ) + 2) =
          ((d' : ℝ) - (m2 : ℝ)) * ((d' + 1).choose (m2 + 1) : ℝ) := by
        by_cases hle : m2 + 1 ≤ d' + 1
        · have hnat : (d' + 1).choose (m2 + 2) * (m2 + 2) =
              (d' + 1 - (m2 + 1)) * (d' + 1).choose (m2 + 1) := by
            have := Nat.choose_succ_right_eq (d' + 1) (m2 + 1)
            linarith
          have hreal : ((d' + 1).choose (m2 + 2) : ℝ) * ((m2 + 2 : ℕ) : ℝ) =
              ((d' + 1 - (m2 + 1) : ℕ) : ℝ) * ((d' + 1).choose (m2 + 1) : ℝ) := by
            exact_mod_cast hnat
          have hsub : ((d' + 1 - (m2 + 1) : ℕ) : ℝ) = (d' : ℝ) - (m2 : ℝ) := by
            have : d' + 1 - (m2 + 1) = d' - m2 := by omega
            rw [this, Nat.cast_sub (by omega)]
          rw [hsub] at hreal
          push_cast at hreal ⊢
          exact hreal
        · have h0a : (d' + 1).choose (m2 + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          have h0b : (d' + 1).choose (m2 + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [h0a, h0b]
      have hBC : ((d' + 1).choose (m2 + 1) : ℝ) * ((m2 : ℝ) + 1) =
          ((d' : ℝ) + 1) * (d'.choose m2 : ℝ) := by
        have hreal : ((d' + 1).choose (m2 + 1) : ℝ) * ((m2 + 1 : ℕ) : ℝ) =
            ((d' + 1 : ℕ) : ℝ) * (d'.choose m2 : ℝ) := by
          exact_mod_cast nat_choose_abs d' m2
        push_cast at hreal ⊢
        exact hreal
      have hf2 : (Nat.factorial (m2 + 2) : ℝ) =
          ((m2 : ℝ) + 2) * ((m2 : ℝ) + 1) * (Nat.factorial m2 : ℝ) := by
        simp [Nat.factorial_succ]; ring
      have hf1 : (Nat.factorial (m2 + 1) : ℝ) =
          ((m2 : ℝ) + 1) * (Nat.factorial m2 : ℝ) := by
        simp [Nat.factorial_succ]
      rw [hc1, hf2, hf1]
      set A := ((d' + 1).choose (m2 + 2) : ℝ)
      set B := ((d' + 1).choose (m2 + 1) : ℝ)
      set C := (d'.choose m2 : ℝ)
      set F := (Nat.factorial m2 : ℝ)
      push_cast
      have hCsq : ((d' : ℝ) + 1) ^ 2 * C ^ 2 = B ^ 2 * ((m2 : ℝ) + 1) ^ 2 := by
        linear_combination (B * ((m2 : ℝ) + 1) + ((d' : ℝ) + 1) * C) * (-hBC)
      linear_combination (2 * B * ((m2 : ℝ) + 1) * F) * hAB + F * hCsq

/-- Laguerre 3-term identity Eq. (13): `MK(d) - beta_{2d-1} * MK(d-1) + (d-1)^2 * lam^2 * MK(d-2) = 0`. -/
private lemma matchPolyKdd_laguerre (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) :
    matchPolyKdd d lam - betaVal (2 * d - 1 : ℕ) lam * matchPolyKdd (d - 1) lam +
      ((d - 1 : ℕ) : ℝ) ^ 2 * lam ^ 2 * matchPolyKdd (d - 2) lam = 0 := by
  unfold matchPolyKdd betaVal
  have h1 : ((2 * d - 1 : ℕ) : ℤ) = (2 * d - 1 : ℕ) := rfl
  -- Expand each sum as a sum over `m ∈ Finset.range (d + 1)`
  have hA : ∑ m ∈ Finset.range d, (((d - 1).choose m : ℝ) ^ 2 * (Nat.factorial m : ℝ)) * lam ^ m =
      ∑ m ∈ Finset.range (d + 1), (((d - 1).choose m : ℝ) ^ 2 * (Nat.factorial m : ℝ)) * lam ^ m := by
    rw [Finset.sum_range_succ]
    have h0 : (d - 1).choose d = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h0]
  have hB : (((2 * d - 1 : ℕ) : ℝ) * lam) *
      ∑ m ∈ Finset.range d, (((d - 1).choose m : ℝ) ^ 2 * (Nat.factorial m : ℝ)) * lam ^ m =
      ∑ m ∈ Finset.range (d + 1),
        (if 1 ≤ m then
          ((2 * d - 1 : ℕ) : ℝ) * (((d - 1).choose (m - 1) : ℝ) ^ 2 * (Nat.factorial (m - 1) : ℝ))
        else 0) * lam ^ m := by
    rw [Finset.mul_sum, Finset.sum_range_succ']
    simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [show 1 ≤ m + 1 by omega, ↓reduceIte, Nat.add_sub_cancel, pow_succ]
    ring
  have hC : (((d - 1 : ℕ) : ℝ) ^ 2 * lam ^ 2) *
      ∑ m ∈ Finset.range (d - 1), (((d - 2).choose m : ℝ) ^ 2 * (Nat.factorial m : ℝ)) * lam ^ m =
      ∑ m ∈ Finset.range (d + 1),
        (if 2 ≤ m then
          (((d - 1 : ℕ) : ℝ) ^ 2) * (((d - 2).choose (m - 2) : ℝ) ^ 2 * (Nat.factorial (m - 2) : ℝ))
        else 0) * lam ^ m := by
    have hd_eq : d + 1 = (d - 1) + 2 := by omega
    rw [Finset.mul_sum, hd_eq, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [show ¬ (2 ≤ 0) by omega, show ¬ (2 ≤ 1) by omega, ↓reduceIte, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h2m : 2 ≤ m + 1 + 1 := by omega
    have hsubm : m + 1 + 1 - 2 = m := by omega
    simp only [h2m, ↓reduceIte, hsubm, pow_succ]
    ring
  have hdm1 : d - 1 + 1 = d := by omega
  have hdm2 : d - 2 + 1 = d - 1 := by omega
  rw [hdm1, hdm2]
  have hexp : (1 + (((2 * d - 1 : ℕ) : ℤ) : ℝ) * lam) *
      ∑ m ∈ Finset.range d, (((d - 1).choose m : ℝ) ^ 2 * (Nat.factorial m : ℝ)) * lam ^ m =
      (∑ m ∈ Finset.range d, (((d - 1).choose m : ℝ) ^ 2 * (Nat.factorial m : ℝ)) * lam ^ m) +
      (((2 * d - 1 : ℕ) : ℝ) * lam) *
        ∑ m ∈ Finset.range d, (((d - 1).choose m : ℝ) ^ 2 * (Nat.factorial m : ℝ)) * lam ^ m := by
    push_cast; ring
  rw [hexp, hB, hA, hC, sub_add_eq_add_sub, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun m _ => ?_
  have hcoeff := laguerre_coeff_id d m hd
  linear_combination hcoeff * lam ^ m

/-- Helper `Phi_d(t)` from the proof of Claim 2. -/
private noncomputable def phiVal (d : ℕ) (lam : ℝ) (t : ℕ) : ℝ :=
  (Nat.factorial (d - 1 - t) : ℝ) *
    ((∑ l ∈ Finset.Icc t (d - 2),
        lam ^ (d - l) * matchPolyKdd l lam / (Nat.factorial (l - t) : ℝ)) -
      (t : ℝ) ^ 2 *
      ∑ l ∈ Finset.Icc (t - 1) (d - 2),
        lam ^ (d + 1 - l) * matchPolyKdd l lam / (Nat.factorial (l + 1 - t) : ℝ)) -
    lam * (matchPolyKdd d lam - betaVal (d + t : ℕ) lam * matchPolyKdd (d - 1) lam)

private lemma phiVal_recurrence (d t : ℕ) (hd : 2 ≤ d) (ht1 : 1 ≤ t) (ht2 : t ≤ d - 1) (lam : ℝ) :
    phiVal (d + 1) lam t =
      lam * (((d - t : ℕ) : ℝ) * phiVal d lam t -
        matchPolyKdd (d + 1) lam + betaVal (2 * d + 1 : ℕ) lam * matchPolyKdd d lam -
        (d : ℝ) ^ 2 * lam ^ 2 * matchPolyKdd (d - 1) lam) := by
  unfold phiVal
  have hf : (Nat.factorial (d + 1 - 1 - t) : ℝ) =
      ((d - t : ℕ) : ℝ) * (Nat.factorial (d - 1 - t) : ℝ) := by
    have h1 : d + 1 - 1 - t = (d - 1 - t) + 1 := by omega
    have h2 : (d - 1 - t) + 1 = d - t := by omega
    rw [h1, Nat.factorial_succ, h2]; push_cast; rfl
  have hS1 : ∑ l ∈ Finset.Icc t (d + 1 - 2),
      lam ^ (d + 1 - l) * matchPolyKdd l lam / (Nat.factorial (l - t) : ℝ) =
      lam * (∑ l ∈ Finset.Icc t (d - 2),
        lam ^ (d - l) * matchPolyKdd l lam / (Nat.factorial (l - t) : ℝ)) +
      lam ^ 2 * matchPolyKdd (d - 1) lam / (Nat.factorial (d - 1 - t) : ℝ) := by
    have hIcc : Finset.Icc t (d + 1 - 2) = insert (d - 1) (Finset.Icc t (d - 2)) := by
      ext l
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : d - 1 ∉ Finset.Icc t (d - 2) := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnotmem, Finset.mul_sum, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun l hl => ?_
      simp only [Finset.mem_Icc] at hl
      have hp : d + 1 - l = (d - l) + 1 := by omega
      rw [hp, pow_succ]; ring
    · have hp : d + 1 - (d - 1) = 2 := by omega
      rw [hp]
  have hS2 : ∑ l ∈ Finset.Icc (t - 1) (d + 1 - 2),
      lam ^ (d + 1 + 1 - l) * matchPolyKdd l lam / (Nat.factorial (l + 1 - t) : ℝ) =
      lam * (∑ l ∈ Finset.Icc (t - 1) (d - 2),
        lam ^ (d + 1 - l) * matchPolyKdd l lam / (Nat.factorial (l + 1 - t) : ℝ)) +
      lam ^ 3 * matchPolyKdd (d - 1) lam / (Nat.factorial (d - t) : ℝ) := by
    have hIcc : Finset.Icc (t - 1) (d + 1 - 2) = insert (d - 1) (Finset.Icc (t - 1) (d - 2)) := by
      ext l
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : d - 1 ∉ Finset.Icc (t - 1) (d - 2) := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnotmem, Finset.mul_sum, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun l hl => ?_
      simp only [Finset.mem_Icc] at hl
      have hp : d + 1 + 1 - l = (d + 1 - l) + 1 := by omega
      rw [hp, pow_succ]; ring
    · have hp : d + 1 + 1 - (d - 1) = 3 := by omega
      have hf2 : d - 1 + 1 - t = d - t := by omega
      rw [hp, hf2]
  rw [hS1, hS2, hf]
  have hfac_pos : (Nat.factorial (d - 1 - t) : ℝ) ≠ 0 := by positivity
  have hdt_pos : ((d - t : ℕ) : ℝ) ≠ 0 := by
    have : 0 < d - t := by omega
    positivity
  have hfac_dt : (Nat.factorial (d - t) : ℝ) =
      ((d - t : ℕ) : ℝ) * (Nat.factorial (d - 1 - t) : ℝ) := by
    have h1 : d - t = (d - 1 - t) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ]
    rw [← h1]; push_cast; rfl
  rw [hfac_dt]
  have hdt_cast : ((d - t : ℕ) : ℝ) = (d : ℝ) - (t : ℝ) := by
    rw [Nat.cast_sub (by omega)]
  have hsub1 : d + 1 - 1 = d := by omega
  rw [hsub1]
  unfold betaVal
  push_cast
  field_simp [hfac_pos, hdt_pos]
  rw [hdt_cast]
  ring

private lemma phiVal_eq_zero (d t : ℕ) (hd : 2 ≤ d) (ht1 : 1 ≤ t) (ht2 : t ≤ d - 1) (lam : ℝ) :
    phiVal d lam t = 0 := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hteq : t = d
    · subst hteq
      unfold phiVal
      have h1 : t + 1 - 1 - t = 0 := by omega
      have hI1 : Finset.Icc t (t + 1 - 2) = ∅ := by
        ext l; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      have hI2 : Finset.Icc (t - 1) (t + 1 - 2) = {t - 1} := by
        ext l; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
      rw [h1, hI1, hI2]
      simp only [Nat.factorial_zero, Nat.cast_one, one_mul, Finset.sum_empty,
        Finset.sum_singleton, zero_sub]
      have hsub1 : t - 1 + 1 - t = 0 := by omega
      have hsub2 : t + 1 + 1 - (t - 1) = 3 := by omega
      have hsub3 : t + 1 - 1 = t := by omega
      rw [hsub1, hsub2, hsub3]
      simp only [Nat.factorial_zero, Nat.cast_one, div_one]
      have hlag := matchPolyKdd_laguerre (t + 1) (by omega) lam
      have h2d : 2 * (t + 1) - 1 = t + 1 + t := by omega
      have hdm1 : t + 1 - 1 = t := by omega
      have hdm2 : t + 1 - 2 = t - 1 := by omega
      rw [h2d, hdm1, hdm2] at hlag
      linear_combination -lam * hlag
    · have ht_le : t ≤ d - 1 := by omega
      have hd2 : 2 ≤ d := by omega
      rw [phiVal_recurrence d t hd2 ht1 ht_le lam, ih hd2 ht_le]
      have hlag := matchPolyKdd_laguerre (d + 1) (by omega) lam
      have h2d : 2 * (d + 1) - 1 = 2 * d + 1 := by omega
      have hdm1 : d + 1 - 1 = d := by omega
      have hdm2 : d + 1 - 2 = d - 1 := by omega
      rw [h2d, hdm1, hdm2] at hlag
      linear_combination -lam * hlag

/-- Claim 2 (Eq. 12): Explicit formula for `F_d(t)` for `d ≥ 2`, `1 ≤ t ≤ d - 1`. -/
def claim_6 : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (lam : ℝ), 0 < lam →
    ∀ (t : ℕ), 1 ≤ t → t ≤ d - 1 → FdVal d lam t = FdExplicit d lam t

private lemma FdVal_recurrence (d t : ℕ) (hd : 2 ≤ d) (ht1 : 1 ≤ t) (ht2 : t ≤ d - 2)
    {lam : ℝ} (hlam : 0 < lam) :
    ((d - 1 - t : ℕ) : ℝ) * FdVal d lam (t + 1) =
      ((t + 1 : ℕ) : ℝ) *
        ((t : ℝ) * lam * FdVal d lam t + ((d - 1 : ℕ) : ℝ) * lam -
          ((d - 1 : ℕ) : ℝ) * alphaMK d lam * betaVal (d + t : ℕ) lam) := by
  have ht_ne : t ≠ 0 := by omega
  have ht1_ne : t + 1 ≠ 0 := by omega
  unfold FdVal
  simp only [ht_ne, ht1_ne, ↓reduceIte, Nat.add_sub_cancel]
  -- Relate `dualLam d lam (t - 1)` to `dualLam d lam t` and `dualLam d lam (t + 1)` via `dualLamDown`!
  set m := d - 2 - t
  have hm0 : d - 1 - (t + 1) = m := by omega
  have hm1 : d - 1 - t = m + 1 := by omega
  have hm2 : d - 1 - (t - 1) = m + 2 := by omega
  have hrec : dualLam d lam (t - 1) =
      (dualLam d lam t * (((d - 1 - t : ℕ) : ℝ) + (t : ℝ) ^ 2 * lam) -
        dualLam d lam (t + 1) * ((d - 1 - t : ℕ) : ℝ) +
        (t : ℝ) * lam * betaVal t lam -
        alphaMK d lam * betaVal t lam * (((d - 1 : ℕ) : ℝ) * betaVal t lam + (t : ℝ) * lam)) /
        ((t : ℝ) ^ 2 * lam) := by
    unfold dualLam
    rw [hm2, hm1, hm0]
    have ht_eq : d - 2 - m = t := by omega
    rw [dualLamDown]
    simp only [ht_eq, hm1]
  have ht_pos : (t : ℝ) ≠ 0 := by positivity
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hden : (t : ℝ) ^ 2 * lam ≠ 0 := by positivity
  rw [hrec]
  unfold betaVal
  have hdm1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hdmt : ((d - 1 - t : ℕ) : ℝ) = (d : ℝ) - 1 - (t : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  push_cast
  rw [hdm1, hdmt]
  field_simp [hden]
  ring

private lemma FdExplicit_recurrence (d t : ℕ) (hd : 2 ≤ d) (ht1 : 1 ≤ t) (ht2 : t ≤ d - 2)
    {lam : ℝ} (hlam : 0 < lam) :
    ((d - 1 - t : ℕ) : ℝ) * FdExplicit d lam (t + 1) =
      ((t + 1 : ℕ) : ℝ) *
        ((t : ℝ) * lam * FdExplicit d lam t + ((d - 1 : ℕ) : ℝ) * lam -
          ((d - 1 : ℕ) : ℝ) * alphaMK d lam * betaVal (d + t : ℕ) lam) := by
  have hphi := phiVal_eq_zero d t hd ht1 (by omega) lam
  have hMK_pos : matchPolyKdd d lam ≠ 0 := ne_of_gt (matchPolyKdd_pos d hlam)
  unfold FdExplicit alphaMK
  unfold phiVal at hphi
  have hsub1 : d - 1 - (t + 1) = d - 2 - t := by omega
  have hfac : ((d - 1 - t : ℕ) : ℝ) * (Nat.factorial (d - 1 - (t + 1)) : ℝ) =
      (Nat.factorial (d - 1 - t) : ℝ) := by
    have h : d - 1 - t = (d - 1 - (t + 1)) + 1 := by omega
    conv_rhs => rw [h, Nat.factorial_succ]
    rw [← h]; push_cast; rfl
  have hsum1 : ∑ l ∈ Finset.Icc (t + 1 - 1) (d - 2),
      (Nat.factorial (d - 1 - (t + 1)) : ℝ) / (Nat.factorial (l + 1 - (t + 1)) : ℝ) *
        lam ^ (d - l) * matchPolyKdd l lam =
      (Nat.factorial (d - 1 - (t + 1)) : ℝ) *
        ∑ l ∈ Finset.Icc t (d - 2),
          lam ^ (d - l) * matchPolyKdd l lam / (Nat.factorial (l - t) : ℝ) := by
    rw [Nat.add_sub_cancel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have : l + 1 - (t + 1) = l - t := by omega
    rw [this]; ring
  have hsum2 : ∑ l ∈ Finset.Icc (t - 1) (d - 2),
      (Nat.factorial (d - 1 - t) : ℝ) / (Nat.factorial (l + 1 - t) : ℝ) *
        lam ^ (d - l) * matchPolyKdd l lam =
      (Nat.factorial (d - 1 - t) : ℝ) *
        ∑ l ∈ Finset.Icc (t - 1) (d - 2),
          lam ^ (d - l) * matchPolyKdd l lam / (Nat.factorial (l + 1 - t) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have hsum2_lam : lam * ∑ l ∈ Finset.Icc (t - 1) (d - 2),
      lam ^ (d - l) * matchPolyKdd l lam / (Nat.factorial (l + 1 - t) : ℝ) =
      ∑ l ∈ Finset.Icc (t - 1) (d - 2),
        lam ^ (d + 1 - l) * matchPolyKdd l lam / (Nat.factorial (l + 1 - t) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp only [Finset.mem_Icc] at hl
    have hp : d + 1 - l = (d - l) + 1 := by omega
    rw [hp, pow_succ]; ring
  rw [hsum1, hsum2]
  field_simp [hMK_pos]
  rw [← hsum2_lam] at hphi
  linear_combination ((d - 1 : ℕ) : ℝ) * hphi +
    (((d - 1 : ℕ) : ℝ) *
      ∑ l ∈ Finset.Icc t (d - 2),
        lam ^ (d - l) * matchPolyKdd l lam / (Nat.factorial (l - t) : ℝ)) * hfac

theorem prove_claim_6 : claim_6 := by
  intro d hd lam hlam t ht1 ht2
  -- Downward induction on `k = d - 1 - t`!
  suffices h : ∀ k : ℕ, k ≤ d - 2 → FdVal d lam (d - 1 - k) = FdExplicit d lam (d - 1 - k) by
    have := h (d - 1 - t) (by omega)
    have hteq : d - 1 - (d - 1 - t) = t := by omega
    rwa [hteq] at this
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.sub_zero]
    -- Base case: t = d - 1
    have hne : d - 1 ≠ 0 := by omega
    unfold FdVal FdExplicit dualLam
    simp only [hne, ↓reduceIte, Nat.sub_self, dualLamDown]
    have hsub1 : d - 1 - (d - 1 - 1) = 1 := by omega
    have hIcc : Finset.Icc (d - 1 - 1) (d - 2) = {d - 2} := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
    rw [hsub1, hIcc]
    simp only [dualLamDown, Finset.sum_singleton]
    have h1 : d - 2 + 1 - (d - 1) = 0 := by omega
    have h2 : d - (d - 2) = 2 := by omega
    rw [h1, h2]
    simp only [Nat.factorial_zero, Nat.cast_one, div_one]
    unfold alphaMK
    have hMK_pos : matchPolyKdd d lam ≠ 0 := ne_of_gt (matchPolyKdd_pos d hlam)
    have hdm1_pos : ((d - 1 : ℕ) : ℝ) ≠ 0 := by
      have : 0 < d - 1 := by omega
      positivity
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam
    have hlag := matchPolyKdd_laguerre d hd lam
    have hdm1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have h2d : ((2 * d - 1 : ℕ) : ℝ) = 2 * (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    unfold betaVal at hlag ⊢
    push_cast at hlag ⊢
    rw [hdm1, h2d] at hlag
    rw [hdm1] at hdm1_pos ⊢
    field_simp [hMK_pos, hdm1_pos, hlam_ne]
    linear_combination -hlag
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    set t' := d - 1 - (k + 1)
    have ht'_eq : t' + 1 = d - 1 - k := by omega
    have hrec1 := FdVal_recurrence d t' hd (by omega) (by omega) hlam
    have hrec2 := FdExplicit_recurrence d t' hd (by omega) (by omega) hlam
    have hprev' : FdVal d lam (t' + 1) = FdExplicit d lam (t' + 1) := by rwa [ht'_eq]
    rw [hprev'] at hrec1
    have hdiff : ((t' + 1 : ℕ) : ℝ) * ((t' : ℝ) * lam * (FdVal d lam t' - FdExplicit d lam t')) = 0 := by
      linarith
    have hfac_ne : ((t' + 1 : ℕ) : ℝ) * ((t' : ℝ) * lam) ≠ 0 := by
      have ht'pos : 0 < t' := by omega
      positivity
    have hzero : FdVal d lam t' - FdExplicit d lam t' = 0 := by
      have : (((t' + 1 : ℕ) : ℝ) * ((t' : ℝ) * lam)) * (FdVal d lam t' - FdExplicit d lam t') = 0 := by
        linarith
      exact (mul_eq_zero.mp this).resolve_left hfac_ne
    linarith

/-- Crude lower bound Eq. (15): `MK(t) > t * lam * MK(t-1)` for `t ≥ 1, lam > 0`. -/
private lemma matchPolyKdd_gt_mul (t : ℕ) (ht : 1 ≤ t) {lam : ℝ} (hlam : 0 < lam) :
    (t : ℝ) * lam * matchPolyKdd (t - 1) lam < matchPolyKdd t lam := by
  unfold matchPolyKdd
  have htm1 : t - 1 + 1 = t := by omega
  rw [htm1, Finset.mul_sum, Finset.sum_range_succ']
  have hconst : (0 : ℝ) < ((t.choose 0 : ℝ) ^ 2 * (Nat.factorial 0 : ℝ)) * lam ^ 0 := by simp
  have hle : ∑ x ∈ Finset.range t,
      (t : ℝ) * lam * ((((t - 1).choose x : ℝ) ^ 2 * (Nat.factorial x : ℝ)) * lam ^ x) ≤
      ∑ x ∈ Finset.range t,
        ((t.choose (x + 1) : ℝ) ^ 2 * (Nat.factorial (x + 1) : ℝ)) * lam ^ (x + 1) := by
    refine Finset.sum_le_sum fun x _ => ?_
    rw [pow_succ lam x]
    have habs : (t.choose (x + 1) : ℝ) * ((x + 1 : ℕ) : ℝ) =
        (t : ℝ) * ((t - 1).choose x : ℝ) := by
      have h1 : t = (t - 1) + 1 := by omega
      have hnat := nat_choose_abs (t - 1) x
      rw [← h1] at hnat
      exact_mod_cast hnat
    have hfac : (Nat.factorial (x + 1) : ℝ) = ((x + 1 : ℕ) : ℝ) * (Nat.factorial x : ℝ) := by
      simp [Nat.factorial_succ]
    rw [hfac]
    by_cases hle' : x + 1 ≤ t
    · have hx1_pos : (0 : ℝ) < ((x + 1 : ℕ) : ℝ) := by positivity
      have hxt : ((x + 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hle'
      have hcoeff : (t : ℝ) * ((t - 1).choose x : ℝ) ^ 2 * (Nat.factorial x : ℝ) ≤
          (t.choose (x + 1) : ℝ) ^ 2 * (((x + 1 : ℕ) : ℝ) * (Nat.factorial x : ℝ)) := by
        have hsq : (t.choose (x + 1) : ℝ) ^ 2 * ((x + 1 : ℕ) : ℝ) ^ 2 =
            (t : ℝ) ^ 2 * ((t - 1).choose x : ℝ) ^ 2 := by
          linear_combination ((t.choose (x + 1) : ℝ) * ((x + 1 : ℕ) : ℝ) +
            (t : ℝ) * ((t - 1).choose x : ℝ)) * habs
        have hmul : (t : ℝ) * ((t - 1).choose x : ℝ) ^ 2 * ((x + 1 : ℕ) : ℝ) ≤
            (t : ℝ) ^ 2 * ((t - 1).choose x : ℝ) ^ 2 := by
          have ht_nn : (0 : ℝ) ≤ (t : ℝ) * ((t - 1).choose x : ℝ) ^ 2 := by positivity
          have := mul_le_mul_of_nonneg_left hxt ht_nn
          linarith
        have hmul2 : (t : ℝ) * ((t - 1).choose x : ℝ) ^ 2 * ((x + 1 : ℕ) : ℝ) ≤
            (t.choose (x + 1) : ℝ) ^ 2 * ((x + 1 : ℕ) : ℝ) ^ 2 := by
          linarith
        have hdiv : (t : ℝ) * ((t - 1).choose x : ℝ) ^ 2 ≤
            (t.choose (x + 1) : ℝ) ^ 2 * ((x + 1 : ℕ) : ℝ) := by
          nlinarith [hx1_pos]
        have hfn : (0 : ℝ) ≤ (Nat.factorial x : ℝ) := by positivity
        nlinarith
      have hlam_nn : 0 ≤ lam ^ x * lam := by positivity
      have hL : (t : ℝ) * lam * ((((t - 1).choose x : ℝ) ^ 2 * (Nat.factorial x : ℝ)) * lam ^ x) =
          ((t : ℝ) * ((t - 1).choose x : ℝ) ^ 2 * (Nat.factorial x : ℝ)) * (lam ^ x * lam) := by
        ring
      rw [hL]
      exact mul_le_mul_of_nonneg_right hcoeff hlam_nn
    · have h0a : (t - 1).choose x = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have h0b : t.choose (x + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h0a, h0b]
  linarith

private lemma matchPolyKdd_crude (t l : ℕ) (hl : l < t) {lam : ℝ} (hlam : 0 < lam) :
    ((Nat.factorial t : ℝ) / (Nat.factorial l : ℝ)) * lam ^ (t - l) * matchPolyKdd l lam <
      matchPolyKdd t lam := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hlt : l = t
    · subst hlt
      have hsub : l + 1 - l = 1 := by omega
      rw [hsub, pow_one, Nat.factorial_succ]
      push_cast
      have hfl : (Nat.factorial l : ℝ) ≠ 0 := by positivity
      have h1 : (((l : ℝ) + 1) * (Nat.factorial l : ℝ) / (Nat.factorial l : ℝ)) * lam *
          matchPolyKdd l lam = ((l + 1 : ℕ) : ℝ) * lam * matchPolyKdd (l + 1 - 1) lam := by
        field_simp [hfl]; push_cast; ring
      rw [h1]
      exact matchPolyKdd_gt_mul (l + 1) (by omega) hlam
    · have hlt' : l < t := by omega
      have hih := ih hlt'
      have hstep := matchPolyKdd_gt_mul (t + 1) (by omega) hlam
      simp only [Nat.add_sub_cancel] at hstep
      have hmul : ((t + 1 : ℕ) : ℝ) * lam *
          (((Nat.factorial t : ℝ) / (Nat.factorial l : ℝ)) * lam ^ (t - l) * matchPolyKdd l lam) <
          ((t + 1 : ℕ) : ℝ) * lam * matchPolyKdd t lam := by
        apply mul_lt_mul_of_pos_left hih
        positivity
      have heq : ((t + 1 : ℕ) : ℝ) * lam *
          (((Nat.factorial t : ℝ) / (Nat.factorial l : ℝ)) * lam ^ (t - l) * matchPolyKdd l lam) =
          ((Nat.factorial (t + 1) : ℝ) / (Nat.factorial l : ℝ)) * lam ^ (t + 1 - l) *
            matchPolyKdd l lam := by
        have hp : t + 1 - l = (t - l) + 1 := by omega
        rw [hp, pow_succ, Nat.factorial_succ]
        push_cast; ring
      linarith

/-- Hockey-stick identity: `∑_{l = t-1}^{d-2} C(l, t-1) = C(d-1, t)` for `1 ≤ t ≤ d - 1`. -/
private lemma hockey_stick (d t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ d - 1) :
    ∑ l ∈ Finset.Icc (t - 1) (d - 2), l.choose (t - 1) = (d - 1).choose t := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hbase : d = t
    · subst hbase
      have hIcc : Finset.Icc (d - 1) (d + 1 - 2) = {d - 1} := by
        ext l; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
      rw [hIcc, Finset.sum_singleton, Nat.choose_self, Nat.add_sub_cancel, Nat.choose_self]
    · have hIcc : Finset.Icc (t - 1) (d + 1 - 2) = insert (d - 1) (Finset.Icc (t - 1) (d - 2)) := by
        ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnm : d - 1 ∉ Finset.Icc (t - 1) (d - 2) := by simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnm, ih (by omega)]
      have h1 : d + 1 - 1 = (d - 1) + 1 := by omega
      have h2 : t = (t - 1) + 1 := by omega
      conv_rhs => rw [h1, h2, Nat.choose_succ_succ]
      rw [show (t - 1).succ = t by omega]

/-- Helper `R_d(t)` from the proof of Claim 3. -/
private noncomputable def RdVal (d : ℕ) (lam : ℝ) (t : ℕ) : ℝ :=
  ((t + 1 : ℕ) : ℝ) *
    (∑ l ∈ Finset.Icc t (d - 2), lam ^ (d - l) / (Nat.factorial (l - t) : ℝ) * matchPolyKdd l lam) -
  ((t : ℝ) * ((d - 1 - t : ℕ) : ℝ)) *
    (∑ l ∈ Finset.Icc (t - 1) (d - 2),
      lam ^ (d - l) / (Nat.factorial (l + 1 - t) : ℝ) * matchPolyKdd l lam)

private lemma RdVal_pos (t d : ℕ) (ht1 : 1 ≤ t) (hd : t + 2 ≤ d) {lam : ℝ} (hlam : 0 < lam) :
    0 < RdVal d lam t := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hbase : d = t + 1
    · subst hbase
      unfold RdVal
      have hI1 : Finset.Icc t (t + 1 + 1 - 2) = {t} := by
        ext l; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
      have hI2 : Finset.Icc (t - 1) (t + 1 + 1 - 2) = {t - 1, t} := by
        ext l; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
      have hne : t - 1 ≠ t := by omega
      rw [hI1, hI2, Finset.sum_singleton, Finset.sum_pair hne]
      have h1 : t + 1 + 1 - t = 2 := by omega
      have h2 : t - t = 0 := by omega
      have h3 : t + 1 + 1 - 1 - t = 1 := by omega
      have h4 : t + 1 + 1 - (t - 1) = 3 := by omega
      have h5 : t - 1 + 1 - t = 0 := by omega
      have h6 : t + 1 - t = 1 := by omega
      rw [h1, h2, h3, h4, h5, h6]
      simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, mul_one]
      have hgt := matchPolyKdd_gt_mul t ht1 hlam
      have hpow : lam ^ 3 = lam ^ 2 * lam := by ring
      have hdiff : ((t + 1 : ℕ) : ℝ) * (lam ^ 2 * matchPolyKdd t lam) -
          (t : ℝ) * (lam ^ 3 * matchPolyKdd (t - 1) lam + lam ^ 2 * matchPolyKdd t lam) =
          lam ^ 2 * (matchPolyKdd t lam - (t : ℝ) * lam * matchPolyKdd (t - 1) lam) := by
        push_cast; ring
      rw [hdiff]
      have hpos1 : 0 < lam ^ 2 := by positivity
      nlinarith
    · have hih := ih (by omega)
      -- Step: R_{d+1}(t) = lam * (R_d(t) + lam / (d-1-t)! * MK(d-1) - ∑_{l=t-1}^{d-2} t*lam^{d-l}/(l+1-t)! * MK(l))
      have hrec : RdVal (d + 1) lam t =
          lam * (RdVal d lam t +
            lam / (Nat.factorial (d - 1 - t) : ℝ) * matchPolyKdd (d - 1) lam -
            ∑ l ∈ Finset.Icc (t - 1) (d - 2),
              (t : ℝ) * lam ^ (d - l) / (Nat.factorial (l + 1 - t) : ℝ) * matchPolyKdd l lam) := by
        unfold RdVal
        have hI1 : Finset.Icc t (d + 1 - 2) = insert (d - 1) (Finset.Icc t (d - 2)) := by
          ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnm1 : d - 1 ∉ Finset.Icc t (d - 2) := by simp only [Finset.mem_Icc]; omega
        have hI2 : Finset.Icc (t - 1) (d + 1 - 2) = insert (d - 1) (Finset.Icc (t - 1) (d - 2)) := by
          ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnm2 : d - 1 ∉ Finset.Icc (t - 1) (d - 2) := by simp only [Finset.mem_Icc]; omega
        rw [hI1, Finset.sum_insert hnm1, hI2, Finset.sum_insert hnm2]
        have hs1 : ∑ l ∈ Finset.Icc t (d - 2),
            lam ^ (d + 1 - l) / (Nat.factorial (l - t) : ℝ) * matchPolyKdd l lam =
            lam * ∑ l ∈ Finset.Icc t (d - 2),
              lam ^ (d - l) / (Nat.factorial (l - t) : ℝ) * matchPolyKdd l lam := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l hl => ?_
          simp only [Finset.mem_Icc] at hl
          have hp : d + 1 - l = (d - l) + 1 := by omega
          rw [hp, pow_succ]; ring
        have hs2 : ∑ l ∈ Finset.Icc (t - 1) (d - 2),
            lam ^ (d + 1 - l) / (Nat.factorial (l + 1 - t) : ℝ) * matchPolyKdd l lam =
            lam * ∑ l ∈ Finset.Icc (t - 1) (d - 2),
              lam ^ (d - l) / (Nat.factorial (l + 1 - t) : ℝ) * matchPolyKdd l lam := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l hl => ?_
          simp only [Finset.mem_Icc] at hl
          have hp : d + 1 - l = (d - l) + 1 := by omega
          rw [hp, pow_succ]; ring
        have hs3 : ∑ l ∈ Finset.Icc (t - 1) (d - 2),
            (t : ℝ) * lam ^ (d - l) / (Nat.factorial (l + 1 - t) : ℝ) * matchPolyKdd l lam =
            (t : ℝ) * ∑ l ∈ Finset.Icc (t - 1) (d - 2),
              lam ^ (d - l) / (Nat.factorial (l + 1 - t) : ℝ) * matchPolyKdd l lam := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
        rw [hs1, hs2, hs3]
        have hp1 : d + 1 - (d - 1) = 2 := by omega
        have hsub1 : d + 1 - 1 - t = d - t := by omega
        have hsub2 : d - 1 + 1 - t = d - t := by omega
        have hfac : (Nat.factorial (d - t) : ℝ) =
            ((d - t : ℕ) : ℝ) * (Nat.factorial (d - 1 - t) : ℝ) := by
          have : d - t = (d - 1 - t) + 1 := by omega
          conv_lhs => rw [this, Nat.factorial_succ]
          rw [← this]; push_cast; rfl
        have hdt : ((d - t : ℕ) : ℝ) = ((d - 1 - t : ℕ) : ℝ) + 1 := by
          have : d - t = (d - 1 - t) + 1 := by omega
          rw [this]; push_cast; ring
        have hdt_ne : ((d - t : ℕ) : ℝ) ≠ 0 := by
          have : 0 < d - t := by omega
          positivity
        have hfac_ne : (Nat.factorial (d - 1 - t) : ℝ) ≠ 0 := by positivity
        rw [hp1, hsub1, hsub2, hfac]
        field_simp [hdt_ne, hfac_ne]
        rw [hdt]
        push_cast; ring
      -- Bound the subtracted sum strictly below `lam / (d-1-t)! * MK(d-1)` using `matchPolyKdd_crude` and `hockey_stick`!
      have hsum_lt : ∑ l ∈ Finset.Icc (t - 1) (d - 2),
          (t : ℝ) * lam ^ (d - l) / (Nat.factorial (l + 1 - t) : ℝ) * matchPolyKdd l lam <
          lam / (Nat.factorial (d - 1 - t) : ℝ) * matchPolyKdd (d - 1) lam := by
        have hne_Icc : (Finset.Icc (t - 1) (d - 2)).Nonempty :=
          ⟨t - 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        have hlt1 : ∑ l ∈ Finset.Icc (t - 1) (d - 2),
            (t : ℝ) * lam ^ (d - l) / (Nat.factorial (l + 1 - t) : ℝ) * matchPolyKdd l lam <
            ∑ l ∈ Finset.Icc (t - 1) (d - 2),
              ((t : ℝ) * (Nat.factorial l : ℝ) * lam /
                ((Nat.factorial (l + 1 - t) : ℝ) * (Nat.factorial (d - 1) : ℝ))) *
                matchPolyKdd (d - 1) lam := by
          refine Finset.sum_lt_sum_of_nonempty hne_Icc fun l hl => ?_
          simp only [Finset.mem_Icc] at hl
          have hcr := matchPolyKdd_crude (d - 1) l (by omega) hlam
          have hfl : (0 : ℝ) < (Nat.factorial l : ℝ) := by positivity
          have hfd : (0 : ℝ) < (Nat.factorial (d - 1) : ℝ) := by positivity
          have hflt : (0 : ℝ) < (Nat.factorial (l + 1 - t) : ℝ) := by positivity
          have htpos : (0 : ℝ) < (t : ℝ) := by positivity
          have hp : d - l = (d - 1 - l) + 1 := by omega
          rw [hp, pow_succ]
          have h1 : lam ^ (d - 1 - l) * matchPolyKdd l lam <
              ((Nat.factorial l : ℝ) / (Nat.factorial (d - 1) : ℝ)) * matchPolyKdd (d - 1) lam := by
            have h2 := mul_lt_mul_of_pos_left hcr (show (0 : ℝ) < (Nat.factorial l : ℝ) / (Nat.factorial (d - 1) : ℝ) by positivity)
            have h3 : ((Nat.factorial l : ℝ) / (Nat.factorial (d - 1) : ℝ)) *
                (((Nat.factorial (d - 1) : ℝ) / (Nat.factorial l : ℝ)) *
                  lam ^ (d - 1 - l) * matchPolyKdd l lam) =
                lam ^ (d - 1 - l) * matchPolyKdd l lam := by
              field_simp [ne_of_gt hfl, ne_of_gt hfd]
            linarith
          have hmul := mul_lt_mul_of_pos_left h1 (show (0 : ℝ) < (t : ℝ) * lam / (Nat.factorial (l + 1 - t) : ℝ) by positivity)
          have hL : (t : ℝ) * lam / (Nat.factorial (l + 1 - t) : ℝ) *
              (lam ^ (d - 1 - l) * matchPolyKdd l lam) =
              (t : ℝ) * (lam ^ (d - 1 - l) * lam) / (Nat.factorial (l + 1 - t) : ℝ) *
                matchPolyKdd l lam := by ring
          have hR : (t : ℝ) * lam / (Nat.factorial (l + 1 - t) : ℝ) *
              ((Nat.factorial l : ℝ) / (Nat.factorial (d - 1) : ℝ) * matchPolyKdd (d - 1) lam) =
              (t : ℝ) * (Nat.factorial l : ℝ) * lam /
                ((Nat.factorial (l + 1 - t) : ℝ) * (Nat.factorial (d - 1) : ℝ)) *
                matchPolyKdd (d - 1) lam := by ring
          linarith
        -- Evaluate the RHS sum using `hockey_stick`!
        have heq_rhs : ∑ l ∈ Finset.Icc (t - 1) (d - 2),
            ((t : ℝ) * (Nat.factorial l : ℝ) * lam /
              ((Nat.factorial (l + 1 - t) : ℝ) * (Nat.factorial (d - 1) : ℝ))) *
              matchPolyKdd (d - 1) lam =
            lam / (Nat.factorial (d - 1 - t) : ℝ) * matchPolyKdd (d - 1) lam := by
          have hterm : ∀ l ∈ Finset.Icc (t - 1) (d - 2),
              ((t : ℝ) * (Nat.factorial l : ℝ) * lam /
                ((Nat.factorial (l + 1 - t) : ℝ) * (Nat.factorial (d - 1) : ℝ))) *
                matchPolyKdd (d - 1) lam =
              (lam * matchPolyKdd (d - 1) lam /
                ((Nat.factorial (d - 1 - t) : ℝ) * ((d - 1).choose t : ℝ))) *
                (l.choose (t - 1) : ℝ) := by
            intro l hl
            simp only [Finset.mem_Icc] at hl
            have hcl : (l.choose (t - 1) : ℝ) * (Nat.factorial (t - 1) : ℝ) *
                (Nat.factorial (l + 1 - t) : ℝ) = (Nat.factorial l : ℝ) := by
              have hsub : l - (t - 1) = l + 1 - t := by omega
              have := Nat.choose_mul_factorial_mul_factorial (show t - 1 ≤ l by omega)
              rw [hsub] at this
              exact_mod_cast this
            have hcd : ((d - 1).choose t : ℝ) * (Nat.factorial t : ℝ) *
                (Nat.factorial (d - 1 - t) : ℝ) = (Nat.factorial (d - 1) : ℝ) := by
              have := Nat.choose_mul_factorial_mul_factorial (show t ≤ d - 1 by omega)
              exact_mod_cast this
            have hft : (Nat.factorial t : ℝ) = (t : ℝ) * (Nat.factorial (t - 1) : ℝ) := by
              have h1 : t = (t - 1) + 1 := by omega
              conv_lhs => rw [h1, Nat.factorial_succ]
              rw [← h1]; push_cast; rfl
            have hpos1 : (Nat.factorial (l + 1 - t) : ℝ) ≠ 0 := by positivity
            have hpos2 : (Nat.factorial (d - 1) : ℝ) ≠ 0 := by positivity
            have hpos3 : (Nat.factorial (d - 1 - t) : ℝ) ≠ 0 := by positivity
            have hpos4 : ((d - 1).choose t : ℝ) ≠ 0 := by
              have : 0 < (d - 1).choose t := Nat.choose_pos (by omega)
              positivity
            field_simp [hpos1, hpos2, hpos3, hpos4]
            rw [← hcd, hft, ← hcl]
            ring
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
          have hhs : (∑ l ∈ Finset.Icc (t - 1) (d - 2), (l.choose (t - 1) : ℝ)) =
              ((d - 1).choose t : ℝ) := by
            exact_mod_cast hockey_stick d t ht1 (by omega)
          rw [hhs]
          have hpos3 : (Nat.factorial (d - 1 - t) : ℝ) ≠ 0 := by positivity
          have hpos4 : ((d - 1).choose t : ℝ) ≠ 0 := by
            have : 0 < (d - 1).choose t := Nat.choose_pos (by omega)
            positivity
          field_simp [hpos3, hpos4]
        linarith
      rw [hrec]
      nlinarith

/-- Claim 3: `F_d(t)` is strictly increasing on `0 ≤ t ≤ d - 1`. -/
def claim_7 : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (lam : ℝ), 0 < lam →
    ∀ (t₁ t₂ : ℕ), t₁ < t₂ → t₂ ≤ d - 1 → FdVal d lam t₁ < FdVal d lam t₂

theorem prove_claim_7 : claim_7 := by
  intro d hd lam hlam t₁ t₂ hlt hle
  suffices hstep : ∀ t : ℕ, t + 1 ≤ d - 1 → FdVal d lam t < FdVal d lam (t + 1) by
    induction t₂ with
    | zero => omega
    | succ t ih =>
      by_cases h : t₁ = t
      · subst h; exact hstep t₁ hle
      · exact lt_trans (ih (by omega) (by omega)) (hstep t hle)
  intro t ht
  by_cases ht0 : t = 0
  · subst ht0
    simp only [zero_add]
    have h0 : FdVal d lam 0 = 0 := by simp [FdVal]
    rw [h0, prove_claim_6 d hd lam hlam 1 (by omega) (by omega)]
    unfold FdExplicit
    have hMK_pos : 0 < matchPolyKdd d lam := matchPolyKdd_pos d hlam
    have hdm1 : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
      have : 0 < d - 1 := by omega
      positivity
    have hsum_pos : 0 < ∑ l ∈ Finset.Icc (1 - 1) (d - 2),
        (Nat.factorial (d - 1 - 1) : ℝ) / (Nat.factorial (l + 1 - 1) : ℝ) *
          lam ^ (d - l) * matchPolyKdd l lam := by
      apply Finset.sum_pos
      · intro l _
        have hml := matchPolyKdd_pos l hlam
        positivity
      · exact ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    positivity
  · have ht1 : 1 ≤ t := by omega
    rw [prove_claim_6 d hd lam hlam t ht1 (by omega),
      prove_claim_6 d hd lam hlam (t + 1) (by omega) ht]
    have hRd := RdVal_pos t d ht1 (by omega) hlam
    -- Relate `FdExplicit d lam (t + 1) - FdExplicit d lam t` to `RdVal d lam t`!
    have hrel : FdExplicit d lam (t + 1) - FdExplicit d lam t =
        (((d - 1 : ℕ) : ℝ) * (Nat.factorial (d - 2 - t) : ℝ) / matchPolyKdd d lam) *
          RdVal d lam t := by
      unfold FdExplicit RdVal
      have hfac : (Nat.factorial (d - 1 - t) : ℝ) =
          ((d - 1 - t : ℕ) : ℝ) * (Nat.factorial (d - 2 - t) : ℝ) := by
        have h : d - 1 - t = (d - 2 - t) + 1 := by omega
        conv_lhs => rw [h, Nat.factorial_succ]
        rw [← h]; push_cast; rfl
      have hsub : d - 1 - (t + 1) = d - 2 - t := by omega
      have h1 : ∑ l ∈ Finset.Icc (t + 1 - 1) (d - 2),
          (Nat.factorial (d - 1 - (t + 1)) : ℝ) / (Nat.factorial (l + 1 - (t + 1)) : ℝ) *
            lam ^ (d - l) * matchPolyKdd l lam =
          (Nat.factorial (d - 2 - t) : ℝ) *
            ∑ l ∈ Finset.Icc t (d - 2),
              lam ^ (d - l) / (Nat.factorial (l - t) : ℝ) * matchPolyKdd l lam := by
        rw [Nat.add_sub_cancel, hsub, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        have : l + 1 - (t + 1) = l - t := by omega
        rw [this]; ring
      have h2 : ∑ l ∈ Finset.Icc (t - 1) (d - 2),
          (Nat.factorial (d - 1 - t) : ℝ) / (Nat.factorial (l + 1 - t) : ℝ) *
            lam ^ (d - l) * matchPolyKdd l lam =
          ((d - 1 - t : ℕ) : ℝ) * (Nat.factorial (d - 2 - t) : ℝ) *
            ∑ l ∈ Finset.Icc (t - 1) (d - 2),
              lam ^ (d - l) / (Nat.factorial (l + 1 - t) : ℝ) * matchPolyKdd l lam := by
        rw [hfac, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [h1, h2]
      push_cast; ring
    have hcoeff_pos : 0 < ((d - 1 : ℕ) : ℝ) * (Nat.factorial (d - 2 - t) : ℝ) / matchPolyKdd d lam := by
      have hMK_pos := matchPolyKdd_pos d hlam
      have : 0 < d - 1 := by omega
      positivity
    linarith [mul_pos hcoeff_pos hRd]

/-! ### Matching definitions and Claim 1 (`claim_5`) -/

/-- A set of edges `M` is a matching of `G` if `M ⊆ G.edgeFinset` and distinct edges share no vertex. -/
def IsMatching {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V)) : Prop :=
  M ⊆ G.edgeFinset ∧ ∀ e₁ ∈ M, ∀ e₂ ∈ M, ∀ v : V, v ∈ e₁ → v ∈ e₂ → e₁ = e₂

instance instDecidableIsMatching {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V)) :
    Decidable (IsMatching G M) := by
  unfold IsMatching
  infer_instance

/-- The finset of all matchings of `G`. -/
def matchings {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset (Sym2 V)) :=
  G.edgeFinset.powerset.filter (IsMatching G)

/-- The matching polynomial `M_G(lam) = ∑_{H ∈ M(G)} lam ^ |H|`. -/
noncomputable def matchPoly {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) : ℝ :=
  ∑ M ∈ matchings G, lam ^ M.card

/-- The edge occupancy fraction `alpha^M_G(lam)` of the monomer-dimer model on `G`. -/
noncomputable def edgeOccFrac {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) : ℝ :=
  (1 / (G.edgeFinset.card : ℝ)) *
    (∑ M ∈ matchings G, (M.card : ℝ) * lam ^ M.card) / matchPoly G lam

/-- Matching polynomial `M_{i,j,k}(lam)` of a free edge neighborhood with parameters (i, j, k)`. -/
def matchPolyFree (i j k : ℕ) (lam : ℝ) : ℝ :=
  1 + ((i : ℝ) + (j : ℝ) + 2 * (k : ℝ)) * lam +
    ((k : ℝ) ^ 2 + (k : ℝ) * ((i : ℝ) + (j : ℝ) - 1) + (i : ℝ) * (j : ℝ)) * lam ^ 2

/-- Derivative term `lam * M'_{i,j,k}(lam)`. -/
def lamMatchPolyFreeDeriv (i j k : ℕ) (lam : ℝ) : ℝ :=
  ((i : ℝ) + (j : ℝ) + 2 * (k : ℝ)) * lam +
    2 * ((k : ℝ) ^ 2 + (k : ℝ) * ((i : ℝ) + (j : ℝ) - 1) + (i : ℝ) * (j : ℝ)) * lam ^ 2

/-- Vertex `w` is covered by an outer matching `H_ext`. -/
def extCovered {V : Type} [DecidableEq V] (H_ext : Finset (Sym2 V)) (w : V) : Prop :=
  ∃ e' ∈ H_ext, w ∈ e'

instance instDecidableExtCovered {V : Type} [DecidableEq V] (H_ext : Finset (Sym2 V)) (w : V) :
    Decidable (extCovered H_ext w) := by
  unfold extCovered
  infer_instance

/-- An edge `g` is uncovered in matching `M` if no other edge of `M` shares a vertex with `g`. -/
def edgeUncovered {V : Type} [DecidableEq V] (M : Finset (Sym2 V)) (g : Sym2 V) : Prop :=
  ∀ h ∈ M, h ≠ g → ∀ x : V, x ∈ g → x ∉ h

instance instDecidableEdgeUncovered {V : Type} [Fintype V] [DecidableEq V]
    (M : Finset (Sym2 V)) (g : Sym2 V) : Decidable (edgeUncovered M g) := by
  unfold edgeUncovered
  infer_instance

/-- Left neighbors of oriented edge (u, v)`: vertices adjacent to `u` other than `v`. -/
def sideNeighbors {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : Finset V :=
  (G.neighborFinset u).erase v

/-- Free left degree-1 neighbors of (u, v)` relative to `H_ext`. -/
def freeLeftVerts {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (H_ext : Finset (Sym2 V)) : Finset V :=
  (sideNeighbors G u v).filter (fun w => ¬ extCovered H_ext w ∧ ¬ G.Adj v w)

/-- Free right degree-1 neighbors of (u, v)` relative to `H_ext`. -/
def freeRightVerts {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (H_ext : Finset (Sym2 V)) : Finset V :=
  (sideNeighbors G v u).filter (fun w => ¬ extCovered H_ext w ∧ ¬ G.Adj u w)

/-- Free common neighbors (triangles) of (u, v)` relative to `H_ext`. -/
def freeCommonVerts {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (H_ext : Finset (Sym2 V)) : Finset V :=
  (sideNeighbors G u v ∩ sideNeighbors G v u).filter (fun w => ¬ extCovered H_ext w)

/-- Local matchings incident to `e = s(u, v)` compatible with outer matching `H_ext`. -/
def localMatchings {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (H_ext : Finset (Sym2 V)) :
    Finset (Finset (Sym2 V)) :=
  (matchings G).filter (fun H => (∀ h ∈ H, u ∈ h ∨ v ∈ h) ∧ IsMatching G (H_ext ∪ H))

/-- Number of uncovered neighbors of `s(u, v)` on the `u`-side in matching `M`. -/
def uncovSideCount {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V)) (u v : V) : ℕ :=
  ((sideNeighbors G u v).filter (fun w => edgeUncovered M s(u, w))).card

/-- Conditional probability `gamma^e` given outer matching `H_ext`. -/
noncomputable def gammaEGraph {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (H_ext : Finset (Sym2 V))
    (lam : ℝ) (t : ℕ) : ℝ :=
  (∑ H ∈ (localMatchings G u v H_ext).filter (fun H => uncovSideCount G (H_ext ∪ H) u v = t),
    lam ^ H.card) /
  (∑ H ∈ localMatchings G u v H_ext, lam ^ H.card)

/-- Conditional probability `gamma^f` given outer matching `H_ext`, averaged over left neighbors `f` of `e`. -/
noncomputable def gammaFGraph {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (H_ext : Finset (Sym2 V))
    (lam : ℝ) (t : ℕ) : ℝ :=
  (1 / ((sideNeighbors G u v).card : ℝ)) *
    ∑ w ∈ sideNeighbors G u v,
      ((∑ H ∈ (localMatchings G u v H_ext).filter (fun H => uncovSideCount G (H_ext ∪ H) u w = t),
          lam ^ H.card) /
        (∑ H ∈ localMatchings G u v H_ext, lam ^ H.card))

/-- RHS of Eq. (6) for `gamma^e_{i,j,k}(t)`. -/
noncomputable def gammaEFormula (i j k : ℕ) (lam : ℝ) (t : ℕ) : ℝ :=
  (1 / (lam + matchPolyFree i j k lam)) *
    ((if (t : ℤ) = 0 then lam else 0) +
     (if (t : ℤ) = 1 then
       (i : ℝ) * lam * betaVal ((j : ℤ) + k) lam +
         (k : ℝ) * lam * betaVal ((j : ℤ) + k - 1) lam
     else 0) +
     (if (t : ℤ) = (i : ℤ) + k then betaVal j lam else 0) +
     (if (t : ℤ) = (i : ℤ) + k - 1 then (k : ℝ) * lam else 0))

/-- RHS of Eq. (7) for `gamma^f_{i,j,k}(t)`. -/
noncomputable def gammaFFormula (d i j k : ℕ) (lam : ℝ) (t : ℕ) : ℝ :=
  (1 / (((d - 1 : ℕ) : ℝ) * (lam + matchPolyFree i j k lam))) *
    ((if (t : ℤ) = 0 then
       (i : ℝ) * lam * betaVal ((j : ℤ) + k) lam +
         (k : ℝ) * lam * betaVal ((j : ℤ) + k - 1) lam
     else 0) +
     (if (t : ℤ) = 1 then
       ((d - 1 : ℕ) : ℝ) * lam +
         ((d - 2 : ℕ) : ℝ) * ((i : ℝ) * lam * betaVal ((j : ℤ) + k) lam +
           (k : ℝ) * lam * betaVal ((j : ℤ) + k - 1) lam)
     else 0) +
     (if (t : ℤ) = (i : ℤ) + k - 2 then (((i : ℝ) + k - 1) * (k : ℝ) * lam) else 0) +
     (if (t : ℤ) = (i : ℤ) + k - 1 then
       (((d : ℝ) - i - k) * (k : ℝ) * lam + ((i : ℝ) + k) * (j : ℝ) * lam)
     else 0) +
     (if (t : ℤ) = (i : ℤ) + k then
       (((d : ℝ) - 1 - i - k) * (j : ℝ) * lam + ((i : ℝ) + k))
     else 0) +
     (if (t : ℤ) = (i : ℤ) + k + 1 then ((d : ℝ) - 1 - i - k) else 0))

/-! ### Proof of Claim 1 (`claim_5`) via explicit decomposition of `localMatchings` -/

private lemma sym2_mem_eq_pair {V : Type} {e : Sym2 V} {a b : V}
    (hab : a ≠ b) (ha : a ∈ e) (hb : b ∈ e) : e = s(a, b) := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Sym2.mem_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (hab rfl).elim

private lemma sym2_exists_other {V : Type} {e : Sym2 V} {a : V} (ha : a ∈ e) :
    ∃ b : V, e = s(a, b) := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Sym2.mem_iff] at ha
    rcases ha with rfl | rfl
    · exact ⟨y, rfl⟩
    · exact ⟨x, Sym2.eq_swap⟩

private lemma sym2_pair_inj {V : Type} {u a b : V} (h : s(u, a) = s(u, b)) : a = b := by
  rw [Sym2.eq_iff] at h
  rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
  · exact h2
  · exact h2.trans h1

private lemma localMatchings_mem_iff
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v)
    {H_ext : Finset (Sym2 V)} (hHext : IsMatching G H_ext)
    (hdisj : ∀ e' ∈ H_ext, u ∉ e' ∧ v ∉ e')
    (H : Finset (Sym2 V)) :
    H ∈ localMatchings G u v H_ext ↔
      H ∈ ({∅} : Finset (Finset (Sym2 V))) ∨
      H ∈ ({{s(u, v)}} : Finset (Finset (Sym2 V))) ∨
      H ∈ (freeRightVerts G u v H_ext).image (fun r => ({s(v, r)} : Finset (Sym2 V))) ∨
      H ∈ (freeCommonVerts G u v H_ext).image (fun w => ({s(v, w)} : Finset (Sym2 V))) ∨
      H ∈ (freeLeftVerts G u v H_ext).biUnion
            (fun l => insert ({s(u, l)} : Finset (Sym2 V))
              ((freeRightVerts G u v H_ext ∪ freeCommonVerts G u v H_ext).image
                (fun r => ({s(u, l), s(v, r)} : Finset (Sym2 V))))) ∨
      H ∈ (freeCommonVerts G u v H_ext).biUnion
            (fun w => insert ({s(u, w)} : Finset (Sym2 V))
              (((freeRightVerts G u v H_ext ∪ freeCommonVerts G u v H_ext).erase w).image
                (fun r => ({s(u, w), s(v, r)} : Finset (Sym2 V))))) := by
  set Lf := freeLeftVerts G u v H_ext
  set Rf := freeRightVerts G u v H_ext
  set Kf := freeCommonVerts G u v H_ext
  have huv_ne : u ≠ v := huv.ne
  have hL_props : ∀ l ∈ Lf, G.Adj u l ∧ l ≠ v ∧ l ≠ u ∧ ¬ extCovered H_ext l ∧ ¬ G.Adj v l := by
    intro l hl
    simp only [Lf, freeLeftVerts, sideNeighbors, Finset.mem_filter, Finset.mem_erase,
      SimpleGraph.mem_neighborFinset] at hl
    exact ⟨hl.1.2, hl.1.1, hl.1.2.ne.symm, hl.2.1, hl.2.2⟩
  have hR_props : ∀ r ∈ Rf, G.Adj v r ∧ r ≠ u ∧ r ≠ v ∧ ¬ extCovered H_ext r ∧ ¬ G.Adj u r := by
    intro r hr
    simp only [Rf, freeRightVerts, sideNeighbors, Finset.mem_filter, Finset.mem_erase,
      SimpleGraph.mem_neighborFinset] at hr
    exact ⟨hr.1.2, hr.1.1, hr.1.2.ne.symm, hr.2.1, hr.2.2⟩
  have hK_props : ∀ w ∈ Kf, G.Adj u w ∧ G.Adj v w ∧ w ≠ u ∧ w ≠ v ∧ ¬ extCovered H_ext w := by
    intro w hw
    simp only [Kf, freeCommonVerts, sideNeighbors, Finset.mem_filter, Finset.mem_inter,
      Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
    exact ⟨hw.1.1.2, hw.1.2.2, hw.1.2.1, hw.1.1.1, hw.2⟩
  have hDisj_LK : Disjoint Lf Kf := by
    rw [Finset.disjoint_left]; intro x hxL hxK
    exact (hL_props x hxL).2.2.2.2 (hK_props x hxK).2.1
  have hDisj_LR : Disjoint Lf Rf := by
    rw [Finset.disjoint_left]; intro x hxL hxR
    exact (hL_props x hxL).2.2.2.2 (hR_props x hxR).1
  constructor
  · intro hH
    simp only [localMatchings, matchings, Finset.mem_filter, Finset.mem_powerset] at hH
    obtain ⟨⟨_, hH_match⟩, hH_uv, hH_comb⟩ := hH
    have hH_sub_E : H ⊆ G.edgeFinset := hH_match.1
    have h_edge_not_ext : ∀ e' ∈ H, ∀ x ∈ e', ¬ extCovered H_ext x := by
      intro e' he' x hx ⟨e2, he2, hx2⟩
      have heq := hH_comb.2 e' (Finset.mem_union_right _ he') e2 (Finset.mem_union_left _ he2) x hx hx2
      subst heq
      rcases hH_uv e' he' with hu | hv
      · exact (hdisj e' he2).1 hu
      · exact (hdisj e' he2).2 hv
    by_cases h_suv : s(u, v) ∈ H
    · right; left; rw [Finset.mem_singleton]
      ext e'; rw [Finset.mem_singleton]
      refine ⟨fun he' => ?_, fun h => h ▸ h_suv⟩
      rcases hH_uv e' he' with hu | hv
      · exact hH_match.2 e' he' s(u, v) h_suv u hu (by simp)
      · exact hH_match.2 e' he' s(u, v) h_suv v hv (by simp)
    · have h_no_both : ∀ e' ∈ H, ¬ (u ∈ e' ∧ v ∈ e') :=
        fun e' he' ⟨hu, hv⟩ => h_suv (sym2_mem_eq_pair huv_ne hu hv ▸ he')
      by_cases hex_u : ∃ e1 ∈ H, u ∈ e1
      · obtain ⟨e1, he1, hu1⟩ := hex_u
        obtain ⟨w1, rfl⟩ := sym2_exists_other hu1
        have hadj1 : G.Adj u w1 := SimpleGraph.mem_edgeFinset.mp (hH_sub_E he1)
        have hw1_ne_v : w1 ≠ v := fun h => h_suv (h ▸ he1)
        have hw1_nExt : ¬ extCovered H_ext w1 := h_edge_not_ext s(u, w1) he1 w1 (by simp)
        have hw1_LK : w1 ∈ Lf ∨ w1 ∈ Kf := by
          by_cases hvw : G.Adj v w1
          · right
            simp only [Kf, freeCommonVerts, sideNeighbors, Finset.mem_filter, Finset.mem_inter,
              Finset.mem_erase, SimpleGraph.mem_neighborFinset]
            exact ⟨⟨⟨hw1_ne_v, hadj1⟩, ⟨hadj1.ne.symm, hvw⟩⟩, hw1_nExt⟩
          · left
            simp only [Lf, freeLeftVerts, sideNeighbors, Finset.mem_filter, Finset.mem_erase,
              SimpleGraph.mem_neighborFinset]
            exact ⟨⟨hw1_ne_v, hadj1⟩, hw1_nExt, hvw⟩
        by_cases hex_v : ∃ e2 ∈ H, v ∈ e2
        · obtain ⟨e2, he2, hv2⟩ := hex_v
          obtain ⟨w2, rfl⟩ := sym2_exists_other hv2
          have hadj2 : G.Adj v w2 := SimpleGraph.mem_edgeFinset.mp (hH_sub_E he2)
          have hw2_ne_u : w2 ≠ u := fun h => h_no_both s(v, w2) he2 ⟨by simp [h], by simp⟩
          have hw2_nExt : ¬ extCovered H_ext w2 := h_edge_not_ext s(v, w2) he2 w2 (by simp)
          have hw2_RK : w2 ∈ Rf ∪ Kf := by
            rw [Finset.mem_union]
            by_cases huw : G.Adj u w2
            · right
              simp only [Kf, freeCommonVerts, sideNeighbors, Finset.mem_filter, Finset.mem_inter,
                Finset.mem_erase, SimpleGraph.mem_neighborFinset]
              exact ⟨⟨⟨hadj2.ne.symm, huw⟩, ⟨hw2_ne_u, hadj2⟩⟩, hw2_nExt⟩
            · left
              simp only [Rf, freeRightVerts, sideNeighbors, Finset.mem_filter, Finset.mem_erase,
                SimpleGraph.mem_neighborFinset]
              exact ⟨⟨hw2_ne_u, hadj2⟩, hw2_nExt, huw⟩
          have hw2_ne_w1 : w2 ≠ w1 := by
            intro hEq; subst hEq
            have heEq := hH_match.2 s(u, w2) he1 s(v, w2) he2 w2 (by simp) (by simp)
            exact h_no_both s(u, w2) he1 ⟨by simp, by rw [heEq]; simp⟩
          have hH_eq : H = {s(u, w1), s(v, w2)} := by
            ext e'; simp only [Finset.mem_insert, Finset.mem_singleton]
            refine ⟨fun he' => ?_, fun h => by rcases h with rfl | rfl <;> assumption⟩
            rcases hH_uv e' he' with hu' | hv'
            · left; exact hH_match.2 e' he' s(u, w1) he1 u hu' (by simp)
            · right; exact hH_match.2 e' he' s(v, w2) he2 v hv' (by simp)
          rcases hw1_LK with hw1L | hw1K
          · right; right; right; right; left
            simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image]
            exact ⟨w1, hw1L, Or.inr ⟨w2, hw2_RK, hH_eq.symm⟩⟩
          · right; right; right; right; right
            simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
            exact ⟨w1, hw1K, Or.inr ⟨w2, ⟨hw2_ne_w1, hw2_RK⟩, hH_eq.symm⟩⟩
        · have hH_eq : H = {s(u, w1)} := by
            ext e'; rw [Finset.mem_singleton]
            refine ⟨fun he' => ?_, fun h => h ▸ he1⟩
            rcases hH_uv e' he' with hu' | hv'
            · exact hH_match.2 e' he' s(u, w1) he1 u hu' (by simp)
            · exact (hex_v ⟨e', he', hv'⟩).elim
          rcases hw1_LK with hw1L | hw1K
          · right; right; right; right; left
            simp only [Finset.mem_biUnion, Finset.mem_insert]
            exact ⟨w1, hw1L, Or.inl hH_eq⟩
          · right; right; right; right; right
            simp only [Finset.mem_biUnion, Finset.mem_insert]
            exact ⟨w1, hw1K, Or.inl hH_eq⟩
      · by_cases hex_v : ∃ e2 ∈ H, v ∈ e2
        · obtain ⟨e2, he2, hv2⟩ := hex_v
          obtain ⟨w2, rfl⟩ := sym2_exists_other hv2
          have hadj2 : G.Adj v w2 := SimpleGraph.mem_edgeFinset.mp (hH_sub_E he2)
          have hw2_ne_u : w2 ≠ u := fun h => hex_u ⟨s(v, w2), he2, by simp [h]⟩
          have hw2_nExt : ¬ extCovered H_ext w2 := h_edge_not_ext s(v, w2) he2 w2 (by simp)
          have hH_eq : H = {s(v, w2)} := by
            ext e'; rw [Finset.mem_singleton]
            refine ⟨fun he' => ?_, fun h => h ▸ he2⟩
            rcases hH_uv e' he' with hu' | hv'
            · exact (hex_u ⟨e', he', hu'⟩).elim
            · exact hH_match.2 e' he' s(v, w2) he2 v hv' (by simp)
          by_cases huw : G.Adj u w2
          · right; right; right; left
            simp only [Finset.mem_image]
            refine ⟨w2, ?_, hH_eq.symm⟩
            simp only [Kf, freeCommonVerts, sideNeighbors, Finset.mem_filter, Finset.mem_inter,
              Finset.mem_erase, SimpleGraph.mem_neighborFinset]
            exact ⟨⟨⟨hadj2.ne.symm, huw⟩, ⟨hw2_ne_u, hadj2⟩⟩, hw2_nExt⟩
          · right; right; left
            simp only [Finset.mem_image]
            refine ⟨w2, ?_, hH_eq.symm⟩
            simp only [Rf, freeRightVerts, sideNeighbors, Finset.mem_filter, Finset.mem_erase,
              SimpleGraph.mem_neighborFinset]
            exact ⟨⟨hw2_ne_u, hadj2⟩, hw2_nExt, huw⟩
        · left; rw [Finset.mem_singleton]
          ext e'; simp only [Finset.notMem_empty, iff_false]
          intro he'
          rcases hH_uv e' he' with hu' | hv'
          · exact hex_u ⟨e', he', hu'⟩
          · exact hex_v ⟨e', he', hv'⟩
  · have hmk_loc : ∀ H : Finset (Sym2 V),
        (∀ h ∈ H, h ∈ G.edgeFinset) →
        (∀ h ∈ H, u ∈ h ∨ v ∈ h) →
        (∀ h ∈ H, ∀ x ∈ h, ¬ extCovered H_ext x) →
        (∀ e1 ∈ H, ∀ e2 ∈ H, ∀ x, x ∈ e1 → x ∈ e2 → e1 = e2) →
        H ∈ localMatchings G u v H_ext := by
      intro H hsub huv_H hnoext hdisjH
      simp only [localMatchings, matchings, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨⟨fun e' he' => hsub e' he', ⟨fun e' he' => hsub e' he', hdisjH⟩⟩, huv_H, ?_⟩
      refine ⟨Finset.union_subset hHext.1 (fun e' he' => hsub e' he'), ?_⟩
      intro e1 he1 e2 he2 x hx1 hx2
      rcases Finset.mem_union.mp he1 with h1 | h1 <;> rcases Finset.mem_union.mp he2 with h2 | h2
      · exact hHext.2 e1 h1 e2 h2 x hx1 hx2
      · exact (hnoext e2 h2 x hx2 ⟨e1, h1, hx1⟩).elim
      · exact (hnoext e1 h1 x hx1 ⟨e2, h2, hx2⟩).elim
      · exact hdisjH e1 h1 e2 h2 x hx1 hx2
    have hnoext_u : ¬ extCovered H_ext u := fun ⟨e', he', hu⟩ => (hdisj e' he').1 hu
    have hnoext_v : ¬ extCovered H_ext v := fun ⟨e', he', hv⟩ => (hdisj e' he').2 hv
    rintro (h | h | h | h | h | h)
    · rw [Finset.mem_singleton] at h; subst h
      exact hmk_loc ∅ (by simp) (by simp) (by simp) (by simp)
    · rw [Finset.mem_singleton] at h; subst h
      refine hmk_loc {s(u, v)}
        (fun h hh => (Finset.mem_singleton.mp hh) ▸ SimpleGraph.mem_edgeFinset.mpr huv)
        (fun h hh => (Finset.mem_singleton.mp hh) ▸ by simp)
        (fun h hh x hx => by
          rw [Finset.mem_singleton.mp hh, Sym2.mem_iff] at hx
          rcases hx with rfl | rfl <;> assumption)
        (fun e1 h1 e2 h2 _ _ _ => by rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2])
    · rw [Finset.mem_image] at h; obtain ⟨r, hr, rfl⟩ := h; have hrp := hR_props r hr
      refine hmk_loc {s(v, r)}
        (fun h hh => (Finset.mem_singleton.mp hh) ▸ SimpleGraph.mem_edgeFinset.mpr hrp.1)
        (fun h hh => (Finset.mem_singleton.mp hh) ▸ by simp)
        (fun h hh x hx => by
          rw [Finset.mem_singleton.mp hh, Sym2.mem_iff] at hx
          rcases hx with rfl | rfl; exact hnoext_v; exact hrp.2.2.2.1)
        (fun e1 h1 e2 h2 _ _ _ => by rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2])
    · rw [Finset.mem_image] at h; obtain ⟨w, hw, rfl⟩ := h; have hwp := hK_props w hw
      refine hmk_loc {s(v, w)}
        (fun h hh => (Finset.mem_singleton.mp hh) ▸ SimpleGraph.mem_edgeFinset.mpr hwp.2.1)
        (fun h hh => (Finset.mem_singleton.mp hh) ▸ by simp)
        (fun h hh x hx => by
          rw [Finset.mem_singleton.mp hh, Sym2.mem_iff] at hx
          rcases hx with rfl | rfl; exact hnoext_v; exact hwp.2.2.2.2)
        (fun e1 h1 e2 h2 _ _ _ => by rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2])
    · simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image] at h
      obtain ⟨l, hl, rfl | ⟨r, hr, rfl⟩⟩ := h
      · have hlp := hL_props l hl
        refine hmk_loc {s(u, l)}
          (fun h hh => (Finset.mem_singleton.mp hh) ▸ SimpleGraph.mem_edgeFinset.mpr hlp.1)
          (fun h hh => (Finset.mem_singleton.mp hh) ▸ by simp)
          (fun h hh x hx => by
            rw [Finset.mem_singleton.mp hh, Sym2.mem_iff] at hx
            rcases hx with rfl | rfl; exact hnoext_u; exact hlp.2.2.2.1)
          (fun e1 h1 e2 h2 _ _ _ => by rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2])
      · have hlp := hL_props l hl
        have hrp : G.Adj v r ∧ r ≠ u ∧ ¬ extCovered H_ext r ∧ r ≠ l := by
          rcases Finset.mem_union.mp hr with hrR | hrK
          · have p := hR_props r hrR
            exact ⟨p.1, p.2.1, p.2.2.2.1, fun hEq => Finset.disjoint_left.mp hDisj_LR hl (hEq ▸ hrR)⟩
          · have p := hK_props r hrK
            exact ⟨p.2.1, p.2.2.1, p.2.2.2.2, fun hEq => Finset.disjoint_left.mp hDisj_LK hl (hEq ▸ hrK)⟩
        refine hmk_loc {s(u, l), s(v, r)} ?_ ?_ ?_ ?_
        · intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh
          rcases hh with rfl | rfl
          · exact SimpleGraph.mem_edgeFinset.mpr hlp.1
          · exact SimpleGraph.mem_edgeFinset.mpr hrp.1
        · intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh
          rcases hh with rfl | rfl <;> simp
        · intro h hh x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hh
          rcases hh with rfl | rfl <;> simp only [Sym2.mem_iff] at hx
          · rcases hx with rfl | rfl; exact hnoext_u; exact hlp.2.2.2.1
          · rcases hx with rfl | rfl; exact hnoext_v; exact hrp.2.2.1
        · intro e1 h1 e2 h2 x hx1 hx2
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · rfl
          · simp only [Sym2.mem_iff] at hx1 hx2
            rcases hx1 with rfl | rfl <;> rcases hx2 with hxv | hxr
            · exact (huv_ne hxv).elim
            · exact (hrp.2.1 hxr.symm).elim
            · exact (hlp.2.1 hxv).elim
            · exact (hrp.2.2.2 hxr.symm).elim
          · simp only [Sym2.mem_iff] at hx1 hx2
            rcases hx1 with rfl | rfl <;> rcases hx2 with hxu | hxl
            · exact (huv_ne hxu.symm).elim
            · exact (hlp.2.1 hxl.symm).elim
            · exact (hrp.2.1 hxu).elim
            · exact (hrp.2.2.2 hxl).elim
          · rfl
    · simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at h
      obtain ⟨w, hw, rfl | ⟨r, ⟨hr_ne, hr⟩, rfl⟩⟩ := h
      · have hwp := hK_props w hw
        refine hmk_loc {s(u, w)}
          (fun h hh => (Finset.mem_singleton.mp hh) ▸ SimpleGraph.mem_edgeFinset.mpr hwp.1)
          (fun h hh => (Finset.mem_singleton.mp hh) ▸ by simp)
          (fun h hh x hx => by
            rw [Finset.mem_singleton.mp hh, Sym2.mem_iff] at hx
            rcases hx with rfl | rfl; exact hnoext_u; exact hwp.2.2.2.2)
          (fun e1 h1 e2 h2 _ _ _ => by rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2])
      · have hwp := hK_props w hw
        have hrp : G.Adj v r ∧ r ≠ u ∧ ¬ extCovered H_ext r := by
          rcases Finset.mem_union.mp hr with hrR | hrK
          · have p := hR_props r hrR; exact ⟨p.1, p.2.1, p.2.2.2.1⟩
          · have p := hK_props r hrK; exact ⟨p.2.1, p.2.2.1, p.2.2.2.2⟩
        refine hmk_loc {s(u, w), s(v, r)} ?_ ?_ ?_ ?_
        · intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh
          rcases hh with rfl | rfl
          · exact SimpleGraph.mem_edgeFinset.mpr hwp.1
          · exact SimpleGraph.mem_edgeFinset.mpr hrp.1
        · intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh
          rcases hh with rfl | rfl <;> simp
        · intro h hh x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hh
          rcases hh with rfl | rfl <;> simp only [Sym2.mem_iff] at hx
          · rcases hx with rfl | rfl; exact hnoext_u; exact hwp.2.2.2.2
          · rcases hx with rfl | rfl; exact hnoext_v; exact hrp.2.2
        · intro e1 h1 e2 h2 x hx1 hx2
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · rfl
          · simp only [Sym2.mem_iff] at hx1 hx2
            rcases hx1 with rfl | rfl <;> rcases hx2 with hxv | hxr
            · exact (huv_ne hxv).elim
            · exact (hrp.2.1 hxr.symm).elim
            · exact (hwp.2.2.2.1 hxv).elim
            · exact (hr_ne hxr.symm).elim
          · simp only [Sym2.mem_iff] at hx1 hx2
            rcases hx1 with rfl | rfl <;> rcases hx2 with hxu | hxw
            · exact (huv_ne hxu.symm).elim
            · exact (hwp.2.2.2.1 hxw.symm).elim
            · exact (hrp.2.1 hxu).elim
            · exact (hr_ne hxw).elim
          · rfl

private lemma localMatchings_decompose
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v)
    {H_ext : Finset (Sym2 V)} (hHext : IsMatching G H_ext)
    (hdisj : ∀ e' ∈ H_ext, u ∉ e' ∧ v ∉ e')
    (f : Finset (Sym2 V) → ℝ) :
    ∑ H ∈ localMatchings G u v H_ext, f H =
      f ∅ +
      f {s(u, v)} +
      (∑ r ∈ freeRightVerts G u v H_ext, f {s(v, r)}) +
      (∑ w ∈ freeCommonVerts G u v H_ext, f {s(v, w)}) +
      (∑ l ∈ freeLeftVerts G u v H_ext,
        (f {s(u, l)} +
          ∑ r ∈ freeRightVerts G u v H_ext ∪ freeCommonVerts G u v H_ext, f {s(u, l), s(v, r)})) +
      (∑ w ∈ freeCommonVerts G u v H_ext,
        (f {s(u, w)} +
          ∑ r ∈ (freeRightVerts G u v H_ext ∪ freeCommonVerts G u v H_ext).erase w,
            f {s(u, w), s(v, r)})) := by
  set Lf := freeLeftVerts G u v H_ext
  set Rf := freeRightVerts G u v H_ext
  set Kf := freeCommonVerts G u v H_ext
  have huv_ne : u ≠ v := huv.ne
  have hL_ne_v : ∀ l ∈ Lf, l ≠ v := fun l hl => (Finset.mem_erase.mp (Finset.mem_filter.mp hl).1).1
  have hR_ne_u : ∀ r ∈ Rf, r ≠ u := fun r hr => (Finset.mem_erase.mp (Finset.mem_filter.mp hr).1).1
  have hK_ne_u : ∀ w ∈ Kf, w ≠ u := fun w hw =>
    (Finset.mem_erase.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hw).1).2).1
  have hK_ne_v : ∀ w ∈ Kf, w ≠ v := fun w hw =>
    (Finset.mem_erase.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hw).1).1).1
  have hRK_ne_u : ∀ r ∈ Rf ∪ Kf, r ≠ u := fun r hr =>
    (Finset.mem_union.mp hr).elim (hR_ne_u r) (hK_ne_u r)
  have hDisj_LK : Disjoint Lf Kf := by
    rw [Finset.disjoint_left]; intro x hxL hxK
    simp only [Lf, freeLeftVerts, Kf, freeCommonVerts, sideNeighbors, Finset.mem_filter,
      Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hxL hxK
    exact hxL.2.2 hxK.1.2.2
  have hDisj_RK : Disjoint Rf Kf := by
    rw [Finset.disjoint_left]; intro x hxR hxK
    simp only [Rf, freeRightVerts, Kf, freeCommonVerts, sideNeighbors, Finset.mem_filter,
      Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hxR hxK
    exact hxR.2.2 hxK.1.1.2
  let S0 : Finset (Finset (Sym2 V)) := {∅}
  let Se : Finset (Finset (Sym2 V)) := {{s(u, v)}}
  let S1 : Finset (Finset (Sym2 V)) := Rf.image (fun r => {s(v, r)})
  let S4 : Finset (Finset (Sym2 V)) := Kf.image (fun w => {s(v, w)})
  let S3a : Finset (Finset (Sym2 V)) :=
    Lf.biUnion (fun l => insert {s(u, l)} ((Rf ∪ Kf).image (fun r => {s(u, l), s(v, r)})))
  let S3b : Finset (Finset (Sym2 V)) :=
    Kf.biUnion (fun w => insert {s(u, w)} (((Rf ∪ Kf).erase w).image (fun r => {s(u, w), s(v, r)})))
  have hEq : localMatchings G u v H_ext = S0 ∪ Se ∪ S1 ∪ S4 ∪ S3a ∪ S3b := by
    ext H
    rw [localMatchings_mem_iff G huv hHext hdisj H]
    simp only [S0, Se, S1, S4, S3a, S3b, Finset.mem_union]
    tauto
  have h_pair_ne : ∀ a b : V, a ≠ v → b ≠ u → s(u, a) ≠ s(v, b) := by
    intro a b _ hbu hEq'; rw [Sym2.eq_iff] at hEq'
    rcases hEq' with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact huv_ne h1
    · exact hbu h1.symm
  have h_no_u_S1 : ∀ H ∈ S1, ∀ e' ∈ H, u ∉ e' := by
    intro H hH e' he' hu; simp only [S1, Finset.mem_image] at hH
    obtain ⟨r, hr, rfl⟩ := hH; rw [Finset.mem_singleton.mp he', Sym2.mem_iff] at hu
    rcases hu with h1 | h1; exact huv_ne h1; exact hR_ne_u r hr h1.symm
  have h_no_u_S4 : ∀ H ∈ S4, ∀ e' ∈ H, u ∉ e' := by
    intro H hH e' he' hu; simp only [S4, Finset.mem_image] at hH
    obtain ⟨w, hw, rfl⟩ := hH; rw [Finset.mem_singleton.mp he', Sym2.mem_iff] at hu
    rcases hu with h1 | h1; exact huv_ne h1; exact hK_ne_u w hw h1.symm
  have h_has_L_S3a : ∀ H ∈ S3a, ∃ l ∈ Lf, s(u, l) ∈ H := by
    intro H hH; simp only [S3a, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image] at hH
    obtain ⟨l, hl, rfl | ⟨_, _, rfl⟩⟩ := hH <;> exact ⟨l, hl, by simp⟩
  have h_has_K_S3b : ∀ H ∈ S3b, ∃ w ∈ Kf, s(u, w) ∈ H := by
    intro H hH; simp only [S3b, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image] at hH
    obtain ⟨w, hw, rfl | ⟨_, _, rfl⟩⟩ := hH <;> exact ⟨w, hw, by simp⟩
  have h_u_edge_S3a : ∀ H ∈ S3a, ∀ x : V, s(u, x) ∈ H → x ∈ Lf := by
    intro H hH x hx
    simp only [S3a, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image] at hH
    obtain ⟨l, hl, rfl | ⟨r, hr, rfl⟩⟩ := hH
    · rw [sym2_pair_inj (Finset.mem_singleton.mp hx)]; exact hl
    · rcases Finset.mem_insert.mp hx with h1 | h1
      · rw [sym2_pair_inj h1]; exact hl
      · exact (h_pair_ne x r (by intro h; have : u ∈ s(v, r) := (Finset.mem_singleton.mp h1) ▸ (by simp : u ∈ s(u, x)); simp [Sym2.mem_iff, huv_ne, (hRK_ne_u r hr).symm] at this) (hRK_ne_u r hr) (Finset.mem_singleton.mp h1)).elim
  have hd_S0_Se : Disjoint S0 Se := by
    rw [Finset.disjoint_left]; intro H h0 he
    rw [Finset.mem_singleton.mp h0] at he
    exact Finset.singleton_ne_empty _ (Finset.mem_singleton.mp he).symm
  have hd_0e_S1 : Disjoint (S0 ∪ Se) S1 := by
    rw [Finset.disjoint_left]; intro H h0e h1
    rcases Finset.mem_union.mp h0e with h0 | he
    · rw [Finset.mem_singleton.mp h0] at h1
      obtain ⟨_, _, hEq'⟩ := Finset.mem_image.mp h1
      exact Finset.singleton_ne_empty _ hEq'
    · rw [Finset.mem_singleton.mp he] at h1
      exact h_no_u_S1 _ h1 s(u, v) (by simp) (by simp)
  have hd_0e1_S4 : Disjoint (S0 ∪ Se ∪ S1) S4 := by
    rw [Finset.disjoint_left]; intro H hL h4
    rcases Finset.mem_union.mp hL with h0e | h1
    · rcases Finset.mem_union.mp h0e with h0 | he
      · rw [Finset.mem_singleton.mp h0] at h4
        obtain ⟨_, _, hEq'⟩ := Finset.mem_image.mp h4
        exact Finset.singleton_ne_empty _ hEq'
      · rw [Finset.mem_singleton.mp he] at h4
        exact h_no_u_S4 _ h4 s(u, v) (by simp) (by simp)
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp h4
      exact Finset.disjoint_left.mp hDisj_RK hr ((sym2_pair_inj (Finset.singleton_injective heq)) ▸ hw)
  have hd_0e14_S3a : Disjoint (S0 ∪ Se ∪ S1 ∪ S4) S3a := by
    rw [Finset.disjoint_left]; intro H hL h3a
    obtain ⟨l, hl, hmem⟩ := h_has_L_S3a H h3a
    rcases Finset.mem_union.mp hL with hL1 | h4
    · rcases Finset.mem_union.mp hL1 with h0e | h1
      · rcases Finset.mem_union.mp h0e with h0 | he
        · rw [Finset.mem_singleton.mp h0] at hmem; simp at hmem
        · rw [Finset.mem_singleton.mp he, Finset.mem_singleton] at hmem
          exact hL_ne_v l hl (sym2_pair_inj hmem)
      · exact h_no_u_S1 H h1 s(u, l) hmem (by simp)
    · exact h_no_u_S4 H h4 s(u, l) hmem (by simp)
  have hd_all_S3b : Disjoint (S0 ∪ Se ∪ S1 ∪ S4 ∪ S3a) S3b := by
    rw [Finset.disjoint_left]; intro H hL h3b
    obtain ⟨w, hw, hmem⟩ := h_has_K_S3b H h3b
    rcases Finset.mem_union.mp hL with hL2 | h3a
    · rcases Finset.mem_union.mp hL2 with hL1 | h4
      · rcases Finset.mem_union.mp hL1 with h0e | h1
        · rcases Finset.mem_union.mp h0e with h0 | he
          · rw [Finset.mem_singleton.mp h0] at hmem; simp at hmem
          · rw [Finset.mem_singleton.mp he, Finset.mem_singleton] at hmem
            exact hK_ne_v w hw (sym2_pair_inj hmem)
        · exact h_no_u_S1 H h1 s(u, w) hmem (by simp)
      · exact h_no_u_S4 H h4 s(u, w) hmem (by simp)
    · exact Finset.disjoint_left.mp hDisj_LK (h_u_edge_S3a H h3a w hmem) hw
  rw [hEq, Finset.sum_union hd_all_S3b, Finset.sum_union hd_0e14_S3a,
    Finset.sum_union hd_0e1_S4, Finset.sum_union hd_0e_S1, Finset.sum_union hd_S0_Se]
  have hsum_S0 : ∑ H ∈ S0, f H = f ∅ := Finset.sum_singleton f ∅
  have hsum_Se : ∑ H ∈ Se, f H = f {s(u, v)} := Finset.sum_singleton f {s(u, v)}
  have hsum_S1 : ∑ H ∈ S1, f H = ∑ r ∈ Rf, f {s(v, r)} :=
    Finset.sum_image (fun r1 _ r2 _ hEq' => sym2_pair_inj (Finset.singleton_injective hEq'))
  have hsum_S4 : ∑ H ∈ S4, f H = ∑ w ∈ Kf, f {s(v, w)} :=
    Finset.sum_image (fun w1 _ w2 _ hEq' => sym2_pair_inj (Finset.singleton_injective hEq'))
  have hsum_S3a : ∑ H ∈ S3a, f H =
      ∑ l ∈ Lf, (f {s(u, l)} + ∑ r ∈ Rf ∪ Kf, f {s(u, l), s(v, r)}) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun l hl => ?_
      have hnotmem : {s(u, l)} ∉ (Rf ∪ Kf).image (fun r => ({s(u, l), s(v, r)} : Finset (Sym2 V))) := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro r hr hEq'
        have hmem_vr : s(v, r) ∈ ({s(u, l)} : Finset (Sym2 V)) := by rw [← hEq']; simp
        exact h_pair_ne l r (hL_ne_v l hl) (hRK_ne_u r hr) (Finset.mem_singleton.mp hmem_vr).symm
      rw [Finset.sum_insert hnotmem]
      congr 1
      refine Finset.sum_image fun r1 hr1 r2 _ hEq' => ?_
      have hmem1 : s(v, r1) ∈ ({s(u, l), s(v, r2)} : Finset (Sym2 V)) := by rw [← hEq']; simp
      rcases Finset.mem_insert.mp hmem1 with hbad | hgood
      · exact (h_pair_ne l r1 (hL_ne_v l hl) (hRK_ne_u r1 hr1) hbad.symm).elim
      · exact sym2_pair_inj (Finset.mem_singleton.mp hgood)
    · intro l1 hl1 l2 _ hne
      refine Finset.disjoint_left.mpr fun H h1 h2 => ?_
      have hu1 : s(u, l1) ∈ H := by
        rcases Finset.mem_insert.mp h1 with rfl | h1'
        · simp
        · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1'; simp
      rcases Finset.mem_insert.mp h2 with rfl | h2'
      · exact hne (sym2_pair_inj (Finset.mem_singleton.mp hu1))
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h2'
        rcases Finset.mem_insert.mp hu1 with h1' | h1'
        · exact hne (sym2_pair_inj h1')
        · exact h_pair_ne l1 r (hL_ne_v l1 hl1) (hRK_ne_u r hr) (Finset.mem_singleton.mp h1')
  have hsum_S3b : ∑ H ∈ S3b, f H =
      ∑ w ∈ Kf, (f {s(u, w)} + ∑ r ∈ (Rf ∪ Kf).erase w, f {s(u, w), s(v, r)}) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun w hw => ?_
      have hnotmem : {s(u, w)} ∉
          ((Rf ∪ Kf).erase w).image (fun r => ({s(u, w), s(v, r)} : Finset (Sym2 V))) := by
        simp only [Finset.mem_image, Finset.mem_erase, not_exists, not_and]
        rintro r ⟨_, hr⟩ hEq'
        have hmem_vr : s(v, r) ∈ ({s(u, w)} : Finset (Sym2 V)) := by rw [← hEq']; simp
        exact h_pair_ne w r (hK_ne_v w hw) (hRK_ne_u r hr) (Finset.mem_singleton.mp hmem_vr).symm
      rw [Finset.sum_insert hnotmem]
      congr 1
      refine Finset.sum_image fun r1 hr1 r2 _ hEq' => ?_
      have hmem1 : s(v, r1) ∈ ({s(u, w), s(v, r2)} : Finset (Sym2 V)) := by rw [← hEq']; simp
      rcases Finset.mem_insert.mp hmem1 with hbad | hgood
      · exact (h_pair_ne w r1 (hK_ne_v w hw) (hRK_ne_u r1 (Finset.mem_erase.mp hr1).2) hbad.symm).elim
      · exact sym2_pair_inj (Finset.mem_singleton.mp hgood)
    · intro w1 hw1 w2 _ hne
      refine Finset.disjoint_left.mpr fun H h1 h2 => ?_
      have hu1 : s(u, w1) ∈ H := by
        rcases Finset.mem_insert.mp h1 with rfl | h1'
        · simp
        · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1'; simp
      rcases Finset.mem_insert.mp h2 with rfl | h2'
      · exact hne (sym2_pair_inj (Finset.mem_singleton.mp hu1))
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h2'
        rcases Finset.mem_insert.mp hu1 with h1' | h1'
        · exact hne (sym2_pair_inj h1')
        · exact h_pair_ne w1 r (hK_ne_v w1 hw1) (hRK_ne_u r (Finset.mem_erase.mp hr).2)
            (Finset.mem_singleton.mp h1')
  rw [hsum_S0, hsum_Se, hsum_S1, hsum_S4, hsum_S3a, hsum_S3b]

private lemma localMatchings_partition
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v)
    {H_ext : Finset (Sym2 V)} (hHext : IsMatching G H_ext)
    (hdisj : ∀ e' ∈ H_ext, u ∉ e' ∧ v ∉ e')
    (lam : ℝ) :
    ∑ H ∈ localMatchings G u v H_ext, lam ^ H.card =
      lam + matchPolyFree
        (freeLeftVerts G u v H_ext).card
        (freeRightVerts G u v H_ext).card
        (freeCommonVerts G u v H_ext).card lam := by
  rw [localMatchings_decompose G huv hHext hdisj]
  set Lf := freeLeftVerts G u v H_ext
  set Rf := freeRightVerts G u v H_ext
  set Kf := freeCommonVerts G u v H_ext
  have huv_ne : u ≠ v := huv.ne
  have hDisj_RK : Disjoint Rf Kf := by
    rw [Finset.disjoint_left]
    intro x hxR hxK
    simp only [Rf, freeRightVerts, Kf, freeCommonVerts, sideNeighbors, Finset.mem_filter,
      Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hxR hxK
    exact hxR.2.2 hxK.1.1.2
  have hcard_RK : (Rf ∪ Kf).card = Rf.card + Kf.card := Finset.card_union_of_disjoint hDisj_RK
  have hpair_card : ∀ l ∈ Lf, ∀ r ∈ Rf ∪ Kf, ({s(u, l), s(v, r)} : Finset (Sym2 V)).card = 2 := by
    intro l hl r hr
    rw [Finset.card_pair]
    intro hEq
    rw [Sym2.eq_iff] at hEq
    simp only [Lf, freeLeftVerts, sideNeighbors, Finset.mem_filter, Finset.mem_erase,
      SimpleGraph.mem_neighborFinset] at hl
    rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact huv_ne h1
    · rcases Finset.mem_union.mp hr with hrR | hrK
      · simp only [Rf, freeRightVerts, sideNeighbors, Finset.mem_filter, Finset.mem_erase,
          SimpleGraph.mem_neighborFinset] at hrR
        exact hrR.1.1 h1.symm
      · simp only [Kf, freeCommonVerts, sideNeighbors, Finset.mem_filter, Finset.mem_inter,
          Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hrK
        exact hrK.1.2.1 h1.symm
  have hpair_cardK : ∀ w ∈ Kf, ∀ r ∈ (Rf ∪ Kf).erase w, ({s(u, w), s(v, r)} : Finset (Sym2 V)).card = 2 := by
    intro w hw r hr
    rw [Finset.card_pair]
    intro hEq
    rw [Sym2.eq_iff] at hEq
    have hr' := (Finset.mem_erase.mp hr).2
    rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact huv_ne h1
    · rcases Finset.mem_union.mp hr' with hrR | hrK
      · simp only [Rf, freeRightVerts, sideNeighbors, Finset.mem_filter, Finset.mem_erase,
          SimpleGraph.mem_neighborFinset] at hrR
        exact hrR.1.1 h1.symm
      · simp only [Kf, freeCommonVerts, sideNeighbors, Finset.mem_filter, Finset.mem_inter,
          Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hrK
        exact hrK.1.2.1 h1.symm
  have hS3a : ∑ l ∈ Lf, (lam ^ ({s(u, l)} : Finset (Sym2 V)).card +
      ∑ r ∈ Rf ∪ Kf, lam ^ ({s(u, l), s(v, r)} : Finset (Sym2 V)).card) =
      (Lf.card : ℝ) * (lam + ((Rf.card : ℝ) + (Kf.card : ℝ)) * lam ^ 2) := by
    have h1 : ∀ l ∈ Lf,
        lam ^ ({s(u, l)} : Finset (Sym2 V)).card +
          ∑ r ∈ Rf ∪ Kf, lam ^ ({s(u, l), s(v, r)} : Finset (Sym2 V)).card =
        lam + ((Rf.card : ℝ) + (Kf.card : ℝ)) * lam ^ 2 := by
      intro l hl
      rw [Finset.card_singleton, pow_one,
        Finset.sum_congr rfl (fun r hr => by rw [hpair_card l hl r hr])]
      simp [hcard_RK]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  have hS3b : ∑ w ∈ Kf, (lam ^ ({s(u, w)} : Finset (Sym2 V)).card +
      ∑ r ∈ (Rf ∪ Kf).erase w, lam ^ ({s(u, w), s(v, r)} : Finset (Sym2 V)).card) =
      (Kf.card : ℝ) * (lam + ((Rf.card : ℝ) + (Kf.card : ℝ) - 1) * lam ^ 2) := by
    have h1 : ∀ w ∈ Kf,
        lam ^ ({s(u, w)} : Finset (Sym2 V)).card +
          ∑ r ∈ (Rf ∪ Kf).erase w, lam ^ ({s(u, w), s(v, r)} : Finset (Sym2 V)).card =
        lam + ((Rf.card : ℝ) + (Kf.card : ℝ) - 1) * lam ^ 2 := by
      intro w hw
      have hwU : w ∈ Rf ∪ Kf := Finset.mem_union_right _ hw
      have hcardE : (((Rf ∪ Kf).erase w).card : ℝ) = (Rf.card : ℝ) + (Kf.card : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem hwU, hcard_RK]
        have hpos : 1 ≤ Rf.card + Kf.card := by
          have : 0 < Kf.card := Finset.card_pos.mpr ⟨w, hw⟩
          omega
        rw [Nat.cast_sub hpos]; push_cast; ring
      rw [Finset.card_singleton, pow_one,
        Finset.sum_congr rfl (fun r hr => by rw [hpair_cardK w hw r hr]),
        Finset.sum_const, nsmul_eq_mul, hcardE]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  rw [hS3a, hS3b]
  simp only [Finset.card_empty, pow_zero, Finset.card_singleton, pow_one, Finset.sum_const,
    nsmul_eq_mul]
  unfold matchPolyFree
  ring

private lemma localMatchings_partition_pos
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v)
    {H_ext : Finset (Sym2 V)} (hHext : IsMatching G H_ext)
    (hdisj : ∀ e' ∈ H_ext, u ∉ e' ∧ v ∉ e')
    {lam : ℝ} (hlam : 0 < lam) :
    0 < ∑ H ∈ localMatchings G u v H_ext, lam ^ H.card := by
  have hmem0 : (∅ : Finset (Sym2 V)) ∈ localMatchings G u v H_ext := by
    simp only [localMatchings, matchings, Finset.mem_filter, Finset.mem_powerset,
      Finset.union_empty]
    exact ⟨⟨Finset.empty_subset _, ⟨Finset.empty_subset _, by simp⟩⟩, by simp, hHext⟩
  have hnn : ∀ H ∈ localMatchings G u v H_ext, 0 ≤ lam ^ H.card := fun _ _ => by positivity
  calc (0 : ℝ) < lam ^ (∅ : Finset (Sym2 V)).card := by simp
    _ ≤ ∑ H ∈ localMatchings G u v H_ext, lam ^ H.card := Finset.single_le_sum hnn hmem0

/-- Claim 1 (Eqs. 6 & 7): Conditional probabilities `gamma^e_{i,j,k}(t)` and `gamma^f_{i,j,k}(t)`
    for any `d`-regular graph (`d ≥ 2`), oriented edge (u, v)`, and outer matching `H_ext`. -/
def claim_5 : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree d →
    ∀ (u v : V), G.Adj u v →
    ∀ (H_ext : Finset (Sym2 V)),
      IsMatching G H_ext →
      (∀ e' ∈ H_ext, u ∉ e' ∧ v ∉ e') →
      ∀ (lam : ℝ), 0 < lam →
        let i := (freeLeftVerts G u v H_ext).card
        let j := (freeRightVerts G u v H_ext).card
        let k := (freeCommonVerts G u v H_ext).card
        ∀ (t : ℕ),
          gammaEGraph G u v H_ext lam t = gammaEFormula i j k lam t ∧
          gammaFGraph G u v H_ext lam t = gammaFFormula d i j k lam t

private lemma uncovSideCount_eq_card_erase
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) (u x : V) :
    uncovSideCount G M u x =
      (((G.neighborFinset u).filter (fun y => edgeUncovered M s(u, y))).erase x).card := by
  unfold uncovSideCount sideNeighbors
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_erase]
  tauto

private lemma sum_card_erase_eq
    {V : Type} [DecidableEq V]
    (S U : Finset V) (t : ℕ) :
    (∑ w ∈ S, if (U.erase w).card = t then (1 : ℝ) else 0) =
      (if (t : ℤ) = (U.card : ℤ) - 1 then ((S ∩ U).card : ℝ) else 0) +
      (if (t : ℤ) = (U.card : ℤ) then ((S \ U).card : ℝ) else 0) := by
  have hpart : S = (S ∩ U) ∪ (S \ U) := by ext x; simp
  have hdisj : Disjoint (S ∩ U) (S \ U) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  conv_lhs => rw [hpart, Finset.sum_union hdisj]
  congr 1
  · have h1 : ∀ w ∈ S ∩ U, (if (U.erase w).card = t then (1 : ℝ) else 0) =
        (if (t : ℤ) = (U.card : ℤ) - 1 then (1 : ℝ) else 0) := by
      intro w hw
      have hwU : w ∈ U := (Finset.mem_inter.mp hw).2
      have hpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨w, hwU⟩
      rw [Finset.card_erase_of_mem hwU]
      have hiff : U.card - 1 = t ↔ (t : ℤ) = (U.card : ℤ) - 1 := by omega
      simp [hiff]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    split_ifs <;> ring
  · have h2 : ∀ w ∈ S \ U, (if (U.erase w).card = t then (1 : ℝ) else 0) =
        (if (t : ℤ) = (U.card : ℤ) then (1 : ℝ) else 0) := by
      intro w hw
      have hnw : w ∉ U := (Finset.mem_sdiff.mp hw).2
      rw [Finset.erase_eq_of_notMem hnw]
      have hiff : U.card = t ↔ (t : ℤ) = (U.card : ℤ) := by omega
      simp [hiff]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
    split_ifs <;> ring

theorem prove_claim_5 : claim_5 := by
  intro d hd V _ _ G _ hreg u v huv H_ext hHext hdisj lam hlam i j k t
  set Lf := freeLeftVerts G u v H_ext
  set Rf := freeRightVerts G u v H_ext
  set Kf := freeCommonVerts G u v H_ext
  have hi : i = Lf.card := rfl
  have hj : j = Rf.card := rfl
  have hk : k = Kf.card := rfl
  have huv_ne : u ≠ v := huv.ne
  have hNu_card : (G.neighborFinset u).card = d := hreg u
  have hv_mem_Nu : v ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u v).mpr huv
  have hSide_card : (sideNeighbors G u v).card = d - 1 := by
    unfold sideNeighbors
    rw [Finset.card_erase_of_mem hv_mem_Nu, hNu_card]
  have hDisj_LK : Disjoint Lf Kf := by
    rw [Finset.disjoint_left]
    intro x hxL hxK
    simp only [Lf, freeLeftVerts, Kf, freeCommonVerts, sideNeighbors, Finset.mem_filter,
      Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hxL hxK
    exact hxL.2.2 hxK.1.2.2
  have hDisj_RK : Disjoint Rf Kf := by
    rw [Finset.disjoint_left]
    intro x hxR hxK
    simp only [Rf, freeRightVerts, Kf, freeCommonVerts, sideNeighbors, Finset.mem_filter,
      Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hxR hxK
    exact hxR.2.2 hxK.1.1.2
  have hLK_sub : Lf ∪ Kf ⊆ sideNeighbors G u v := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxL | hxK
    · exact (Finset.mem_filter.mp hxL).1
    · exact (Finset.mem_inter.mp (Finset.mem_filter.mp hxK).1).1
  have hLK_card : (Lf ∪ Kf).card = i + k := by
    rw [Finset.card_union_of_disjoint hDisj_LK, hi, hk]
  have hik_le : i + k ≤ d - 1 := by
    rw [← hLK_card, ← hSide_card]
    exact Finset.card_le_card hLK_sub
  have hv_not_LK : v ∉ Lf ∪ Kf := fun h => (Finset.mem_erase.mp (hLK_sub h)).1 rfl
  have hLK_eq_notExt : ∀ x ∈ sideNeighbors G u v, x ∈ Lf ∪ Kf ↔ ¬ extCovered H_ext x := by
    intro x hx
    rw [Finset.mem_union]
    simp only [Lf, freeLeftVerts, Kf, freeCommonVerts, Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro (⟨_, h1, _⟩ | ⟨_, h1⟩) <;> exact h1
    · intro hnoext
      by_cases hvw : G.Adj v x
      · right
        refine ⟨⟨hx, ?_⟩, hnoext⟩
        have hux : G.Adj u x := (SimpleGraph.mem_neighborFinset G u x).mp (Finset.mem_erase.mp hx).2
        simp only [sideNeighbors, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        exact ⟨hux.ne.symm, hvw⟩
      · left; exact ⟨hx, hnoext, hvw⟩
  let U : Finset (Sym2 V) → Finset V :=
    fun H => (G.neighborFinset u).filter (fun y => edgeUncovered (H_ext ∪ H) s(u, y))
  have hU_mem : ∀ H y, y ∈ U H ↔
      y ∈ G.neighborFinset u ∧ (y = v ∨ y ∈ Lf ∪ Kf) ∧
      ∀ h ∈ H, h ≠ s(u, y) → u ∉ h ∧ y ∉ h := by
    intro H y
    simp only [U, Finset.mem_filter, edgeUncovered, Finset.mem_union]
    constructor
    · intro ⟨hy, hcov⟩
      refine ⟨hy, ?_, ?_⟩
      · by_cases hyv : y = v
        · exact Or.inl hyv
        · right
          have hyS : y ∈ sideNeighbors G u v := Finset.mem_erase.mpr ⟨hyv, hy⟩
          rw [← Finset.mem_union, hLK_eq_notExt y hyS]
          rintro ⟨e', he', hye'⟩
          have hne : e' ≠ s(u, y) := fun hEq => (hdisj e' he').1 (hEq ▸ by simp)
          exact hcov e' (Or.inl he') hne y (by simp) hye'
      · intro h hh hne
        exact ⟨hcov h (Or.inr hh) hne u (by simp), hcov h (Or.inr hh) hne y (by simp)⟩
    · intro ⟨hy, hyv_LK, hHcov⟩
      refine ⟨hy, fun h hh hne x hx => ?_⟩
      simp only [Sym2.mem_iff] at hx
      rcases hh with hExt | hLoc
      · rcases hx with rfl | rfl
        · exact (hdisj h hExt).1
        · rcases hyv_LK with rfl | hyLK
          · exact (hdisj h hExt).2
          · intro hxh
            have hxLK : x ∈ Lf ∪ Kf := Finset.mem_union.mpr hyLK
            have hno := (hLK_eq_notExt x (hLK_sub hxLK)).mp hxLK
            exact hno ⟨h, hExt, hxh⟩
      · rcases hx with rfl | rfl
        · exact (hHcov h hLoc hne).1
        · exact (hHcov h hLoc hne).2
  have hU_empty : U ∅ = insert v (Lf ∪ Kf) := by
    ext y
    rw [hU_mem, Finset.mem_insert]
    constructor
    · intro ⟨_, h1, _⟩; exact h1
    · intro h1
      refine ⟨?_, h1, by simp⟩
      rcases h1 with rfl | hyLK
      · exact hv_mem_Nu
      · exact (Finset.mem_erase.mp (hLK_sub hyLK)).2
  have hU_e : U {s(u, v)} = {v} := by
    ext y
    rw [hU_mem, Finset.mem_singleton]
    constructor
    · intro ⟨_, _, hcov⟩
      by_contra hne
      have he_ne : s(u, v) ≠ s(u, y) := by
        intro hEq; exact hne (sym2_pair_inj hEq).symm
      exact (hcov s(u, v) (by simp) he_ne).1 (by simp)
    · rintro rfl
      exact ⟨hv_mem_Nu, Or.inl rfl, by simp⟩
  have hU_r : ∀ r ∈ Rf, U {s(v, r)} = Lf ∪ Kf := by
    intro r hr
    have hrp : G.Adj v r ∧ r ≠ u ∧ r ≠ v ∧ ¬ G.Adj u r := by
      simp only [Rf, freeRightVerts, sideNeighbors, Finset.mem_filter, Finset.mem_erase,
        SimpleGraph.mem_neighborFinset] at hr
      exact ⟨hr.1.2, hr.1.1, hr.1.2.ne.symm, hr.2.2⟩
    ext y
    rw [hU_mem]
    constructor
    · intro ⟨_, h1, hcov⟩
      rcases h1 with hyv | hyLK
      · exfalso
        rw [hyv] at hcov
        have hne : s(v, r) ≠ s(u, v) := by
          intro hEq; rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact huv_ne h1.symm
          · exact hrp.2.1 h2
        exact (hcov s(v, r) (by simp) hne).2 (by simp)
      · exact hyLK
    · intro hyLK
      have hyN : y ∈ G.neighborFinset u := (Finset.mem_erase.mp (hLK_sub hyLK)).2
      have hy_ne_v : y ≠ v := (Finset.mem_erase.mp (hLK_sub hyLK)).1
      have hy_ne_r : y ≠ r := fun hEq => hrp.2.2.2 (hEq ▸ (SimpleGraph.mem_neighborFinset G u y).mp hyN)
      refine ⟨hyN, Or.inr hyLK, fun h hh _ => ?_⟩
      simp only [Finset.mem_singleton] at hh; subst hh
      simp only [Sym2.mem_iff, not_or]
      exact ⟨⟨huv_ne, hrp.2.1.symm⟩, ⟨hy_ne_v, hy_ne_r⟩⟩
  have hU_vw : ∀ w ∈ Kf, U {s(v, w)} = (Lf ∪ Kf).erase w := by
    intro w hw
    have hwp : G.Adj u w ∧ G.Adj v w ∧ w ≠ u ∧ w ≠ v := by
      simp only [Kf, freeCommonVerts, sideNeighbors, Finset.mem_filter, Finset.mem_inter,
        Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
      exact ⟨hw.1.1.2, hw.1.2.2, hw.1.2.1, hw.1.1.1⟩
    ext y
    rw [hU_mem, Finset.mem_erase]
    constructor
    · intro ⟨_, h1, hcov⟩
      have hy_ne_w : y ≠ w := by
        intro hEq; subst hEq
        have hne : s(v, y) ≠ s(u, y) := by
          intro hEq'; rw [Sym2.eq_iff] at hEq'
          rcases hEq' with ⟨h1', _⟩ | ⟨h1', _⟩
          · exact huv_ne h1'.symm
          · exact hwp.2.2.2 h1'.symm
        exact (hcov s(v, y) (by simp) hne).2 (by simp)
      rcases h1 with hyv | hyLK
      · exfalso
        rw [hyv] at hcov
        have hne : s(v, w) ≠ s(u, v) := by
          intro hEq; rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨h1', _⟩ | ⟨_, h2'⟩
          · exact huv_ne h1'.symm
          · exact hwp.2.2.1 h2'
        exact (hcov s(v, w) (by simp) hne).2 (by simp)
      · exact ⟨hy_ne_w, hyLK⟩
    · intro ⟨hy_ne_w, hyLK⟩
      have hyN : y ∈ G.neighborFinset u := (Finset.mem_erase.mp (hLK_sub hyLK)).2
      have hy_ne_v : y ≠ v := (Finset.mem_erase.mp (hLK_sub hyLK)).1
      refine ⟨hyN, Or.inr hyLK, fun h hh _ => ?_⟩
      simp only [Finset.mem_singleton] at hh; subst hh
      simp only [Sym2.mem_iff, not_or]
      exact ⟨⟨huv_ne, hwp.2.2.1.symm⟩, ⟨hy_ne_v, hy_ne_w⟩⟩
  have hU_ul : ∀ l ∈ Lf ∪ Kf, U {s(u, l)} = {l} := by
    intro l hl
    have hlN : l ∈ G.neighborFinset u := (Finset.mem_erase.mp (hLK_sub hl)).2
    ext y
    rw [hU_mem, Finset.mem_singleton]
    constructor
    · intro ⟨_, _, hcov⟩
      by_contra hne
      have he_ne : s(u, l) ≠ s(u, y) := fun hEq => hne (sym2_pair_inj hEq).symm
      exact (hcov s(u, l) (by simp) he_ne).1 (by simp)
    · rintro rfl
      exact ⟨hlN, Or.inr hl, by simp⟩
  have hU_ul_vr : ∀ l ∈ Lf ∪ Kf, ∀ r ∈ Rf ∪ Kf, r ≠ l → U {s(u, l), s(v, r)} = {l} := by
    intro l hl r hr hrl
    have hlN : l ∈ G.neighborFinset u := (Finset.mem_erase.mp (hLK_sub hl)).2
    have hl_ne_v : l ≠ v := (Finset.mem_erase.mp (hLK_sub hl)).1
    have hr_ne_u : r ≠ u := by
      rcases Finset.mem_union.mp hr with hrR | hrK
      · simp only [Rf, freeRightVerts, sideNeighbors, Finset.mem_filter, Finset.mem_erase] at hrR
        exact hrR.1.1
      · simp only [Kf, freeCommonVerts, sideNeighbors, Finset.mem_filter, Finset.mem_inter,
          Finset.mem_erase] at hrK
        exact hrK.1.2.1
    ext y
    rw [hU_mem, Finset.mem_singleton]
    constructor
    · intro ⟨_, _, hcov⟩
      by_contra hne
      have he_ne : s(u, l) ≠ s(u, y) := fun hEq => hne (sym2_pair_inj hEq).symm
      exact (hcov s(u, l) (by simp) he_ne).1 (by simp)
    · rintro rfl
      refine ⟨hlN, Or.inr hl, fun h hh hne => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl
      · exact (hne rfl).elim
      · simp only [Sym2.mem_iff, not_or]
        exact ⟨⟨huv_ne, hr_ne_u.symm⟩, ⟨hl_ne_v, hrl.symm⟩⟩
  -- Common denominator and pair-card facts
  have hZ : ∑ H ∈ localMatchings G u v H_ext, lam ^ H.card = lam + matchPolyFree i j k lam :=
    localMatchings_partition G huv hHext hdisj lam
  have hZ_pos : 0 < lam + matchPolyFree i j k lam := by
    rw [← hZ]; exact localMatchings_partition_pos G huv hHext hdisj hlam
  have hcard_RK : (Rf ∪ Kf).card = j + k := by
    rw [Finset.card_union_of_disjoint hDisj_RK, hj, hk]
  have hpair_card : ∀ l ∈ Lf, ∀ r ∈ Rf ∪ Kf, ({s(u, l), s(v, r)} : Finset (Sym2 V)).card = 2 := by
    intro l hl r hr
    rw [Finset.card_pair]
    intro hEq; rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact huv_ne h1
    · rcases Finset.mem_union.mp hr with hrR | hrK
      · simp only [Rf, freeRightVerts, sideNeighbors, Finset.mem_filter, Finset.mem_erase] at hrR
        exact hrR.1.1 h1.symm
      · simp only [Kf, freeCommonVerts, sideNeighbors, Finset.mem_filter, Finset.mem_inter,
          Finset.mem_erase] at hrK
        exact hrK.1.2.1 h1.symm
  have hpair_cardK : ∀ w ∈ Kf, ∀ r ∈ (Rf ∪ Kf).erase w, ({s(u, w), s(v, r)} : Finset (Sym2 V)).card = 2 := by
    intro w _ r hr
    rw [Finset.card_pair]
    intro hEq; rw [Sym2.eq_iff] at hEq
    have hr' := (Finset.mem_erase.mp hr).2
    rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact huv_ne h1
    · rcases Finset.mem_union.mp hr' with hrR | hrK
      · simp only [Rf, freeRightVerts, sideNeighbors, Finset.mem_filter, Finset.mem_erase] at hrR
        exact hrR.1.1 h1.symm
      · simp only [Kf, freeCommonVerts, sideNeighbors, Finset.mem_filter, Finset.mem_inter,
          Finset.mem_erase] at hrK
        exact hrK.1.2.1 h1.symm
  -- Total weight of Event 3 (left edge in H):
  let W3 : ℝ := (i : ℝ) * lam * betaVal ((j : ℤ) + k) lam +
      (k : ℝ) * lam * betaVal ((j : ℤ) + k - 1) lam
  have hW3_sum :
      (∑ l ∈ Lf, (lam ^ ({s(u, l)} : Finset (Sym2 V)).card +
        ∑ r ∈ Rf ∪ Kf, lam ^ ({s(u, l), s(v, r)} : Finset (Sym2 V)).card)) +
      (∑ w ∈ Kf, (lam ^ ({s(u, w)} : Finset (Sym2 V)).card +
        ∑ r ∈ (Rf ∪ Kf).erase w, lam ^ ({s(u, w), s(v, r)} : Finset (Sym2 V)).card)) = W3 := by
    have h1 : ∀ l ∈ Lf,
        lam ^ ({s(u, l)} : Finset (Sym2 V)).card +
          ∑ r ∈ Rf ∪ Kf, lam ^ ({s(u, l), s(v, r)} : Finset (Sym2 V)).card =
        lam * betaVal ((j : ℤ) + k) lam := by
      intro l hl
      rw [Finset.card_singleton, pow_one,
        Finset.sum_congr rfl (fun r hr => by rw [hpair_card l hl r hr]),
        Finset.sum_const, nsmul_eq_mul, hcard_RK]
      unfold betaVal; push_cast; ring
    have h2 : ∀ w ∈ Kf,
        lam ^ ({s(u, w)} : Finset (Sym2 V)).card +
          ∑ r ∈ (Rf ∪ Kf).erase w, lam ^ ({s(u, w), s(v, r)} : Finset (Sym2 V)).card =
        lam * betaVal ((j : ℤ) + k - 1) lam := by
      intro w hw
      have hwU : w ∈ Rf ∪ Kf := Finset.mem_union_right _ hw
      have hcardE : (((Rf ∪ Kf).erase w).card : ℝ) = (j : ℝ) + (k : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem hwU, hcard_RK]
        have hpos : 1 ≤ j + k := by
          have : 0 < k := by rw [hk]; exact Finset.card_pos.mpr ⟨w, hw⟩
          omega
        rw [Nat.cast_sub hpos]; push_cast; ring
      rw [Finset.card_singleton, pow_one,
        Finset.sum_congr rfl (fun r hr => by rw [hpair_cardK w hw r hr]),
        Finset.sum_const, nsmul_eq_mul, hcardE]
      unfold betaVal; push_cast; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, ← hi, ← hk]
    simp only [W3]
    ring
  constructor
  · -- Part 1: `gammaEGraph = gammaEFormula`
    unfold gammaEGraph gammaEFormula
    rw [hZ, div_eq_mul_inv, mul_comm, ← one_div]
    congr 1
    rw [Finset.sum_filter, localMatchings_decompose G huv hHext hdisj]
    have h_uc : ∀ H, uncovSideCount G (H_ext ∪ H) u v = ((U H).erase v).card :=
      fun H => uncovSideCount_eq_card_erase G (H_ext ∪ H) u v
    simp_rw [h_uc]
    -- Evaluate each of the 6 terms:
    have ht0 : ((U ∅).erase v).card = i + k := by
      rw [hU_empty, Finset.erase_insert hv_not_LK, hLK_card]
    have hte : ((U {s(u, v)}).erase v).card = 0 := by
      rw [hU_e, Finset.erase_singleton, Finset.card_empty]
    have htr : ∀ r ∈ Rf, ((U {s(v, r)}).erase v).card = i + k := by
      intro r hr; rw [hU_r r hr, Finset.erase_eq_of_notMem hv_not_LK, hLK_card]
    have htw : ∀ w ∈ Kf, ((U {s(v, w)}).erase v).card = i + k - 1 := by
      intro w hw
      have hwLK : w ∈ Lf ∪ Kf := Finset.mem_union_right _ hw
      rw [hU_vw w hw, Finset.erase_right_comm, Finset.erase_eq_of_notMem hv_not_LK,
        Finset.card_erase_of_mem hwLK, hLK_card]
    have htl1 : ∀ l ∈ Lf, ((U {s(u, l)}).erase v).card = 1 := by
      intro l hl
      have hl_ne : l ≠ v := (Finset.mem_erase.mp (hLK_sub (Finset.mem_union_left _ hl))).1
      rw [hU_ul l (Finset.mem_union_left _ hl), Finset.erase_eq_of_notMem (by simp [hl_ne.symm]),
        Finset.card_singleton]
    have htl2 : ∀ l ∈ Lf, ∀ r ∈ Rf ∪ Kf, ((U {s(u, l), s(v, r)}).erase v).card = 1 := by
      intro l hl r hr
      have hl_ne : l ≠ v := (Finset.mem_erase.mp (hLK_sub (Finset.mem_union_left _ hl))).1
      have hrl : r ≠ l := by
        intro hEq; subst hEq
        rcases Finset.mem_union.mp hr with hrR | hrK
        · simp only [Lf, freeLeftVerts, Rf, freeRightVerts, sideNeighbors, Finset.mem_filter,
            Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hl hrR
          exact hl.2.2 hrR.1.2
        · exact Finset.disjoint_left.mp hDisj_LK hl hrK
      rw [hU_ul_vr l (Finset.mem_union_left _ hl) r hr hrl,
        Finset.erase_eq_of_notMem (by simp [hl_ne.symm]), Finset.card_singleton]
    have htk1 : ∀ w ∈ Kf, ((U {s(u, w)}).erase v).card = 1 := by
      intro w hw
      have hw_ne : w ≠ v := (Finset.mem_erase.mp (hLK_sub (Finset.mem_union_right _ hw))).1
      rw [hU_ul w (Finset.mem_union_right _ hw), Finset.erase_eq_of_notMem (by simp [hw_ne.symm]),
        Finset.card_singleton]
    have htk2 : ∀ w ∈ Kf, ∀ r ∈ (Rf ∪ Kf).erase w, ((U {s(u, w), s(v, r)}).erase v).card = 1 := by
      intro w hw r hr
      have hw_ne : w ≠ v := (Finset.mem_erase.mp (hLK_sub (Finset.mem_union_right _ hw))).1
      rw [hU_ul_vr w (Finset.mem_union_right _ hw) r (Finset.mem_erase.mp hr).2 (Finset.mem_erase.mp hr).1,
        Finset.erase_eq_of_notMem (by simp [hw_ne.symm]), Finset.card_singleton]
    -- Rewrite all 6 terms
    rw [ht0, hte]
    have hS1_eq : ∑ r ∈ Rf, (if ((U {s(v, r)}).erase v).card = t then lam ^ ({s(v, r)} : Finset (Sym2 V)).card else 0) =
        if (t : ℤ) = (i : ℤ) + k then (j : ℝ) * lam else 0 := by
      rw [Finset.sum_congr rfl (fun r hr => by rw [htr r hr, Finset.card_singleton, pow_one]),
        Finset.sum_const, nsmul_eq_mul, ← hj]
      have hiff : i + k = t ↔ (t : ℤ) = (i : ℤ) + k := by omega
      simp [hiff]
    have hS4_eq : ∑ w ∈ Kf, (if ((U {s(v, w)}).erase v).card = t then lam ^ ({s(v, w)} : Finset (Sym2 V)).card else 0) =
        if (t : ℤ) = (i : ℤ) + k - 1 then (k : ℝ) * lam else 0 := by
      by_cases hk0 : k = 0
      · have hKf_emp : Kf = ∅ := Finset.card_eq_zero.mp (by rw [← hk, hk0])
        simp [hKf_emp, hk0]
      · rw [Finset.sum_congr rfl (fun w hw => by rw [htw w hw, Finset.card_singleton, pow_one]),
          Finset.sum_const, nsmul_eq_mul, ← hk]
        have hiff : i + k - 1 = t ↔ (t : ℤ) = (i : ℤ) + k - 1 := by omega
        simp [hiff]
    have hS3_eq :
        (∑ l ∈ Lf,
          ((if ((U {s(u, l)}).erase v).card = t then lam ^ ({s(u, l)} : Finset (Sym2 V)).card else 0) +
           ∑ r ∈ Rf ∪ Kf, if ((U {s(u, l), s(v, r)}).erase v).card = t then
             lam ^ ({s(u, l), s(v, r)} : Finset (Sym2 V)).card else 0)) +
        (∑ w ∈ Kf,
          ((if ((U {s(u, w)}).erase v).card = t then lam ^ ({s(u, w)} : Finset (Sym2 V)).card else 0) +
           ∑ r ∈ (Rf ∪ Kf).erase w, if ((U {s(u, w), s(v, r)}).erase v).card = t then
             lam ^ ({s(u, w), s(v, r)} : Finset (Sym2 V)).card else 0)) =
        if (t : ℤ) = 1 then W3 else 0 := by
      have hiff : (1 : ℕ) = t ↔ (t : ℤ) = 1 := by omega
      have hA : ∀ l ∈ Lf,
          (if ((U {s(u, l)}).erase v).card = t then lam ^ ({s(u, l)} : Finset (Sym2 V)).card else 0) +
           (∑ r ∈ Rf ∪ Kf, if ((U {s(u, l), s(v, r)}).erase v).card = t then
             lam ^ ({s(u, l), s(v, r)} : Finset (Sym2 V)).card else 0) =
          if (t : ℤ) = 1 then lam ^ ({s(u, l)} : Finset (Sym2 V)).card +
            ∑ r ∈ Rf ∪ Kf, lam ^ ({s(u, l), s(v, r)} : Finset (Sym2 V)).card else 0 := by
        intro l hl
        rw [htl1 l hl, Finset.sum_congr rfl (fun r hr => by rw [htl2 l hl r hr])]
        simp only [hiff]
        split_ifs <;> simp
      have hB : ∀ w ∈ Kf,
          (if ((U {s(u, w)}).erase v).card = t then lam ^ ({s(u, w)} : Finset (Sym2 V)).card else 0) +
           (∑ r ∈ (Rf ∪ Kf).erase w, if ((U {s(u, w), s(v, r)}).erase v).card = t then
             lam ^ ({s(u, w), s(v, r)} : Finset (Sym2 V)).card else 0) =
          if (t : ℤ) = 1 then lam ^ ({s(u, w)} : Finset (Sym2 V)).card +
            ∑ r ∈ (Rf ∪ Kf).erase w, lam ^ ({s(u, w), s(v, r)} : Finset (Sym2 V)).card else 0 := by
        intro w hw
        rw [htk1 w hw, Finset.sum_congr rfl (fun r hr => by rw [htk2 w hw r hr])]
        simp only [hiff]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hA, Finset.sum_congr rfl hB]
      split_ifs
      · exact hW3_sum
      · simp
    rw [hS1_eq, hS4_eq]
    have hrearr :
        (if i + k = t then lam ^ (∅ : Finset (Sym2 V)).card else 0) +
        (if 0 = t then lam ^ ({s(u, v)} : Finset (Sym2 V)).card else 0) +
        (if (t : ℤ) = (i : ℤ) + k then (j : ℝ) * lam else 0) +
        (if (t : ℤ) = (i : ℤ) + k - 1 then (k : ℝ) * lam else 0) +
        (∑ l ∈ Lf,
          ((if ((U {s(u, l)}).erase v).card = t then lam ^ ({s(u, l)} : Finset (Sym2 V)).card else 0) +
           ∑ r ∈ Rf ∪ Kf, if ((U {s(u, l), s(v, r)}).erase v).card = t then
             lam ^ ({s(u, l), s(v, r)} : Finset (Sym2 V)).card else 0)) +
        (∑ w ∈ Kf,
          ((if ((U {s(u, w)}).erase v).card = t then lam ^ ({s(u, w)} : Finset (Sym2 V)).card else 0) +
           ∑ r ∈ (Rf ∪ Kf).erase w, if ((U {s(u, w), s(v, r)}).erase v).card = t then
             lam ^ ({s(u, w), s(v, r)} : Finset (Sym2 V)).card else 0)) =
        (if 0 = t then lam else 0) +
        ((∑ l ∈ Lf,
          ((if ((U {s(u, l)}).erase v).card = t then lam ^ ({s(u, l)} : Finset (Sym2 V)).card else 0) +
           ∑ r ∈ Rf ∪ Kf, if ((U {s(u, l), s(v, r)}).erase v).card = t then
             lam ^ ({s(u, l), s(v, r)} : Finset (Sym2 V)).card else 0)) +
        (∑ w ∈ Kf,
          ((if ((U {s(u, w)}).erase v).card = t then lam ^ ({s(u, w)} : Finset (Sym2 V)).card else 0) +
           ∑ r ∈ (Rf ∪ Kf).erase w, if ((U {s(u, w), s(v, r)}).erase v).card = t then
             lam ^ ({s(u, w), s(v, r)} : Finset (Sym2 V)).card else 0))) +
        ((if i + k = t then (1 : ℝ) else 0) + (if (t : ℤ) = (i : ℤ) + k then (j : ℝ) * lam else 0)) +
        (if (t : ℤ) = (i : ℤ) + k - 1 then (k : ℝ) * lam else 0) := by
      simp only [Finset.card_empty, pow_zero, Finset.card_singleton, pow_one]
      ring
    rw [hrearr, hS3_eq]
    have hiff0 : (0 : ℕ) = t ↔ (t : ℤ) = 0 := by omega
    have hiffik : i + k = t ↔ (t : ℤ) = (i : ℤ) + k := by omega
    simp only [hiff0, hiffik, W3, betaVal]
    split_ifs <;> push_cast <;> ring
  · -- Part 2: `gammaFGraph = gammaFFormula`
    unfold gammaFGraph gammaFFormula
    rw [hSide_card, hZ]
    have hswap :
        (1 / ((d - 1 : ℕ) : ℝ)) *
          ∑ w ∈ sideNeighbors G u v,
            (∑ H ∈ (localMatchings G u v H_ext).filter (fun H => uncovSideCount G (H_ext ∪ H) u w = t),
              lam ^ H.card) / (lam + matchPolyFree i j k lam) =
        (1 / (((d - 1 : ℕ) : ℝ) * (lam + matchPolyFree i j k lam))) *
          ∑ H ∈ localMatchings G u v H_ext,
            lam ^ H.card *
              ∑ w ∈ sideNeighbors G u v,
                if uncovSideCount G (H_ext ∪ H) u w = t then (1 : ℝ) else 0 := by
      simp_rw [Finset.sum_filter, ← Finset.sum_div, Finset.sum_comm (s := sideNeighbors G u v)]
      have h1 : ∀ H ∈ localMatchings G u v H_ext,
          ∑ w ∈ sideNeighbors G u v, (if uncovSideCount G (H_ext ∪ H) u w = t then lam ^ H.card else 0) =
          lam ^ H.card * ∑ w ∈ sideNeighbors G u v,
            if uncovSideCount G (H_ext ∪ H) u w = t then (1 : ℝ) else 0 := by
        intro H _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, one_div, one_div, div_eq_mul_inv, mul_inv]
      ring
    rw [hswap]
    congr 1
    have h_inner : ∀ H : Finset (Sym2 V),
        (∑ w ∈ sideNeighbors G u v, if uncovSideCount G (H_ext ∪ H) u w = t then (1 : ℝ) else 0) =
          (if (t : ℤ) = ((U H).card : ℤ) - 1 then ((sideNeighbors G u v ∩ U H).card : ℝ) else 0) +
          (if (t : ℤ) = ((U H).card : ℤ) then ((sideNeighbors G u v \ U H).card : ℝ) else 0) := by
      intro H
      simp_rw [uncovSideCount_eq_card_erase]
      exact sum_card_erase_eq (sideNeighbors G u v) (U H) t
    simp_rw [h_inner]
    rw [localMatchings_decompose G huv hHext hdisj]
    set S := sideNeighbors G u v
    -- Compute (U H).card`, (S ∩ U H).card`, (S \ U H).card` for each of the 6 families!
    have h0_card : (U ∅).card = i + k + 1 := by
      rw [hU_empty, Finset.card_insert_of_notMem hv_not_LK, hLK_card]
    have h0_inter : (S ∩ U ∅).card = i + k := by
      have : S ∩ U ∅ = Lf ∪ Kf := by
        rw [hU_empty]; ext x
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hxS, rfl | hxLK⟩
          · exact ((Finset.mem_erase.mp hxS).1 rfl).elim
          · exact hxLK
        · intro hxLK; exact ⟨hLK_sub hxLK, Or.inr hxLK⟩
      rw [this, hLK_card]
    have h0_sdiff : (S \ U ∅).card = d - 1 - i - k := by
      have : S \ U ∅ = S \ (S ∩ U ∅) := by ext x; simp
      rw [this, Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_left,
        h0_inter, hSide_card]
      omega
    have he_card : (U {s(u, v)}).card = 1 := by rw [hU_e, Finset.card_singleton]
    have he_inter : (S ∩ U {s(u, v)}).card = 0 := by
      rw [hU_e, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx; simp only [Finset.mem_inter, Finset.mem_singleton] at hx
      exact (Finset.mem_erase.mp hx.1).1 hx.2
    have he_sdiff : (S \ U {s(u, v)}).card = d - 1 := by
      have : S \ U {s(u, v)} = S := by
        rw [hU_e]; ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨fun h => h.1, fun hx => ⟨hx, (Finset.mem_erase.mp hx).1⟩⟩
      rw [this, hSide_card]
    have hr_vals : ∀ r ∈ Rf,
        (U {s(v, r)}).card = i + k ∧
        (S ∩ U {s(v, r)}).card = i + k ∧
        (S \ U {s(v, r)}).card = d - 1 - i - k := by
      intro r hr
      rw [hU_r r hr, hLK_card, Finset.inter_eq_right.mpr hLK_sub,
        Finset.card_sdiff, Finset.inter_eq_left.mpr hLK_sub, hSide_card, hLK_card]
      exact ⟨rfl, rfl, by omega⟩
    have hw_vals : ∀ w ∈ Kf,
        (U {s(v, w)}).card = i + k - 1 ∧
        (S ∩ U {s(v, w)}).card = i + k - 1 ∧
        (S \ U {s(v, w)}).card = d - i - k := by
      intro w hw
      have hwLK : w ∈ Lf ∪ Kf := Finset.mem_union_right _ hw
      have hsub' : (Lf ∪ Kf).erase w ⊆ S := (Finset.erase_subset w _).trans hLK_sub
      have hpos : 1 ≤ i + k := by
        have : 0 < k := by rw [hk]; exact Finset.card_pos.mpr ⟨w, hw⟩
        omega
      rw [hU_vw w hw, Finset.inter_eq_right.mpr hsub', Finset.card_sdiff,
        Finset.inter_eq_left.mpr hsub', Finset.card_erase_of_mem hwLK, hLK_card, hSide_card]
      exact ⟨rfl, rfl, by omega⟩
    have hsing_vals : ∀ x ∈ Lf ∪ Kf,
        ({x} : Finset V).card = 1 ∧ (S ∩ {x}).card = 1 ∧ (S \ {x}).card = d - 2 := by
      intro x hx
      have hxS : x ∈ S := hLK_sub hx
      rw [Finset.card_singleton, Finset.inter_singleton_of_mem hxS, Finset.card_singleton,
        Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hxS, hSide_card]
      exact ⟨rfl, rfl, by omega⟩
    -- Simplify the 6 terms!
    have hT0 : lam ^ (∅ : Finset (Sym2 V)).card *
        ((if (t : ℤ) = ((U ∅).card : ℤ) - 1 then ((S ∩ U ∅).card : ℝ) else 0) +
         (if (t : ℤ) = ((U ∅).card : ℤ) then ((S \ U ∅).card : ℝ) else 0)) =
        (if (t : ℤ) = (i : ℤ) + k then ((i : ℝ) + k) else 0) +
        (if (t : ℤ) = (i : ℤ) + k + 1 then ((d : ℝ) - 1 - i - k) else 0) := by
      rw [Finset.card_empty, pow_zero, one_mul, h0_card, h0_inter, h0_sdiff]
      have h1 : (((i + k + 1 : ℕ) : ℤ) - 1) = (i : ℤ) + k := by omega
      have h2 : ((i + k + 1 : ℕ) : ℤ) = (i : ℤ) + k + 1 := by omega
      have h3 : ((d - 1 - i - k : ℕ) : ℝ) = (d : ℝ) - 1 - i - k := by
        have hsub : d - 1 - i - k = d - (1 + i + k) := by omega
        rw [hsub, Nat.cast_sub (by omega)]; push_cast; ring
      rw [h1, h2, h3]; push_cast; rfl
    have hTe : lam ^ ({s(u, v)} : Finset (Sym2 V)).card *
        ((if (t : ℤ) = ((U {s(u, v)}).card : ℤ) - 1 then ((S ∩ U {s(u, v)}).card : ℝ) else 0) +
         (if (t : ℤ) = ((U {s(u, v)}).card : ℤ) then ((S \ U {s(u, v)}).card : ℝ) else 0)) =
        if (t : ℤ) = 1 then ((d - 1 : ℕ) : ℝ) * lam else 0 := by
      rw [Finset.card_singleton, pow_one, he_card, he_inter, he_sdiff]
      simp only [Nat.cast_zero, ite_self, zero_add, Nat.cast_one]
      split_ifs <;> ring
    have hT1 : ∑ r ∈ Rf, lam ^ ({s(v, r)} : Finset (Sym2 V)).card *
        ((if (t : ℤ) = ((U {s(v, r)}).card : ℤ) - 1 then ((S ∩ U {s(v, r)}).card : ℝ) else 0) +
         (if (t : ℤ) = ((U {s(v, r)}).card : ℤ) then ((S \ U {s(v, r)}).card : ℝ) else 0)) =
        (if (t : ℤ) = (i : ℤ) + k - 1 then ((i : ℝ) + k) * (j : ℝ) * lam else 0) +
        (if (t : ℤ) = (i : ℤ) + k then ((d : ℝ) - 1 - i - k) * (j : ℝ) * lam else 0) := by
      have hterm : ∀ r ∈ Rf,
          lam ^ ({s(v, r)} : Finset (Sym2 V)).card *
            ((if (t : ℤ) = ((U {s(v, r)}).card : ℤ) - 1 then ((S ∩ U {s(v, r)}).card : ℝ) else 0) +
             (if (t : ℤ) = ((U {s(v, r)}).card : ℤ) then ((S \ U {s(v, r)}).card : ℝ) else 0)) =
          lam * ((if (t : ℤ) = (i : ℤ) + k - 1 then ((i : ℝ) + k) else 0) +
            (if (t : ℤ) = (i : ℤ) + k then ((d : ℝ) - 1 - i - k) else 0)) := by
        intro r hr
        obtain ⟨hc, hi', hs⟩ := hr_vals r hr
        rw [Finset.card_singleton, pow_one, hc, hi', hs]
        have h3 : ((d - 1 - i - k : ℕ) : ℝ) = (d : ℝ) - 1 - i - k := by
          have hsub : d - 1 - i - k = d - (1 + i + k) := by omega
          rw [hsub, Nat.cast_sub (by omega)]; push_cast; ring
        rw [h3]; push_cast; rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← hj]
      split_ifs <;> ring
    have hT4 : ∑ w ∈ Kf, lam ^ ({s(v, w)} : Finset (Sym2 V)).card *
        ((if (t : ℤ) = ((U {s(v, w)}).card : ℤ) - 1 then ((S ∩ U {s(v, w)}).card : ℝ) else 0) +
         (if (t : ℤ) = ((U {s(v, w)}).card : ℤ) then ((S \ U {s(v, w)}).card : ℝ) else 0)) =
        (if (t : ℤ) = (i : ℤ) + k - 2 then (((i : ℝ) + k - 1) * (k : ℝ) * lam) else 0) +
        (if (t : ℤ) = (i : ℤ) + k - 1 then (((d : ℝ) - i - k) * (k : ℝ) * lam) else 0) := by
      by_cases hk0 : k = 0
      · have hKf_emp : Kf = ∅ := Finset.card_eq_zero.mp (by rw [← hk, hk0])
        simp [hKf_emp, hk0]
      · have hkpos : 1 ≤ i + k := by omega
        have hterm : ∀ w ∈ Kf,
            lam ^ ({s(v, w)} : Finset (Sym2 V)).card *
              ((if (t : ℤ) = ((U {s(v, w)}).card : ℤ) - 1 then ((S ∩ U {s(v, w)}).card : ℝ) else 0) +
               (if (t : ℤ) = ((U {s(v, w)}).card : ℤ) then ((S \ U {s(v, w)}).card : ℝ) else 0)) =
            lam * ((if (t : ℤ) = (i : ℤ) + k - 2 then ((i : ℝ) + k - 1) else 0) +
              (if (t : ℤ) = (i : ℤ) + k - 1 then ((d : ℝ) - i - k) else 0)) := by
          intro w hw
          obtain ⟨hc, hi', hs⟩ := hw_vals w hw
          rw [Finset.card_singleton, pow_one, hc, hi', hs]
          have h1 : (((i + k - 1 : ℕ) : ℤ) - 1) = (i : ℤ) + k - 2 := by omega
          have h2 : ((i + k - 1 : ℕ) : ℤ) = (i : ℤ) + k - 1 := by omega
          have h3 : ((i + k - 1 : ℕ) : ℝ) = (i : ℝ) + k - 1 := by
            rw [Nat.cast_sub hkpos]; push_cast; ring
          have h4 : ((d - i - k : ℕ) : ℝ) = (d : ℝ) - i - k := by
            have hsub : d - i - k = d - (i + k) := by omega
            rw [hsub, Nat.cast_sub (by omega)]; push_cast; ring
          rw [h1, h2, h3, h4]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← hk]
        split_ifs <;> ring
    -- Event 3 terms: factor out the common factor (if t = 0 then 1 else 0) + (if t = 1 then (d-2) else 0)`!
    let C3 : ℝ := (if (t : ℤ) = 0 then (1 : ℝ) else 0) +
        (if (t : ℤ) = 1 then ((d - 2 : ℕ) : ℝ) else 0)
    have hT3a : ∀ l ∈ Lf,
        (lam ^ ({s(u, l)} : Finset (Sym2 V)).card *
          ((if (t : ℤ) = ((U {s(u, l)}).card : ℤ) - 1 then ((S ∩ U {s(u, l)}).card : ℝ) else 0) +
           (if (t : ℤ) = ((U {s(u, l)}).card : ℤ) then ((S \ U {s(u, l)}).card : ℝ) else 0)) +
         ∑ r ∈ Rf ∪ Kf, lam ^ ({s(u, l), s(v, r)} : Finset (Sym2 V)).card *
          ((if (t : ℤ) = ((U {s(u, l), s(v, r)}).card : ℤ) - 1 then ((S ∩ U {s(u, l), s(v, r)}).card : ℝ) else 0) +
           (if (t : ℤ) = ((U {s(u, l), s(v, r)}).card : ℤ) then ((S \ U {s(u, l), s(v, r)}).card : ℝ) else 0))) =
        (lam ^ ({s(u, l)} : Finset (Sym2 V)).card +
          ∑ r ∈ Rf ∪ Kf, lam ^ ({s(u, l), s(v, r)} : Finset (Sym2 V)).card) * C3 := by
      intro l hl
      obtain ⟨hc, hi', hs⟩ := hsing_vals l (Finset.mem_union_left _ hl)
      rw [hU_ul l (Finset.mem_union_left _ hl), hc, hi', hs]
      have h1 : ∀ r ∈ Rf ∪ Kf,
          lam ^ ({s(u, l), s(v, r)} : Finset (Sym2 V)).card *
            ((if (t : ℤ) = ((U {s(u, l), s(v, r)}).card : ℤ) - 1 then ((S ∩ U {s(u, l), s(v, r)}).card : ℝ) else 0) +
             (if (t : ℤ) = ((U {s(u, l), s(v, r)}).card : ℤ) then ((S \ U {s(u, l), s(v, r)}).card : ℝ) else 0)) =
          lam ^ ({s(u, l), s(v, r)} : Finset (Sym2 V)).card * C3 := by
        intro r hr
        have hrl : r ≠ l := by
          intro hEq; subst hEq
          rcases Finset.mem_union.mp hr with hrR | hrK
          · simp only [Lf, freeLeftVerts, Rf, freeRightVerts, sideNeighbors, Finset.mem_filter,
              Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hl hrR
            exact hl.2.2 hrR.1.2
          · exact Finset.disjoint_left.mp hDisj_LK hl hrK
        rw [hU_ul_vr l (Finset.mem_union_left _ hl) r hr hrl, hc, hi', hs]
        simp [C3]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
      simp only [C3, Nat.cast_one, sub_self]
      ring
    have hT3b : ∀ w ∈ Kf,
        (lam ^ ({s(u, w)} : Finset (Sym2 V)).card *
          ((if (t : ℤ) = ((U {s(u, w)}).card : ℤ) - 1 then ((S ∩ U {s(u, w)}).card : ℝ) else 0) +
           (if (t : ℤ) = ((U {s(u, w)}).card : ℤ) then ((S \ U {s(u, w)}).card : ℝ) else 0)) +
         ∑ r ∈ (Rf ∪ Kf).erase w, lam ^ ({s(u, w), s(v, r)} : Finset (Sym2 V)).card *
          ((if (t : ℤ) = ((U {s(u, w), s(v, r)}).card : ℤ) - 1 then ((S ∩ U {s(u, w), s(v, r)}).card : ℝ) else 0) +
           (if (t : ℤ) = ((U {s(u, w), s(v, r)}).card : ℤ) then ((S \ U {s(u, w), s(v, r)}).card : ℝ) else 0))) =
        (lam ^ ({s(u, w)} : Finset (Sym2 V)).card +
          ∑ r ∈ (Rf ∪ Kf).erase w, lam ^ ({s(u, w), s(v, r)} : Finset (Sym2 V)).card) * C3 := by
      intro w hw
      obtain ⟨hc, hi', hs⟩ := hsing_vals w (Finset.mem_union_right _ hw)
      rw [hU_ul w (Finset.mem_union_right _ hw), hc, hi', hs]
      have h1 : ∀ r ∈ (Rf ∪ Kf).erase w,
          lam ^ ({s(u, w), s(v, r)} : Finset (Sym2 V)).card *
            ((if (t : ℤ) = ((U {s(u, w), s(v, r)}).card : ℤ) - 1 then ((S ∩ U {s(u, w), s(v, r)}).card : ℝ) else 0) +
             (if (t : ℤ) = ((U {s(u, w), s(v, r)}).card : ℤ) then ((S \ U {s(u, w), s(v, r)}).card : ℝ) else 0)) =
          lam ^ ({s(u, w), s(v, r)} : Finset (Sym2 V)).card * C3 := by
        intro r hr
        rw [hU_ul_vr w (Finset.mem_union_right _ hw) r (Finset.mem_erase.mp hr).2 (Finset.mem_erase.mp hr).1,
          hc, hi', hs]
        simp [C3]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
      simp only [C3, Nat.cast_one, sub_self]
      ring
    rw [hT0, hTe, hT1, hT4, Finset.sum_congr rfl hT3a, Finset.sum_congr rfl hT3b,
      ← Finset.sum_mul, ← Finset.sum_mul]
    have hT3_comb :
        (∑ l ∈ Lf, (lam ^ ({s(u, l)} : Finset (Sym2 V)).card +
          ∑ r ∈ Rf ∪ Kf, lam ^ ({s(u, l), s(v, r)} : Finset (Sym2 V)).card)) * C3 +
        (∑ w ∈ Kf, (lam ^ ({s(u, w)} : Finset (Sym2 V)).card +
          ∑ r ∈ (Rf ∪ Kf).erase w, lam ^ ({s(u, w), s(v, r)} : Finset (Sym2 V)).card)) * C3 =
        W3 * C3 := by
      rw [← add_mul, hW3_sum]
    rw [add_assoc _ _ ((∑ w ∈ Kf, _) * C3), hT3_comb]
    simp only [C3, W3]
    split_ifs <;> ring

/-! ### Independent set definitions and Theorem 1 (`claim_1`) -/

/-- A finset `I` of vertices is independent in `G` if no two vertices in `I` are adjacent. -/
def IsIndep {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : Finset V) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v

instance instDecidableIsIndep {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : Finset V) : Decidable (IsIndep G I) := by
  unfold IsIndep
  infer_instance

/-- The finset of all independent sets of `G`. -/
def indepSets {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset V) :=
  Finset.univ.filter (IsIndep G)

/-- Number of independent sets of size `k` in `G`. -/
def indepCount {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  ((indepSets G).filter (fun I => I.card = k)).card

/-- Independence polynomial `P_G(lam) = ∑_{I ∈ I(G)} lam ^ |I|`. -/
noncomputable def indepPoly {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) : ℝ :=
  ∑ I ∈ indepSets G, lam ^ I.card

/-- Hard-core occupancy fraction `alpha_G(lam) = (1/|V|) * (∑ |I| lam^|I|) / P_G(lam)`. -/
noncomputable def occFrac {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) : ℝ :=
  (1 / (Fintype.card V : ℝ)) *
    (∑ I ∈ indepSets G, (I.card : ℝ) * lam ^ I.card) / indepPoly G lam

/-- Independent sets of `G` contained in a vertex subset `S`. -/
def indepSetsOn {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Finset (Finset V) :=
  S.powerset.filter (IsIndep G)

/-- Independence polynomial of the induced subgraph on `S`. -/
noncomputable def indepPolyOn {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (lam : ℝ) : ℝ :=
  ∑ T ∈ indepSetsOn G S, lam ^ T.card

/-- Weighted size sum `lam * P'_S(lam)` on the induced subgraph on `S`. -/
noncomputable def lamIndepPolyDerivOn {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (lam : ℝ) : ℝ :=
  ∑ T ∈ indepSetsOn G S, (T.card : ℝ) * lam ^ T.card

/-- Free neighborhood of vertex `v` given independent set `I`. -/
def freeNbhd {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (I : Finset V) : Finset V :=
  (G.neighborFinset v).filter (fun u => ∀ w ∈ I \ G.neighborFinset v, ¬ G.Adj u w)

private lemma indepPoly_pos {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam : ℝ} (hlam : 0 ≤ lam) :
    0 < indepPoly G lam := by
  unfold indepPoly
  have h0 : (∅ : Finset V) ∈ indepSets G := by simp [indepSets, IsIndep]
  have hnn : ∀ I ∈ indepSets G, 0 ≤ lam ^ I.card := fun _ _ => pow_nonneg hlam _
  calc (0 : ℝ) < lam ^ (∅ : Finset V).card := by simp
    _ ≤ ∑ I ∈ indepSets G, lam ^ I.card := Finset.single_le_sum hnn h0

private lemma indepPolyOn_pos {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 < indepPolyOn G S lam := by
  unfold indepPolyOn
  have h0 : (∅ : Finset V) ∈ indepSetsOn G S := by simp [indepSetsOn, IsIndep]
  have hnn : ∀ T ∈ indepSetsOn G S, 0 ≤ lam ^ T.card := fun _ _ => pow_nonneg hlam _
  calc (0 : ℝ) < lam ^ (∅ : Finset V).card := by simp
    _ ≤ ∑ T ∈ indepSetsOn G S, lam ^ T.card := Finset.single_le_sum hnn h0

private lemma sum_powerset_card_pow {α : Type} [DecidableEq α] (S : Finset α) (lam : ℝ) :
    ∑ T ∈ S.powerset, lam ^ T.card = (1 + lam) ^ S.card := by
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have h1 : ∑ T ∈ s.powerset, lam ^ (insert a T).card =
            lam * ∑ T ∈ s.powerset, lam ^ T.card := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T hT => ?_
          have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
          rw [Finset.card_insert_of_notMem haT, pow_succ]
          ring
        rw [h1, ih, Finset.card_insert_of_notMem ha, pow_succ]
        ring
      · intro T1 hT1 T2 hT2 hEq
        have ha1 : a ∉ T1 := fun h => ha (Finset.mem_powerset.mp hT1 h)
        have ha2 : a ∉ T2 := fun h => ha (Finset.mem_powerset.mp hT2 h)
        have := congrArg (fun X => X.erase a) hEq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
    · rw [Finset.disjoint_left]
      intro T hT hImg
      obtain ⟨T', _, rfl⟩ := Finset.mem_image.mp hImg
      exact ha (Finset.mem_powerset.mp hT (Finset.mem_insert_self a T'))

private lemma sum_powerset_weighted_pow {α : Type} [DecidableEq α] (S : Finset α) (lam : ℝ) :
    ∑ T ∈ S.powerset, (T.card : ℝ) * lam ^ T.card =
      (S.card : ℝ) * lam * (1 + lam) ^ (S.card - 1) := by
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have h1 : ∑ T ∈ s.powerset, ((insert a T).card : ℝ) * lam ^ (insert a T).card =
            lam * (∑ T ∈ s.powerset, (T.card : ℝ) * lam ^ T.card) +
            lam * (∑ T ∈ s.powerset, lam ^ T.card) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun T hT => ?_
          have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
          rw [Finset.card_insert_of_notMem haT, pow_succ]
          push_cast; ring
        rw [h1, ih, sum_powerset_card_pow, Finset.card_insert_of_notMem ha, Nat.add_sub_cancel]
        cases hs : s.card with
        | zero => simp
        | succ k =>
          have hsub : k + 1 - 1 = k := by omega
          rw [hsub, pow_succ]
          push_cast; ring
      · intro T1 hT1 T2 hT2 hEq
        have ha1 : a ∉ T1 := fun h => ha (Finset.mem_powerset.mp hT1 h)
        have ha2 : a ∉ T2 := fun h => ha (Finset.mem_powerset.mp hT2 h)
        have := congrArg (fun X => X.erase a) hEq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
    · rw [Finset.disjoint_left]
      intro T hT hImg
      obtain ⟨T', _, rfl⟩ := Finset.mem_image.mp hImg
      exact ha (Finset.mem_powerset.mp hT (Finset.mem_insert_self a T'))

instance instDecidableRelCompleteBipartite (A B : Type) :
    DecidableRel (completeBipartiteGraph A B).Adj := fun x y => by
  change Decidable ((x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft))
  infer_instance

private lemma completeBipartite_adj_iff {A B : Type} (x y : A ⊕ B) :
    (completeBipartiteGraph A B).Adj x y ↔ (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft) :=
  Iff.rfl

private lemma indepSets_Kdd_decompose (d : ℕ) (f : Finset (Fin d ⊕ Fin d) → ℝ) :
    ∑ I ∈ indepSets (completeBipartiteGraph (Fin d) (Fin d)), f I =
      (∑ A ∈ (Finset.univ : Finset (Fin d)).powerset, f (A.map ⟨Sum.inl, Sum.inl_injective⟩)) +
      (∑ B ∈ (Finset.univ : Finset (Fin d)).powerset, f (B.map ⟨Sum.inr, Sum.inr_injective⟩)) -
      f ∅ := by
  let SL := (Finset.univ : Finset (Fin d)).powerset.image
    (fun A => A.map ⟨@Sum.inl (Fin d) (Fin d), Sum.inl_injective⟩)
  let SR := (Finset.univ : Finset (Fin d)).powerset.image
    (fun B => B.map ⟨@Sum.inr (Fin d) (Fin d), Sum.inr_injective⟩)
  have hU : indepSets (completeBipartiteGraph (Fin d) (Fin d)) = SL ∪ SR := by
    ext I
    simp only [indepSets, Finset.mem_filter, Finset.mem_univ, true_and, IsIndep,
      completeBipartite_adj_iff, Finset.mem_union, SL, SR, Finset.mem_image,
      Finset.mem_powerset]
    constructor
    · intro hI
      by_cases hexL : ∃ a : Fin d, Sum.inl a ∈ I
      · left
        refine ⟨Finset.univ.filter (fun a => Sum.inl a ∈ I), Finset.subset_univ _, ?_⟩
        ext x
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        cases x with
        | inl a =>
          constructor
          · rintro ⟨a', ha', hEq⟩; exact Sum.inl.inj hEq ▸ ha'
          · intro ha; exact ⟨a, ha, rfl⟩
        | inr b =>
          simp only [reduceCtorEq, and_false, exists_false, false_iff]
          intro hb
          obtain ⟨a, ha⟩ := hexL
          exact hI (Sum.inl a) ha (Sum.inr b) hb (Or.inl ⟨rfl, rfl⟩)
      · right
        refine ⟨Finset.univ.filter (fun b => Sum.inr b ∈ I), Finset.subset_univ _, ?_⟩
        ext x
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        cases x with
        | inl a =>
          simp only [reduceCtorEq, and_false, exists_false, false_iff]
          intro ha; exact hexL ⟨a, ha⟩
        | inr b =>
          constructor
          · rintro ⟨b', hb', hEq⟩; exact Sum.inr.inj hEq ▸ hb'
          · intro hb; exact ⟨b, hb, rfl⟩
    · rintro (⟨A, _, rfl⟩ | ⟨B, _, rfl⟩) u hu v hv hadj
      · simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hu hv
        obtain ⟨a1, _, rfl⟩ := hu
        obtain ⟨a2, _, rfl⟩ := hv
        simp at hadj
      · simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hu hv
        obtain ⟨b1, _, rfl⟩ := hu
        obtain ⟨b2, _, rfl⟩ := hv
        simp at hadj
  have hI : SL ∩ SR = {∅} := by
    ext I
    simp only [Finset.mem_inter, SL, SR, Finset.mem_image, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨A, _, rfl⟩, ⟨B, _, hEq⟩⟩
      ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hx
      have hx' : x ∈ B.map ⟨Sum.inr, Sum.inr_injective⟩ := hEq ▸ hx
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx hx'
      obtain ⟨a, _, rfl⟩ := hx
      obtain ⟨b, _, hb⟩ := hx'
      cases hb
    · rintro rfl
      exact ⟨⟨∅, Finset.empty_subset _, by simp⟩, ⟨∅, Finset.empty_subset _, by simp⟩⟩
  have hUI := Finset.sum_union_inter (s₁ := SL) (s₂ := SR) (f := f)
  rw [← hU, hI, Finset.sum_singleton] at hUI
  have hSL : ∑ I ∈ SL, f I = ∑ A ∈ (Finset.univ : Finset (Fin d)).powerset,
      f (A.map ⟨Sum.inl, Sum.inl_injective⟩) := by
    apply Finset.sum_image
    intro A1 _ A2 _ hEq
    exact Finset.map_injective _ hEq
  have hSR : ∑ I ∈ SR, f I = ∑ B ∈ (Finset.univ : Finset (Fin d)).powerset,
      f (B.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    apply Finset.sum_image
    intro B1 _ B2 _ hEq
    exact Finset.map_injective _ hEq
  rw [hSL, hSR] at hUI
  linarith

private lemma indepPoly_Kdd (d : ℕ) (lam : ℝ) :
    indepPoly (completeBipartiteGraph (Fin d) (Fin d)) lam = 2 * (1 + lam) ^ d - 1 := by
  unfold indepPoly
  rw [indepSets_Kdd_decompose]
  simp only [Finset.card_map, Finset.card_empty, pow_zero, sum_powerset_card_pow, Finset.card_univ,
    Fintype.card_fin]
  ring

private lemma occFrac_Kdd (d : ℕ) (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam) :
    occFrac (completeBipartiteGraph (Fin d) (Fin d)) lam =
      lam * (1 + lam) ^ (d - 1) / (2 * (1 + lam) ^ d - 1) := by
  unfold occFrac
  rw [indepPoly_Kdd, indepSets_Kdd_decompose]
  simp only [Finset.card_map, Finset.card_empty, Nat.cast_zero, zero_mul, sub_zero,
    sum_powerset_weighted_pow, Finset.card_univ, Fintype.card_fin, Fintype.card_sum]
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  have hden : 2 * (1 + lam) ^ d - 1 ≠ 0 := by
    have h1 : (1 : ℝ) < (1 + lam) ^ d := one_lt_pow₀ (by linarith) (by omega)
    linarith
  field_simp [hd_ne, hden]
  push_cast; ring

/-- Double counting on independent sets of a subgraph `S` of size `≤ d`:
    (m + 1) * r_{m+1} ≤ (d - m) * r_m`. -/
private lemma indepSetsOn_card_ratio
    {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {d : ℕ} (hSd : S.card ≤ d) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * (((indepSetsOn G S).filter (fun T => T.card = m + 1)).card : ℝ) ≤
      ((d - m : ℕ) : ℝ) * (((indepSetsOn G S).filter (fun T => T.card = m)).card : ℝ) := by
  set A := (indepSetsOn G S).filter (fun T => T.card = m + 1)
  set B := (indepSetsOn G S).filter (fun T => T.card = m)
  have hcard1 : (A.sigma (fun T => T)).card = (m + 1) * A.card := by
    rw [Finset.card_sigma]
    have h1 : ∀ T ∈ A, T.card = m + 1 := fun T hT => (Finset.mem_filter.mp hT).2
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard2 : (B.sigma (fun T' => S \ T')).card ≤ (d - m) * B.card := by
    rw [Finset.card_sigma]
    calc ∑ T' ∈ B, (S \ T').card
        ≤ ∑ _T' ∈ B, (d - m) := by
          refine Finset.sum_le_sum fun T' hT' => ?_
          have hT'_in := Finset.mem_filter.mp hT'
          have hT'_sub : T' ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT'_in.1).1
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT'_sub, hT'_in.2]
          omega
      _ = (d - m) * B.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hinj : (A.sigma (fun T => T)).card ≤ (B.sigma (fun T' => S \ T')).card := by
    refine Finset.card_le_card_of_injOn
      (f := fun p : Σ _ : Finset V, V => (⟨p.1.erase p.2, p.2⟩ : Σ _ : Finset V, V)) ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_sigma] at hp ⊢
      obtain ⟨hA, hxT⟩ := hp
      have hA' := Finset.mem_filter.mp hA
      have hInd := Finset.mem_filter.mp hA'.1
      have hsub : p.1 ⊆ S := Finset.mem_powerset.mp hInd.1
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩, ?_⟩, ?_⟩
      · exact (Finset.erase_subset p.2 p.1).trans hsub
      · intro u hu v hv
        exact hInd.2 u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
      · rw [Finset.card_erase_of_mem hxT, hA'.2]; omega
      · exact Finset.mem_sdiff.mpr ⟨hsub hxT, Finset.notMem_erase p.2 p.1⟩
    · intro p hp q hq hEq
      simp only [Finset.mem_coe, Finset.mem_sigma] at hp hq
      cases p with | mk T1 x1 =>
      cases q with | mk T2 x2 =>
      simp only [Sigma.mk.injEq, heq_eq_eq] at hEq
      obtain ⟨hEr, rfl⟩ := hEq
      have hT : T1 = T2 := calc
        T1 = insert x1 (T1.erase x1) := (Finset.insert_erase hp.2).symm
        _ = insert x1 (T2.erase x1) := by rw [hEr]
        _ = T2 := Finset.insert_erase hq.2
      subst hT; rfl
  have hnat : (m + 1) * A.card ≤ (d - m) * B.card := by omega
  exact_mod_cast hnat

private lemma indepSetsOn_ratio_mono
    {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {d : ℕ} (hSd : S.card ≤ d) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ d) :
    (d.choose i : ℝ) * (((indepSetsOn G S).filter (fun T => T.card = j)).card : ℝ) ≤
      (d.choose j : ℝ) * (((indepSetsOn G S).filter (fun T => T.card = i)).card : ℝ) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases heq : i = j + 1
    · subst heq; exact le_rfl
    · have hij' : i ≤ j := by omega
      have hih := ih hij' (by omega)
      have hstep := indepSetsOn_card_ratio G hSd j
      have hch : (d.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
          ((d - j : ℕ) : ℝ) * (d.choose j : ℝ) := by
        have hnat : d.choose (j + 1) * (j + 1) = (d - j) * d.choose j := by
          have := Nat.choose_succ_right_eq d j; linarith
        exact_mod_cast hnat
      have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      have hci_nn : (0 : ℝ) ≤ (d.choose i : ℝ) := by positivity
      have hdmj_nn : (0 : ℝ) ≤ ((d - j : ℕ) : ℝ) := by positivity
      have h1 : ((j + 1 : ℕ) : ℝ) *
          ((d.choose i : ℝ) * (((indepSetsOn G S).filter (fun T => T.card = j + 1)).card : ℝ)) ≤
          ((d - j : ℕ) : ℝ) *
          ((d.choose i : ℝ) * (((indepSetsOn G S).filter (fun T => T.card = j)).card : ℝ)) := by
        nlinarith [mul_le_mul_of_nonneg_left hstep hci_nn]
      have h2 : ((d - j : ℕ) : ℝ) *
          ((d.choose i : ℝ) * (((indepSetsOn G S).filter (fun T => T.card = j)).card : ℝ)) ≤
          ((d - j : ℕ) : ℝ) *
          ((d.choose j : ℝ) * (((indepSetsOn G S).filter (fun T => T.card = i)).card : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hih hdmj_nn
      have h3 : ((d - j : ℕ) : ℝ) *
          ((d.choose j : ℝ) * (((indepSetsOn G S).filter (fun T => T.card = i)).card : ℝ)) =
          ((j + 1 : ℕ) : ℝ) *
          ((d.choose (j + 1) : ℝ) * (((indepSetsOn G S).filter (fun T => T.card = i)).card : ℝ)) := by
        linear_combination -(((indepSetsOn G S).filter (fun T => T.card = i)).card : ℝ) * hch
      nlinarith

/-- Key inequality Eq. (5) for any induced subgraph `S` of size `≤ d` (`d ≥ 1`, `lam > 0`),
    together with the exact equality characterization. -/
private lemma indepPolyOn_ineq
    {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {d : ℕ} (hd : 1 ≤ d) (hSd : S.card ≤ d) {lam : ℝ} (hlam : 0 < lam) :
    ((1 + lam) ^ d - 1) * lamIndepPolyDerivOn G S lam ≤
      ((d : ℝ) * lam * (1 + lam) ^ (d - 1)) * (indepPolyOn G S lam - 1) ∧
    (((1 + lam) ^ d - 1) * lamIndepPolyDerivOn G S lam =
        ((d : ℝ) * lam * (1 + lam) ^ (d - 1)) * (indepPolyOn G S lam - 1) ↔
      S = ∅ ∨ (S.card = d ∧ IsIndep G S)) := by
  let r : ℕ → ℝ := fun m => (((indepSetsOn G S).filter (fun T => T.card = m)).card : ℝ)
  let t : ℕ → ℝ := fun m => (d.choose m : ℝ)
  have hr_card_le : ∀ T ∈ indepSetsOn G S, T.card ≤ d := by
    intro T hT
    exact (Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)).trans hSd
  have hP_sub : indepPolyOn G S lam - 1 = ∑ m ∈ Finset.Icc 1 d, r m * lam ^ m := by
    unfold indepPolyOn
    have hpart : ∑ T ∈ indepSetsOn G S, lam ^ T.card =
        ∑ m ∈ Finset.range (d + 1), ∑ T ∈ (indepSetsOn G S).filter (fun T => T.card = m), lam ^ T.card := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (d + 1))]
      intro T hT
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hr_card_le T hT))
    rw [hpart, Finset.sum_range_succ']
    have h0 : (indepSetsOn G S).filter (fun T => T.card = 0) = {∅} := by
      ext T
      simp only [indepSetsOn, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton, Finset.card_eq_zero]
      constructor
      · intro h; exact h.2
      · rintro rfl; exact ⟨⟨Finset.empty_subset _, fun _ hu => by simp at hu⟩, rfl⟩
    rw [h0, Finset.sum_singleton, Finset.card_empty, pow_zero, add_sub_cancel_right]
    have hIcc : (Finset.range d).image (· + 1) = Finset.Icc 1 d := by
      ext m; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
      exact ⟨fun ⟨a, ha, h⟩ => by omega, fun ⟨h1, h2⟩ => ⟨m - 1, by omega, by omega⟩⟩
    rw [← hIcc, Finset.sum_image (fun _ _ _ _ h => by omega)]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h1 : ∀ T ∈ (indepSetsOn G S).filter (fun T => T.card = m + 1),
        lam ^ T.card = lam ^ (m + 1) := fun T hT => by rw [(Finset.mem_filter.mp hT).2]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  have hQ_eq : lamIndepPolyDerivOn G S lam = ∑ m ∈ Finset.Icc 1 d, (m : ℝ) * r m * lam ^ m := by
    unfold lamIndepPolyDerivOn
    have hpart : ∑ T ∈ indepSetsOn G S, (T.card : ℝ) * lam ^ T.card =
        ∑ m ∈ Finset.range (d + 1),
          ∑ T ∈ (indepSetsOn G S).filter (fun T => T.card = m), (T.card : ℝ) * lam ^ T.card := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (d + 1))]
      intro T hT
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hr_card_le T hT))
    rw [hpart, Finset.sum_range_succ']
    have h0 : ∑ T ∈ (indepSetsOn G S).filter (fun T => T.card = 0), (T.card : ℝ) * lam ^ T.card = 0 :=
      Finset.sum_eq_zero fun T hT => by simp [(Finset.mem_filter.mp hT).2]
    rw [h0, add_zero]
    have hIcc : (Finset.range d).image (· + 1) = Finset.Icc 1 d := by
      ext m; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
      exact ⟨fun ⟨a, ha, h⟩ => by omega, fun ⟨h1, h2⟩ => ⟨m - 1, by omega, by omega⟩⟩
    rw [← hIcc, Finset.sum_image (fun _ _ _ _ h => by omega)]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h1 : ∀ T ∈ (indepSetsOn G S).filter (fun T => T.card = m + 1),
        (T.card : ℝ) * lam ^ T.card = ((m + 1 : ℕ) : ℝ) * lam ^ (m + 1) :=
      fun T hT => by rw [(Finset.mem_filter.mp hT).2]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    ring
  have hT_sub : (1 + lam) ^ d - 1 = ∑ m ∈ Finset.Icc 1 d, t m * lam ^ m := by
    have hb : (1 + lam) ^ d = ∑ m ∈ Finset.range (d + 1), t m * lam ^ m := by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [t]; ring
    rw [hb, Finset.sum_range_succ']
    simp only [t, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, add_sub_cancel_right]
    have hIcc : (Finset.range d).image (· + 1) = Finset.Icc 1 d := by
      ext m; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
      exact ⟨fun ⟨a, ha, h⟩ => by omega, fun ⟨h1, h2⟩ => ⟨m - 1, by omega, by omega⟩⟩
    rw [← hIcc, Finset.sum_image (fun _ _ _ _ h => by omega)]
  have hDT_eq : (d : ℝ) * lam * (1 + lam) ^ (d - 1) = ∑ m ∈ Finset.Icc 1 d, (m : ℝ) * t m * lam ^ m := by
    have hb : (1 + lam) ^ (d - 1) = ∑ m ∈ Finset.range d, ((d - 1).choose m : ℝ) * lam ^ m := by
      have hdm : d - 1 + 1 = d := by omega
      rw [add_comm, add_pow, hdm]
      refine Finset.sum_congr rfl fun m _ => by simp; ring
    rw [hb, Finset.mul_sum]
    have hIcc : (Finset.range d).image (· + 1) = Finset.Icc 1 d := by
      ext m; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
      exact ⟨fun ⟨a, ha, h⟩ => by omega, fun ⟨h1, h2⟩ => ⟨m - 1, by omega, by omega⟩⟩
    rw [← hIcc, Finset.sum_image (fun _ _ _ _ h => by omega)]
    refine Finset.sum_congr rfl fun m _ => ?_
    have habs : (d.choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) =
        (d : ℝ) * ((d - 1).choose m : ℝ) := by
      have h1 : d = (d - 1) + 1 := by omega
      have hnat := nat_choose_abs (d - 1) m
      rw [← h1] at hnat
      exact_mod_cast hnat
    simp only [t, pow_succ]
    linear_combination -lam ^ m * lam * habs
  -- Symmetrized double sum identity:
  have hdiff :
      ((d : ℝ) * lam * (1 + lam) ^ (d - 1)) * (indepPolyOn G S lam - 1) -
      ((1 + lam) ^ d - 1) * lamIndepPolyDerivOn G S lam =
      (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 1 d, ∑ j ∈ Finset.Icc 1 d,
        (((j : ℝ) - (i : ℝ)) * (t j * r i - t i * r j)) * lam ^ (i + j) := by
    rw [hP_sub, hQ_eq, hT_sub, hDT_eq]
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
    have hswap :
        ∑ i ∈ Finset.Icc 1 d, ∑ j ∈ Finset.Icc 1 d,
          (((j : ℝ) - (i : ℝ)) * (t j * r i - t i * r j)) * lam ^ (i + j) =
        2 * ((∑ j ∈ Finset.Icc 1 d, ∑ i ∈ Finset.Icc 1 d, ((j : ℝ) * t j * lam ^ j) * (r i * lam ^ i)) -
          (∑ j ∈ Finset.Icc 1 d, ∑ i ∈ Finset.Icc 1 d, (t j * lam ^ j) * ((i : ℝ) * r i * lam ^ i))) := by
      have h1 : ∑ i ∈ Finset.Icc 1 d, ∑ j ∈ Finset.Icc 1 d,
            (((j : ℝ) - (i : ℝ)) * (t j * r i - t i * r j)) * lam ^ (i + j) =
          (∑ i ∈ Finset.Icc 1 d, ∑ j ∈ Finset.Icc 1 d, ((j : ℝ) - (i : ℝ)) * t j * r i * lam ^ (i + j)) +
          (∑ i ∈ Finset.Icc 1 d, ∑ j ∈ Finset.Icc 1 d, ((i : ℝ) - (j : ℝ)) * t i * r j * lam ^ (i + j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have h2 : (∑ i ∈ Finset.Icc 1 d, ∑ j ∈ Finset.Icc 1 d, ((i : ℝ) - (j : ℝ)) * t i * r j * lam ^ (i + j)) =
          (∑ i ∈ Finset.Icc 1 d, ∑ j ∈ Finset.Icc 1 d, ((j : ℝ) - (i : ℝ)) * t j * r i * lam ^ (i + j)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [add_comm j i]
      rw [h1, h2, ← two_mul]
      congr 1
      rw [Finset.sum_comm (s := Finset.Icc 1 d)]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_add]; ring
    rw [hswap]; ring
  have hterm_nn : ∀ i ∈ Finset.Icc 1 d, ∀ j ∈ Finset.Icc 1 d,
      0 ≤ (((j : ℝ) - (i : ℝ)) * (t j * r i - t i * r j)) * lam ^ (i + j) := by
    intro i hi j hj
    simp only [Finset.mem_Icc] at hi hj
    have hpow : 0 ≤ lam ^ (i + j) := by positivity
    rcases le_total i j with hij | hji
    · have h1 : (0 : ℝ) ≤ (j : ℝ) - (i : ℝ) := by
        have : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
        linarith
      have h2 : 0 ≤ t j * r i - t i * r j := by
        have := indepSetsOn_ratio_mono G hSd hi.1 hij hj.2
        linarith
      exact mul_nonneg (mul_nonneg h1 h2) hpow
    · have h1 : (j : ℝ) - (i : ℝ) ≤ 0 := by
        have : (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast hji
        linarith
      have h2 : t j * r i - t i * r j ≤ 0 := by
        have := indepSetsOn_ratio_mono G hSd hj.1 hji hi.2
        linarith
      exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos h1 h2) hpow
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 d, ∑ j ∈ Finset.Icc 1 d,
      (((j : ℝ) - (i : ℝ)) * (t j * r i - t i * r j)) * lam ^ (i + j) :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => hterm_nn i hi j hj
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have hsum0 : ∑ i ∈ Finset.Icc 1 d, ∑ j ∈ Finset.Icc 1 d,
        (((j : ℝ) - (i : ℝ)) * (t j * r i - t i * r j)) * lam ^ (i + j) = 0 := by
      linarith
    by_cases hSemp : S = ∅
    · exact Or.inl hSemp
    · right
      have hSpos : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSemp)
      by_cases hd1 : d = 1
      · have hSc1 : S.card = 1 := by omega
        refine ⟨by omega, ?_⟩
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hSc1
        intro u hu v hv
        rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
        exact G.irrefl
      · have hd2 : 2 ≤ d := by omega
        -- Look at term (i = 1, j = 2) which must be 0!
        have h1mem : 1 ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨le_rfl, hd⟩
        have h2mem : 2 ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨by omega, hd2⟩
        have hinner0 : ∑ j ∈ Finset.Icc 1 d,
            (((j : ℝ) - (1 : ℝ)) * (t j * r 1 - t 1 * r j)) * lam ^ (1 + j) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun i hi =>
            Finset.sum_nonneg fun j hj => hterm_nn i hi j hj)).mp hsum0 1 h1mem
        have h12_0 : (((2 : ℝ) - (1 : ℝ)) * (t 2 * r 1 - t 1 * r 2)) * lam ^ (1 + 2) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => hterm_nn 1 h1mem j hj)).mp hinner0 2 h2mem
        have hlam3 : lam ^ (1 + 2) ≠ 0 := by positivity
        have ht12 : t 2 * r 1 = t 1 * r 2 := by
          have := (mul_eq_zero.mp h12_0).resolve_right hlam3
          linarith
        have hr1 : r 1 = (S.card : ℝ) := by
          have hcard1 : ((indepSetsOn G S).filter (fun T => T.card = 1)).card = S.card := by
            have hEq : (indepSetsOn G S).filter (fun T => T.card = 1) = S.image (fun x => ({x} : Finset V)) := by
              ext T
              simp only [indepSetsOn, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
              constructor
              · rintro ⟨⟨hTS, _⟩, hTc⟩
                obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hTc
                exact ⟨x, hTS (Finset.mem_singleton_self x), rfl⟩
              · rintro ⟨x, hxS, rfl⟩
                refine ⟨⟨Finset.singleton_subset_iff.mpr hxS, ?_⟩, Finset.card_singleton x⟩
                intro u hu v hv
                rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
                exact G.irrefl
            rw [hEq, Finset.card_image_of_injective _ Finset.singleton_injective]
          dsimp only [r]
          exact_mod_cast hcard1
        have hsub2 : (indepSetsOn G S).filter (fun T => T.card = 2) ⊆ S.powersetCard 2 := by
          intro T hT
          simp only [indepSetsOn, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard] at hT ⊢
          exact ⟨hT.1.1, hT.2⟩
        have hr2_le : ((indepSetsOn G S).filter (fun T => T.card = 2)).card ≤ S.card.choose 2 := by
          rw [← Finset.card_powersetCard]
          exact Finset.card_le_card hsub2
        have ht1 : t 1 = (d : ℝ) := by simp [t]
        have ht2 : 2 * t 2 = (d : ℝ) * ((d : ℝ) - 1) := by
          have hnat : 2 * d.choose 2 = d * (d - 1) := by
            have := Nat.choose_two_right d
            have h2 : 2 ∣ d * (d - 1) := Nat.even_mul_pred_self d |>.two_dvd
            omega
          have hreal : 2 * (d.choose 2 : ℝ) = (d : ℝ) * ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
          rw [Nat.cast_sub hd] at hreal; push_cast at hreal; exact hreal
        have hSc_ch2 : 2 * (S.card.choose 2 : ℝ) = (S.card : ℝ) * ((S.card : ℝ) - 1) := by
          have hnat : 2 * S.card.choose 2 = S.card * (S.card - 1) := by
            have := Nat.choose_two_right S.card
            have h2 : 2 ∣ S.card * (S.card - 1) := Nat.even_mul_pred_self S.card |>.two_dvd
            omega
          have hreal : 2 * (S.card.choose 2 : ℝ) = (S.card : ℝ) * ((S.card - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
          rw [Nat.cast_sub hSpos] at hreal; push_cast at hreal; exact hreal
        have hr2_le_real : r 2 ≤ (S.card.choose 2 : ℝ) := by
          dsimp only [r]; exact_mod_cast hr2_le
        have hSc_pos : (0 : ℝ) < (S.card : ℝ) := by positivity
        have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
        have h1_key : (d : ℝ) * ((d : ℝ) - 1) * (S.card : ℝ) = 2 * (d : ℝ) * r 2 := by
          rw [← ht2, ← hr1, ← ht1]
          linarith [ht12]
        have hScd_eq : S.card = d := by
          have h2 : 2 * (d : ℝ) * r 2 ≤ (d : ℝ) * ((S.card : ℝ) * ((S.card : ℝ) - 1)) := by
            rw [← hSc_ch2]
            have hmul := mul_le_mul_of_nonneg_left hr2_le_real (show (0 : ℝ) ≤ 2 * (d : ℝ) by positivity)
            linarith
          have h3 : (d : ℝ) * (S.card : ℝ) * ((d : ℝ) - (S.card : ℝ)) ≤ 0 := by linarith
          have hprod : (0 : ℝ) < (d : ℝ) * (S.card : ℝ) := mul_pos hd_pos hSc_pos
          have h4 : (d : ℝ) ≤ (S.card : ℝ) := by nlinarith
          have h5 : d ≤ S.card := by exact_mod_cast h4
          omega
        refine ⟨hScd_eq, ?_⟩
        have hr2_eq : ((indepSetsOn G S).filter (fun T => T.card = 2)).card = (S.powersetCard 2).card := by
          rw [Finset.card_powersetCard]
          have hSc_d : (S.card : ℝ) = (d : ℝ) := by exact_mod_cast hScd_eq
          have h2 : r 2 = (S.card.choose 2 : ℝ) := by
            have h3 : 2 * (d : ℝ) * r 2 = 2 * (d : ℝ) * (S.card.choose 2 : ℝ) := by
              calc 2 * (d : ℝ) * r 2
                  = (d : ℝ) * ((d : ℝ) - 1) * (S.card : ℝ) := h1_key.symm
                _ = (d : ℝ) * ((S.card : ℝ) * ((S.card : ℝ) - 1)) := by rw [hSc_d]; ring
                _ = (d : ℝ) * (2 * (S.card.choose 2 : ℝ)) := by rw [← hSc_ch2]
                _ = 2 * (d : ℝ) * (S.card.choose 2 : ℝ) := by ring
            have h2d_ne : 2 * (d : ℝ) ≠ 0 := by positivity
            exact mul_left_cancel₀ h2d_ne h3
          dsimp only [r] at h2
          exact_mod_cast h2
        have hEq2 : (indepSetsOn G S).filter (fun T => T.card = 2) = S.powersetCard 2 :=
          Finset.eq_of_subset_of_card_le hsub2 (le_of_eq hr2_eq.symm)
        intro u hu v hv hadj
        have hne : u ≠ v := hadj.ne
        have hpair_mem : ({u, v} : Finset V) ∈ S.powersetCard 2 :=
          Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv),
            Finset.card_pair hne⟩
        rw [← hEq2] at hpair_mem
        have hind := (Finset.mem_filter.mp (Finset.mem_filter.mp hpair_mem).1).2
        exact hind u (by simp) v (by simp) hadj
  · rintro (rfl | ⟨hSc, hInd⟩)
    · have hOn0 : indepSetsOn G (∅ : Finset V) = {∅} := by
        ext T; simp only [indepSetsOn, Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty,
          Finset.mem_singleton]
        constructor
        · intro h; exact h.1
        · rintro rfl; exact ⟨rfl, fun _ hu => by simp at hu⟩
      simp [indepPolyOn, lamIndepPolyDerivOn, hOn0]
    · have hOn_eq : indepSetsOn G S = S.powerset := by
        ext T
        simp only [indepSetsOn, Finset.mem_filter, Finset.mem_powerset, and_iff_left_iff_imp]
        intro hTS u hu v hv
        exact hInd u (hTS hu) v (hTS hv)
      unfold indepPolyOn lamIndepPolyDerivOn
      rw [hOn_eq, sum_powerset_card_pow, sum_powerset_weighted_pow, hSc]
      ring

/-- Free-neighborhood identities Eqs. (3) and (4) for any vertex `v` in a graph `G`. -/
private lemma freeNbhd_vertex_identities
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) {lam : ℝ} (hlam : 0 < lam) :
    (∑ I ∈ indepSets G, if v ∈ I then lam ^ I.card else 0) =
      (lam / (1 + lam)) *
        ∑ I ∈ indepSets G, lam ^ I.card / indepPolyOn G (freeNbhd G v I) lam ∧
    (∑ I ∈ indepSets G, ((I ∩ G.neighborFinset v).card : ℝ) * lam ^ I.card) =
      ∑ I ∈ indepSets G, lam ^ I.card *
        lamIndepPolyDerivOn G (freeNbhd G v I) lam / indepPolyOn G (freeNbhd G v I) lam := by
  let Nv := G.neighborFinset v
  let Bv := insert v Nv
  let outerSet := (indepSets G).filter (fun J => Disjoint J Bv)
  let C : Finset V → Finset V := fun J => Nv.filter (fun u => ∀ w ∈ J, ¬ G.Adj u w)
  -- Partition `indepSets G` by `J = I \ Bv ∈ outerSet`!
  have hmaps : ∀ I ∈ indepSets G, I \ Bv ∈ outerSet := by
    intro I hI
    have hInd := (Finset.mem_filter.mp hI).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.sdiff_disjoint⟩
    intro x hx y hy
    exact hInd x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1
  -- For each `J ∈ outerSet`, the fiber `{I ∈ indepSets G | I \ Bv = J}` consists of
  -- `{insert v J}` disjoint union (indepSetsOn G (C J)).image (fun T => J ∪ T)`!
  have hfiber : ∀ J ∈ outerSet,
      (indepSets G).filter (fun I => I \ Bv = J) =
        insert (insert v J) ((indepSetsOn G (C J)).image (fun T => J ∪ T)) := by
    intro J hJ
    obtain ⟨hJ_ind, hJ_disj⟩ := Finset.mem_filter.mp hJ
    have hJ_isInd : IsIndep G J := (Finset.mem_filter.mp hJ_ind).2
    have hv_notJ : v ∉ J := Finset.disjoint_right.mp hJ_disj (Finset.mem_insert_self v Nv)
    ext I
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨hI_in, hI_sdiff⟩
      have hI_ind : IsIndep G I := (Finset.mem_filter.mp hI_in).2
      by_cases hvI : v ∈ I
      · left
        ext x
        simp only [Finset.mem_insert]
        constructor
        · intro hxI
          by_cases hxv : x = v
          · exact Or.inl hxv
          · right
            rw [← hI_sdiff, Finset.mem_sdiff]
            refine ⟨hxI, ?_⟩
            intro hxB
            rcases Finset.mem_insert.mp hxB with rfl | hxN
            · exact hxv rfl
            · exact hI_ind v hvI x hxI ((SimpleGraph.mem_neighborFinset G v x).mp hxN)
        · rintro (rfl | hxJ)
          · exact hvI
          · rw [← hI_sdiff] at hxJ; exact (Finset.mem_sdiff.mp hxJ).1
      · right
        refine ⟨I ∩ Nv, ?_, ?_⟩
        · simp only [indepSetsOn, Finset.mem_filter, Finset.mem_powerset]
          refine ⟨fun u hu => ?_, fun a ha b hb =>
            hI_ind a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1⟩
          obtain ⟨huI, huN⟩ := Finset.mem_inter.mp hu
          refine Finset.mem_filter.mpr ⟨huN, fun w hwJ => ?_⟩
          rw [← hI_sdiff] at hwJ
          exact hI_ind u huI w (Finset.mem_sdiff.mp hwJ).1
        · ext x
          simp only [Finset.mem_union, Finset.mem_inter]
          rw [← hI_sdiff, Finset.mem_sdiff]
          constructor
          · rintro (⟨hxI, _⟩ | ⟨hxI, _⟩) <;> exact hxI
          · intro hxI
            by_cases hxN : x ∈ Nv
            · exact Or.inr ⟨hxI, hxN⟩
            · left; refine ⟨hxI, fun hxB => ?_⟩
              rcases Finset.mem_insert.mp hxB with rfl | hxN'
              · exact hvI hxI
              · exact hxN hxN'
    · rintro (rfl | ⟨T, hT, rfl⟩)
      · refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · intro a ha b hb hadj
          rcases Finset.mem_insert.mp ha with rfl | haJ <;>
          rcases Finset.mem_insert.mp hb with rfl | hbJ
          · exact G.irrefl hadj
          · exact Finset.disjoint_left.mp hJ_disj hbJ
              (Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset G a b).mpr hadj))
          · exact Finset.disjoint_left.mp hJ_disj haJ
              (Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset G b a).mpr hadj.symm))
          · exact hJ_isInd a haJ b hbJ hadj
        · ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hxJ, hxB⟩
            · exact (hxB (Finset.mem_insert_self x Nv)).elim
            · exact hxJ
          · intro hxJ
            exact ⟨Or.inr hxJ, Finset.disjoint_left.mp hJ_disj hxJ⟩
      · obtain ⟨hT_sub, hT_ind⟩ := Finset.mem_filter.mp hT
        have hT_C : T ⊆ C J := Finset.mem_powerset.mp hT_sub
        have hT_Nv : T ⊆ Nv := fun u hu => (Finset.mem_filter.mp (hT_C hu)).1
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · intro a ha b hb hadj
          rcases Finset.mem_union.mp ha with haJ | haT <;>
          rcases Finset.mem_union.mp hb with hbJ | hbT
          · exact hJ_isInd a haJ b hbJ hadj
          · exact (Finset.mem_filter.mp (hT_C hbT)).2 a haJ hadj.symm
          · exact (Finset.mem_filter.mp (hT_C haT)).2 b hbJ hadj
          · exact hT_ind a haT b hbT hadj
        · ext x
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hxJ | hxT, hxB⟩
            · exact hxJ
            · exact (hxB (Finset.mem_insert_of_mem (hT_Nv hxT))).elim
          · intro hxJ
            exact ⟨Or.inl hxJ, Finset.disjoint_left.mp hJ_disj hxJ⟩
  have hfiber_sum : ∀ (f : Finset V → ℝ),
      ∑ I ∈ indepSets G, f I =
        ∑ J ∈ outerSet,
          (f (insert v J) + ∑ T ∈ indepSetsOn G (C J), f (J ∪ T)) := by
    intro f
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun J hJ => ?_
    obtain ⟨_, hJ_disj⟩ := Finset.mem_filter.mp hJ
    have hv_notJ : v ∉ J := Finset.disjoint_right.mp hJ_disj (Finset.mem_insert_self v Nv)
    rw [hfiber J hJ]
    have hnotmem : insert v J ∉ (indepSetsOn G (C J)).image (fun T => J ∪ T) := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro T hT hEq
      have hv_in : v ∈ J ∪ T := hEq ▸ Finset.mem_insert_self v J
      rcases Finset.mem_union.mp hv_in with hvJ | hvT
      · exact hv_notJ hvJ
      · have hvN : v ∈ Nv := (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1 hvT)).1
        exact G.irrefl ((SimpleGraph.mem_neighborFinset G v v).mp hvN)
    rw [Finset.sum_insert hnotmem]
    congr 1
    refine Finset.sum_image fun T1 hT1 T2 hT2 hEq => ?_
    have hdisj1 : Disjoint J T1 := by
      rw [Finset.disjoint_left]; intro x hxJ hxT
      exact Finset.disjoint_left.mp hJ_disj hxJ
        (Finset.mem_insert_of_mem (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hT1).1 hxT)).1)
    have hdisj2 : Disjoint J T2 := by
      rw [Finset.disjoint_left]; intro x hxJ hxT
      exact Finset.disjoint_left.mp hJ_disj hxJ
        (Finset.mem_insert_of_mem (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hT2).1 hxT)).1)
    ext x
    constructor
    · intro hx1
      have : x ∈ J ∪ T2 := hEq ▸ Finset.mem_union_right J hx1
      exact (Finset.mem_union.mp this).resolve_left (Finset.disjoint_right.mp hdisj1 hx1)
    · intro hx2
      have : x ∈ J ∪ T1 := hEq.symm ▸ Finset.mem_union_right J hx2
      exact (Finset.mem_union.mp this).resolve_left (Finset.disjoint_right.mp hdisj2 hx2)
  have hfn_ins : ∀ J ∈ outerSet, freeNbhd G v (insert v J) = ∅ := by
    intro J _
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    simp only [freeNbhd, Finset.mem_filter] at hu
    have hv_mem : v ∈ insert v J \ G.neighborFinset v :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self v J, fun h => G.irrefl ((SimpleGraph.mem_neighborFinset G v v).mp h)⟩
    exact hu.2 v hv_mem ((SimpleGraph.mem_neighborFinset G v u).mp hu.1).symm
  have hfn_uni : ∀ J ∈ outerSet, ∀ T ∈ indepSetsOn G (C J), freeNbhd G v (J ∪ T) = C J := by
    intro J hJ T hT
    obtain ⟨_, hJ_disj⟩ := Finset.mem_filter.mp hJ
    have hT_Nv : T ⊆ Nv := fun u hu => (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1 hu)).1
    have hsdiff : (J ∪ T) \ G.neighborFinset v = J := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hxJ | hxT, hxN⟩; exact hxJ; exact (hxN (hT_Nv hxT)).elim
      · intro hxJ; exact ⟨Or.inl hxJ, fun hxN => Finset.disjoint_left.mp hJ_disj hxJ (Finset.mem_insert_of_mem hxN)⟩
    unfold freeNbhd; rw [hsdiff]
  have hOn0 : indepSetsOn G (∅ : Finset V) = {∅} := by
    ext T; simp only [indepSetsOn, Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty,
      Finset.mem_singleton]
    constructor
    · intro h; exact h.1
    · rintro rfl; exact ⟨rfl, fun _ hu => by simp at hu⟩
  have hP_empty : indepPolyOn G (∅ : Finset V) lam = 1 := by simp [indepPolyOn, hOn0]
  have hQ_empty : lamIndepPolyDerivOn G (∅ : Finset V) lam = 0 := by simp [lamIndepPolyDerivOn, hOn0]
  constructor
  · -- Part 1: Eq. (3)
    rw [hfiber_sum, hfiber_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J hJ => ?_
    obtain ⟨_, hJ_disj⟩ := Finset.mem_filter.mp hJ
    have hv_notJ : v ∉ J := Finset.disjoint_right.mp hJ_disj (Finset.mem_insert_self v Nv)
    have hL_zero : ∑ T ∈ indepSetsOn G (C J), (if v ∈ J ∪ T then lam ^ (J ∪ T).card else 0) = 0 := by
      refine Finset.sum_eq_zero fun T hT => ?_
      have hv_not : v ∉ J ∪ T := by
        intro hvU
        rcases Finset.mem_union.mp hvU with hvJ | hvT
        · exact hv_notJ hvJ
        · have hvN : v ∈ Nv := (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1 hvT)).1
          exact G.irrefl ((SimpleGraph.mem_neighborFinset G v v).mp hvN)
      simp [hv_not]
    have hR_sum : ∑ T ∈ indepSetsOn G (C J),
        lam ^ (J ∪ T).card / indepPolyOn G (freeNbhd G v (J ∪ T)) lam = lam ^ J.card := by
      have hterm : ∀ T ∈ indepSetsOn G (C J),
          lam ^ (J ∪ T).card / indepPolyOn G (freeNbhd G v (J ∪ T)) lam =
          (lam ^ J.card / indepPolyOn G (C J) lam) * lam ^ T.card := by
        intro T hT
        have hdisjJT : Disjoint J T := by
          rw [Finset.disjoint_left]; intro x hxJ hxT
          exact Finset.disjoint_left.mp hJ_disj hxJ
            (Finset.mem_insert_of_mem (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1 hxT)).1)
        rw [hfn_uni J hJ T hT, Finset.card_union_of_disjoint hdisjJT, pow_add]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hPpos : indepPolyOn G (C J) lam ≠ 0 := ne_of_gt (indepPolyOn_pos G (C J) (le_of_lt hlam))
      change (lam ^ J.card / indepPolyOn G (C J) lam) * indepPolyOn G (C J) lam = lam ^ J.card
      field_simp [hPpos]
    rw [hL_zero, add_zero, hfn_ins J hJ, hP_empty, div_one, hR_sum, if_pos (Finset.mem_insert_self v J),
      Finset.card_insert_of_notMem hv_notJ, pow_succ]
    have h1lam : 1 + lam ≠ 0 := by linarith
    field_simp [h1lam]
    ring
  · -- Part 2: Eq. (4)
    rw [hfiber_sum, hfiber_sum]
    refine Finset.sum_congr rfl fun J hJ => ?_
    obtain ⟨_, hJ_disj⟩ := Finset.mem_filter.mp hJ
    have hL0 : ((insert v J ∩ G.neighborFinset v).card : ℝ) * lam ^ (insert v J).card = 0 := by
      have hemp : insert v J ∩ G.neighborFinset v = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
        obtain ⟨hx1, hxN⟩ := Finset.mem_inter.mp hx
        rcases Finset.mem_insert.mp hx1 with rfl | hxJ
        · exact G.irrefl ((SimpleGraph.mem_neighborFinset G x x).mp hxN)
        · exact Finset.disjoint_left.mp hJ_disj hxJ (Finset.mem_insert_of_mem hxN)
      simp [hemp]
    rw [hL0, zero_add, hfn_ins J hJ, hQ_empty, mul_zero, zero_div, zero_add]
    have hL_term : ∀ T ∈ indepSetsOn G (C J),
        (((J ∪ T) ∩ G.neighborFinset v).card : ℝ) * lam ^ (J ∪ T).card =
        lam ^ J.card * ((T.card : ℝ) * lam ^ T.card) := by
      intro T hT
      have hT_Nv : T ⊆ Nv := fun u hu => (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1 hu)).1
      have hdisjJT : Disjoint J T := by
        rw [Finset.disjoint_left]; intro x hxJ hxT
        exact Finset.disjoint_left.mp hJ_disj hxJ (Finset.mem_insert_of_mem (hT_Nv hxT))
      have hinter : (J ∪ T) ∩ G.neighborFinset v = T := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hxJ | hxT, hxN⟩
          · exact (Finset.disjoint_left.mp hJ_disj hxJ (Finset.mem_insert_of_mem hxN)).elim
          · exact hxT
        · intro hxT; exact ⟨Or.inr hxT, hT_Nv hxT⟩
      rw [hinter, Finset.card_union_of_disjoint hdisjJT, pow_add]; ring
    have hR_term : ∀ T ∈ indepSetsOn G (C J),
        lam ^ (J ∪ T).card * lamIndepPolyDerivOn G (freeNbhd G v (J ∪ T)) lam /
          indepPolyOn G (freeNbhd G v (J ∪ T)) lam =
        (lam ^ J.card * lamIndepPolyDerivOn G (C J) lam / indepPolyOn G (C J) lam) * lam ^ T.card := by
      intro T hT
      have hT_Nv : T ⊆ Nv := fun u hu => (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1 hu)).1
      have hdisjJT : Disjoint J T := by
        rw [Finset.disjoint_left]; intro x hxJ hxT
        exact Finset.disjoint_left.mp hJ_disj hxJ (Finset.mem_insert_of_mem (hT_Nv hxT))
      rw [hfn_uni J hJ T hT, Finset.card_union_of_disjoint hdisjJT, pow_add]; ring
    rw [Finset.sum_congr rfl hL_term, Finset.sum_congr rfl hR_term, ← Finset.mul_sum, ← Finset.mul_sum]
    have hPpos : indepPolyOn G (C J) lam ≠ 0 := ne_of_gt (indepPolyOn_pos G (C J) (le_of_lt hlam))
    change lam ^ J.card * lamIndepPolyDerivOn G (C J) lam =
      (lam ^ J.card * lamIndepPolyDerivOn G (C J) lam / indepPolyOn G (C J) lam) * indepPolyOn G (C J) lam
    field_simp [hPpos]

/-- Characterization of unions of copies of `K_{d,d}` via triangle-freeness and
    shared neighborhoods at distance 2 (reused in both Theorem 1 and Theorem 3!). -/
private lemma components_iso_Kdd_of_nbhd_eq
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d)
    (htri : ∀ v : V, IsIndep G (G.neighborFinset v))
    (hdist2 : ∀ u v w : V, G.Adj u v → G.Adj v w → G.neighborFinset u = G.neighborFinset w) :
    ∀ c : G.ConnectedComponent,
      Nonempty (G.induce c.supp ≃g completeBipartiteGraph (Fin d) (Fin d)) := by
  intro c
  obtain ⟨v0, hv0⟩ := c.nonempty_supp
  have hdeg0 : (G.neighborFinset v0).card = d := hreg v0
  obtain ⟨v1, hv1_mem⟩ : (G.neighborFinset v0).Nonempty := Finset.card_pos.mp (by omega)
  have hv01 : G.Adj v0 v1 := (SimpleGraph.mem_neighborFinset G v0 v1).mp hv1_mem
  let Lset : Finset V := G.neighborFinset v1
  let Rset : Finset V := G.neighborFinset v0
  have hL_card : Lset.card = d := hreg v1
  have hR_card : Rset.card = d := hreg v0
  have hDisj_LR : Disjoint Lset Rset := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    exact htri v0 v1 hv1_mem x hxR ((SimpleGraph.mem_neighborFinset G v1 x).mp hxL)
  -- Every vertex in `Lset` has `neighborFinset = Rset`, and every vertex in `Rset` has `neighborFinset = Lset`!
  have hN_L : ∀ x ∈ Lset, G.neighborFinset x = Rset := fun x hx =>
    hdist2 x v1 v0 ((SimpleGraph.mem_neighborFinset G v1 x).mp hx).symm hv01.symm
  have hN_R : ∀ y ∈ Rset, G.neighborFinset y = Lset := fun y hy =>
    hdist2 y v0 v1 ((SimpleGraph.mem_neighborFinset G v0 y).mp hy).symm hv01
  -- Show `c.supp = (Lset : Set V) ∪ (Rset : Set V)`!
  have hwalk : ∀ {a b : V}, G.Walk a b → (b ∈ Lset ∨ b ∈ Rset) → (a ∈ Lset ∨ a ∈ Rset) := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons u w _ huw _ ih =>
      intro hb
      rcases ih hb with hwL | hwR
      · right; rw [← hN_L w hwL]; exact (SimpleGraph.mem_neighborFinset G w u).mpr huw.symm
      · left; rw [← hN_R w hwR]; exact (SimpleGraph.mem_neighborFinset G w u).mpr huw.symm
  have hsupp : ∀ x : V, x ∈ c.supp ↔ x ∈ Lset ∨ x ∈ Rset := by
    intro x
    have hv0_eq : G.connectedComponentMk v0 = c := hv0
    change G.connectedComponentMk x = c ↔ x ∈ Lset ∨ x ∈ Rset
    rw [← hv0_eq, SimpleGraph.ConnectedComponent.eq]
    constructor
    · intro hreach
      obtain ⟨p⟩ := hreach
      exact hwalk p (Or.inl ((SimpleGraph.mem_neighborFinset G v1 v0).mpr hv01.symm))
    · rintro (hxL | hxR)
      · exact SimpleGraph.Reachable.trans
          (SimpleGraph.Adj.reachable ((SimpleGraph.mem_neighborFinset G v1 x).mp hxL).symm)
          (SimpleGraph.Adj.reachable hv01.symm)
      · exact SimpleGraph.Adj.reachable ((SimpleGraph.mem_neighborFinset G v0 x).mp hxR).symm
  -- Build equivalence `c.supp ≃ Fin d ⊕ Fin d` from `Lset ≃ Fin d` and `Rset ≃ Fin d`!
  have eL : {x : V // x ∈ Lset} ≃ Fin d := Fintype.equivFinOfCardEq (by simp [hL_card])
  have eR : {x : V // x ∈ Rset} ≃ Fin d := Fintype.equivFinOfCardEq (by simp [hR_card])
  let toFun : c.supp → Fin d ⊕ Fin d := fun x =>
    if hxL : x.1 ∈ Lset then Sum.inl (eL ⟨x.1, hxL⟩)
    else Sum.inr (eR ⟨x.1, ((hsupp x.1).mp x.2).resolve_left hxL⟩)
  let invFun : Fin d ⊕ Fin d → c.supp := fun s =>
    match s with
    | Sum.inl i => ⟨(eL.symm i).1, (hsupp _).mpr (Or.inl (eL.symm i).2)⟩
    | Sum.inr j => ⟨(eR.symm j).1, (hsupp _).mpr (Or.inr (eR.symm j).2)⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro ⟨x, hx⟩
    dsimp only [toFun]
    split_ifs with hxL
    · dsimp only [invFun]; ext; simp
    · dsimp only [invFun]; ext; simp
  have hright : Function.RightInverse invFun toFun := by
    intro s
    cases s with
    | inl i =>
      dsimp only [invFun, toFun]
      rw [dif_pos (eL.symm i).2]
      simp
    | inr j =>
      dsimp only [invFun, toFun]
      have hnotL : (eR.symm j).1 ∉ Lset := Finset.disjoint_right.mp hDisj_LR (eR.symm j).2
      rw [dif_neg hnotL]
      simp
  refine ⟨{
    toEquiv := ⟨toFun, invFun, hleft, hright⟩
    map_rel_iff' := by
      intro ⟨x, hx⟩ ⟨y, hy⟩
      change (completeBipartiteGraph (Fin d) (Fin d)).Adj (toFun ⟨x, hx⟩) (toFun ⟨y, hy⟩) ↔ G.Adj x y
      simp only [toFun, completeBipartite_adj_iff]
      split_ifs with hxL hyL hyL
      · simp only [Sum.isLeft_inl, Sum.isRight_inl, Bool.false_eq_true, and_false, false_and, or_self, false_iff]
        exact htri v1 x hxL y hyL
      · have hyR : y ∈ Rset := ((hsupp y).mp hy).resolve_left hyL
        simp only [Sum.isLeft_inl, Sum.isRight_inr, and_self, true_or, true_iff]
        rw [← SimpleGraph.mem_neighborFinset G x y, hN_L x hxL]
        exact hyR
      · have hxR : x ∈ Rset := ((hsupp x).mp hx).resolve_left hxL
        simp only [Sum.isLeft_inr, Sum.isRight_inl, Sum.isRight_inr, Sum.isLeft_inl,
          Bool.false_eq_true, and_false, and_self, or_true, true_iff]
        rw [← SimpleGraph.mem_neighborFinset G x y, hN_R x hxR]
        exact hyL
      · have hxR : x ∈ Rset := ((hsupp x).mp hx).resolve_left hxL
        have hyR : y ∈ Rset := ((hsupp y).mp hy).resolve_left hyL
        simp only [Sum.isLeft_inr, Sum.isRight_inr, Bool.false_eq_true, and_false, false_and, or_self, false_iff]
        exact htri v0 x hxR y hyR
  }⟩

/-- Theorem 1: Hard-core occupancy fraction of any `d`-regular graph (`d ≥ 1`) is at most
    `alpha_{K_{d,d}}(lam) = lam (1 + lam)^{d - 1} / (2 (1 + lam)^d - 1)`, with equality iff
    every connected component of `G` is isomorphic to `K_{d,d}`. -/
def claim_1 : Prop :=
  ∀ (d : ℕ), 1 ≤ d →
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree d →
    ∀ (lam : ℝ), 0 < lam →
      occFrac G lam ≤ occFrac (completeBipartiteGraph (Fin d) (Fin d)) lam ∧
      occFrac (completeBipartiteGraph (Fin d) (Fin d)) lam =
        lam * (1 + lam) ^ (d - 1) / (2 * (1 + lam) ^ d - 1) ∧
      (occFrac G lam = occFrac (completeBipartiteGraph (Fin d) (Fin d)) lam ↔
        ∀ c : G.ConnectedComponent,
          Nonempty (G.induce c.supp ≃g completeBipartiteGraph (Fin d) (Fin d)))

theorem prove_claim_1 : claim_1 := by
  intro d hd V _ _ _ G _ hreg lam hlam
  have hKdd := occFrac_Kdd d hd hlam
  -- Set up the dual LP slack for every (v, I)`:
  have hPG_pos : 0 < indepPoly G lam := indepPoly_pos G (le_of_lt hlam)
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have h1lam_pos : 0 < 1 + lam := by linarith
  have hpow_gt : (1 : ℝ) < (1 + lam) ^ d := one_lt_pow₀ (by linarith) (by omega)
  have hD_pos : 0 < 2 * (1 + lam) ^ d - 1 := by linarith
  -- Define dual variables `L1 = 2 * (1 + lam)^d / (2 * (1 + lam)^d - 1)` and `L2 = 1 - L1`.
  -- For any subgraph `S` of size `≤ d`, define:
  -- `a(S) = 1 / P_S`, `b(S) = (1 + lam) * Q_S / (d * lam * P_S)`.
  -- Notice `L1 + L2 * (a(S) - b(S)) - (a(S) + b(S)) = (2 / (P_S * d * lam * (2*(1+lam)^d - 1))) *
  --   ((d * lam * (1 + lam)^(d - 1)) * (P_S - 1) - ((1 + lam)^d - 1) * Q_S) ≥ 0`!
  let L1 : ℝ := 2 * (1 + lam) ^ d / (2 * (1 + lam) ^ d - 1)
  let L2 : ℝ := 1 - L1
  let aF : Finset V → ℝ := fun S => 1 / indepPolyOn G S lam
  let bF : Finset V → ℝ := fun S => (1 + lam) * lamIndepPolyDerivOn G S lam / ((d : ℝ) * lam * indepPolyOn G S lam)
  let slack : Finset V → ℝ := fun S => L1 + L2 * (aF S - bF S) - (aF S + bF S)
  have hslack_eq : ∀ S : Finset V,
      slack S =
        (2 * (1 + lam) / ((d : ℝ) * lam * (2 * (1 + lam) ^ d - 1) * indepPolyOn G S lam)) *
          (((d : ℝ) * lam * (1 + lam) ^ (d - 1)) * (indepPolyOn G S lam - 1) -
            ((1 + lam) ^ d - 1) * lamIndepPolyDerivOn G S lam) := by
    intro S
    have hPS : indepPolyOn G S lam ≠ 0 := ne_of_gt (indepPolyOn_pos G S (le_of_lt hlam))
    have hpow : (1 + lam) ^ d = (1 + lam) * (1 + lam) ^ (d - 1) := by
      have h1 : d = (d - 1) + 1 := by omega
      conv_lhs => rw [h1, pow_succ]
      ring
    unfold slack aF bF
    simp only [L1, L2]
    field_simp [ne_of_gt hd_pos, ne_of_gt hlam, ne_of_gt hD_pos, hPS]
    linear_combination 2 * (d : ℝ) * lam * (indepPolyOn G S lam - 1) * hpow
  -- Check the exact algebraic identity in `hslack_eq` directly!
  have hslack_nn : ∀ (v : V) (I : Finset V), 0 ≤ slack (freeNbhd G v I) := by
    intro v I
    have hSd : (freeNbhd G v I).card ≤ d := by
      calc (freeNbhd G v I).card ≤ (G.neighborFinset v).card := Finset.card_filter_le _ _
        _ = d := hreg v
    rw [hslack_eq]
    have hPS : 0 < indepPolyOn G (freeNbhd G v I) lam := indepPolyOn_pos G _ (le_of_lt hlam)
    have hfac : 0 < 2 * (1 + lam) / ((d : ℝ) * lam * (2 * (1 + lam) ^ d - 1) * indepPolyOn G (freeNbhd G v I) lam) := by
      positivity
    have hineq := (indepPolyOn_ineq G hd hSd hlam).1
    exact mul_nonneg (le_of_lt hfac) (by linarith)
  have hslack_zero_iff : ∀ (v : V) (I : Finset V),
      slack (freeNbhd G v I) = 0 ↔
        freeNbhd G v I = ∅ ∨ ((freeNbhd G v I).card = d ∧ IsIndep G (freeNbhd G v I)) := by
    intro v I
    have hSd : (freeNbhd G v I).card ≤ d := by
      calc (freeNbhd G v I).card ≤ (G.neighborFinset v).card := Finset.card_filter_le _ _
        _ = d := hreg v
    rw [hslack_eq]
    have hPS : 0 < indepPolyOn G (freeNbhd G v I) lam := indepPolyOn_pos G _ (le_of_lt hlam)
    have hfac : 2 * (1 + lam) / ((d : ℝ) * lam * (2 * (1 + lam) ^ d - 1) * indepPolyOn G (freeNbhd G v I) lam) ≠ 0 := by
      positivity
    rw [mul_eq_zero, or_iff_right hfac, sub_eq_zero, eq_comm]
    exact (indepPolyOn_ineq G hd hSd hlam).2
  -- Sum Eqs. (3) and (4) over all `v ∈ Finset.univ`!
  have hsum_a : (∑ v : V, ∑ I ∈ indepSets G, lam ^ I.card * aF (freeNbhd G v I)) =
      ((1 + lam) / lam) * ∑ I ∈ indepSets G, (I.card : ℝ) * lam ^ I.card := by
    have h1 : ∀ v : V, ∑ I ∈ indepSets G, lam ^ I.card * aF (freeNbhd G v I) =
        ((1 + lam) / lam) * ∑ I ∈ indepSets G, if v ∈ I then lam ^ I.card else 0 := by
      intro v
      have hv := (freeNbhd_vertex_identities G v hlam).1
      have hterm : ∀ I ∈ indepSets G, lam ^ I.card * aF (freeNbhd G v I) =
          lam ^ I.card / indepPolyOn G (freeNbhd G v I) lam := fun I _ => by simp [aF, div_eq_mul_inv]
      rw [Finset.sum_congr rfl hterm, hv]
      field_simp [ne_of_gt hlam, ne_of_gt h1lam_pos]
    rw [Finset.sum_congr rfl (fun v _ => h1 v), ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hsum_b : (∑ v : V, ∑ I ∈ indepSets G, lam ^ I.card * bF (freeNbhd G v I)) =
      ((1 + lam) / lam) * ∑ I ∈ indepSets G, (I.card : ℝ) * lam ^ I.card := by
    have h1 : ∀ v : V, ∑ I ∈ indepSets G, lam ^ I.card * bF (freeNbhd G v I) =
        ((1 + lam) / ((d : ℝ) * lam)) * ∑ I ∈ indepSets G, ((I ∩ G.neighborFinset v).card : ℝ) * lam ^ I.card := by
      intro v
      have hv := (freeNbhd_vertex_identities G v hlam).2
      rw [hv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      unfold bF; ring
    rw [Finset.sum_congr rfl (fun v _ => h1 v), ← Finset.mul_sum, Finset.sum_comm]
    have hdeg_sum : ∀ I ∈ indepSets G,
        ∑ v : V, ((I ∩ G.neighborFinset v).card : ℝ) * lam ^ I.card =
          (d : ℝ) * ((I.card : ℝ) * lam ^ I.card) := by
      intro I _
      rw [← Finset.sum_mul]
      have hnat : ∑ v : V, (I ∩ G.neighborFinset v).card = d * I.card := by
        calc ∑ v : V, (I ∩ G.neighborFinset v).card
            = ∑ v : V, ∑ u ∈ I, if u ∈ G.neighborFinset v then 1 else 0 := by
                refine Finset.sum_congr rfl fun v _ => ?_
                rw [Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul, mul_one]
          _ = ∑ u ∈ I, ∑ v : V, if v ∈ G.neighborFinset u then 1 else 0 := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
                simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
          _ = ∑ u ∈ I, (G.neighborFinset u).card := by
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
          _ = ∑ _u ∈ I, d := Finset.sum_congr rfl fun u _ => hreg u
          _ = d * I.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hreal : (∑ v : V, ((I ∩ G.neighborFinset v).card : ℝ)) = (d : ℝ) * (I.card : ℝ) := by
        exact_mod_cast hnat
      rw [hreal]; ring
    rw [Finset.sum_congr rfl hdeg_sum, ← Finset.mul_sum]
    set Ssum := ∑ I ∈ indepSets G, (I.card : ℝ) * lam ^ I.card
    field_simp [ne_of_gt hd_pos, ne_of_gt hlam]
  -- Master gap identity:
  -- `∑ v, ∑ I, lam^|I| * slack(freeNbhd G v I) = (Fintype.card V) * indepPoly G lam * (2 * (1+lam)/lam) * (occFrac Kdd - occFrac G)`!
  have hgap :
      (∑ v : V, ∑ I ∈ indepSets G, lam ^ I.card * slack (freeNbhd G v I)) =
        (Fintype.card V : ℝ) * indepPoly G lam * (2 * (1 + lam) / lam) *
          (occFrac (completeBipartiteGraph (Fin d) (Fin d)) lam - occFrac G lam) := by
    have hL :
        (∑ v : V, ∑ I ∈ indepSets G, lam ^ I.card * slack (freeNbhd G v I)) =
        L1 * ((Fintype.card V : ℝ) * indepPoly G lam) +
        L2 * ((∑ v : V, ∑ I ∈ indepSets G, lam ^ I.card * aF (freeNbhd G v I)) -
              (∑ v : V, ∑ I ∈ indepSets G, lam ^ I.card * bF (freeNbhd G v I))) -
        ((∑ v : V, ∑ I ∈ indepSets G, lam ^ I.card * aF (freeNbhd G v I)) +
         (∑ v : V, ∑ I ∈ indepSets G, lam ^ I.card * bF (freeNbhd G v I))) := by
      have h1 : ∀ v : V, ∑ I ∈ indepSets G, lam ^ I.card * slack (freeNbhd G v I) =
          L1 * indepPoly G lam +
          L2 * ((∑ I ∈ indepSets G, lam ^ I.card * aF (freeNbhd G v I)) -
                (∑ I ∈ indepSets G, lam ^ I.card * bF (freeNbhd G v I))) -
          ((∑ I ∈ indepSets G, lam ^ I.card * aF (freeNbhd G v I)) +
           (∑ I ∈ indepSets G, lam ^ I.card * bF (freeNbhd G v I))) := by
        intro v
        have hterm : ∀ I ∈ indepSets G, lam ^ I.card * slack (freeNbhd G v I) =
            L1 * lam ^ I.card +
            L2 * (lam ^ I.card * aF (freeNbhd G v I) - lam ^ I.card * bF (freeNbhd G v I)) -
            (lam ^ I.card * aF (freeNbhd G v I) + lam ^ I.card * bF (freeNbhd G v I)) := by
          intro I _; simp only [slack]; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        rfl
      rw [Finset.sum_congr rfl (fun v _ => h1 v), Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
        Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring
    rw [hL, hsum_a, hsum_b, sub_self, mul_zero, add_zero, hKdd]
    unfold occFrac
    have hpow : (1 + lam) ^ d = (1 + lam) * (1 + lam) ^ (d - 1) := by
      have h1 : d = (d - 1) + 1 := by omega
      conv_lhs => rw [h1, pow_succ]
      ring
    simp only [L1]
    set Ssum := ∑ I ∈ indepSets G, (I.card : ℝ) * lam ^ I.card
    rw [hpow]
    have hD_pos' : 2 * ((1 + lam) * (1 + lam) ^ (d - 1)) - 1 ≠ 0 := by rw [← hpow]; exact ne_of_gt hD_pos
    field_simp [ne_of_gt hV_pos, ne_of_gt hPG_pos, ne_of_gt hlam, hD_pos']
    ring
  have hgap_nn : 0 ≤ ∑ v : V, ∑ I ∈ indepSets G, lam ^ I.card * slack (freeNbhd G v I) :=
    Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun I _ =>
      mul_nonneg (by positivity) (hslack_nn v I)
  have hcoeff_pos : 0 < (Fintype.card V : ℝ) * indepPoly G lam * (2 * (1 + lam) / lam) := by
    positivity
  have hle : occFrac G lam ≤ occFrac (completeBipartiteGraph (Fin d) (Fin d)) lam := by
    nlinarith [hgap, hgap_nn, hcoeff_pos]
  refine ⟨hle, hKdd, ?_⟩
  constructor
  · intro heq
    have hsum0 : ∑ v : V, ∑ I ∈ indepSets G, lam ^ I.card * slack (freeNbhd G v I) = 0 := by
      rw [hgap, heq, sub_self, mul_zero]
    have hall0 : ∀ v : V, ∀ I ∈ indepSets G, slack (freeNbhd G v I) = 0 := by
      intro v I hI
      have hv0 : ∑ I' ∈ indepSets G, lam ^ I'.card * slack (freeNbhd G v I') = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun u _ =>
          Finset.sum_nonneg fun J _ => mul_nonneg (by positivity) (hslack_nn u J))).mp hsum0 v (Finset.mem_univ v)
      have hI0 : lam ^ I.card * slack (freeNbhd G v I) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun J _ =>
          mul_nonneg (by positivity) (hslack_nn v J))).mp hv0 I hI
      exact (mul_eq_zero.mp hI0).resolve_left (by positivity)
    -- Deduce triangle-freeness from `I = ∅` and distance-2 shared neighborhoods from `I = {w}`!
    have htri : ∀ v : V, IsIndep G (G.neighborFinset v) := by
      intro v
      have h0 := (hslack_zero_iff v ∅).mp (hall0 v ∅ (by simp [indepSets, IsIndep]))
      have hfn0 : freeNbhd G v ∅ = G.neighborFinset v := by simp [freeNbhd]
      rw [hfn0] at h0
      rcases h0 with hemp | ⟨_, hind⟩
      · exfalso
        have hdeg : (G.neighborFinset v).card = d := hreg v
        rw [hemp, Finset.card_empty] at hdeg
        omega
      · exact hind
    have hdist2 : ∀ u v w : V, G.Adj u v → G.Adj v w → G.neighborFinset u = G.neighborFinset w := by
      intro u v w huv hvw
      by_cases huw : u = w
      · subst huw; rfl
      · have hnotadj : ¬ G.Adj u w := fun hadj =>
          htri v u ((SimpleGraph.mem_neighborFinset G v u).mpr huv.symm)
            w ((SimpleGraph.mem_neighborFinset G v w).mpr hvw) hadj
        have hsing_ind : ({w} : Finset V) ∈ indepSets G := by
          simp only [indepSets, Finset.mem_filter, Finset.mem_univ, true_and, IsIndep]
          intro a ha b hb; rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; exact G.irrefl
        have h0 := (hslack_zero_iff u {w}).mp (hall0 u {w} hsing_ind)
        have hw_notN : w ∉ G.neighborFinset u := fun h => hnotadj ((SimpleGraph.mem_neighborFinset G u w).mp h)
        have hsdiff : ({w} : Finset V) \ G.neighborFinset u = {w} := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton]
          exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hw_notN⟩⟩
        have hv_not_fn : v ∉ freeNbhd G u {w} := by
          simp only [freeNbhd, hsdiff, Finset.mem_filter, Finset.mem_singleton, forall_eq, not_and, not_not]
          intro _; exact hvw
        have hcard_lt : (freeNbhd G u {w}).card < d := by
          have hss : freeNbhd G u {w} ⊂ G.neighborFinset u :=
            Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun hEq =>
              hv_not_fn (hEq ▸ (SimpleGraph.mem_neighborFinset G u v).mpr huv)⟩
          calc (freeNbhd G u {w}).card < (G.neighborFinset u).card := Finset.card_lt_card hss
            _ = d := hreg u
        have hemp : freeNbhd G u {w} = ∅ := by
          rcases h0 with hemp | ⟨hcd, _⟩
          · exact hemp
          · omega
        have hsub : G.neighborFinset u ⊆ G.neighborFinset w := by
          intro x hx
          have hnot : x ∉ freeNbhd G u {w} := by rw [hemp]; simp
          simp only [freeNbhd, hsdiff, Finset.mem_filter, Finset.mem_singleton, forall_eq, not_and, not_not] at hnot
          exact (SimpleGraph.mem_neighborFinset G w x).mpr (hnot hx).symm
        have hdu : (G.neighborFinset u).card = d := hreg u
        have hdw : (G.neighborFinset w).card = d := hreg w
        exact Finset.eq_of_subset_of_card_le hsub (by omega)
    exact components_iso_Kdd_of_nbhd_eq G hd hreg htri hdist2
  · -- Reverse direction: if every component is isomorphic to `K_{d,d}`, every `freeNbhd G v I`
    -- is either `∅` or independent of size `d`, hence slack = 0 everywhere!
    intro hcomp
    suffices hsum0 : ∑ v : V, ∑ I ∈ indepSets G, lam ^ I.card * slack (freeNbhd G v I) = 0 by
      rw [hgap] at hsum0
      have hdiff0 := (mul_eq_zero.mp hsum0).resolve_left (ne_of_gt hcoeff_pos)
      linarith
    refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun I _ => ?_
    suffices hsl0 : slack (freeNbhd G v I) = 0 by rw [hsl0, mul_zero]
    rw [hslack_zero_iff]
    obtain ⟨φ⟩ := hcomp (G.connectedComponentMk v)
    let v' : (G.connectedComponentMk v).supp := ⟨v, rfl⟩
    -- Any neighbor `u` of `v` lies in the same connected component, hence maps to the opposite side of `K_{d,d}`!
    have hmem_comp : ∀ u : V, G.Adj v u → u ∈ (G.connectedComponentMk v).supp := fun u hvu =>
      SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hvu.symm)
    have hsame_side_adj : ∀ w : V, w ∈ (G.connectedComponentMk v).supp →
        (∃ u ∈ G.neighborFinset v, G.Adj u w) → ∀ u ∈ G.neighborFinset v, G.Adj u w := by
      intro w hw ⟨u0, hu0, hu0w⟩ u hu
      have hvu0 : G.Adj v u0 := (SimpleGraph.mem_neighborFinset G v u0).mp hu0
      have hvu : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
      have h1 : (completeBipartiteGraph (Fin d) (Fin d)).Adj (φ v') (φ ⟨u0, hmem_comp u0 hvu0⟩) :=
        φ.map_rel_iff.mpr hvu0
      have h2 : (completeBipartiteGraph (Fin d) (Fin d)).Adj (φ ⟨u0, hmem_comp u0 hvu0⟩) (φ ⟨w, hw⟩) :=
        φ.map_rel_iff.mpr hu0w
      have h3 : (completeBipartiteGraph (Fin d) (Fin d)).Adj (φ v') (φ ⟨u, hmem_comp u hvu⟩) :=
        φ.map_rel_iff.mpr hvu
      have h4 : (completeBipartiteGraph (Fin d) (Fin d)).Adj (φ ⟨u, hmem_comp u hvu⟩) (φ ⟨w, hw⟩) := by
        simp only [completeBipartite_adj_iff] at h1 h2 h3 ⊢
        rcases hvφ : φ v' with a | b <;> rcases hu0φ : φ ⟨u0, hmem_comp u0 hvu0⟩ with c | e <;>
        rcases hwφ : φ ⟨w, hw⟩ with f | g <;> rcases huφ : φ ⟨u, hmem_comp u hvu⟩ with h | k <;>
        simp only [hvφ, hu0φ, hwφ, huφ, Sum.isLeft_inl, Sum.isLeft_inr, Sum.isRight_inl, Sum.isRight_inr,
          Bool.false_eq_true, and_false, and_true, or_self, or_true, true_or] at h1 h2 h3 ⊢
      exact φ.map_rel_iff.mp h4
    by_cases hex : ∃ w ∈ I \ G.neighborFinset v, ∃ u ∈ G.neighborFinset v, G.Adj u w
    · left
      obtain ⟨w, hwI, u0, hu0, hu0w⟩ := hex
      have hw_comp : w ∈ (G.connectedComponentMk v).supp :=
        SimpleGraph.ConnectedComponent.eq.mpr
          (SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable hu0w.symm)
            (SimpleGraph.Adj.reachable ((SimpleGraph.mem_neighborFinset G v u0).mp hu0).symm))
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      simp only [freeNbhd, Finset.mem_filter] at hu
      exact hu.2 w hwI (hsame_side_adj w hw_comp ⟨u0, hu0, hu0w⟩ u hu.1)
    · right
      have hfn_eq : freeNbhd G v I = G.neighborFinset v := by
        ext u; simp only [freeNbhd, Finset.mem_filter, and_iff_left_iff_imp]
        intro hu w hwI hadj
        exact hex ⟨w, hwI, u, hu, hadj⟩
      rw [hfn_eq]
      refine ⟨hreg v, ?_⟩
      intro u1 hu1 u2 hu2 hadj
      have hvu1 : G.Adj v u1 := (SimpleGraph.mem_neighborFinset G v u1).mp hu1
      have hvu2 : G.Adj v u2 := (SimpleGraph.mem_neighborFinset G v u2).mp hu2
      have h1 : (completeBipartiteGraph (Fin d) (Fin d)).Adj (φ v') (φ ⟨u1, hmem_comp u1 hvu1⟩) :=
        φ.map_rel_iff.mpr hvu1
      have h2 : (completeBipartiteGraph (Fin d) (Fin d)).Adj (φ v') (φ ⟨u2, hmem_comp u2 hvu2⟩) :=
        φ.map_rel_iff.mpr hvu2
      have h3 : (completeBipartiteGraph (Fin d) (Fin d)).Adj (φ ⟨u1, hmem_comp u1 hvu1⟩) (φ ⟨u2, hmem_comp u2 hvu2⟩) :=
        φ.map_rel_iff.mpr hadj
      simp only [completeBipartite_adj_iff] at h1 h2 h3
      rcases hvφ : φ v' with a | b <;> rcases hu1φ : φ ⟨u1, hmem_comp u1 hvu1⟩ with c | e <;>
      rcases hu2φ : φ ⟨u2, hmem_comp u2 hvu2⟩ with f | g <;>
      simp only [hvφ, hu1φ, hu2φ, Sum.isLeft_inl, Sum.isLeft_inr, Sum.isRight_inl, Sum.isRight_inr,
        Bool.false_eq_true, and_true, true_and, or_self, or_true, true_or] at h1 h2 h3



/-! ### Theorem 3 (`claim_3`): Matching polynomial & edge occupancy fraction of `K_{d,d}` and dual LP -/

private lemma matchPoly_pos {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam : ℝ} (hlam : 0 ≤ lam) :
    0 < matchPoly G lam := by
  unfold matchPoly
  have h0 : (∅ : Finset (Sym2 V)) ∈ matchings G := by
    simp only [matchings, Finset.mem_filter, Finset.mem_powerset, IsMatching]
    exact ⟨Finset.empty_subset _, Finset.empty_subset _, by simp⟩
  have hnn : ∀ M ∈ matchings G, 0 ≤ lam ^ M.card := fun _ _ => pow_nonneg hlam _
  calc (0 : ℝ) < lam ^ (∅ : Finset (Sym2 V)).card := by simp
    _ ≤ ∑ M ∈ matchings G, lam ^ M.card := Finset.single_le_sum hnn h0

private lemma matchings_K_ab_card (a b m : ℕ) :
    ((matchings (completeBipartiteGraph (Fin a) (Fin b))).filter (fun M => M.card = m)).card =
      a.choose m * b.choose m * Nat.factorial m := by
  induction a generalizing b m with
  | zero =>
    have hE : (completeBipartiteGraph (Fin 0) (Fin b)).edgeFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : (completeBipartiteGraph (Fin 0) (Fin b)).Adj x y := SimpleGraph.mem_edgeFinset.mp he
        simp only [completeBipartite_adj_iff] at hadj
        cases x with
        | inl i => exact Fin.elim0 i
        | inr j =>
          cases y with
          | inl i => exact Fin.elim0 i
          | inr j' => simp at hadj
    have hM : matchings (completeBipartiteGraph (Fin 0) (Fin b)) = {∅} := by
      ext M
      simp only [matchings, hE, Finset.powerset_empty, Finset.mem_filter, Finset.mem_singleton,
        IsMatching]
      constructor
      · intro h; exact h.1
      · rintro rfl; exact ⟨rfl, Finset.empty_subset _, by simp⟩
    rw [hM]
    cases m with
    | zero =>
      have h0 : (({∅} : Finset (Finset (Sym2 (Fin 0 ⊕ Fin b)))).filter (fun M => M.card = 0)) = {∅} := by
        ext M; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · intro h; exact h.1
        · rintro rfl; exact ⟨rfl, by simp⟩
      rw [h0]; simp
    | succ m =>
      have h0 : (({∅} : Finset (Finset (Sym2 (Fin 0 ⊕ Fin b)))).filter (fun M => M.card = m + 1)) = ∅ := by
        ext M; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro rfl; simp
      rw [h0, Finset.card_empty, Nat.choose_zero_succ]
      simp
  | succ a ih =>
    -- Partition matchings of `K_{a+1, b}` by whether `Sum.inl (Fin.last a)` is matched!
    let G1 := completeBipartiteGraph (Fin (a + 1)) (Fin b)
    let S := (matchings G1).filter (fun M => M.card = m)
    let v0 : Fin (a + 1) ⊕ Fin b := Sum.inl (Fin.last a)
    let S_unm := S.filter (fun M => ∀ e ∈ M, v0 ∉ e)
    let S_mat := S.filter (fun M => ∃ e ∈ M, v0 ∈ e)
    have hS_eq : S = S_unm ∪ S_mat := by
      ext M; simp only [S_unm, S_mat, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hM
        by_cases hex : ∃ e ∈ M, v0 ∈ e
        · exact Or.inr ⟨hM, hex⟩
        · push_neg at hex; exact Or.inl ⟨hM, hex⟩
      · rintro (⟨hM, _⟩ | ⟨hM, _⟩) <;> exact hM
    have hS_disj : Disjoint S_unm S_mat := by
      rw [Finset.disjoint_left]; intro M h1 h2
      obtain ⟨e, he, hv⟩ := (Finset.mem_filter.mp h2).2
      exact (Finset.mem_filter.mp h1).2 e he hv
    -- Map `emb0 : Fin a ⊕ Fin b ↪ Fin (a + 1) ⊕ Fin b` via `Fin.castSucc` on the left:
    let emb0 : Fin a ⊕ Fin b ↪ Fin (a + 1) ⊕ Fin b :=
      ⟨Sum.map Fin.castSucc id, Sum.map_injective.mpr ⟨Fin.castSucc_injective a, Function.injective_id⟩⟩
    let symEmb0 : Sym2 (Fin a ⊕ Fin b) ↪ Sym2 (Fin (a + 1) ⊕ Fin b) :=
      ⟨Sym2.map emb0, Sym2.map.injective emb0.injective⟩
    have hcard_unm : S_unm.card = a.choose m * b.choose m * Nat.factorial m := by
      rw [← ih b m]
      refine Finset.card_bij (fun M _ => M.map symEmb0) ?_ ?_ ?_ |>.symm
      · intro M hM
        obtain ⟨hM_in, hM_card⟩ := Finset.mem_filter.mp hM
        have hM_match := (Finset.mem_filter.mp hM_in).2
        simp only [S_unm, S, matchings, Finset.mem_filter, Finset.mem_powerset, IsMatching]
        refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
        · intro e he
          obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
          have hadj := SimpleGraph.mem_edgeFinset.mp (hM_match.1 he')
          induction e' using Sym2.ind with
          | _ x y =>
            have hadj' : (completeBipartiteGraph (Fin a) (Fin b)).Adj x y := hadj
            rw [SimpleGraph.mem_edgeFinset]
            change G1.Adj (emb0 x) (emb0 y)
            simp only [G1, completeBipartite_adj_iff] at hadj' ⊢
            cases x <;> cases y <;> simp [emb0] at hadj' ⊢
        · intro e he
          obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
          have hadj := SimpleGraph.mem_edgeFinset.mp (hM_match.1 he')
          induction e' using Sym2.ind with
          | _ x y =>
            have hadj' : (completeBipartiteGraph (Fin a) (Fin b)).Adj x y := hadj
            rw [SimpleGraph.mem_edgeFinset]
            change G1.Adj (emb0 x) (emb0 y)
            simp only [G1, completeBipartite_adj_iff] at hadj' ⊢
            cases x <;> cases y <;> simp [emb0] at hadj' ⊢
        · intro e1 he1 e2 he2 x hx1 hx2
          obtain ⟨e1', he1', rfl⟩ := Finset.mem_map.mp he1
          obtain ⟨e2', he2', rfl⟩ := Finset.mem_map.mp he2
          simp only [symEmb0, Function.Embedding.coeFn_mk, Sym2.mem_map] at hx1 hx2
          obtain ⟨x1, hx1', rfl⟩ := hx1
          obtain ⟨x2, hx2', hEqx⟩ := hx2
          have hxEq : x1 = x2 := emb0.injective hEqx.symm
          subst hxEq
          rw [hM_match.2 e1' he1' e2' he2' x1 hx1' hx2']
        · rw [Finset.card_map]; exact hM_card
        · intro e he hv
          obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp he
          simp only [symEmb0, Function.Embedding.coeFn_mk, Sym2.mem_map] at hv
          obtain ⟨x, _, hx⟩ := hv
          cases x with
          | inl i =>
            simp only [emb0, Function.Embedding.coeFn_mk, Sum.map_inl, v0, Sum.inl.injEq] at hx
            exact Fin.castSucc_ne_last i hx
          | inr j =>
            simp only [emb0, Function.Embedding.coeFn_mk, Sum.map_inr, v0, reduceCtorEq] at hx
      · intro M1 _ M2 _ hEq
        exact Finset.map_injective symEmb0 hEq
      · intro M hM
        simp only [S_unm, S, matchings, Finset.mem_filter, Finset.mem_powerset, IsMatching] at hM
        obtain ⟨⟨⟨_, hM_sub, hM_disj⟩, hM_card⟩, hno_v0⟩ := hM
        have hlift : ∀ x : Fin (a + 1) ⊕ Fin b, x ≠ v0 → ∃ y : Fin a ⊕ Fin b, emb0 y = x := by
          intro x hx
          cases x with
          | inl i =>
            have hne : i ≠ Fin.last a := fun h => hx (by simp [v0, h])
            obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hne
            exact ⟨Sum.inl i', rfl⟩
          | inr j => exact ⟨Sum.inr j, rfl⟩
        -- Build preimage `M'` by filtering edges of `K_{a,b}` whose image is in `M`!
        let M' := (completeBipartiteGraph (Fin a) (Fin b)).edgeFinset.filter (fun e' => symEmb0 e' ∈ M)
        have hM'_map : M'.map symEmb0 = M := by
          ext e
          simp only [Finset.mem_map, M', Finset.mem_filter, SimpleGraph.mem_edgeFinset]
          constructor
          · rintro ⟨e', ⟨_, he'⟩, rfl⟩; exact he'
          · intro he
            have hadj := SimpleGraph.mem_edgeFinset.mp (hM_sub he)
            induction e using Sym2.ind with
            | _ x y =>
              have hxne : x ≠ v0 := fun h => hno_v0 s(x, y) he (by simp [h])
              have hyne : y ≠ v0 := fun h => hno_v0 s(x, y) he (by simp [h])
              obtain ⟨x', rfl⟩ := hlift x hxne
              obtain ⟨y', rfl⟩ := hlift y hyne
              have hadj' : G1.Adj (emb0 x') (emb0 y') := hadj
              refine ⟨s(x', y'), ⟨?_, he⟩, rfl⟩
              change (completeBipartiteGraph (Fin a) (Fin b)).Adj x' y'
              simp only [G1, completeBipartite_adj_iff] at hadj' ⊢
              cases x' <;> cases y' <;> simp [emb0] at hadj' ⊢
        refine ⟨M', ?_, hM'_map⟩
        simp only [matchings, Finset.mem_filter, Finset.mem_powerset, IsMatching]
        refine ⟨⟨Finset.filter_subset _ _, Finset.filter_subset _ _, ?_⟩, ?_⟩
        · intro e1 he1 e2 he2 x hx1 hx2
          have h1 := (Finset.mem_filter.mp he1).2
          have h2 := (Finset.mem_filter.mp he2).2
          have hEq := hM_disj (symEmb0 e1) h1 (symEmb0 e2) h2 (emb0 x)
            (Sym2.mem_map.mpr ⟨x, hx1, rfl⟩) (Sym2.mem_map.mpr ⟨x, hx2, rfl⟩)
          exact symEmb0.injective hEq
        · rw [← Finset.card_map symEmb0, hM'_map]; exact hM_card
    -- Now count `S_mat`!
    have hcard_mat : S_mat.card =
        if m = 0 then 0 else b * (a.choose (m - 1) * (b - 1).choose (m - 1) * Nat.factorial (m - 1)) := by
      cases m with
      | zero =>
        simp only [↓reduceIte]
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro M hM
        simp only [S_mat, S, Finset.mem_filter, Finset.card_eq_zero] at hM
        obtain ⟨⟨_, rfl⟩, ⟨e, he, _⟩⟩ := hM
        exact Finset.notMem_empty e he
      | succ m' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        cases b with
        | zero =>
          simp only [zero_mul]
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro M hM
          simp only [S_mat, S, matchings, Finset.mem_filter, IsMatching] at hM
          obtain ⟨⟨⟨_, hsub, _⟩, _⟩, ⟨e, he, hv0⟩⟩ := hM
          obtain ⟨y, rfl⟩ := sym2_exists_other hv0
          have hadj0 : G1.Adj v0 y := SimpleGraph.mem_edgeFinset.mp (hsub he)
          simp only [G1, v0, completeBipartite_adj_iff] at hadj0
          cases y with
          | inl i => simp at hadj0
          | inr j => exact Fin.elim0 j
        | succ b' =>
          simp only [Nat.add_sub_cancel]
          let T := (Finset.univ : Finset (Fin (b' + 1))) ×ˢ
            ((matchings (completeBipartiteGraph (Fin a) (Fin b'))).filter (fun M => M.card = m'))
          have hT_card : T.card = (b' + 1) * (a.choose m' * b'.choose m' * Nat.factorial m') := by
            dsimp only [T]
            rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, ih b' m']
          rw [← hT_card]
          let embJ (j : Fin (b' + 1)) : Fin a ⊕ Fin b' ↪ Fin (a + 1) ⊕ Fin (b' + 1) :=
            ⟨Sum.map Fin.castSucc j.succAbove,
              Sum.map_injective.mpr ⟨Fin.castSucc_injective a, j.succAbove_right_injective⟩⟩
          let symEmbJ (j : Fin (b' + 1)) : Sym2 (Fin a ⊕ Fin b') ↪ Sym2 (Fin (a + 1) ⊕ Fin (b' + 1)) :=
            ⟨Sym2.map (embJ j), Sym2.map.injective (embJ j).injective⟩
          refine Finset.card_bij
            (fun p _ => insert s(v0, Sum.inr p.1) (p.2.map (symEmbJ p.1))) ?_ ?_ ?_ |>.symm
          · intro ⟨j, M⟩ hp
            simp only [T, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hp
            obtain ⟨hM_in, hM_card⟩ := hp
            have hM_match := (Finset.mem_filter.mp hM_in).2
            have hnot_v0 : ∀ e ∈ M.map (symEmbJ j), v0 ∉ e := by
              intro e he hv
              obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp he
              simp only [symEmbJ, Function.Embedding.coeFn_mk, Sym2.mem_map] at hv
              obtain ⟨x, _, hx⟩ := hv
              cases x with
              | inl i =>
                simp only [embJ, Function.Embedding.coeFn_mk, Sum.map_inl, v0, Sum.inl.injEq] at hx
                exact Fin.castSucc_ne_last i hx
              | inr r => simp [embJ, v0] at hx
            have hnot_j : ∀ e ∈ M.map (symEmbJ j), Sum.inr j ∉ e := by
              intro e he hj
              obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp he
              simp only [symEmbJ, Function.Embedding.coeFn_mk, Sym2.mem_map] at hj
              obtain ⟨x, _, hx⟩ := hj
              cases x with
              | inl i => simp [embJ] at hx
              | inr r =>
                simp only [embJ, Function.Embedding.coeFn_mk, Sum.map_inr, Sum.inr.injEq] at hx
                exact Fin.succAbove_ne j r hx
            have hnot_mem : s(v0, Sum.inr j) ∉ M.map (symEmbJ j) := fun h => hnot_v0 _ h (by simp)
            simp only [S_mat, S, matchings, Finset.mem_filter, Finset.mem_powerset, IsMatching]
            have hsubE : insert s(v0, Sum.inr j) (M.map (symEmbJ j)) ⊆ G1.edgeFinset := by
              intro e he
              rcases Finset.mem_insert.mp he with rfl | he'
              · rw [SimpleGraph.mem_edgeFinset]; simp [G1, v0, completeBipartite_adj_iff]
              · obtain ⟨e0, he0, rfl⟩ := Finset.mem_map.mp he'
                have hadj := SimpleGraph.mem_edgeFinset.mp (hM_match.1 he0)
                induction e0 using Sym2.ind with
                | _ x y =>
                  have hadj' : (completeBipartiteGraph (Fin a) (Fin b')).Adj x y := hadj
                  rw [SimpleGraph.mem_edgeFinset]
                  change G1.Adj (embJ j x) (embJ j y)
                  simp only [G1, completeBipartite_adj_iff] at hadj' ⊢
                  cases x <;> cases y <;> simp [embJ] at hadj' ⊢
            refine ⟨⟨⟨hsubE, hsubE, ?_⟩, ?_⟩, ⟨s(v0, Sum.inr j), Finset.mem_insert_self _ _, by simp⟩⟩
            · intro e1 he1 e2 he2 x hx1 hx2
              rcases Finset.mem_insert.mp he1 with rfl | he1' <;>
              rcases Finset.mem_insert.mp he2 with rfl | he2'
              · rfl
              · simp only [Sym2.mem_iff] at hx1
                rcases hx1 with rfl | rfl
                · exact (hnot_v0 e2 he2' hx2).elim
                · exact (hnot_j e2 he2' hx2).elim
              · simp only [Sym2.mem_iff] at hx2
                rcases hx2 with rfl | rfl
                · exact (hnot_v0 e1 he1' hx1).elim
                · exact (hnot_j e1 he1' hx1).elim
              · obtain ⟨e1', he1'', rfl⟩ := Finset.mem_map.mp he1'
                obtain ⟨e2', he2'', rfl⟩ := Finset.mem_map.mp he2'
                simp only [symEmbJ, Function.Embedding.coeFn_mk, Sym2.mem_map] at hx1 hx2
                obtain ⟨x1, hx1', rfl⟩ := hx1
                obtain ⟨x2, hx2', hEqx⟩ := hx2
                have hxEq : x1 = x2 := (embJ j).injective hEqx.symm
                subst hxEq
                rw [hM_match.2 e1' he1'' e2' he2'' x1 hx1' hx2']
            · rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_map, hM_card]
          · intro ⟨j1, M1⟩ _ ⟨j2, M2⟩ _ hEq
            have hnot1 : ∀ e ∈ M1.map (symEmbJ j1), v0 ∉ e := by
              intro e he hv
              obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp he
              simp only [symEmbJ, Function.Embedding.coeFn_mk, Sym2.mem_map] at hv
              obtain ⟨x, _, hx⟩ := hv
              cases x with
              | inl i =>
                simp only [embJ, Function.Embedding.coeFn_mk, Sum.map_inl, v0, Sum.inl.injEq] at hx
                exact Fin.castSucc_ne_last i hx
              | inr r => simp [embJ, v0] at hx
            have hnot2 : ∀ e ∈ M2.map (symEmbJ j2), v0 ∉ e := by
              intro e he hv
              obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp he
              simp only [symEmbJ, Function.Embedding.coeFn_mk, Sym2.mem_map] at hv
              obtain ⟨x, _, hx⟩ := hv
              cases x with
              | inl i =>
                simp only [embJ, Function.Embedding.coeFn_mk, Sum.map_inl, v0, Sum.inl.injEq] at hx
                exact Fin.castSucc_ne_last i hx
              | inr r => simp [embJ, v0] at hx
            have hmem1 : s(v0, Sum.inr j1) ∈ insert s(v0, Sum.inr j2) (M2.map (symEmbJ j2)) :=
              hEq ▸ Finset.mem_insert_self _ _
            have hjEq : j1 = j2 := by
              rcases Finset.mem_insert.mp hmem1 with h | h
              · exact Sum.inr.inj (sym2_pair_inj h)
              · exact (hnot2 _ h (by simp)).elim
            subst hjEq
            have hnot1' : s(v0, Sum.inr j1) ∉ M1.map (symEmbJ j1) := fun h => hnot1 _ h (by simp)
            have hnot2' : s(v0, Sum.inr j1) ∉ M2.map (symEmbJ j1) := fun h => hnot2 _ h (by simp)
            have hEqM := congrArg (fun X => X.erase s(v0, Sum.inr j1)) hEq
            simp only [Finset.erase_insert hnot1', Finset.erase_insert hnot2'] at hEqM
            have hM := Finset.map_injective (symEmbJ j1) hEqM
            subst hM; rfl
          · intro M hM
            simp only [S_mat, S, matchings, Finset.mem_filter, Finset.mem_powerset, IsMatching] at hM
            obtain ⟨⟨⟨_, hM_sub, hM_disj⟩, hM_card⟩, ⟨e0, he0, hv0⟩⟩ := hM
            obtain ⟨y0, rfl⟩ := sym2_exists_other hv0
            have hadj0 : G1.Adj v0 y0 := SimpleGraph.mem_edgeFinset.mp (hM_sub he0)
            cases y0 with
            | inl i => simp [G1, v0, completeBipartite_adj_iff] at hadj0
            | inr j =>
              have hlift : ∀ x : Fin (a + 1) ⊕ Fin (b' + 1), x ≠ v0 → x ≠ Sum.inr j →
                  ∃ y : Fin a ⊕ Fin b', embJ j y = x := by
                intro x hx1 hx2
                cases x with
                | inl i =>
                  have hne : i ≠ Fin.last a := fun h => hx1 (by simp [v0, h])
                  obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hne
                  exact ⟨Sum.inl i', rfl⟩
                | inr r =>
                  have hne : r ≠ j := fun h => hx2 (by simp [h])
                  obtain ⟨r', rfl⟩ := Fin.exists_succAbove_eq hne
                  exact ⟨Sum.inr r', rfl⟩
              let M0 := M.erase s(v0, Sum.inr j)
              let M' := (completeBipartiteGraph (Fin a) (Fin b')).edgeFinset.filter (fun e' => symEmbJ j e' ∈ M0)
              have hM'_map : M'.map (symEmbJ j) = M0 := by
                ext e
                simp only [Finset.mem_map, M', Finset.mem_filter, SimpleGraph.mem_edgeFinset]
                constructor
                · rintro ⟨e', ⟨_, he'⟩, rfl⟩; exact he'
                · intro he
                  obtain ⟨hne0, heM⟩ := Finset.mem_erase.mp he
                  have hadj := SimpleGraph.mem_edgeFinset.mp (hM_sub heM)
                  have hno_v0 : v0 ∉ e := fun hv => hne0 (hM_disj e heM s(v0, Sum.inr j) he0 v0 hv (by simp))
                  have hno_j : Sum.inr j ∉ e := fun hj => hne0 (hM_disj e heM s(v0, Sum.inr j) he0 (Sum.inr j) hj (by simp))
                  induction e using Sym2.ind with
                  | _ x y =>
                    have hx1 : x ≠ v0 := fun h => hno_v0 (by simp [h])
                    have hx2 : x ≠ Sum.inr j := fun h => hno_j (by simp [h])
                    have hy1 : y ≠ v0 := fun h => hno_v0 (by simp [h])
                    have hy2 : y ≠ Sum.inr j := fun h => hno_j (by simp [h])
                    obtain ⟨x', rfl⟩ := hlift x hx1 hx2
                    obtain ⟨y', rfl⟩ := hlift y hy1 hy2
                    have hadj' : G1.Adj (embJ j x') (embJ j y') := hadj
                    refine ⟨s(x', y'), ⟨?_, he⟩, rfl⟩
                    change (completeBipartiteGraph (Fin a) (Fin b')).Adj x' y'
                    simp only [G1, completeBipartite_adj_iff] at hadj' ⊢
                    cases x' <;> cases y' <;> simp [embJ] at hadj' ⊢
              refine ⟨(j, M'), ?_, ?_⟩
              · simp only [T, Finset.mem_product, Finset.mem_univ, true_and, matchings,
                  Finset.mem_filter, Finset.mem_powerset, IsMatching]
                refine ⟨⟨Finset.filter_subset _ _, Finset.filter_subset _ _, ?_⟩, ?_⟩
                · intro e1 he1 e2 he2 x hx1 hx2
                  have h1 := (Finset.mem_erase.mp (Finset.mem_filter.mp he1).2).2
                  have h2 := (Finset.mem_erase.mp (Finset.mem_filter.mp he2).2).2
                  have hEq := hM_disj (symEmbJ j e1) h1 (symEmbJ j e2) h2 (embJ j x)
                    (Sym2.mem_map.mpr ⟨x, hx1, rfl⟩) (Sym2.mem_map.mpr ⟨x, hx2, rfl⟩)
                  exact (symEmbJ j).injective hEq
                · rw [← Finset.card_map (symEmbJ j), hM'_map]
                  dsimp only [M0]
                  rw [Finset.card_erase_of_mem he0]
                  omega
              · rw [hM'_map, Finset.insert_erase he0]
    -- Combine `S_unm.card + S_mat.card`:
    have htot : S.card = S_unm.card + S_mat.card := by
      rw [hS_eq, Finset.card_union_of_disjoint hS_disj]
    rw [htot, hcard_unm, hcard_mat]
    cases m with
    | zero => simp
    | succ m' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      cases b with
      | zero => simp
      | succ b' =>
        simp only [Nat.add_sub_cancel]
        have hch1 : (a + 1).choose (m' + 1) = a.choose (m' + 1) + a.choose m' :=
          by rw [Nat.choose_succ_succ, add_comm]
        have hch2 : (b' + 1).choose (m' + 1) * (m' + 1) = (b' + 1) * b'.choose m' :=
          nat_choose_abs b' m'
        have hf : Nat.factorial (m' + 1) = (m' + 1) * Nat.factorial m' := Nat.factorial_succ m'
        rw [hch1, hf]
        have hstep : a.choose m' * (b' + 1).choose (m' + 1) * ((m' + 1) * Nat.factorial m') =
            (b' + 1) * (a.choose m' * b'.choose m' * Nat.factorial m') := by
          calc a.choose m' * (b' + 1).choose (m' + 1) * ((m' + 1) * Nat.factorial m')
              = a.choose m' * ((b' + 1).choose (m' + 1) * (m' + 1)) * Nat.factorial m' := by ring
            _ = a.choose m' * ((b' + 1) * b'.choose m') * Nat.factorial m' := by rw [hch2]
            _ = (b' + 1) * (a.choose m' * b'.choose m' * Nat.factorial m') := by ring
        calc a.choose (m' + 1) * (b' + 1).choose (m' + 1) * ((m' + 1) * Nat.factorial m') +
              (b' + 1) * (a.choose m' * b'.choose m' * Nat.factorial m')
            = a.choose (m' + 1) * (b' + 1).choose (m' + 1) * ((m' + 1) * Nat.factorial m') +
              a.choose m' * (b' + 1).choose (m' + 1) * ((m' + 1) * Nat.factorial m') := by rw [← hstep]
          _ = (a.choose (m' + 1) + a.choose m') * (b' + 1).choose (m' + 1) * ((m' + 1) * Nat.factorial m') := by ring

private lemma matchPoly_Kdd (d : ℕ) (lam : ℝ) :
    matchPoly (completeBipartiteGraph (Fin d) (Fin d)) lam = matchPolyKdd d lam := by
  unfold matchPoly matchPolyKdd
  have hcard_le : ∀ M ∈ matchings (completeBipartiteGraph (Fin d) (Fin d)), M.card ≤ d := by
    intro M hM
    have hM_match := (Finset.mem_filter.mp hM).2
    by_cases hd0 : d = 0
    · subst hd0
      have hM0 : M = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        have hadj := SimpleGraph.mem_edgeFinset.mp (hM_match.1 he)
        induction e using Sym2.ind with
        | _ x y => cases x with | inl i => exact Fin.elim0 i | inr j => exact Fin.elim0 j
      simp [hM0]
    · have hdom : ∀ e ∈ M, ∃ i : Fin d, Sum.inl i ∈ e := by
        intro e he
        have hadj := SimpleGraph.mem_edgeFinset.mp (hM_match.1 he)
        induction e using Sym2.ind with
        | _ x y =>
          have hadj' : (completeBipartiteGraph (Fin d) (Fin d)).Adj x y := hadj
          simp only [completeBipartite_adj_iff] at hadj'
          cases x with
          | inl i => exact ⟨i, by simp⟩
          | inr j =>
            cases y with
            | inl i => exact ⟨i, by simp⟩
            | inr j' => simp at hadj'
      let f : Sym2 (Fin d ⊕ Fin d) → Fin d := fun e =>
        if h : ∃ i : Fin d, Sum.inl i ∈ e then Classical.choose h else ⟨0, by omega⟩
      have hinj : Set.InjOn f M := by
        intro e1 he1 e2 he2 hEq
        have h1 := hdom e1 he1
        have h2 := hdom e2 he2
        simp only [f, dif_pos h1, dif_pos h2] at hEq
        have hm1 : Sum.inl (Classical.choose h1) ∈ e1 := Classical.choose_spec h1
        have hm2 : Sum.inl (Classical.choose h1) ∈ e2 := hEq ▸ Classical.choose_spec h2
        exact hM_match.2 e1 he1 e2 he2 _ hm1 hm2
      calc M.card = (M.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = d := by simp
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (d + 1))
    (fun M hM => Finset.mem_range.mpr (Nat.lt_succ_of_le (hcard_le M hM)))]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h1 : ∀ M ∈ (matchings (completeBipartiteGraph (Fin d) (Fin d))).filter (fun M => M.card = m),
      lam ^ M.card = lam ^ m := fun M hM => by rw [(Finset.mem_filter.mp hM).2]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, matchings_K_ab_card d d m]
  push_cast; ring

private lemma edgeFinset_card_Kdd (d : ℕ) :
    (completeBipartiteGraph (Fin d) (Fin d)).edgeFinset.card = d * d := by
  have hbij : (completeBipartiteGraph (Fin d) (Fin d)).edgeFinset.card =
      ((Finset.univ : Finset (Fin d)) ×ˢ (Finset.univ : Finset (Fin d))).card := by
    refine Finset.card_bij (fun (p : Fin d × Fin d) _ => s(Sum.inl p.1, Sum.inr p.2)) ?_ ?_ ?_ |>.symm
    · intro p _
      rw [SimpleGraph.mem_edgeFinset]
      change (completeBipartiteGraph (Fin d) (Fin d)).Adj (Sum.inl p.1) (Sum.inr p.2)
      simp [completeBipartite_adj_iff]
    · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ hEq
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
      · cases h1
    · intro e he
      have hadj := SimpleGraph.mem_edgeFinset.mp he
      induction e using Sym2.ind with
      | _ x y =>
        have hadj' : (completeBipartiteGraph (Fin d) (Fin d)).Adj x y := hadj
        simp only [completeBipartite_adj_iff] at hadj'
        cases x with
        | inl a =>
          cases y with
          | inl a' => simp at hadj'
          | inr b => exact ⟨(a, b), by simp, rfl⟩
        | inr b =>
          cases y with
          | inl a => exact ⟨(a, b), by simp, Sym2.eq_swap⟩
          | inr b' => simp at hadj'
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]

private lemma edgeOccFrac_Kdd (d : ℕ) (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam) :
    edgeOccFrac (completeBipartiteGraph (Fin d) (Fin d)) lam = alphaMK d lam := by
  unfold edgeOccFrac alphaMK
  rw [matchPoly_Kdd, edgeFinset_card_Kdd]
  have hcard_le : ∀ M ∈ matchings (completeBipartiteGraph (Fin d) (Fin d)), M.card ≤ d := by
    intro M hM
    have hM_match := (Finset.mem_filter.mp hM).2
    have hdom : ∀ e ∈ M, ∃ i : Fin d, Sum.inl i ∈ e := by
      intro e he
      have hadj := SimpleGraph.mem_edgeFinset.mp (hM_match.1 he)
      induction e using Sym2.ind with
      | _ x y =>
        have hadj' : (completeBipartiteGraph (Fin d) (Fin d)).Adj x y := hadj
        simp only [completeBipartite_adj_iff] at hadj'
        cases x with
        | inl i => exact ⟨i, by simp⟩
        | inr j => cases y with | inl i => exact ⟨i, by simp⟩ | inr j' => simp at hadj'
    let f : Sym2 (Fin d ⊕ Fin d) → Fin d := fun e =>
      if h : ∃ i : Fin d, Sum.inl i ∈ e then Classical.choose h else ⟨0, by omega⟩
    have hinj : Set.InjOn f M := by
      intro e1 he1 e2 he2 hEq
      have h1 := hdom e1 he1; have h2 := hdom e2 he2
      simp only [f, dif_pos h1, dif_pos h2] at hEq
      exact hM_match.2 e1 he1 e2 he2 _ (Classical.choose_spec h1) (hEq ▸ Classical.choose_spec h2)
    calc M.card = (M.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = d := by simp
  have hnum : ∑ M ∈ matchings (completeBipartiteGraph (Fin d) (Fin d)), (M.card : ℝ) * lam ^ M.card =
      (d : ℝ) ^ 2 * lam * matchPolyKdd (d - 1) lam := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (d + 1))
      (fun M hM => Finset.mem_range.mpr (Nat.lt_succ_of_le (hcard_le M hM)))]
    rw [Finset.sum_range_succ']
    have h0 : ∑ M ∈ (matchings (completeBipartiteGraph (Fin d) (Fin d))).filter (fun M => M.card = 0),
        (M.card : ℝ) * lam ^ M.card = 0 :=
      Finset.sum_eq_zero fun M hM => by simp [(Finset.mem_filter.mp hM).2]
    rw [h0, add_zero]
    unfold matchPolyKdd
    have hdm1 : d - 1 + 1 = d := by omega
    rw [hdm1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h1 : ∀ M ∈ (matchings (completeBipartiteGraph (Fin d) (Fin d))).filter (fun M => M.card = m + 1),
        (M.card : ℝ) * lam ^ M.card = ((m + 1 : ℕ) : ℝ) * lam ^ (m + 1) :=
      fun M hM => by rw [(Finset.mem_filter.mp hM).2]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, matchings_K_ab_card d d (m + 1)]
    have habs : (d.choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) = (d : ℝ) * ((d - 1).choose m : ℝ) := by
      have h1' : d = (d - 1) + 1 := by omega
      have hnat := nat_choose_abs (d - 1) m
      rw [← h1'] at hnat
      exact_mod_cast hnat
    have hf : (Nat.factorial (m + 1) : ℝ) = ((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ) := by
      simp [Nat.factorial_succ]
    push_cast
    rw [hf, pow_succ]
    have hsq : (d.choose (m + 1) : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 =
        (d : ℝ) ^ 2 * ((d - 1).choose m : ℝ) ^ 2 := by
      linear_combination ((d.choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) +
        (d : ℝ) * ((d - 1).choose m : ℝ)) * habs
    push_cast at hsq ⊢
    linear_combination (Nat.factorial m : ℝ) * (lam ^ m * lam) * hsq
  rw [hnum]
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  have hMK_ne : matchPolyKdd d lam ≠ 0 := ne_of_gt (matchPolyKdd_pos d hlam)
  push_cast
  field_simp [hd_ne, hMK_ne]

/-- Identity `phiVal d lam 0 = 0` for `d ≥ 2`, yielding `dualLam d lam 0 - dualLam d lam 1 = alphaMK d lam`. -/
private lemma dualLam_zero_sub_one (d : ℕ) (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam) :
    dualLam d lam 0 - dualLam d lam 1 = alphaMK d lam := by
  have hS : ∀ k : ℕ, 2 ≤ k →
      (Nat.factorial (k - 1) : ℝ) *
        ∑ l ∈ Finset.range (k - 1), lam ^ (k - l) * matchPolyKdd l lam / (Nat.factorial l : ℝ) =
      lam * (matchPolyKdd k lam - betaVal k lam * matchPolyKdd (k - 1) lam) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk1 : k = 1
      · subst hk1
        have h2eq : (1 + 1 : ℕ) = 2 := rfl
        rw [h2eq]
        simp only [show (2 - 1 : ℕ) = 1 from rfl, Nat.factorial_one, Nat.cast_one, one_mul,
          Finset.sum_range_one, Nat.sub_zero, Nat.factorial_zero, div_one, matchPolyKdd_zero,
          matchPolyKdd_two, matchPolyKdd_one, betaVal]
        push_cast; ring
      · have hk2 : 2 ≤ k := by omega
        have hih := ih hk2
        have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
        rw [hsub, Finset.sum_range_succ]
        rw [show (k - 1) + 1 = k by omega]
        have hfac : (Nat.factorial k : ℝ) = (k : ℝ) * (Nat.factorial (k - 1) : ℝ) := by
          have h1 : k = (k - 1) + 1 := by omega
          conv_lhs => rw [h1, Nat.factorial_succ]
          rw [← h1]; push_cast; rfl
        have hsum_shift : ∑ l ∈ Finset.range (k - 1),
            lam ^ (k + 1 - l) * matchPolyKdd l lam / (Nat.factorial l : ℝ) =
            lam * ∑ l ∈ Finset.range (k - 1),
              lam ^ (k - l) * matchPolyKdd l lam / (Nat.factorial l : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l hl => ?_
          have hlt : l < k - 1 := Finset.mem_range.mp hl
          have hp : k + 1 - l = (k - l) + 1 := by omega
          rw [hp, pow_succ]; ring
        have hlast : k + 1 - (k - 1) = 2 := by omega
        have hfk_ne : (Nat.factorial (k - 1) : ℝ) ≠ 0 := by positivity
        rw [hsum_shift, hlast, hfac]
        have h1 : (k : ℝ) * (Nat.factorial (k - 1) : ℝ) *
            (lam * (∑ l ∈ Finset.range (k - 1), lam ^ (k - l) * matchPolyKdd l lam / (Nat.factorial l : ℝ)) +
              lam ^ 2 * matchPolyKdd (k - 1) lam / (Nat.factorial (k - 1) : ℝ)) =
            (k : ℝ) * lam * ((Nat.factorial (k - 1) : ℝ) *
              ∑ l ∈ Finset.range (k - 1), lam ^ (k - l) * matchPolyKdd l lam / (Nat.factorial l : ℝ)) +
            (k : ℝ) * lam ^ 2 * matchPolyKdd (k - 1) lam := by
          field_simp [hfk_ne]
        rw [h1, hih]
        have hlag := matchPolyKdd_laguerre (k + 1) (by omega) lam
        have h2k : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        have hkm1 : k + 1 - 1 = k := by omega
        have hkm2 : k + 1 - 2 = k - 1 := by omega
        rw [h2k, hkm1, hkm2] at hlag
        unfold betaVal at hlag ⊢
        push_cast at hlag ⊢
        linear_combination -lam * hlag
  -- Relate `FdVal d lam 1 = FdExplicit d lam 1` to `hS d hd`!
  have hF1 := prove_claim_6 d hd lam hlam 1 (le_refl 1) (by omega)
  have hS_d := hS d hd
  have hIcc : Finset.Icc (1 - 1) (d - 2) = Finset.range (d - 1) := by
    ext l; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  unfold FdVal FdExplicit alphaMK at hF1
  unfold alphaMK
  simp only [one_ne_zero, ↓reduceIte, Nat.cast_one, one_mul, Nat.sub_self, hIcc] at hF1
  have hfac : ((d - 1 : ℕ) : ℝ) * (Nat.factorial (d - 1 - 1) : ℝ) = (Nat.factorial (d - 1) : ℝ) := by
    have h1 : d - 1 = (d - 1 - 1) + 1 := by omega
    conv_rhs => rw [h1, Nat.factorial_succ]
    rw [← h1]; push_cast; rfl
  have hRHS_eq : ((d - 1 : ℕ) : ℝ) / matchPolyKdd d lam *
      ∑ l ∈ Finset.range (d - 1),
        (Nat.factorial (d - 1 - 1) : ℝ) / (Nat.factorial (l + 1 - 1) : ℝ) *
          lam ^ (d - l) * matchPolyKdd l lam =
      lam * (matchPolyKdd d lam - betaVal d lam * matchPolyKdd (d - 1) lam) / matchPolyKdd d lam := by
    have hsum : ∑ l ∈ Finset.range (d - 1),
        (Nat.factorial (d - 1 - 1) : ℝ) / (Nat.factorial (l + 1 - 1) : ℝ) *
          lam ^ (d - l) * matchPolyKdd l lam =
        (Nat.factorial (d - 1 - 1) : ℝ) *
          ∑ l ∈ Finset.range (d - 1), lam ^ (d - l) * matchPolyKdd l lam / (Nat.factorial l : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Nat.add_sub_cancel]; ring
    rw [hsum, ← hS_d]
    have hMK_ne : matchPolyKdd d lam ≠ 0 := ne_of_gt (matchPolyKdd_pos d hlam)
    field_simp [hMK_ne]
    linear_combination (∑ l ∈ Finset.range (d - 1),
      lam ^ (d - l) * matchPolyKdd l lam / (Nat.factorial l : ℝ)) * hfac
  rw [hRHS_eq] at hF1
  have hMK_ne : matchPolyKdd d lam ≠ 0 := ne_of_gt (matchPolyKdd_pos d hlam)
  unfold betaVal at hF1
  push_cast at hF1
  have hkey : lam * (1 - (d : ℝ) * (lam * matchPolyKdd (d - 1) lam / matchPolyKdd d lam)) +
      dualLam d lam 1 - dualLam d lam 0 =
      lam * (1 - (d : ℝ) * (lam * matchPolyKdd (d - 1) lam / matchPolyKdd d lam)) -
        lam * matchPolyKdd (d - 1) lam / matchPolyKdd d lam := by
    rw [hF1]
    field_simp [hMK_ne]; ring
  linarith

/-- Extended dual variable `L_ext d lam z` equal to `dualLam d lam z.toNat` on `[0, d - 1]` and `0` outside. -/
private noncomputable def dualLamExt (d : ℕ) (lam : ℝ) (z : ℤ) : ℝ :=
  if 0 ≤ z ∧ z ≤ (d - 1 : ℤ) then dualLam d lam z.toNat else 0

/-- Uniform Eq. (8) holding for ALL `0 ≤ s ≤ d - 1` (`d ≥ 2`, `lam > 0`). -/
private lemma dualLamExt_eq8 (d s : ℕ) (hd : 2 ≤ d) (hs : s ≤ d - 1) {lam : ℝ} (hlam : 0 < lam) :
    dualLamExt d lam ((s : ℤ) + 1) * ((d : ℝ) - 1 - (s : ℝ)) =
      dualLamExt d lam (s : ℤ) * ((d : ℝ) - 1 - (s : ℝ) + (s : ℝ) ^ 2 * lam) -
      dualLamExt d lam ((s : ℤ) - 1) * ((s : ℝ) ^ 2 * lam) +
      (s : ℝ) * lam * betaVal s lam -
      alphaMK d lam * betaVal s lam * (((d : ℝ) - 1) * betaVal s lam + (s : ℝ) * lam) := by
  have hLs : dualLamExt d lam (s : ℤ) = dualLam d lam s := by
    unfold dualLamExt
    rw [if_pos ⟨Int.natCast_nonneg s, by omega⟩]; simp
  by_cases hs0 : s = 0
  · subst hs0
    have hL1 : dualLamExt d lam 1 = dualLam d lam 1 := by
      unfold dualLamExt
      rw [if_pos ⟨by omega, by omega⟩]; simp
    rw [hLs]
    simp only [Nat.cast_zero, zero_add, sub_zero, sq, zero_mul, add_zero, mul_zero,
      betaVal, Int.cast_zero, mul_one, hL1]
    have h01 := dualLam_zero_sub_one d hd hlam
    have hmul := congrArg (· * ((d : ℝ) - 1)) h01
    linarith
  · by_cases hsd : s = d - 1
    · subst hsd
      have hdm1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hL_d1 : dualLam d lam (d - 1) = 0 := by simp [dualLam, dualLamDown]
      have hL_d2 : dualLamExt d lam (((d - 1 : ℕ) : ℤ) - 1) = dualLam d lam (d - 2) := by
        unfold dualLamExt
        rw [if_pos ⟨by omega, by omega⟩]
        have : (((d - 1 : ℕ) : ℤ) - 1).toNat = d - 2 := by omega
        rw [this]
      rw [hLs, hL_d1, hL_d2, hdm1]
      have hval : dualLam d lam (d - 2) =
          (lam + ((d - 1 : ℕ) : ℝ) * lam ^ 2 -
            alphaMK d lam * betaVal (d - 1 : ℕ) lam * betaVal d lam) /
            (((d - 1 : ℕ) : ℝ) * lam) := by
        unfold dualLam
        have : d - 1 - (d - 2) = 1 := by omega
        rw [this]; rfl
      rw [hval, hdm1]
      have hdm1_ne : (d : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have hlam_ne : lam ≠ 0 := ne_of_gt hlam
      unfold betaVal
      push_cast
      rw [hdm1]
      field_simp [hdm1_ne, hlam_ne]
      ring
    · have hs1 : 1 ≤ s := by omega
      have hs2 : s ≤ d - 2 := by omega
      have hLp1 : dualLamExt d lam ((s : ℤ) + 1) = dualLam d lam (s + 1) := by
        unfold dualLamExt
        rw [if_pos ⟨by omega, by omega⟩]
        have : ((s : ℤ) + 1).toNat = s + 1 := by omega
        rw [this]
      have hLm1 : dualLamExt d lam ((s : ℤ) - 1) = dualLam d lam (s - 1) := by
        unfold dualLamExt
        rw [if_pos ⟨by omega, by omega⟩]
        have : ((s : ℤ) - 1).toNat = s - 1 := by omega
        rw [this]
      rw [hLs, hLp1, hLm1]
      -- Unfold `dualLam d lam (s - 1)` directly via `dualLamDown`!
      set m := d - 2 - s
      have hm0 : d - 1 - (s + 1) = m := by omega
      have hm1 : d - 1 - s = m + 1 := by omega
      have hm2 : d - 1 - (s - 1) = m + 2 := by omega
      have hrec : dualLam d lam (s - 1) =
          (dualLam d lam s * (((d - 1 - s : ℕ) : ℝ) + (s : ℝ) ^ 2 * lam) -
            dualLam d lam (s + 1) * ((d - 1 - s : ℕ) : ℝ) +
            (s : ℝ) * lam * betaVal s lam -
            alphaMK d lam * betaVal s lam * (((d - 1 : ℕ) : ℝ) * betaVal s lam + (s : ℝ) * lam)) /
            ((s : ℝ) ^ 2 * lam) := by
        unfold dualLam
        rw [hm2, hm1, hm0]
        have hs_eq : d - 2 - m = s := by omega
        rw [dualLamDown]
        simp only [hs_eq, hm1]
      rw [hrec]
      have hden : (s : ℝ) ^ 2 * lam ≠ 0 := by positivity
      have hdm1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hdms : ((d - 1 - s : ℕ) : ℝ) = (d : ℝ) - 1 - (s : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      rw [hdm1, hdms]
      field_simp [hden]
      ring

/-- Expression `L(i, j, k)` from Eq. (9). -/
private noncomputable def Lval (d : ℕ) (lam : ℝ) (i j k : ℕ) : ℝ :=
  lam * (((i : ℝ) - (j : ℝ)) ^ 2 + 2 * (k : ℝ)) * (1 - (d : ℝ) * alphaMK d lam) +
  dualLamExt d lam ((i : ℤ) + k - 2) * (((i : ℝ) + k - 1) * (k : ℝ)) +
  dualLamExt d lam ((i : ℤ) + k - 1) * ((k : ℝ) + ((i : ℝ) + k) * ((j : ℝ) - (i : ℝ) - 2 * (k : ℝ))) +
  dualLamExt d lam ((i : ℤ) + k) * (((i : ℝ) + k) * ((i : ℝ) + k - (j : ℝ))) +
  dualLamExt d lam ((j : ℤ) + k - 2) * (((j : ℝ) + k - 1) * (k : ℝ)) +
  dualLamExt d lam ((j : ℤ) + k - 1) * ((k : ℝ) + ((j : ℝ) + k) * ((i : ℝ) - (j : ℝ) - 2 * (k : ℝ))) +
  dualLamExt d lam ((j : ℤ) + k) * (((j : ℝ) + k) * ((j : ℝ) + k - (i : ℝ)))

private lemma Lval_nonneg_and_eq_zero_iff (d : ℕ) (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    {i j k : ℕ} (hik : i + k ≤ d - 1) (hjk : j + k ≤ d - 1) :
    0 ≤ Lval d lam i j k ∧ (Lval d lam i j k = 0 ↔ i = j ∧ k = 0) := by
  have hFd_eq : ∀ s : ℕ, s ≤ d - 1 →
      FdVal d lam s = (s : ℝ) * (lam * (1 - (d : ℝ) * alphaMK d lam) +
        dualLamExt d lam (s : ℤ) - dualLamExt d lam ((s : ℤ) - 1)) := by
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0; simp [FdVal]
    · unfold FdVal
      rw [if_neg hs0]
      have h1 : dualLamExt d lam (s : ℤ) = dualLam d lam s := by
        unfold dualLamExt; rw [if_pos ⟨by omega, by omega⟩]; simp
      have h2 : dualLamExt d lam ((s : ℤ) - 1) = dualLam d lam (s - 1) := by
        unfold dualLamExt; rw [if_pos ⟨by omega, by omega⟩]
        have : ((s : ℤ) - 1).toNat = s - 1 := by omega
        rw [this]
      rw [h1, h2]
  have hk0 : ∀ a b : ℕ, a ≤ d - 1 → b ≤ d - 1 →
      Lval d lam a b 0 = ((b : ℝ) - (a : ℝ)) * (FdVal d lam b - FdVal d lam a) := by
    intro a b ha hb
    rw [hFd_eq a ha, hFd_eq b hb]
    unfold Lval
    simp only [Nat.cast_zero, add_zero, mul_zero, zero_add, sub_zero]
    ring
  have hstep : ∀ a b c : ℕ, a + (c + 1) ≤ d - 1 → b + (c + 1) ≤ d - 1 →
      Lval d lam a b (c + 1) - Lval d lam (a + 1) (b + 1) c =
        (FdVal d lam (a + c + 1) - FdVal d lam (a + c)) +
        (FdVal d lam (b + c + 1) - FdVal d lam (b + c)) := by
    intro a b c hac hbc
    rw [hFd_eq (a + c + 1) (by omega), hFd_eq (a + c) (by omega),
        hFd_eq (b + c + 1) (by omega), hFd_eq (b + c) (by omega)]
    unfold Lval
    have ha1 : ((a : ℤ) + ((c + 1 : ℕ) : ℤ) - 2) = ((a + c : ℕ) : ℤ) - 1 := by omega
    have ha2 : ((a : ℤ) + ((c + 1 : ℕ) : ℤ) - 1) = ((a + c : ℕ) : ℤ) := by omega
    have ha3 : ((a : ℤ) + ((c + 1 : ℕ) : ℤ)) = ((a + c + 1 : ℕ) : ℤ) := by omega
    have ha4 : (((a + 1 : ℕ) : ℤ) + (c : ℤ) - 2) = ((a + c : ℕ) : ℤ) - 1 := by omega
    have ha5 : (((a + 1 : ℕ) : ℤ) + (c : ℤ) - 1) = ((a + c : ℕ) : ℤ) := by omega
    have ha6 : (((a + 1 : ℕ) : ℤ) + (c : ℤ)) = ((a + c + 1 : ℕ) : ℤ) := by omega
    have ha7 : (((a + c + 1 : ℕ) : ℤ) - 1) = ((a + c : ℕ) : ℤ) := by omega
    have hb1 : ((b : ℤ) + ((c + 1 : ℕ) : ℤ) - 2) = ((b + c : ℕ) : ℤ) - 1 := by omega
    have hb2 : ((b : ℤ) + ((c + 1 : ℕ) : ℤ) - 1) = ((b + c : ℕ) : ℤ) := by omega
    have hb3 : ((b : ℤ) + ((c + 1 : ℕ) : ℤ)) = ((b + c + 1 : ℕ) : ℤ) := by omega
    have hb4 : (((b + 1 : ℕ) : ℤ) + (c : ℤ) - 2) = ((b + c : ℕ) : ℤ) - 1 := by omega
    have hb5 : (((b + 1 : ℕ) : ℤ) + (c : ℤ) - 1) = ((b + c : ℕ) : ℤ) := by omega
    have hb6 : (((b + 1 : ℕ) : ℤ) + (c : ℤ)) = ((b + c + 1 : ℕ) : ℤ) := by omega
    have hb7 : (((b + c + 1 : ℕ) : ℤ) - 1) = ((b + c : ℕ) : ℤ) := by omega
    rw [ha1, ha2, ha3, ha4, ha5, ha6, ha7, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
    push_cast; ring
  -- Induction on `k`!
  induction k generalizing i j with
  | zero =>
    rw [hk0 i j (by omega) (by omega)]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hF := prove_claim_7 d hd lam hlam i j hlt (by omega)
      have hji : (0 : ℝ) < (j : ℝ) - (i : ℝ) := by
        have : (i : ℝ) < (j : ℝ) := by exact_mod_cast hlt
        linarith
      have hpos : 0 < ((j : ℝ) - (i : ℝ)) * (FdVal d lam j - FdVal d lam i) :=
        mul_pos hji (by linarith)
      exact ⟨le_of_lt hpos, ⟨fun h => by linarith, fun ⟨h, _⟩ => by omega⟩⟩
    · simp
    · have hF := prove_claim_7 d hd lam hlam j i hgt (by omega)
      have hji : (j : ℝ) - (i : ℝ) < 0 := by
        have : (j : ℝ) < (i : ℝ) := by exact_mod_cast hgt
        linarith
      have hpos : 0 < ((j : ℝ) - (i : ℝ)) * (FdVal d lam j - FdVal d lam i) :=
        mul_pos_of_neg_of_neg hji (by linarith)
      exact ⟨le_of_lt hpos, ⟨fun h => by linarith, fun ⟨h, _⟩ => by omega⟩⟩
  | succ k ih =>
    have hprev := (ih (i := i + 1) (j := j + 1) (by omega) (by omega)).1
    have hst := hstep i j k hik hjk
    have hF1 := prove_claim_7 d hd lam hlam (i + k) (i + k + 1) (by omega) (by omega)
    have hF2 := prove_claim_7 d hd lam hlam (j + k) (j + k + 1) (by omega) (by omega)
    have hpos : 0 < Lval d lam i j (k + 1) := by linarith
    exact ⟨le_of_lt hpos, ⟨fun h => by linarith, fun ⟨_, h⟩ => by omega⟩⟩

/-- Dual LP slack for matching free-neighborhood configuration (i, j, k)`. -/
private noncomputable def alphaBarM (d i j k : ℕ) (lam : ℝ) : ℝ :=
  lamMatchPolyFreeDeriv i j k lam / (2 * ((d - 1 : ℕ) : ℝ) * (lam + matchPolyFree i j k lam))

private noncomputable def dualSlackM (d i j k : ℕ) (lam : ℝ) : ℝ :=
  alphaMK d lam - alphaBarM d i j k lam +
    ∑ t ∈ Finset.range (d - 1),
      dualLam d lam t *
        ((gammaFFormula d i j k lam t + gammaFFormula d j i k lam t -
          gammaEFormula i j k lam t - gammaEFormula j i k lam t) / 2)

private lemma sum_range_ite_dualLam (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (c : ℤ) (v : ℝ)
    (hbd : (0 ≤ c ∧ c ≤ (d - 1 : ℤ)) ∨ v = 0) :
    ∑ t ∈ Finset.range (d - 1), dualLam d lam t * (if (t : ℤ) = c then v else 0) =
      dualLamExt d lam c * v := by
  -- Extend range from `d - 1` to `d` using `dualLam d lam (d - 1) = 0`!
  have hext : ∑ t ∈ Finset.range (d - 1), dualLam d lam t * (if (t : ℤ) = c then v else 0) =
      ∑ t ∈ Finset.range d, dualLam d lam t * (if (t : ℤ) = c then v else 0) := by
    have hd_eq : d = (d - 1) + 1 := by omega
    conv_rhs => arg 1; rw [hd_eq]
    rw [Finset.sum_range_succ]
    have h0 : dualLam d lam (d - 1) = 0 := by simp [dualLam, dualLamDown]
    rw [h0, zero_mul, add_zero]
  rw [hext]
  rcases hbd with ⟨hc0, hc1⟩ | rfl
  · have hmem : c.toNat ∈ Finset.range d := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single c.toNat]
    · have hc_eq : (c.toNat : ℤ) = c := Int.toNat_of_nonneg hc0
      rw [if_pos hc_eq]
      unfold dualLamExt
      rw [if_pos ⟨hc0, hc1⟩]
    · intro t _ hne
      have hne' : (t : ℤ) ≠ c := by omega
      simp [hne']
    · intro hnot; exact (hnot hmem).elim
  · simp

private lemma dualSlackM_eq_Lval (d : ℕ) (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    {i j k : ℕ} (hik : i + k ≤ d - 1) (hjk : j + k ≤ d - 1) :
    2 * ((d - 1 : ℕ) : ℝ) * (lam + matchPolyFree i j k lam) * dualSlackM d i j k lam =
      lam * Lval d lam i j k := by
  have hMpos : 0 < lam + matchPolyFree i j k lam := by
    unfold matchPolyFree
    have hk : 0 ≤ (k : ℝ) ^ 2 + (k : ℝ) * ((i : ℝ) + (j : ℝ) - 1) + (i : ℝ) * (j : ℝ) := by
      cases k with
      | zero => simp; positivity
      | succ k' =>
        have hk1 : (1 : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k'
        have hi0 : (0 : ℝ) ≤ (i : ℝ) := by positivity
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := by positivity
        nlinarith
    positivity
  have hdm1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
    have : 0 < d - 1 := by omega
    positivity
  have hMsym : matchPolyFree j i k lam = matchPolyFree i j k lam := by
    unfold matchPolyFree; ring
  have hdm1_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hdm2_cast : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
  -- Simplify (d - 1) * (lam + M) * (gammaFFormula d a b k lam t - gammaEFormula a b k lam t)`:
  have hterm : ∀ a b : ℕ, a + k ≤ d - 1 → b + k ≤ d - 1 →
      ∑ t ∈ Finset.range (d - 1),
        dualLam d lam t *
          (((d - 1 : ℕ) : ℝ) * (lam + matchPolyFree a b k lam) *
            (gammaFFormula d a b k lam t - gammaEFormula a b k lam t)) =
      (dualLam d lam 0 - dualLam d lam 1) *
        ((a : ℝ) * lam * betaVal ((b : ℤ) + k) lam + (k : ℝ) * lam * betaVal ((b : ℤ) + k - 1) lam -
          ((d - 1 : ℕ) : ℝ) * lam) +
      dualLamExt d lam ((a : ℤ) + k - 2) * (((a : ℝ) + k - 1) * (k : ℝ) * lam) +
      dualLamExt d lam ((a : ℤ) + k - 1) *
        (((d : ℝ) - a - k) * (k : ℝ) * lam + ((a : ℝ) + k) * (b : ℝ) * lam - ((d - 1 : ℕ) : ℝ) * (k : ℝ) * lam) +
      dualLamExt d lam ((a : ℤ) + k) *
        (((d : ℝ) - 1 - a - k) * (b : ℝ) * lam + ((a : ℝ) + k) - ((d - 1 : ℕ) : ℝ) * betaVal b lam) +
      dualLamExt d lam ((a : ℤ) + k + 1) * ((d : ℝ) - 1 - a - k) := by
    intro a b hak hbk
    have hMab : 0 < lam + matchPolyFree a b k lam := by
      unfold matchPolyFree
      have hk : 0 ≤ (k : ℝ) ^ 2 + (k : ℝ) * ((a : ℝ) + (b : ℝ) - 1) + (a : ℝ) * (b : ℝ) := by
        cases k with
        | zero => simp; positivity
        | succ k' =>
          have hk1 : (1 : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k'
          have ha0 : (0 : ℝ) ≤ (a : ℝ) := by positivity
          have hb0 : (0 : ℝ) ≤ (b : ℝ) := by positivity
          nlinarith
      positivity
    have hinner : ∀ t ∈ Finset.range (d - 1),
        dualLam d lam t *
          (((d - 1 : ℕ) : ℝ) * (lam + matchPolyFree a b k lam) *
            (gammaFFormula d a b k lam t - gammaEFormula a b k lam t)) =
        dualLam d lam t * (if (t : ℤ) = 0 then
          ((a : ℝ) * lam * betaVal ((b : ℤ) + k) lam + (k : ℝ) * lam * betaVal ((b : ℤ) + k - 1) lam -
            ((d - 1 : ℕ) : ℝ) * lam) else 0) +
        dualLam d lam t * (if (t : ℤ) = 1 then
          -(((a : ℝ) * lam * betaVal ((b : ℤ) + k) lam + (k : ℝ) * lam * betaVal ((b : ℤ) + k - 1) lam -
            ((d - 1 : ℕ) : ℝ) * lam)) else 0) +
        dualLam d lam t * (if (t : ℤ) = (a : ℤ) + k - 2 then (((a : ℝ) + k - 1) * (k : ℝ) * lam) else 0) +
        dualLam d lam t * (if (t : ℤ) = (a : ℤ) + k - 1 then
          (((d : ℝ) - a - k) * (k : ℝ) * lam + ((a : ℝ) + k) * (b : ℝ) * lam -
            ((d - 1 : ℕ) : ℝ) * (k : ℝ) * lam) else 0) +
        dualLam d lam t * (if (t : ℤ) = (a : ℤ) + k then
          (((d : ℝ) - 1 - a - k) * (b : ℝ) * lam + ((a : ℝ) + k) -
            ((d - 1 : ℕ) : ℝ) * betaVal b lam) else 0) +
        dualLam d lam t * (if (t : ℤ) = (a : ℤ) + k + 1 then ((d : ℝ) - 1 - a - k) else 0) := by
      intro t _
      unfold gammaFFormula gammaEFormula
      have hMne := ne_of_gt hMab
      have hdne := ne_of_gt hdm1_pos
      have hsimp : ((d - 1 : ℕ) : ℝ) * (lam + matchPolyFree a b k lam) *
          (1 / (((d - 1 : ℕ) : ℝ) * (lam + matchPolyFree a b k lam)) *
            ((if (t : ℤ) = 0 then (a : ℝ) * lam * betaVal ((b : ℤ) + k) lam + (k : ℝ) * lam * betaVal ((b : ℤ) + k - 1) lam else 0) +
             (if (t : ℤ) = 1 then ((d - 1 : ℕ) : ℝ) * lam + ((d - 2 : ℕ) : ℝ) * ((a : ℝ) * lam * betaVal ((b : ℤ) + k) lam + (k : ℝ) * lam * betaVal ((b : ℤ) + k - 1) lam) else 0) +
             (if (t : ℤ) = (a : ℤ) + k - 2 then ((a : ℝ) + k - 1) * (k : ℝ) * lam else 0) +
             (if (t : ℤ) = (a : ℤ) + k - 1 then ((d : ℝ) - a - k) * (k : ℝ) * lam + ((a : ℝ) + k) * (b : ℝ) * lam else 0) +
             (if (t : ℤ) = (a : ℤ) + k then ((d : ℝ) - 1 - a - k) * (b : ℝ) * lam + ((a : ℝ) + k) else 0) +
             (if (t : ℤ) = (a : ℤ) + k + 1 then (d : ℝ) - 1 - a - k else 0)) -
           1 / (lam + matchPolyFree a b k lam) *
            ((if (t : ℤ) = 0 then lam else 0) +
             (if (t : ℤ) = 1 then (a : ℝ) * lam * betaVal ((b : ℤ) + k) lam + (k : ℝ) * lam * betaVal ((b : ℤ) + k - 1) lam else 0) +
             (if (t : ℤ) = (a : ℤ) + k then betaVal b lam else 0) +
             (if (t : ℤ) = (a : ℤ) + k - 1 then (k : ℝ) * lam else 0))) =
          ((if (t : ℤ) = 0 then (a : ℝ) * lam * betaVal ((b : ℤ) + k) lam + (k : ℝ) * lam * betaVal ((b : ℤ) + k - 1) lam else 0) +
           (if (t : ℤ) = 1 then ((d - 1 : ℕ) : ℝ) * lam + ((d - 2 : ℕ) : ℝ) * ((a : ℝ) * lam * betaVal ((b : ℤ) + k) lam + (k : ℝ) * lam * betaVal ((b : ℤ) + k - 1) lam) else 0) +
           (if (t : ℤ) = (a : ℤ) + k - 2 then ((a : ℝ) + k - 1) * (k : ℝ) * lam else 0) +
           (if (t : ℤ) = (a : ℤ) + k - 1 then ((d : ℝ) - a - k) * (k : ℝ) * lam + ((a : ℝ) + k) * (b : ℝ) * lam else 0) +
           (if (t : ℤ) = (a : ℤ) + k then ((d : ℝ) - 1 - a - k) * (b : ℝ) * lam + ((a : ℝ) + k) else 0) +
           (if (t : ℤ) = (a : ℤ) + k + 1 then (d : ℝ) - 1 - a - k else 0)) -
          ((d - 1 : ℕ) : ℝ) *
            ((if (t : ℤ) = 0 then lam else 0) +
             (if (t : ℤ) = 1 then (a : ℝ) * lam * betaVal ((b : ℤ) + k) lam + (k : ℝ) * lam * betaVal ((b : ℤ) + k - 1) lam else 0) +
             (if (t : ℤ) = (a : ℤ) + k then betaVal b lam else 0) +
             (if (t : ℤ) = (a : ℤ) + k - 1 then (k : ℝ) * lam else 0)) := by
        field_simp [hMne, hdne]
      rw [hsimp]
      set W := (a : ℝ) * lam * betaVal ((b : ℤ) + k) lam + (k : ℝ) * lam * betaVal ((b : ℤ) + k - 1) lam
      rw [hdm1_cast, hdm2_cast]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [sum_range_ite_dualLam d hd lam 0 _ (Or.inl ⟨by omega, by omega⟩),
        sum_range_ite_dualLam d hd lam 1 _ (Or.inl ⟨by omega, by omega⟩),
        sum_range_ite_dualLam d hd lam ((a : ℤ) + k - 2) _ (by
          by_cases h2 : 2 ≤ a + k
          · exact Or.inl ⟨by omega, by omega⟩
          · right
            have hcases : (a = 0 ∧ k = 0) ∨ (a = 1 ∧ k = 0) ∨ (a = 0 ∧ k = 1) := by omega
            rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp),
        sum_range_ite_dualLam d hd lam ((a : ℤ) + k - 1) _ (by
          by_cases h1 : 1 ≤ a + k
          · exact Or.inl ⟨by omega, by omega⟩
          · right
            have : a = 0 ∧ k = 0 := by omega
            rcases this with ⟨rfl, rfl⟩; simp),
        sum_range_ite_dualLam d hd lam ((a : ℤ) + k) _ (Or.inl ⟨by omega, by omega⟩),
        sum_range_ite_dualLam d hd lam ((a : ℤ) + k + 1) _ (by
          by_cases hlast : a + k = d - 1
          · right
            have : (a : ℝ) + (k : ℝ) = (d : ℝ) - 1 := by
              have hnat : (a + k : ℕ) = d - 1 := hlast
              have hreal : ((a + k : ℕ) : ℝ) = ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
              rw [hdm1_cast] at hreal; push_cast at hreal; exact hreal
            linarith
          · exact Or.inl ⟨by omega, by omega⟩)]
    have hL0 : dualLamExt d lam 0 = dualLam d lam 0 := by
      unfold dualLamExt; rw [if_pos ⟨by omega, by omega⟩]; simp
    have hL1 : dualLamExt d lam 1 = dualLam d lam 1 := by
      unfold dualLamExt; rw [if_pos ⟨by omega, by omega⟩]; simp
    rw [hL0, hL1]; ring
  -- Expand `dualSlackM`:
  unfold dualSlackM alphaBarM
  have hMne := ne_of_gt hMpos
  have hdne := ne_of_gt hdm1_pos
  have h1 : 2 * ((d - 1 : ℕ) : ℝ) * (lam + matchPolyFree i j k lam) *
      (alphaMK d lam - lamMatchPolyFreeDeriv i j k lam / (2 * ((d - 1 : ℕ) : ℝ) * (lam + matchPolyFree i j k lam)) +
        ∑ t ∈ Finset.range (d - 1), dualLam d lam t *
          ((gammaFFormula d i j k lam t + gammaFFormula d j i k lam t -
            gammaEFormula i j k lam t - gammaEFormula j i k lam t) / 2)) =
      2 * ((d - 1 : ℕ) : ℝ) * (lam + matchPolyFree i j k lam) * alphaMK d lam -
        lamMatchPolyFreeDeriv i j k lam +
      (∑ t ∈ Finset.range (d - 1), dualLam d lam t *
        (((d - 1 : ℕ) : ℝ) * (lam + matchPolyFree i j k lam) *
          (gammaFFormula d i j k lam t - gammaEFormula i j k lam t))) +
      (∑ t ∈ Finset.range (d - 1), dualLam d lam t *
        (((d - 1 : ℕ) : ℝ) * (lam + matchPolyFree j i k lam) *
          (gammaFFormula d j i k lam t - gammaEFormula j i k lam t))) := by
    rw [mul_add, mul_sub, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
    have hfrac : 2 * ((d - 1 : ℕ) : ℝ) * (lam + matchPolyFree i j k lam) *
        (lamMatchPolyFreeDeriv i j k lam / (2 * ((d - 1 : ℕ) : ℝ) * (lam + matchPolyFree i j k lam))) =
        lamMatchPolyFreeDeriv i j k lam := by field_simp [hMne, hdne]
    rw [hfrac]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hMsym]; ring
  rw [h1, hterm i j hik hjk, hterm j i hjk hik, dualLam_zero_sub_one d hd hlam]
  have heq8_i := dualLamExt_eq8 d (i + k) hd hik hlam
  have heq8_j := dualLamExt_eq8 d (j + k) hd hjk hlam
  have hci1 : (((i + k : ℕ) : ℤ) + 1) = (i : ℤ) + k + 1 := by omega
  have hci2 : (((i + k : ℕ) : ℤ)) = (i : ℤ) + k := by omega
  have hci3 : (((i + k : ℕ) : ℤ) - 1) = (i : ℤ) + k - 1 := by omega
  have hcj1 : (((j + k : ℕ) : ℤ) + 1) = (j : ℤ) + k + 1 := by omega
  have hcj2 : (((j + k : ℕ) : ℤ)) = (j : ℤ) + k := by omega
  have hcj3 : (((j + k : ℕ) : ℤ) - 1) = (j : ℤ) + k - 1 := by omega
  rw [hci1, hci3, hci2] at heq8_i
  rw [hcj1, hcj3, hcj2] at heq8_j
  have hsub_i : (d : ℝ) - 1 - ((i + k : ℕ) : ℝ) = (d : ℝ) - 1 - (i : ℝ) - (k : ℝ) := by push_cast; ring
  have hsub_j : (d : ℝ) - 1 - ((j + k : ℕ) : ℝ) = (d : ℝ) - 1 - (j : ℝ) - (k : ℝ) := by push_cast; ring
  rw [hsub_i] at heq8_i
  rw [hsub_j] at heq8_j
  rw [heq8_i, heq8_j]
  unfold Lval matchPolyFree lamMatchPolyFreeDeriv betaVal
  rw [hdm1_cast]
  push_cast
  ring

/-- Helper: sum of ((H.erase s(u, v)).card : ℝ) * lam ^ H.card` over `localMatchings G u v H_ext`
    equals `lamMatchPolyFreeDeriv i j k lam`. -/
private lemma localMatchings_incident_sum
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v)
    {H_ext : Finset (Sym2 V)} (hHext : IsMatching G H_ext)
    (hdisj : ∀ e' ∈ H_ext, u ∉ e' ∧ v ∉ e')
    (lam : ℝ) :
    ∑ H ∈ localMatchings G u v H_ext, ((H.erase s(u, v)).card : ℝ) * lam ^ H.card =
      lamMatchPolyFreeDeriv
        (freeLeftVerts G u v H_ext).card
        (freeRightVerts G u v H_ext).card
        (freeCommonVerts G u v H_ext).card lam := by
  rw [localMatchings_decompose G huv hHext hdisj]
  set Lf := freeLeftVerts G u v H_ext
  set Rf := freeRightVerts G u v H_ext
  set Kf := freeCommonVerts G u v H_ext
  have huv_ne : u ≠ v := huv.ne
  have hDisj_RK : Disjoint Rf Kf := by
    rw [Finset.disjoint_left]; intro x hxR hxK
    simp only [Rf, freeRightVerts, Kf, freeCommonVerts, sideNeighbors, Finset.mem_filter,
      Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hxR hxK
    exact hxR.2.2 hxK.1.1.2
  have hcard_RK : (Rf ∪ Kf).card = Rf.card + Kf.card := Finset.card_union_of_disjoint hDisj_RK
  have hL_ne_v : ∀ l ∈ Lf, l ≠ v := fun l hl =>
    (Finset.mem_erase.mp (Finset.mem_filter.mp hl).1).1
  have hR_ne_u : ∀ r ∈ Rf, r ≠ u := fun r hr =>
    (Finset.mem_erase.mp (Finset.mem_filter.mp hr).1).1
  have hK_ne_uv : ∀ w ∈ Kf, w ≠ v ∧ w ≠ u := fun w hw =>
    ⟨(Finset.mem_erase.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hw).1).1).1,
     (Finset.mem_erase.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hw).1).2).1⟩
  have hRK_ne_u : ∀ r ∈ Rf ∪ Kf, r ≠ u := fun r hr => by
    rcases Finset.mem_union.mp hr with hrR | hrK
    · exact hR_ne_u r hrR
    · exact (hK_ne_uv r hrK).2
  have hne_uv_L : ∀ l : V, l ≠ v → s(u, v) ≠ s(u, l) := fun l hlv hEq => hlv (sym2_pair_inj hEq).symm
  have hne_uv_R : ∀ r : V, r ≠ u → s(u, v) ≠ s(v, r) := fun r hru hEq => by
    rw [Sym2.eq_swap (a := u) (b := v)] at hEq
    exact hru (sym2_pair_inj hEq).symm
  have hne_LR : ∀ l r : V, l ≠ v → r ≠ u → s(u, l) ≠ s(v, r) := fun l r _ hru hEq => by
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact huv_ne h1
    · exact hru h1.symm
  have hR_sum : ∑ r ∈ Rf, (({s(v, r)} : Finset (Sym2 V)).erase s(u, v)).card * lam ^ ({s(v, r)} : Finset (Sym2 V)).card =
      (Rf.card : ℝ) * lam := by
    have h1 : ∀ r ∈ Rf, (({s(v, r)} : Finset (Sym2 V)).erase s(u, v)).card * lam ^ ({s(v, r)} : Finset (Sym2 V)).card =
        lam := by
      intro r hr
      rw [Finset.erase_eq_of_notMem (by simp [hne_uv_R r (hR_ne_u r hr)]), Finset.card_singleton,
        Nat.cast_one, one_mul, pow_one]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  have hK_sum : ∑ w ∈ Kf, (({s(v, w)} : Finset (Sym2 V)).erase s(u, v)).card * lam ^ ({s(v, w)} : Finset (Sym2 V)).card =
      (Kf.card : ℝ) * lam := by
    have h1 : ∀ w ∈ Kf, (({s(v, w)} : Finset (Sym2 V)).erase s(u, v)).card * lam ^ ({s(v, w)} : Finset (Sym2 V)).card =
        lam := by
      intro w hw
      rw [Finset.erase_eq_of_notMem (by simp [hne_uv_R w (hK_ne_uv w hw).2]), Finset.card_singleton,
        Nat.cast_one, one_mul, pow_one]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  have hS3a : ∑ l ∈ Lf,
      ((({s(u, l)} : Finset (Sym2 V)).erase s(u, v)).card * lam ^ ({s(u, l)} : Finset (Sym2 V)).card +
        ∑ r ∈ Rf ∪ Kf, (({s(u, l), s(v, r)} : Finset (Sym2 V)).erase s(u, v)).card *
          lam ^ ({s(u, l), s(v, r)} : Finset (Sym2 V)).card) =
      (Lf.card : ℝ) * (lam + 2 * ((Rf.card : ℝ) + (Kf.card : ℝ)) * lam ^ 2) := by
    have h1 : ∀ l ∈ Lf,
        (({s(u, l)} : Finset (Sym2 V)).erase s(u, v)).card * lam ^ ({s(u, l)} : Finset (Sym2 V)).card +
        ∑ r ∈ Rf ∪ Kf, (({s(u, l), s(v, r)} : Finset (Sym2 V)).erase s(u, v)).card *
          lam ^ ({s(u, l), s(v, r)} : Finset (Sym2 V)).card =
        lam + 2 * ((Rf.card : ℝ) + (Kf.card : ℝ)) * lam ^ 2 := by
      intro l hl
      rw [Finset.erase_eq_of_notMem (by simp [hne_uv_L l (hL_ne_v l hl)]), Finset.card_singleton,
        Nat.cast_one, one_mul, pow_one]
      have h2 : ∀ r ∈ Rf ∪ Kf, (({s(u, l), s(v, r)} : Finset (Sym2 V)).erase s(u, v)).card *
          lam ^ ({s(u, l), s(v, r)} : Finset (Sym2 V)).card = 2 * lam ^ 2 := by
        intro r hr
        rw [Finset.erase_eq_of_notMem (by simp [hne_uv_L l (hL_ne_v l hl), hne_uv_R r (hRK_ne_u r hr)]),
          Finset.card_pair (hne_LR l r (hL_ne_v l hl) (hRK_ne_u r hr))]
        norm_num
      rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, hcard_RK]
      push_cast; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  have hS3b : ∑ w ∈ Kf,
      ((({s(u, w)} : Finset (Sym2 V)).erase s(u, v)).card * lam ^ ({s(u, w)} : Finset (Sym2 V)).card +
        ∑ r ∈ (Rf ∪ Kf).erase w, (({s(u, w), s(v, r)} : Finset (Sym2 V)).erase s(u, v)).card *
          lam ^ ({s(u, w), s(v, r)} : Finset (Sym2 V)).card) =
      (Kf.card : ℝ) * (lam + 2 * ((Rf.card : ℝ) + (Kf.card : ℝ) - 1) * lam ^ 2) := by
    have h1 : ∀ w ∈ Kf,
        (({s(u, w)} : Finset (Sym2 V)).erase s(u, v)).card * lam ^ ({s(u, w)} : Finset (Sym2 V)).card +
        ∑ r ∈ (Rf ∪ Kf).erase w, (({s(u, w), s(v, r)} : Finset (Sym2 V)).erase s(u, v)).card *
          lam ^ ({s(u, w), s(v, r)} : Finset (Sym2 V)).card =
        lam + 2 * ((Rf.card : ℝ) + (Kf.card : ℝ) - 1) * lam ^ 2 := by
      intro w hw
      rw [Finset.erase_eq_of_notMem (by simp [hne_uv_L w (hK_ne_uv w hw).1]), Finset.card_singleton,
        Nat.cast_one, one_mul, pow_one]
      have h2 : ∀ r ∈ (Rf ∪ Kf).erase w, (({s(u, w), s(v, r)} : Finset (Sym2 V)).erase s(u, v)).card *
          lam ^ ({s(u, w), s(v, r)} : Finset (Sym2 V)).card = 2 * lam ^ 2 := by
        intro r hr
        have hr' := (Finset.mem_erase.mp hr).2
        rw [Finset.erase_eq_of_notMem (by simp [hne_uv_L w (hK_ne_uv w hw).1, hne_uv_R r (hRK_ne_u r hr')]),
          Finset.card_pair (hne_LR w r (hK_ne_uv w hw).1 (hRK_ne_u r hr'))]
        norm_num
      have hwU : w ∈ Rf ∪ Kf := Finset.mem_union_right _ hw
      have hcardE : (((Rf ∪ Kf).erase w).card : ℝ) = (Rf.card : ℝ) + (Kf.card : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem hwU, hcard_RK]
        have hpos : 1 ≤ Rf.card + Kf.card := by
          have : 0 < Kf.card := Finset.card_pos.mpr ⟨w, hw⟩
          omega
        rw [Nat.cast_sub hpos]; push_cast; ring
      rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, hcardE]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  rw [hR_sum, hK_sum, hS3a, hS3b]
  simp only [Finset.erase_empty, Finset.card_empty, Nat.cast_zero, zero_mul, Finset.erase_singleton,
    zero_add]
  unfold lamMatchPolyFreeDeriv
  ring

/-- Fiberwise decomposition of `matchings G` relative to an oriented edge (u, v)`. -/
private lemma matchings_fiber_sum
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (f : Finset (Sym2 V) → ℝ) :
    ∑ M ∈ matchings G, f M =
      ∑ H_ext ∈ (matchings G).filter (fun H => ∀ e' ∈ H, u ∉ e' ∧ v ∉ e'),
        ∑ H ∈ localMatchings G u v H_ext, f (H_ext ∪ H) := by
  let extSet := (matchings G).filter (fun H => ∀ e' ∈ H, u ∉ e' ∧ v ∉ e')
  let proj : Finset (Sym2 V) → Finset (Sym2 V) := fun M => M.filter (fun e' => u ∉ e' ∧ v ∉ e')
  have hmaps : ∀ M ∈ matchings G, proj M ∈ extSet := by
    intro M hM
    have hM_m := (Finset.mem_filter.mp hM).2
    simp only [extSet, proj, matchings, Finset.mem_filter, Finset.mem_powerset, IsMatching]
    refine ⟨⟨(Finset.filter_subset _ _).trans hM_m.1, (Finset.filter_subset _ _).trans hM_m.1, ?_⟩,
      fun e' he' => he'.2⟩
    intro e1 he1 e2 he2 x hx1 hx2
    exact hM_m.2 e1 he1.1 e2 he2.1 x hx1 hx2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun H_ext hHext => ?_
  obtain ⟨hHext_in, hHext_disj⟩ := Finset.mem_filter.mp hHext
  have hHext_m : IsMatching G H_ext := (Finset.mem_filter.mp hHext_in).2
  refine Finset.sum_bij (fun M _ => M.filter (fun e' => u ∈ e' ∨ v ∈ e')) ?_ ?_ ?_ ?_
  · intro M hM
    obtain ⟨hM_in, hM_proj⟩ := Finset.mem_filter.mp hM
    have hM_m : IsMatching G M := (Finset.mem_filter.mp hM_in).2
    have huni : H_ext ∪ M.filter (fun e' => u ∈ e' ∨ v ∈ e') = M := by
      rw [← hM_proj]
      ext e'; simp only [proj, Finset.mem_union, Finset.mem_filter]; tauto
    simp only [localMatchings, matchings, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨⟨(Finset.filter_subset _ _).trans hM_m.1,
      ⟨(Finset.filter_subset _ _).trans hM_m.1, ?_⟩⟩,
      fun e' he' => he'.2, ?_⟩
    · intro e1 he1 e2 he2 x hx1 hx2
      exact hM_m.2 e1 (Finset.mem_filter.mp he1).1 e2 (Finset.mem_filter.mp he2).1 x hx1 hx2
    · rw [huni]; exact hM_m
  · intro M1 hM1 M2 hM2 hEq
    have h1 := (Finset.mem_filter.mp hM1).2
    have h2 := (Finset.mem_filter.mp hM2).2
    ext e'
    by_cases h : u ∈ e' ∨ v ∈ e'
    · have := Finset.ext_iff.mp hEq e'
      simpa [h] using this
    · have := Finset.ext_iff.mp (h1.trans h2.symm) e'
      have h' : u ∉ e' ∧ v ∉ e' := by tauto
      simpa [proj, h'] using this
  · intro H hH
    simp only [localMatchings, matchings, Finset.mem_filter, Finset.mem_powerset] at hH
    obtain ⟨_, hH_uv, hU_m⟩ := hH
    refine ⟨H_ext ∪ H, ?_, ?_⟩
    · simp only [Finset.mem_filter, matchings, Finset.mem_powerset]
      refine ⟨⟨hU_m.1, hU_m⟩, ?_⟩
      ext e'; simp only [proj, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨he | he, hno⟩
        · exact he
        · have := hH_uv e' he; tauto
      · intro he; exact ⟨Or.inl he, hHext_disj e' he⟩
    · ext e'; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨he | he, huv⟩
        · have := hHext_disj e' he; tauto
        · exact he
      · intro he; exact ⟨Or.inr he, hH_uv e' he⟩
  · intro M hM
    have hM_proj := (Finset.mem_filter.mp hM).2
    congr 1
    rw [← hM_proj]
    ext e'; simp only [proj, Finset.mem_union, Finset.mem_filter]; tauto

private def ordEdges {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (V × V) :=
  (Finset.univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2)

private def extMatchings {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : Finset (Finset (Sym2 V)) :=
  (matchings G).filter (fun H => ∀ e' ∈ H, u ∉ e' ∧ v ∉ e')

private noncomputable def fiberWeight {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (H_ext : Finset (Sym2 V)) (lam : ℝ) : ℝ :=
  lam ^ H_ext.card *
    (lam + matchPolyFree (freeLeftVerts G u v H_ext).card
      (freeRightVerts G u v H_ext).card (freeCommonVerts G u v H_ext).card lam)

private lemma thm3_ordEdges_card
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (ordEdges G).card = 2 * G.edgeFinset.card := by
  have hmaps : ∀ p ∈ ordEdges G, s(p.1, p.2) ∈ G.edgeFinset := fun p hp =>
    SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hper : ∀ e ∈ G.edgeFinset, ((ordEdges G).filter (fun p => s(p.1, p.2) = e)).card = 2 := by
    intro e he
    have hadj := SimpleGraph.mem_edgeFinset.mp he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : G.Adj x y := hadj
      have hEq : (ordEdges G).filter (fun p => s(p.1, p.2) = s(x, y)) = {(x, y), (y, x)} := by
        ext ⟨u, v⟩
        simp only [ordEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        constructor
        · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hxy, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨hxy.symm, Or.inr ⟨rfl, rfl⟩⟩
      rw [hEq, Finset.card_pair]
      intro h; exact hxy.ne (Prod.mk.inj h).1
  rw [Finset.sum_congr rfl hper, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma thm3_sum_alpha
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hd2 : 2 ≤ d) (hreg : G.IsRegularOfDegree d)
    {lam : ℝ} (hlam : 0 < lam) :
    ∑ p ∈ ordEdges G, ∑ H_ext ∈ extMatchings G p.1 p.2,
      fiberWeight G p.1 p.2 H_ext lam *
        alphaBarM d (freeLeftVerts G p.1 p.2 H_ext).card
          (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam =
      2 * (G.edgeFinset.card : ℝ) * matchPoly G lam * edgeOccFrac G lam := by
  have hE_pos : 0 < G.edgeFinset.card := by
    obtain ⟨v0⟩ := ‹Nonempty V›
    have hcard : (G.neighborFinset v0).card = d := hreg v0
    obtain ⟨v1, hv1⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v0).card)
    exact Finset.card_pos.mpr ⟨s(v0, v1), SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset G v0 v1).mp hv1)⟩
  have hMG_pos : 0 < matchPoly G lam := matchPoly_pos G (le_of_lt hlam)
  have h1 : ∀ p ∈ ordEdges G, ∑ H_ext ∈ extMatchings G p.1 p.2,
      fiberWeight G p.1 p.2 H_ext lam *
        alphaBarM d (freeLeftVerts G p.1 p.2 H_ext).card
          (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam =
      (1 / (2 * ((d - 1 : ℕ) : ℝ))) *
        ∑ M ∈ matchings G,
          ((M.filter (fun h => h ≠ s(p.1, p.2) ∧ (p.1 ∈ h ∨ p.2 ∈ h))).card : ℝ) * lam ^ M.card := by
    intro ⟨u, v⟩ hp
    have huv : G.Adj u v := (Finset.mem_filter.mp hp).2
    rw [matchings_fiber_sum G u v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun H_ext hHext => ?_
    obtain ⟨hHext_in, hHext_disj⟩ := Finset.mem_filter.mp hHext
    have hHext_m := (Finset.mem_filter.mp hHext_in).2
    have hMpos : 0 < lam + matchPolyFree (freeLeftVerts G u v H_ext).card
        (freeRightVerts G u v H_ext).card (freeCommonVerts G u v H_ext).card lam := by
      rw [← localMatchings_partition G huv hHext_m hHext_disj lam]
      exact localMatchings_partition_pos G huv hHext_m hHext_disj hlam
    have hdm1_ne : ((d - 1 : ℕ) : ℝ) ≠ 0 := by
      have : 0 < d - 1 := by omega
      positivity
    have hMne := ne_of_gt hMpos
    have hL : fiberWeight G u v H_ext lam * alphaBarM d (freeLeftVerts G u v H_ext).card
        (freeRightVerts G u v H_ext).card (freeCommonVerts G u v H_ext).card lam =
        (1 / (2 * ((d - 1 : ℕ) : ℝ))) *
          (lam ^ H_ext.card * lamMatchPolyFreeDeriv (freeLeftVerts G u v H_ext).card
            (freeRightVerts G u v H_ext).card (freeCommonVerts G u v H_ext).card lam) := by
      unfold fiberWeight alphaBarM
      field_simp [hMne, hdm1_ne]
    rw [hL, ← localMatchings_incident_sum G huv hHext_m hHext_disj lam, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun H hH => ?_
    have hH_uv := (Finset.mem_filter.mp hH).2.1
    have hdisj : Disjoint H_ext H := by
      rw [Finset.disjoint_left]; intro e he1 he2
      have a := hHext_disj e he1; have b := hH_uv e he2; tauto
    have hfilt : (H_ext ∪ H).filter (fun h => h ≠ s(u, v) ∧ (u ∈ h ∨ v ∈ h)) = H.erase s(u, v) := by
      ext e'; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro ⟨he | he, hne, huv'⟩
        · have := hHext_disj e' he; tauto
        · exact ⟨hne, he⟩
      · rintro ⟨hne, he⟩
        exact ⟨Or.inr he, hne, hH_uv e' he⟩
    rw [hfilt, Finset.card_union_of_disjoint hdisj, pow_add]; ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
  have hcount : ∀ M ∈ matchings G,
      ∑ p ∈ ordEdges G, ((M.filter (fun h => h ≠ s(p.1, p.2) ∧ (p.1 ∈ h ∨ p.2 ∈ h))).card : ℝ) * lam ^ M.card =
      (4 * ((d - 1 : ℕ) : ℝ)) * ((M.card : ℝ) * lam ^ M.card) := by
    intro M hM
    have hM_m := (Finset.mem_filter.mp hM).2
    rw [← Finset.sum_mul]
    have hnat : ∑ p ∈ ordEdges G, (M.filter (fun h => h ≠ s(p.1, p.2) ∧ (p.1 ∈ h ∨ p.2 ∈ h))).card =
        4 * (d - 1) * M.card := by
      have hstep1 : ∑ p ∈ ordEdges G, (M.filter (fun h => h ≠ s(p.1, p.2) ∧ (p.1 ∈ h ∨ p.2 ∈ h))).card =
          ∑ h ∈ M, ((ordEdges G).filter (fun p => h ≠ s(p.1, p.2) ∧ (p.1 ∈ h ∨ p.2 ∈ h))).card := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
      rw [hstep1]
      have hper_e : ∀ h ∈ M, ((ordEdges G).filter (fun p => h ≠ s(p.1, p.2) ∧ (p.1 ∈ h ∨ p.2 ∈ h))).card =
          4 * (d - 1) := by
        intro h hh
        have hadj := SimpleGraph.mem_edgeFinset.mp (hM_m.1 hh)
        induction h using Sym2.ind with
        | _ x y =>
          have hxy : G.Adj x y := hadj
          have hxy_ne : x ≠ y := hxy.ne
          let A1 := (sideNeighbors G x y).image (fun w => (x, w))
          let A2 := (sideNeighbors G x y).image (fun w => (w, x))
          let A3 := (sideNeighbors G y x).image (fun w => (y, w))
          let A4 := (sideNeighbors G y x).image (fun w => (w, y))
          have hU : (ordEdges G).filter (fun p => s(x, y) ≠ s(p.1, p.2) ∧ (p.1 ∈ s(x, y) ∨ p.2 ∈ s(x, y))) =
              (A1 ∪ A2) ∪ (A3 ∪ A4) := by
            ext ⟨u, v⟩
            simp only [ordEdges, A1, A2, A3, A4, sideNeighbors, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_union, Finset.mem_image, Finset.mem_erase, Prod.mk.injEq,
              SimpleGraph.mem_neighborFinset, Sym2.mem_iff]
            constructor
            · rintro ⟨huv, hne, (rfl | rfl) | (rfl | rfl)⟩
              · left; left; exact ⟨v, ⟨fun h => hne (by simp [h]), huv⟩, rfl, rfl⟩
              · right; left; exact ⟨v, ⟨fun h => hne (by simp [h, Sym2.eq_swap]), huv⟩, rfl, rfl⟩
              · left; right; exact ⟨u, ⟨fun h => hne (by simp [h, Sym2.eq_swap]), huv.symm⟩, rfl, rfl⟩
              · right; right; exact ⟨u, ⟨fun h => hne (by simp [h]), huv.symm⟩, rfl, rfl⟩
            · rintro ((⟨w, ⟨hne, had⟩, rfl, rfl⟩ | ⟨w, ⟨hne, had⟩, rfl, rfl⟩) |
                      (⟨w, ⟨hne, had⟩, rfl, rfl⟩ | ⟨w, ⟨hne, had⟩, rfl, rfl⟩))
              · exact ⟨had, fun h => hne (sym2_pair_inj h).symm, Or.inl (Or.inl rfl)⟩
              · exact ⟨had.symm, fun h => hne (sym2_pair_inj (h.trans Sym2.eq_swap)).symm, Or.inr (Or.inl rfl)⟩
              · exact ⟨had, fun h => hne (sym2_pair_inj (Sym2.eq_swap.trans h)).symm, Or.inl (Or.inr rfl)⟩
              · exact ⟨had.symm, fun h => hne (sym2_pair_inj (Sym2.eq_swap.trans (h.trans Sym2.eq_swap))).symm, Or.inr (Or.inr rfl)⟩
          have hc1 : A1.card = d - 1 := by
            rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
            unfold sideNeighbors
            rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G x y).mpr hxy),
              SimpleGraph.card_neighborFinset_eq_degree, hreg x]
          have hc2 : A2.card = d - 1 := by
            rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
            unfold sideNeighbors
            rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G x y).mpr hxy),
              SimpleGraph.card_neighborFinset_eq_degree, hreg x]
          have hc3 : A3.card = d - 1 := by
            rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
            unfold sideNeighbors
            rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G y x).mpr hxy.symm),
              SimpleGraph.card_neighborFinset_eq_degree, hreg y]
          have hc4 : A4.card = d - 1 := by
            rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
            unfold sideNeighbors
            rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G y x).mpr hxy.symm),
              SimpleGraph.card_neighborFinset_eq_degree, hreg y]
          have hd12 : Disjoint A1 A2 := by
            rw [Finset.disjoint_left]; intro p hp1 hp2
            obtain ⟨w1, hw1, rfl⟩ := Finset.mem_image.mp hp1
            obtain ⟨w2, hw2, hEq⟩ := Finset.mem_image.mp hp2
            have h1 := (Prod.mk.inj hEq).1
            exact G.irrefl ((SimpleGraph.mem_neighborFinset G x w2).mp (Finset.mem_erase.mp hw2).2 |> (h1 ▸ ·))
          have hd34 : Disjoint A3 A4 := by
            rw [Finset.disjoint_left]; intro p hp1 hp2
            obtain ⟨w1, hw1, rfl⟩ := Finset.mem_image.mp hp1
            obtain ⟨w2, hw2, hEq⟩ := Finset.mem_image.mp hp2
            have h1 := (Prod.mk.inj hEq).1
            exact G.irrefl ((SimpleGraph.mem_neighborFinset G y w2).mp (Finset.mem_erase.mp hw2).2 |> (h1 ▸ ·))
          have hd1234 : Disjoint (A1 ∪ A2) (A3 ∪ A4) := by
            rw [Finset.disjoint_left]; intro p hp1 hp2
            rcases Finset.mem_union.mp hp1 with hp | hp <;> rcases Finset.mem_union.mp hp2 with hq | hq
            · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp; obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hq
              exact hxy_ne (Prod.mk.inj hEq).1.symm
            · obtain ⟨w1, hw1, rfl⟩ := Finset.mem_image.mp hp; obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hq
              exact (Finset.mem_erase.mp hw1).1 (Prod.mk.inj hEq).2.symm
            · obtain ⟨w1, hw1, rfl⟩ := Finset.mem_image.mp hp; obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hq
              exact (Finset.mem_erase.mp hw1).1 (Prod.mk.inj hEq).1.symm
            · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp; obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hq
              exact hxy_ne (Prod.mk.inj hEq).2.symm
          rw [hU, Finset.card_union_of_disjoint hd1234, Finset.card_union_of_disjoint hd12,
            Finset.card_union_of_disjoint hd34, hc1, hc2, hc3, hc4]; omega
      rw [Finset.sum_congr rfl hper_e, Finset.sum_const, smul_eq_mul, mul_comm]
    have hreal : (∑ p ∈ ordEdges G, ((M.filter (fun h => h ≠ s(p.1, p.2) ∧ (p.1 ∈ h ∨ p.2 ∈ h))).card : ℝ)) =
        4 * ((d - 1 : ℕ) : ℝ) * (M.card : ℝ) := by exact_mod_cast hnat
    rw [hreal]; ring
  rw [Finset.sum_congr rfl hcount, ← Finset.mul_sum]
  unfold edgeOccFrac
  have hdm1_ne : ((d - 1 : ℕ) : ℝ) ≠ 0 := by
    have : 0 < d - 1 := by omega
    positivity
  have hE_ne : (G.edgeFinset.card : ℝ) ≠ 0 := by positivity
  have hMG_ne := ne_of_gt hMG_pos
  set Ssum := ∑ M ∈ matchings G, (M.card : ℝ) * lam ^ M.card
  field_simp [hdm1_ne, hE_ne, hMG_ne]
  ring

private lemma thm3_sum_bal
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hd2 : 2 ≤ d) (hreg : G.IsRegularOfDegree d)
    {lam : ℝ} (hlam : 0 < lam) (t : ℕ) :
    (∑ p ∈ ordEdges G, ∑ H_ext ∈ extMatchings G p.1 p.2,
      fiberWeight G p.1 p.2 H_ext lam *
        (gammaFFormula d (freeLeftVerts G p.1 p.2 H_ext).card
          (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam t -
         gammaEFormula (freeLeftVerts G p.1 p.2 H_ext).card
          (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam t)) = 0 ∧
    (∑ p ∈ ordEdges G, ∑ H_ext ∈ extMatchings G p.1 p.2,
      fiberWeight G p.1 p.2 H_ext lam *
        (gammaFFormula d (freeRightVerts G p.1 p.2 H_ext).card
          (freeLeftVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam t -
         gammaEFormula (freeRightVerts G p.1 p.2 H_ext).card
          (freeLeftVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam t)) = 0 := by
  have hE_sum : ∑ p ∈ ordEdges G, ∑ H_ext ∈ extMatchings G p.1 p.2,
      fiberWeight G p.1 p.2 H_ext lam *
        gammaEFormula (freeLeftVerts G p.1 p.2 H_ext).card
          (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam t =
      ∑ p ∈ ordEdges G, ∑ M ∈ matchings G, if uncovSideCount G M p.1 p.2 = t then lam ^ M.card else 0 := by
    refine Finset.sum_congr rfl fun ⟨u, v⟩ hp => ?_
    have huv : G.Adj u v := (Finset.mem_filter.mp hp).2
    rw [matchings_fiber_sum G u v]
    refine Finset.sum_congr rfl fun H_ext hHext => ?_
    obtain ⟨hHext_in, hHext_disj⟩ := Finset.mem_filter.mp hHext
    have hHext_m := (Finset.mem_filter.mp hHext_in).2
    have hc5 := (prove_claim_5 d hd2 V G hreg u v huv H_ext hHext_m hHext_disj lam hlam t).1
    rw [← hc5]
    unfold fiberWeight gammaEGraph
    rw [← localMatchings_partition G huv hHext_m hHext_disj lam]
    have hZ_ne := ne_of_gt (localMatchings_partition_pos G huv hHext_m hHext_disj hlam)
    rw [mul_assoc, mul_div_cancel₀ _ hZ_ne, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun H hH => ?_
    have hH_uv := (Finset.mem_filter.mp hH).2.1
    have hdisj : Disjoint H_ext H := by
      rw [Finset.disjoint_left]; intro e he1 he2
      have a := hHext_disj e he1; have b := hH_uv e he2; tauto
    split_ifs
    · rw [Finset.card_union_of_disjoint hdisj, pow_add]
    · ring
  have hF_sum : ∑ p ∈ ordEdges G, ∑ H_ext ∈ extMatchings G p.1 p.2,
      fiberWeight G p.1 p.2 H_ext lam *
        gammaFFormula d (freeLeftVerts G p.1 p.2 H_ext).card
          (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam t =
      ∑ p ∈ ordEdges G, ∑ M ∈ matchings G, if uncovSideCount G M p.1 p.2 = t then lam ^ M.card else 0 := by
    have hstep : ∀ p ∈ ordEdges G, ∑ H_ext ∈ extMatchings G p.1 p.2,
        fiberWeight G p.1 p.2 H_ext lam *
          gammaFFormula d (freeLeftVerts G p.1 p.2 H_ext).card
            (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam t =
        (1 / ((d - 1 : ℕ) : ℝ)) * ∑ w ∈ sideNeighbors G p.1 p.2,
          ∑ M ∈ matchings G, if uncovSideCount G M p.1 w = t then lam ^ M.card else 0 := by
      intro ⟨u, v⟩ hp
      have huv : G.Adj u v := (Finset.mem_filter.mp hp).2
      have hside_card : (sideNeighbors G u v).card = d - 1 := by
        unfold sideNeighbors
        rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G u v).mpr huv),
          SimpleGraph.card_neighborFinset_eq_degree, hreg u]
      have h1 : ∀ H_ext ∈ extMatchings G u v,
          fiberWeight G u v H_ext lam *
            gammaFFormula d (freeLeftVerts G u v H_ext).card
              (freeRightVerts G u v H_ext).card (freeCommonVerts G u v H_ext).card lam t =
          (1 / ((d - 1 : ℕ) : ℝ)) * ∑ w ∈ sideNeighbors G u v,
            ∑ H ∈ localMatchings G u v H_ext,
              if uncovSideCount G (H_ext ∪ H) u w = t then lam ^ (H_ext ∪ H).card else 0 := by
        intro H_ext hHext
        obtain ⟨hHext_in, hHext_disj⟩ := Finset.mem_filter.mp hHext
        have hHext_m := (Finset.mem_filter.mp hHext_in).2
        have hc5 := (prove_claim_5 d hd2 V G hreg u v huv H_ext hHext_m hHext_disj lam hlam t).2
        rw [← hc5]
        unfold fiberWeight gammaFGraph
        rw [hside_card, ← localMatchings_partition G huv hHext_m hHext_disj lam]
        have hZ_ne := ne_of_gt (localMatchings_partition_pos G huv hHext_m hHext_disj hlam)
        set Z := ∑ H ∈ localMatchings G u v H_ext, lam ^ H.card
        rw [mul_left_comm (lam ^ H_ext.card * Z), Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [mul_assoc, mul_div_cancel₀ _ hZ_ne, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun H hH => ?_
        have hH_uv := (Finset.mem_filter.mp hH).2.1
        have hdisj : Disjoint H_ext H := by
          rw [Finset.disjoint_left]; intro e he1 he2
          have a := hHext_disj e he1; have b := hH_uv e he2; tauto
        split_ifs
        · rw [Finset.card_union_of_disjoint hdisj, pow_add]
        · ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun w _ => ?_
      exact (matchings_fiber_sum G u v (fun M => if uncovSideCount G M u w = t then lam ^ M.card else 0)).symm
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
    let g : V × V → ℝ := fun q => ∑ M ∈ matchings G, if uncovSideCount G M q.1 q.2 = t then lam ^ M.card else 0
    change (1 / ((d - 1 : ℕ) : ℝ)) * ∑ p ∈ ordEdges G, ∑ w ∈ sideNeighbors G p.1 p.2, g (p.1, w) =
      ∑ q ∈ ordEdges G, g q
    have hdouble : ∑ p ∈ ordEdges G, ∑ w ∈ sideNeighbors G p.1 p.2, g (p.1, w) =
        ((d - 1 : ℕ) : ℝ) * ∑ q ∈ ordEdges G, g q := by
      have hord_bi : ordEdges G = Finset.univ.biUnion (fun u => (G.neighborFinset u).image (fun v => (u, v))) := by
        ext ⟨u, v⟩
        simp only [ordEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_image, Prod.mk.injEq, SimpleGraph.mem_neighborFinset]
        exact ⟨fun h => ⟨u, v, h, rfl, rfl⟩, fun ⟨_, _, h, h1, h2⟩ => h1 ▸ h2 ▸ h⟩
      have hdisj_bi : Set.PairwiseDisjoint (↑(Finset.univ : Finset V))
          (fun u => (G.neighborFinset u).image (fun v => (u, v))) := by
        intro u1 _ u2 _ hne
        exact Finset.disjoint_left.mpr fun p hp1 hp2 => by
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
          obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hp2
          exact hne (Prod.mk.inj hEq).1.symm
      rw [hord_bi, Finset.sum_biUnion hdisj_bi, Finset.sum_biUnion hdisj_bi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2),
          Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
      have hinner : ∑ v ∈ G.neighborFinset u, ∑ w ∈ sideNeighbors G u v, g (u, w) =
          ∑ w ∈ G.neighborFinset u, ∑ v ∈ (G.neighborFinset u).erase w, g (u, w) := by
        have h1 : ∀ v ∈ G.neighborFinset u, ∑ w ∈ sideNeighbors G u v, g (u, w) =
            ∑ w ∈ G.neighborFinset u, if w ≠ v then g (u, w) else 0 := by
          intro v _
          unfold sideNeighbors; rw [← Finset.sum_filter]
          congr 1; ext w; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
        have h2 : ∀ w ∈ G.neighborFinset u, ∑ v ∈ (G.neighborFinset u).erase w, g (u, w) =
            ∑ v ∈ G.neighborFinset u, if w ≠ v then g (u, w) else 0 := by
          intro w _
          rw [← Finset.sum_filter]
          congr 1; ext v; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
        rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl h2]
      rw [hinner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hw,
        SimpleGraph.card_neighborFinset_eq_degree, hreg u]
    rw [hdouble]
    have hdm1_ne : ((d - 1 : ℕ) : ℝ) ≠ 0 := by
      have : 0 < d - 1 := by omega
      positivity
    field_simp [hdm1_ne]
  have hbal1 : ∑ p ∈ ordEdges G, ∑ H_ext ∈ extMatchings G p.1 p.2,
      fiberWeight G p.1 p.2 H_ext lam *
        (gammaFFormula d (freeLeftVerts G p.1 p.2 H_ext).card
          (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam t -
         gammaEFormula (freeLeftVerts G p.1 p.2 H_ext).card
          (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam t) = 0 := by
    have hsplit : ∑ p ∈ ordEdges G, ∑ H_ext ∈ extMatchings G p.1 p.2,
        fiberWeight G p.1 p.2 H_ext lam *
          (gammaFFormula d (freeLeftVerts G p.1 p.2 H_ext).card
            (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam t -
           gammaEFormula (freeLeftVerts G p.1 p.2 H_ext).card
            (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam t) =
        (∑ p ∈ ordEdges G, ∑ H_ext ∈ extMatchings G p.1 p.2,
          fiberWeight G p.1 p.2 H_ext lam *
            gammaFFormula d (freeLeftVerts G p.1 p.2 H_ext).card
              (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam t) -
        (∑ p ∈ ordEdges G, ∑ H_ext ∈ extMatchings G p.1 p.2,
          fiberWeight G p.1 p.2 H_ext lam *
            gammaEFormula (freeLeftVerts G p.1 p.2 H_ext).card
              (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam t) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun H_ext _ => by ring
    rw [hsplit, hF_sum, hE_sum, sub_self]
  refine ⟨hbal1, ?_⟩
  have hswap : ∑ p ∈ ordEdges G, ∑ H_ext ∈ extMatchings G p.1 p.2,
      fiberWeight G p.1 p.2 H_ext lam *
        (gammaFFormula d (freeRightVerts G p.1 p.2 H_ext).card
          (freeLeftVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam t -
         gammaEFormula (freeRightVerts G p.1 p.2 H_ext).card
          (freeLeftVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam t) =
      ∑ p ∈ ordEdges G, ∑ H_ext ∈ extMatchings G p.1 p.2,
        fiberWeight G p.1 p.2 H_ext lam *
          (gammaFFormula d (freeLeftVerts G p.1 p.2 H_ext).card
            (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam t -
           gammaEFormula (freeLeftVerts G p.1 p.2 H_ext).card
            (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam t) := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      simp only [ordEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp.symm
    · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ hEq
      simp only [Prod.mk.injEq] at hEq
      exact Prod.ext hEq.2 hEq.1
    · intro ⟨u, v⟩ hp
      exact ⟨(v, u), by simp only [ordEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.symm, rfl⟩
    · intro ⟨u, v⟩ _
      have hext_eq : extMatchings G u v = extMatchings G v u := by
        ext H; simp only [extMatchings, Finset.mem_filter]; constructor <;>
        (rintro ⟨h1, h2⟩; exact ⟨h1, fun e he => (h2 e he).symm⟩)
      rw [hext_eq]
      refine Finset.sum_congr rfl fun H_ext _ => ?_
      have hL_eq : freeLeftVerts G v u H_ext = freeRightVerts G u v H_ext := rfl
      have hR_eq : freeRightVerts G v u H_ext = freeLeftVerts G u v H_ext := rfl
      have hK_eq : freeCommonVerts G v u H_ext = freeCommonVerts G u v H_ext := by
        unfold freeCommonVerts; rw [Finset.inter_comm]
      have hW_sym : fiberWeight G v u H_ext lam = fiberWeight G u v H_ext lam := by
        unfold fiberWeight; rw [hL_eq, hR_eq, hK_eq]; unfold matchPolyFree; ring
      rw [hW_sym, hL_eq, hR_eq, hK_eq]
  rw [hswap, hbal1]

private lemma thm3_comp_iso_eq_free
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hcomp : ∀ c : G.ConnectedComponent,
      Nonempty (G.induce c.supp ≃g completeBipartiteGraph (Fin d) (Fin d)))
    {u v : V} (huv : G.Adj u v)
    {H_ext : Finset (Sym2 V)} (hHext_m : IsMatching G H_ext)
    (hHext_disj : ∀ e' ∈ H_ext, u ∉ e' ∧ v ∉ e') :
    (freeLeftVerts G u v H_ext).card = (freeRightVerts G u v H_ext).card ∧
    (freeCommonVerts G u v H_ext).card = 0 := by
  obtain ⟨φ⟩ := hcomp (G.connectedComponentMk u)
  let u' : (G.connectedComponentMk u).supp := ⟨u, rfl⟩
  have hv_supp : v ∈ (G.connectedComponentMk u).supp :=
    SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable huv.symm)
  let v' : (G.connectedComponentMk u).supp := ⟨v, hv_supp⟩
  have hmem_comp_u : ∀ x : V, G.Adj u x → x ∈ (G.connectedComponentMk u).supp := fun x hux =>
    SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hux.symm)
  have hmem_comp_v : ∀ y : V, G.Adj v y → y ∈ (G.connectedComponentMk u).supp := fun y hvy =>
    SimpleGraph.ConnectedComponent.eq.mpr
      (SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable hvy.symm) (SimpleGraph.Adj.reachable huv.symm))
  have hno_tri : ∀ w : V, ¬ (G.Adj u w ∧ G.Adj v w) := by
    intro w ⟨huw, hvw⟩
    have h1 : (completeBipartiteGraph (Fin d) (Fin d)).Adj (φ u') (φ v') := φ.map_rel_iff.mpr huv
    have h2 : (completeBipartiteGraph (Fin d) (Fin d)).Adj (φ u') (φ ⟨w, hmem_comp_u w huw⟩) := φ.map_rel_iff.mpr huw
    have h3 : (completeBipartiteGraph (Fin d) (Fin d)).Adj (φ v') (φ ⟨w, hmem_comp_u w huw⟩) := φ.map_rel_iff.mpr hvw
    simp only [completeBipartite_adj_iff] at h1 h2 h3
    rcases huφ : φ u' with a | b <;> rcases hvφ : φ v' with c | e <;>
    rcases hwφ : φ ⟨w, hmem_comp_u w huw⟩ with f | g <;>
    simp only [huφ, hvφ, hwφ, Sum.isLeft_inl, Sum.isLeft_inr, Sum.isRight_inl, Sum.isRight_inr,
      Bool.false_eq_true, and_true, true_and, or_self, or_true, true_or] at h1 h2 h3
  have hk0 : (freeCommonVerts G u v H_ext).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    simp only [freeCommonVerts, sideNeighbors, Finset.mem_filter, Finset.mem_inter,
      Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
    exact hno_tri w ⟨hw.1.1.2, hw.1.2.2⟩
  refine ⟨?_, hk0⟩
  have hsideL : (sideNeighbors G u v).card = d - 1 := by
    unfold sideNeighbors
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G u v).mpr huv),
      SimpleGraph.card_neighborFinset_eq_degree, hreg u]
  have hsideR : (sideNeighbors G v u).card = d - 1 := by
    unfold sideNeighbors
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G v u).mpr huv.symm),
      SimpleGraph.card_neighborFinset_eq_degree, hreg v]
  have hL_eq : freeLeftVerts G u v H_ext = (sideNeighbors G u v).filter (fun w => ¬ extCovered H_ext w) := by
    ext w; simp only [freeLeftVerts, sideNeighbors, Finset.mem_filter, Finset.mem_erase,
      SimpleGraph.mem_neighborFinset]
    exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun hvw => hno_tri w ⟨h1.2, hvw⟩⟩⟩
  have hR_eq : freeRightVerts G u v H_ext = (sideNeighbors G v u).filter (fun w => ¬ extCovered H_ext w) := by
    ext w; simp only [freeRightVerts, sideNeighbors, Finset.mem_filter, Finset.mem_erase,
      SimpleGraph.mem_neighborFinset]
    exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun huw => hno_tri w ⟨huw, h1.2⟩⟩⟩
  have hedge_bi : ∀ e' ∈ H_ext, ∀ x ∈ e', x ∈ sideNeighbors G u v →
      ∃ y ∈ e', y ∈ sideNeighbors G v u := by
    intro e' he' x hx hxL
    obtain ⟨y, rfl⟩ := sym2_exists_other hx
    have hxy : G.Adj x y := SimpleGraph.mem_edgeFinset.mp (hHext_m.1 he')
    have hux : G.Adj u x := (SimpleGraph.mem_neighborFinset G u x).mp (Finset.mem_erase.mp hxL).2
    have hy_supp : y ∈ (G.connectedComponentMk u).supp :=
      SimpleGraph.ConnectedComponent.eq.mpr
        (SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable hxy.symm) (SimpleGraph.Adj.reachable hux.symm))
    have h1 : (completeBipartiteGraph (Fin d) (Fin d)).Adj (φ u') (φ v') := φ.map_rel_iff.mpr huv
    have h2 : (completeBipartiteGraph (Fin d) (Fin d)).Adj (φ u') (φ ⟨x, hmem_comp_u x hux⟩) := φ.map_rel_iff.mpr hux
    have h3 : (completeBipartiteGraph (Fin d) (Fin d)).Adj (φ ⟨x, hmem_comp_u x hux⟩) (φ ⟨y, hy_supp⟩) := φ.map_rel_iff.mpr hxy
    have hvy : G.Adj v y := by
      have h4 : (completeBipartiteGraph (Fin d) (Fin d)).Adj (φ v') (φ ⟨y, hy_supp⟩) := by
        simp only [completeBipartite_adj_iff] at h1 h2 h3 ⊢
        rcases huφ : φ u' with a | b <;> rcases hvφ : φ v' with c | e <;>
        rcases hxφ : φ ⟨x, hmem_comp_u x hux⟩ with f | g <;> rcases hyφ : φ ⟨y, hy_supp⟩ with h | k <;>
        simp only [huφ, hvφ, hxφ, hyφ, Sum.isLeft_inl, Sum.isLeft_inr, Sum.isRight_inl, Sum.isRight_inr,
          Bool.false_eq_true, and_false, and_true, or_self, or_true, true_or] at h1 h2 h3 ⊢
      exact φ.map_rel_iff.mp h4
    have hyu : y ≠ u := fun h => (hHext_disj s(x, y) he').1 (by simp [h])
    exact ⟨y, by simp, Finset.mem_erase.mpr ⟨hyu, (SimpleGraph.mem_neighborFinset G v y).mpr hvy⟩⟩
  have hedge_bi' : ∀ e' ∈ H_ext, ∀ y ∈ e', y ∈ sideNeighbors G v u →
      ∃ x ∈ e', x ∈ sideNeighbors G u v := by
    intro e' he' y hy hyR
    obtain ⟨x, rfl⟩ := sym2_exists_other hy
    have hyx : G.Adj y x := SimpleGraph.mem_edgeFinset.mp (hHext_m.1 he')
    have hvy : G.Adj v y := (SimpleGraph.mem_neighborFinset G v y).mp (Finset.mem_erase.mp hyR).2
    have hx_supp : x ∈ (G.connectedComponentMk u).supp :=
      SimpleGraph.ConnectedComponent.eq.mpr
        (SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable hyx.symm)
          (SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable hvy.symm) (SimpleGraph.Adj.reachable huv.symm)))
    have h1 : (completeBipartiteGraph (Fin d) (Fin d)).Adj (φ u') (φ v') := φ.map_rel_iff.mpr huv
    have h2 : (completeBipartiteGraph (Fin d) (Fin d)).Adj (φ v') (φ ⟨y, hmem_comp_v y hvy⟩) := φ.map_rel_iff.mpr hvy
    have h3 : (completeBipartiteGraph (Fin d) (Fin d)).Adj (φ ⟨y, hmem_comp_v y hvy⟩) (φ ⟨x, hx_supp⟩) := φ.map_rel_iff.mpr hyx
    have hux : G.Adj u x := by
      have h4 : (completeBipartiteGraph (Fin d) (Fin d)).Adj (φ u') (φ ⟨x, hx_supp⟩) := by
        simp only [completeBipartite_adj_iff] at h1 h2 h3 ⊢
        rcases huφ : φ u' with a | b <;> rcases hvφ : φ v' with c | e <;>
        rcases hyφ : φ ⟨y, hmem_comp_v y hvy⟩ with f | g <;> rcases hxφ : φ ⟨x, hx_supp⟩ with h | k <;>
        simp only [huφ, hvφ, hyφ, hxφ, Sum.isLeft_inl, Sum.isLeft_inr, Sum.isRight_inl, Sum.isRight_inr,
          Bool.false_eq_true, and_false, and_true, or_self, or_true, true_or] at h1 h2 h3 ⊢
      exact φ.map_rel_iff.mp h4
    have hxv : x ≠ v := fun h => (hHext_disj s(y, x) he').2 (by simp [h])
    exact ⟨x, by simp, Finset.mem_erase.mpr ⟨hxv, (SimpleGraph.mem_neighborFinset G u x).mpr hux⟩⟩
  have hcov_eq : ((sideNeighbors G u v).filter (extCovered H_ext)).card =
      ((sideNeighbors G v u).filter (extCovered H_ext)).card := by
    let covL := (sideNeighbors G u v).filter (extCovered H_ext)
    let covR := (sideNeighbors G v u).filter (extCovered H_ext)
    let edgesC := H_ext.filter (fun e' => ∃ x ∈ e', x ∈ sideNeighbors G u v)
    have hL_edges : covL.card = edgesC.card := by
      refine Finset.card_bij
        (fun x hx => Classical.choose (Finset.mem_filter.mp hx).2) ?_ ?_ ?_
      · intro x hx
        have hxL := (Finset.mem_filter.mp hx).1
        have hspec := Classical.choose_spec (Finset.mem_filter.mp hx).2
        exact Finset.mem_filter.mpr ⟨hspec.1, x, hspec.2, hxL⟩
      · intro x1 hx1 x2 hx2 hEq
        have hx1L := (Finset.mem_filter.mp hx1).1
        have hx2L := (Finset.mem_filter.mp hx2).1
        have hs1 := Classical.choose_spec (Finset.mem_filter.mp hx1).2
        have hs2 := Classical.choose_spec (Finset.mem_filter.mp hx2).2
        have hx2_in : x2 ∈ Classical.choose (Finset.mem_filter.mp hx1).2 := hEq ▸ hs2.2
        by_contra hne
        have hpair := sym2_mem_eq_pair hne hs1.2 hx2_in
        have hadj : G.Adj x1 x2 := SimpleGraph.mem_edgeFinset.mp (hpair ▸ hHext_m.1 hs1.1)
        have hu1 : G.Adj u x1 := (SimpleGraph.mem_neighborFinset G u x1).mp (Finset.mem_erase.mp hx1L).2
        have hu2 : G.Adj u x2 := (SimpleGraph.mem_neighborFinset G u x2).mp (Finset.mem_erase.mp hx2L).2
        have h1 : (completeBipartiteGraph (Fin d) (Fin d)).Adj (φ u') (φ ⟨x1, hmem_comp_u x1 hu1⟩) := φ.map_rel_iff.mpr hu1
        have h2 : (completeBipartiteGraph (Fin d) (Fin d)).Adj (φ u') (φ ⟨x2, hmem_comp_u x2 hu2⟩) := φ.map_rel_iff.mpr hu2
        have h3 : (completeBipartiteGraph (Fin d) (Fin d)).Adj (φ ⟨x1, hmem_comp_u x1 hu1⟩) (φ ⟨x2, hmem_comp_u x2 hu2⟩) := φ.map_rel_iff.mpr hadj
        simp only [completeBipartite_adj_iff] at h1 h2 h3
        rcases huφ : φ u' with a | b <;> rcases hx1φ : φ ⟨x1, hmem_comp_u x1 hu1⟩ with c | e <;>
        rcases hx2φ : φ ⟨x2, hmem_comp_u x2 hu2⟩ with f | g <;>
        simp only [huφ, hx1φ, hx2φ, Sum.isLeft_inl, Sum.isLeft_inr, Sum.isRight_inl, Sum.isRight_inr,
          Bool.false_eq_true, and_true, true_and, or_self, or_true, true_or] at h1 h2 h3
      · intro e' he'
        obtain ⟨he'H, x, hxe', hxL⟩ := Finset.mem_filter.mp he'
        have hxcov : x ∈ covL := Finset.mem_filter.mpr ⟨hxL, e', he'H, hxe'⟩
        refine ⟨x, hxcov, ?_⟩
        have hspec := Classical.choose_spec (Finset.mem_filter.mp hxcov).2
        exact hHext_m.2 _ hspec.1 e' he'H x hspec.2 hxe'
    have hR_edges : covR.card = edgesC.card := by
      have hedgesC_eq : edgesC = H_ext.filter (fun e' => ∃ y ∈ e', y ∈ sideNeighbors G v u) := by
        ext e'; simp only [edgesC, Finset.mem_filter]
        constructor
        · rintro ⟨he', x, hxe', hxL⟩; exact ⟨he', hedge_bi e' he' x hxe' hxL⟩
        · rintro ⟨he', y, hye', hyR⟩; exact ⟨he', hedge_bi' e' he' y hye' hyR⟩
      rw [hedgesC_eq]
      refine Finset.card_bij
        (fun y hy => Classical.choose (Finset.mem_filter.mp hy).2) ?_ ?_ ?_
      · intro y hy
        have hyR := (Finset.mem_filter.mp hy).1
        have hspec := Classical.choose_spec (Finset.mem_filter.mp hy).2
        exact Finset.mem_filter.mpr ⟨hspec.1, y, hspec.2, hyR⟩
      · intro y1 hy1 y2 hy2 hEq
        have hy1R := (Finset.mem_filter.mp hy1).1
        have hy2R := (Finset.mem_filter.mp hy2).1
        have hs1 := Classical.choose_spec (Finset.mem_filter.mp hy1).2
        have hs2 := Classical.choose_spec (Finset.mem_filter.mp hy2).2
        have hy2_in : y2 ∈ Classical.choose (Finset.mem_filter.mp hy1).2 := hEq ▸ hs2.2
        by_contra hne
        have hpair := sym2_mem_eq_pair hne hs1.2 hy2_in
        have hadj : G.Adj y1 y2 := SimpleGraph.mem_edgeFinset.mp (hpair ▸ hHext_m.1 hs1.1)
        have hv1 : G.Adj v y1 := (SimpleGraph.mem_neighborFinset G v y1).mp (Finset.mem_erase.mp hy1R).2
        have hv2 : G.Adj v y2 := (SimpleGraph.mem_neighborFinset G v y2).mp (Finset.mem_erase.mp hy2R).2
        have h1 : (completeBipartiteGraph (Fin d) (Fin d)).Adj (φ v') (φ ⟨y1, hmem_comp_v y1 hv1⟩) := φ.map_rel_iff.mpr hv1
        have h2 : (completeBipartiteGraph (Fin d) (Fin d)).Adj (φ v') (φ ⟨y2, hmem_comp_v y2 hv2⟩) := φ.map_rel_iff.mpr hv2
        have h3 : (completeBipartiteGraph (Fin d) (Fin d)).Adj (φ ⟨y1, hmem_comp_v y1 hv1⟩) (φ ⟨y2, hmem_comp_v y2 hv2⟩) := φ.map_rel_iff.mpr hadj
        simp only [completeBipartite_adj_iff] at h1 h2 h3
        rcases hvφ : φ v' with a | b <;> rcases hy1φ : φ ⟨y1, hmem_comp_v y1 hv1⟩ with c | e <;>
        rcases hy2φ : φ ⟨y2, hmem_comp_v y2 hv2⟩ with f | g <;>
        simp only [hvφ, hy1φ, hy2φ, Sum.isLeft_inl, Sum.isLeft_inr, Sum.isRight_inl, Sum.isRight_inr,
          Bool.false_eq_true, and_true, true_and, or_self, or_true, true_or] at h1 h2 h3
      · intro e' he'
        obtain ⟨he'H, y, hye', hyR⟩ := Finset.mem_filter.mp he'
        have hycov : y ∈ covR := Finset.mem_filter.mpr ⟨hyR, e', he'H, hye'⟩
        refine ⟨y, hycov, ?_⟩
        have hspec := Classical.choose_spec (Finset.mem_filter.mp hycov).2
        exact hHext_m.2 _ hspec.1 e' he'H y hspec.2 hye'
    rw [hL_edges, hR_edges]
  have hpartL : ((sideNeighbors G u v).filter (extCovered H_ext)).card +
      ((sideNeighbors G u v).filter (fun w => ¬ extCovered H_ext w)).card = (sideNeighbors G u v).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext w; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro w h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hpartR : ((sideNeighbors G v u).filter (extCovered H_ext)).card +
      ((sideNeighbors G v u).filter (fun w => ¬ extCovered H_ext w)).card = (sideNeighbors G v u).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext w; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro w h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [hL_eq, hR_eq]
  omega

/-- Theorem 3: Edge occupancy fraction of any `d`-regular graph (`d ≥ 1`) is at most
    `alpha^M_{K_{d,d}}(lam)`, with equality iff every connected component is isomorphic to `K_{d,d}`. -/
def claim_3 : Prop :=
  ∀ (d : ℕ), 1 ≤ d →
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree d →
    ∀ (lam : ℝ), 0 < lam →
      edgeOccFrac G lam ≤ edgeOccFrac (completeBipartiteGraph (Fin d) (Fin d)) lam ∧
      (edgeOccFrac G lam = edgeOccFrac (completeBipartiteGraph (Fin d) (Fin d)) lam ↔
        ∀ c : G.ConnectedComponent,
          Nonempty (G.induce c.supp ≃g completeBipartiteGraph (Fin d) (Fin d)))

theorem prove_claim_3 : claim_3 := by
  intro d hd V _ _ _ G _ hreg lam hlam
  rw [edgeOccFrac_Kdd d hd hlam]
  by_cases hd1 : d = 1
  · subst hd1
    have htri : ∀ v : V, IsIndep G (G.neighborFinset v) := by
      intro v x hx y hy
      have hcard : (G.neighborFinset v).card = 1 := hreg v
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
      rw [hw, Finset.mem_singleton] at hx hy
      subst hx; subst hy; exact G.irrefl
    have hdist2 : ∀ u v w : V, G.Adj u v → G.Adj v w → G.neighborFinset u = G.neighborFinset w := by
      intro u v w huv hvw
      have hcard : (G.neighborFinset v).card = 1 := hreg v
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
      have hu : u = z := Finset.mem_singleton.mp (hz ▸ (SimpleGraph.mem_neighborFinset G v u).mpr huv.symm)
      have hw : w = z := Finset.mem_singleton.mp (hz ▸ (SimpleGraph.mem_neighborFinset G v w).mpr hvw)
      rw [hu, hw]
    have hall_match : matchings G = G.edgeFinset.powerset := by
      ext M
      simp only [matchings, Finset.mem_filter, Finset.mem_powerset, IsMatching, and_iff_left_iff_imp]
      intro hM
      refine ⟨hM, fun e1 he1 e2 he2 x hx1 hx2 => ?_⟩
      obtain ⟨y1, rfl⟩ := sym2_exists_other hx1
      obtain ⟨y2, rfl⟩ := sym2_exists_other hx2
      have h1 : G.Adj x y1 := SimpleGraph.mem_edgeFinset.mp (hM he1)
      have h2 : G.Adj x y2 := SimpleGraph.mem_edgeFinset.mp (hM he2)
      have hcard : (G.neighborFinset x).card = 1 := hreg x
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
      have hy1 : y1 = z := Finset.mem_singleton.mp (hz ▸ (SimpleGraph.mem_neighborFinset G x y1).mpr h1)
      have hy2 : y2 = z := Finset.mem_singleton.mp (hz ▸ (SimpleGraph.mem_neighborFinset G x y2).mpr h2)
      rw [hy1, hy2]
    have hE_pos : 0 < G.edgeFinset.card := by
      obtain ⟨v0⟩ := ‹Nonempty V›
      have hcard : (G.neighborFinset v0).card = 1 := hreg v0
      obtain ⟨v1, hv1⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v0).card)
      exact Finset.card_pos.mpr ⟨s(v0, v1), SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset G v0 v1).mp hv1)⟩
    have hocc_eq : edgeOccFrac G lam = alphaMK 1 lam := by
      unfold edgeOccFrac matchPoly alphaMK
      rw [hall_match, sum_powerset_card_pow, sum_powerset_weighted_pow,
        matchPolyKdd_zero, matchPolyKdd_one]
      have hE_ne : (G.edgeFinset.card : ℝ) ≠ 0 := by positivity
      have h1l : 1 + lam ≠ 0 := by linarith
      have hpow : (1 + lam) ^ G.edgeFinset.card = (1 + lam) * (1 + lam) ^ (G.edgeFinset.card - 1) := by
        have h1 : G.edgeFinset.card = (G.edgeFinset.card - 1) + 1 := by omega
        conv_lhs => rw [h1, pow_succ]
        ring
      rw [hpow]
      have hpow_ne : (1 + lam) ^ (G.edgeFinset.card - 1) ≠ 0 := by positivity
      field_simp [hE_ne, h1l, hpow_ne]
    exact ⟨le_of_eq hocc_eq, ⟨fun _ => components_iso_Kdd_of_nbhd_eq G (le_refl 1) hreg htri hdist2, fun _ => hocc_eq⟩⟩
  have hd2 : 2 ≤ d := by omega
  have hE_pos : 0 < G.edgeFinset.card := by
    obtain ⟨v0⟩ := ‹Nonempty V›
    have hcard : (G.neighborFinset v0).card = d := hreg v0
    obtain ⟨v1, hv1⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v0).card)
    exact Finset.card_pos.mpr ⟨s(v0, v1), SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset G v0 v1).mp hv1)⟩
  have hMG_pos : 0 < matchPoly G lam := matchPoly_pos G (le_of_lt hlam)
  have hW_eq : ∀ p ∈ ordEdges G, ∀ H_ext ∈ extMatchings G p.1 p.2,
      fiberWeight G p.1 p.2 H_ext lam = ∑ H ∈ localMatchings G p.1 p.2 H_ext, lam ^ (H_ext ∪ H).card := by
    intro ⟨u, v⟩ hp H_ext hHext
    have huv : G.Adj u v := (Finset.mem_filter.mp hp).2
    obtain ⟨hHext_in, hHext_disj⟩ := Finset.mem_filter.mp hHext
    have hHext_m := (Finset.mem_filter.mp hHext_in).2
    unfold fiberWeight
    rw [← localMatchings_partition G huv hHext_m hHext_disj lam, Finset.mul_sum]
    refine Finset.sum_congr rfl fun H hH => ?_
    have hH_uv := (Finset.mem_filter.mp hH).2.1
    have hdisj : Disjoint H_ext H := by
      rw [Finset.disjoint_left]; intro e he1 he2
      have h1 := hHext_disj e he1; have h2 := hH_uv e he2; tauto
    rw [Finset.card_union_of_disjoint hdisj, pow_add]
  have hW_pos : ∀ p ∈ ordEdges G, ∀ H_ext ∈ extMatchings G p.1 p.2, 0 < fiberWeight G p.1 p.2 H_ext lam := by
    intro ⟨u, v⟩ hp H_ext hHext
    have huv : G.Adj u v := (Finset.mem_filter.mp hp).2
    obtain ⟨hHext_in, hHext_disj⟩ := Finset.mem_filter.mp hHext
    have hHext_m := (Finset.mem_filter.mp hHext_in).2
    unfold fiberWeight
    rw [← localMatchings_partition G huv hHext_m hHext_disj lam]
    exact mul_pos (by positivity) (localMatchings_partition_pos G huv hHext_m hHext_disj hlam)
  have hijk_le : ∀ p ∈ ordEdges G, ∀ H_ext ∈ extMatchings G p.1 p.2,
      (freeLeftVerts G p.1 p.2 H_ext).card + (freeCommonVerts G p.1 p.2 H_ext).card ≤ d - 1 ∧
      (freeRightVerts G p.1 p.2 H_ext).card + (freeCommonVerts G p.1 p.2 H_ext).card ≤ d - 1 := by
    intro ⟨u, v⟩ hp H_ext _
    have huv : G.Adj u v := (Finset.mem_filter.mp hp).2
    have hsideL : (sideNeighbors G u v).card = d - 1 := by
      unfold sideNeighbors
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G u v).mpr huv),
        SimpleGraph.card_neighborFinset_eq_degree, hreg u]
    have hsideR : (sideNeighbors G v u).card = d - 1 := by
      unfold sideNeighbors
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G v u).mpr huv.symm),
        SimpleGraph.card_neighborFinset_eq_degree, hreg v]
    constructor
    · have hdisj : Disjoint (freeLeftVerts G u v H_ext) (freeCommonVerts G u v H_ext) := by
        rw [Finset.disjoint_left]; intro x hxL hxK
        simp only [freeLeftVerts, freeCommonVerts, sideNeighbors, Finset.mem_filter,
          Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hxL hxK
        exact hxL.2.2 hxK.1.2.2
      rw [← Finset.card_union_of_disjoint hdisj, ← hsideL]
      refine Finset.card_le_card fun x hx => ?_
      rcases Finset.mem_union.mp hx with hxL | hxK
      · exact (Finset.mem_filter.mp hxL).1
      · exact (Finset.mem_inter.mp (Finset.mem_filter.mp hxK).1).1
    · have hdisj : Disjoint (freeRightVerts G u v H_ext) (freeCommonVerts G u v H_ext) := by
        rw [Finset.disjoint_left]; intro x hxR hxK
        simp only [freeRightVerts, freeCommonVerts, sideNeighbors, Finset.mem_filter,
          Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hxR hxK
        exact hxR.2.2 hxK.1.1.2
      rw [← Finset.card_union_of_disjoint hdisj, ← hsideR]
      refine Finset.card_le_card fun x hx => ?_
      rcases Finset.mem_union.mp hx with hxR | hxK
      · exact (Finset.mem_filter.mp hxR).1
      · exact (Finset.mem_inter.mp (Finset.mem_filter.mp hxK).1).2
  have hsum_W : ∑ p ∈ ordEdges G, ∑ H_ext ∈ extMatchings G p.1 p.2, fiberWeight G p.1 p.2 H_ext lam =
      2 * (G.edgeFinset.card : ℝ) * matchPoly G lam := by
    have h1 : ∀ p ∈ ordEdges G, ∑ H_ext ∈ extMatchings G p.1 p.2, fiberWeight G p.1 p.2 H_ext lam = matchPoly G lam := by
      intro p hp
      rw [Finset.sum_congr rfl (fun H_ext hHext => hW_eq p hp H_ext hHext)]
      exact (matchings_fiber_sum G p.1 p.2 (fun M => lam ^ M.card)).symm
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, thm3_ordEdges_card G]
    push_cast; ring
  have hsum_alpha := thm3_sum_alpha G hd2 hreg hlam
  have hgap :
      ∑ p ∈ ordEdges G, ∑ H_ext ∈ extMatchings G p.1 p.2,
        fiberWeight G p.1 p.2 H_ext lam *
          dualSlackM d (freeLeftVerts G p.1 p.2 H_ext).card
            (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam =
      2 * (G.edgeFinset.card : ℝ) * matchPoly G lam * (alphaMK d lam - edgeOccFrac G lam) := by
    have hexp : ∑ p ∈ ordEdges G, ∑ H_ext ∈ extMatchings G p.1 p.2,
        fiberWeight G p.1 p.2 H_ext lam *
          dualSlackM d (freeLeftVerts G p.1 p.2 H_ext).card
            (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam =
        alphaMK d lam * (∑ p ∈ ordEdges G, ∑ H_ext ∈ extMatchings G p.1 p.2, fiberWeight G p.1 p.2 H_ext lam) -
        (∑ p ∈ ordEdges G, ∑ H_ext ∈ extMatchings G p.1 p.2,
          fiberWeight G p.1 p.2 H_ext lam * alphaBarM d (freeLeftVerts G p.1 p.2 H_ext).card
            (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam) +
        ∑ t ∈ Finset.range (d - 1), (dualLam d lam t / 2) *
          ((∑ p ∈ ordEdges G, ∑ H_ext ∈ extMatchings G p.1 p.2,
            fiberWeight G p.1 p.2 H_ext lam *
              (gammaFFormula d (freeLeftVerts G p.1 p.2 H_ext).card
                (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam t -
               gammaEFormula (freeLeftVerts G p.1 p.2 H_ext).card
                (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam t)) +
           (∑ p ∈ ordEdges G, ∑ H_ext ∈ extMatchings G p.1 p.2,
            fiberWeight G p.1 p.2 H_ext lam *
              (gammaFFormula d (freeRightVerts G p.1 p.2 H_ext).card
                (freeLeftVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam t -
               gammaEFormula (freeRightVerts G p.1 p.2 H_ext).card
                (freeLeftVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam t))) := by
      have h1 : ∀ p ∈ ordEdges G, ∑ H_ext ∈ extMatchings G p.1 p.2,
          fiberWeight G p.1 p.2 H_ext lam *
            dualSlackM d (freeLeftVerts G p.1 p.2 H_ext).card
              (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam =
          alphaMK d lam * (∑ H_ext ∈ extMatchings G p.1 p.2, fiberWeight G p.1 p.2 H_ext lam) -
          (∑ H_ext ∈ extMatchings G p.1 p.2,
            fiberWeight G p.1 p.2 H_ext lam * alphaBarM d (freeLeftVerts G p.1 p.2 H_ext).card
              (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam) +
          ∑ t ∈ Finset.range (d - 1), (dualLam d lam t / 2) *
            ((∑ H_ext ∈ extMatchings G p.1 p.2,
              fiberWeight G p.1 p.2 H_ext lam *
                (gammaFFormula d (freeLeftVerts G p.1 p.2 H_ext).card
                  (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam t -
                 gammaEFormula (freeLeftVerts G p.1 p.2 H_ext).card
                  (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam t)) +
             (∑ H_ext ∈ extMatchings G p.1 p.2,
              fiberWeight G p.1 p.2 H_ext lam *
                (gammaFFormula d (freeRightVerts G p.1 p.2 H_ext).card
                  (freeLeftVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam t -
                 gammaEFormula (freeRightVerts G p.1 p.2 H_ext).card
                  (freeLeftVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam t))) := by
        intro p _
        have ht1 : ∀ H_ext ∈ extMatchings G p.1 p.2,
            fiberWeight G p.1 p.2 H_ext lam *
              dualSlackM d (freeLeftVerts G p.1 p.2 H_ext).card
                (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam =
            (alphaMK d lam * fiberWeight G p.1 p.2 H_ext lam -
              fiberWeight G p.1 p.2 H_ext lam * alphaBarM d (freeLeftVerts G p.1 p.2 H_ext).card
                (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam) +
            ∑ t ∈ Finset.range (d - 1), (dualLam d lam t / 2) *
              (fiberWeight G p.1 p.2 H_ext lam *
                (gammaFFormula d (freeLeftVerts G p.1 p.2 H_ext).card
                  (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam t -
                 gammaEFormula (freeLeftVerts G p.1 p.2 H_ext).card
                  (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam t) +
               fiberWeight G p.1 p.2 H_ext lam *
                (gammaFFormula d (freeRightVerts G p.1 p.2 H_ext).card
                  (freeLeftVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam t -
                 gammaEFormula (freeRightVerts G p.1 p.2 H_ext).card
                  (freeLeftVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam t)) := by
          intro H_ext _
          unfold dualSlackM
          rw [mul_add, mul_sub, Finset.mul_sum]
          congr 1; · ring
          refine Finset.sum_congr rfl fun t _ => by ring
        rw [Finset.sum_congr rfl ht1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    rw [hexp, hsum_W, hsum_alpha]
    have hzero_t : ∑ t ∈ Finset.range (d - 1), (dualLam d lam t / 2) *
        ((∑ p ∈ ordEdges G, ∑ H_ext ∈ extMatchings G p.1 p.2,
          fiberWeight G p.1 p.2 H_ext lam *
            (gammaFFormula d (freeLeftVerts G p.1 p.2 H_ext).card
              (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam t -
             gammaEFormula (freeLeftVerts G p.1 p.2 H_ext).card
              (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam t)) +
         (∑ p ∈ ordEdges G, ∑ H_ext ∈ extMatchings G p.1 p.2,
          fiberWeight G p.1 p.2 H_ext lam *
            (gammaFFormula d (freeRightVerts G p.1 p.2 H_ext).card
              (freeLeftVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam t -
             gammaEFormula (freeRightVerts G p.1 p.2 H_ext).card
              (freeLeftVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam t))) = 0 :=
      Finset.sum_eq_zero fun t _ => by
        have hb := thm3_sum_bal G hd2 hreg hlam t
        rw [hb.1, hb.2, add_zero, mul_zero]
    rw [hzero_t, add_zero]; ring
  have hslack_nn : ∀ p ∈ ordEdges G, ∀ H_ext ∈ extMatchings G p.1 p.2,
      0 ≤ dualSlackM d (freeLeftVerts G p.1 p.2 H_ext).card
        (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam := by
    intro p hp H_ext hHext
    obtain ⟨hik, hjk⟩ := hijk_le p hp H_ext hHext
    have heq := dualSlackM_eq_Lval d hd2 hlam hik hjk
    have hLnn := (Lval_nonneg_and_eq_zero_iff d hd2 hlam hik hjk).1
    have hW := hW_pos p hp H_ext hHext
    have hMpos : 0 < lam + matchPolyFree (freeLeftVerts G p.1 p.2 H_ext).card
        (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam := by
      unfold fiberWeight at hW; nlinarith [pow_pos hlam H_ext.card]
    have hfac : 0 < 2 * ((d - 1 : ℕ) : ℝ) * (lam + matchPolyFree (freeLeftVerts G p.1 p.2 H_ext).card
        (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam) := by
      have : 0 < d - 1 := by omega
      positivity
    nlinarith [mul_nonneg (le_of_lt hlam) hLnn]
  have hslack_zero_iff : ∀ p ∈ ordEdges G, ∀ H_ext ∈ extMatchings G p.1 p.2,
      dualSlackM d (freeLeftVerts G p.1 p.2 H_ext).card
        (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam = 0 ↔
      (freeLeftVerts G p.1 p.2 H_ext).card = (freeRightVerts G p.1 p.2 H_ext).card ∧
      (freeCommonVerts G p.1 p.2 H_ext).card = 0 := by
    intro p hp H_ext hHext
    obtain ⟨hik, hjk⟩ := hijk_le p hp H_ext hHext
    have heq := dualSlackM_eq_Lval d hd2 hlam hik hjk
    have hLiff := (Lval_nonneg_and_eq_zero_iff d hd2 hlam hik hjk).2
    have hW := hW_pos p hp H_ext hHext
    have hMpos : 0 < lam + matchPolyFree (freeLeftVerts G p.1 p.2 H_ext).card
        (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam := by
      unfold fiberWeight at hW; nlinarith [pow_pos hlam H_ext.card]
    have hfac_ne : 2 * ((d - 1 : ℕ) : ℝ) * (lam + matchPolyFree (freeLeftVerts G p.1 p.2 H_ext).card
        (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam) ≠ 0 := by
      have : 0 < d - 1 := by omega
      positivity
    constructor
    · intro h0
      rw [h0, mul_zero] at heq
      exact hLiff.mp ((mul_eq_zero.mp heq.symm).resolve_left (ne_of_gt hlam))
    · intro hijk
      rw [hLiff.mpr hijk, mul_zero] at heq
      exact (mul_eq_zero.mp heq).resolve_left hfac_ne
  have hcoeff_pos : 0 < 2 * (G.edgeFinset.card : ℝ) * matchPoly G lam := by positivity
  have hgap_nn : 0 ≤ ∑ p ∈ ordEdges G, ∑ H_ext ∈ extMatchings G p.1 p.2,
      fiberWeight G p.1 p.2 H_ext lam *
        dualSlackM d (freeLeftVerts G p.1 p.2 H_ext).card
          (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam :=
    Finset.sum_nonneg fun p hp => Finset.sum_nonneg fun H_ext hHext =>
      mul_nonneg (le_of_lt (hW_pos p hp H_ext hHext)) (hslack_nn p hp H_ext hHext)
  refine ⟨by nlinarith [hgap, hgap_nn, hcoeff_pos], ?_⟩
  constructor
  · intro heq
    have hsum0 : ∑ p ∈ ordEdges G, ∑ H_ext ∈ extMatchings G p.1 p.2,
        fiberWeight G p.1 p.2 H_ext lam *
          dualSlackM d (freeLeftVerts G p.1 p.2 H_ext).card
            (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam = 0 := by
      rw [hgap, heq, sub_self, mul_zero]
    have hall0 : ∀ p ∈ ordEdges G, ∀ H_ext ∈ extMatchings G p.1 p.2,
        (freeLeftVerts G p.1 p.2 H_ext).card = (freeRightVerts G p.1 p.2 H_ext).card ∧
        (freeCommonVerts G p.1 p.2 H_ext).card = 0 := by
      intro p hp H_ext hHext
      have hp0 := (Finset.sum_eq_zero_iff_of_nonneg (fun q hq =>
        Finset.sum_nonneg fun H hH => mul_nonneg (le_of_lt (hW_pos q hq H hH)) (hslack_nn q hq H hH))).mp hsum0 p hp
      have hH0 := (Finset.sum_eq_zero_iff_of_nonneg (fun H hH =>
        mul_nonneg (le_of_lt (hW_pos p hp H hH)) (hslack_nn p hp H hH))).mp hp0 H_ext hHext
      have hs0 := (mul_eq_zero.mp hH0).resolve_left (ne_of_gt (hW_pos p hp H_ext hHext))
      exact (hslack_zero_iff p hp H_ext hHext).mp hs0
    have htri : ∀ v : V, IsIndep G (G.neighborFinset v) := by
      intro v x hx y hy hxy
      have hvx : G.Adj v x := (SimpleGraph.mem_neighborFinset G v x).mp hx
      have hvy : G.Adj v y := (SimpleGraph.mem_neighborFinset G v y).mp hy
      have hmem_p : (x, y) ∈ ordEdges G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
      have hmem_0 : (∅ : Finset (Sym2 V)) ∈ extMatchings G x y := by
        simp only [extMatchings, matchings, Finset.mem_filter, Finset.mem_powerset, IsMatching]
        exact ⟨⟨Finset.empty_subset _, Finset.empty_subset _, by simp⟩, by simp⟩
      have hk0 : (freeCommonVerts G x y ∅).card = 0 := (hall0 (x, y) hmem_p ∅ hmem_0).2
      have hv_in : v ∈ freeCommonVerts G x y ∅ := by
        unfold freeCommonVerts sideNeighbors
        rw [Finset.mem_filter, Finset.mem_inter, Finset.mem_erase, Finset.mem_erase,
          SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        exact ⟨⟨⟨hvy.ne, hvx.symm⟩, ⟨hvx.ne, hvy.symm⟩⟩, fun ⟨e', he', _⟩ => Finset.notMem_empty e' he'⟩
      have hpos := Finset.card_pos.mpr ⟨v, hv_in⟩
      omega
    have hdist2 : ∀ u v w : V, G.Adj u v → G.Adj v w → G.neighborFinset u = G.neighborFinset w := by
      intro u v w huv hvw
      by_cases huw : u = w
      · subst huw; rfl
      · have hnot_uw : ¬ G.Adj u w := fun hadj =>
          htri v u ((SimpleGraph.mem_neighborFinset G v u).mpr huv.symm)
            w ((SimpleGraph.mem_neighborFinset G v w).mpr hvw) hadj
        have hsub : G.neighborFinset w ⊆ G.neighborFinset u := by
          intro z hz
          have hwz : G.Adj w z := (SimpleGraph.mem_neighborFinset G w z).mp hz
          by_cases hzv : z = v
          · subst hzv; exact (SimpleGraph.mem_neighborFinset G u z).mpr huv
          · by_contra hnot_uz
            have hnot_uz' : ¬ G.Adj u z := fun h => hnot_uz ((SimpleGraph.mem_neighborFinset G u z).mpr h)
            have hzu : z ≠ u := fun h => hnot_uw (h ▸ hwz.symm)
            have hmem_p : (u, v) ∈ ordEdges G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
            have hmem_e : ({s(w, z)} : Finset (Sym2 V)) ∈ extMatchings G u v := by
              simp only [extMatchings, matchings, Finset.mem_filter, Finset.mem_powerset, IsMatching]
              refine ⟨⟨Finset.singleton_subset_iff.mpr (SimpleGraph.mem_edgeFinset.mpr hwz),
                Finset.singleton_subset_iff.mpr (SimpleGraph.mem_edgeFinset.mpr hwz), ?_⟩, ?_⟩
              · intro e1 he1 e2 he2 _ _ _
                rw [Finset.mem_singleton.mp he1, Finset.mem_singleton.mp he2]
              · intro e' he'
                rw [Finset.mem_singleton.mp he', Sym2.mem_iff, Sym2.mem_iff]
                exact ⟨by tauto, fun h => by rcases h with rfl | rfl; exact hvw.ne rfl; exact hzv rfl⟩
            have heq_ij : (freeLeftVerts G u v {s(w, z)}).card =
                (freeRightVerts G u v {s(w, z)}).card := (hall0 (u, v) hmem_p {s(w, z)} hmem_e).1
            have hL_full : freeLeftVerts G u v {s(w, z)} = sideNeighbors G u v := by
              unfold freeLeftVerts
              rw [Finset.filter_eq_self]
              intro x hx
              have hx' := Finset.mem_erase.mp hx
              have hux : G.Adj u x := (SimpleGraph.mem_neighborFinset G u x).mp hx'.2
              refine ⟨?_, fun hvx => htri u v ((SimpleGraph.mem_neighborFinset G u v).mpr huv)
                x ((SimpleGraph.mem_neighborFinset G u x).mpr hux) hvx⟩
              rintro ⟨e', he', hx''⟩
              rw [Finset.mem_singleton.mp he', Sym2.mem_iff] at hx''
              rcases hx'' with rfl | rfl
              · exact hnot_uw hux
              · exact hnot_uz' hux
            have hR_lt : (freeRightVerts G u v {s(w, z)}).card < (sideNeighbors G v u).card := by
              refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun hEq => ?_⟩)
              have hw_in : w ∈ freeRightVerts G u v {s(w, z)} := by
                rw [hEq]; simp only [sideNeighbors, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
                exact ⟨Ne.symm huw, hvw⟩
              exact (Finset.mem_filter.mp hw_in).2.1 ⟨s(w, z), Finset.mem_singleton_self _, by simp⟩
            have hsideL : (sideNeighbors G u v).card = d - 1 := by
              unfold sideNeighbors
              rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G u v).mpr huv),
                SimpleGraph.card_neighborFinset_eq_degree, hreg u]
            have hsideR : (sideNeighbors G v u).card = d - 1 := by
              unfold sideNeighbors
              rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G v u).mpr huv.symm),
                SimpleGraph.card_neighborFinset_eq_degree, hreg v]
            rw [hL_full, hsideL] at heq_ij
            omega
        have hdu : (G.neighborFinset u).card = d := hreg u
        have hdw : (G.neighborFinset w).card = d := hreg w
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    exact components_iso_Kdd_of_nbhd_eq G hd hreg htri hdist2
  · intro hcomp
    suffices hsum0 : ∑ p ∈ ordEdges G, ∑ H_ext ∈ extMatchings G p.1 p.2,
        fiberWeight G p.1 p.2 H_ext lam *
          dualSlackM d (freeLeftVerts G p.1 p.2 H_ext).card
            (freeRightVerts G p.1 p.2 H_ext).card (freeCommonVerts G p.1 p.2 H_ext).card lam = 0 by
      rw [hgap] at hsum0
      have hdiff0 := (mul_eq_zero.mp hsum0).resolve_left (ne_of_gt hcoeff_pos)
      linarith
    refine Finset.sum_eq_zero fun ⟨u, v⟩ hp => Finset.sum_eq_zero fun H_ext hHext => ?_
    suffices hs0 : dualSlackM d (freeLeftVerts G u v H_ext).card
        (freeRightVerts G u v H_ext).card (freeCommonVerts G u v H_ext).card lam = 0 by
      rw [hs0, mul_zero]
    rw [hslack_zero_iff (u, v) hp H_ext hHext]
    have huv : G.Adj u v := (Finset.mem_filter.mp hp).2
    obtain ⟨hHext_in, hHext_disj⟩ := Finset.mem_filter.mp hHext
    exact thm3_comp_iso_eq_free G hreg hcomp huv (Finset.mem_filter.mp hHext_in).2 hHext_disj

/-! ### Part A1: Ahlswede-Daykin, FKG, Holley, and Law of Total Covariance -/

private lemma ad_scalar {a0 a1 b0 b1 c0 c1 d0 d1 : ℝ}
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1)
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hd0 : 0 ≤ d0) (hd1 : 0 ≤ d1)
    (h00 : a0 * b0 ≤ c0 * d0) (h01 : a0 * b1 ≤ c1 * d0)
    (h10 : a1 * b0 ≤ c1 * d0) (h11 : a1 * b1 ≤ c1 * d1) :
    (a0 + a1) * (b0 + b1) ≤ (c0 + c1) * (d0 + d1) := by
  by_cases hc1z : c1 = 0
  · subst hc1z
    have h1 : a0 * b1 = 0 := le_antisymm (by linarith) (mul_nonneg ha0 hb1)
    have h2 : a1 * b0 = 0 := le_antisymm (by linarith) (mul_nonneg ha1 hb0)
    have h3 : a1 * b1 = 0 := le_antisymm (by linarith) (mul_nonneg ha1 hb1)
    nlinarith [mul_nonneg hc0 hd1]
  · by_cases hd0z : d0 = 0
    · subst hd0z
      have h1 : a0 * b0 = 0 := le_antisymm (by linarith) (mul_nonneg ha0 hb0)
      have h2 : a0 * b1 = 0 := le_antisymm (by linarith) (mul_nonneg ha0 hb1)
      have h3 : a1 * b0 = 0 := le_antisymm (by linarith) (mul_nonneg ha1 hb0)
      nlinarith [mul_nonneg hc0 hd1]
    · have hc1p : 0 < c1 := lt_of_le_of_ne hc1 (Ne.symm hc1z)
      have hd0p : 0 < d0 := lt_of_le_of_ne hd0 (Ne.symm hd0z)
      have hprod : 0 < c1 * d0 := mul_pos hc1p hd0p
      have hkey : 0 ≤ (c1 * d0 - a0 * b1) * (c1 * d0 - a1 * b0) :=
        mul_nonneg (by linarith) (by linarith)
      have hmul : a0 * b0 * (a1 * b1) ≤ c0 * d0 * (c1 * d1) :=
        mul_le_mul h00 h11 (mul_nonneg ha1 hb1) (mul_nonneg hc0 hd0)
      have hcross : (c1 * d0) * (c0 * d1 + c1 * d0 - a0 * b1 - a1 * b0) ≥ 0 := by
        nlinarith
      have hcross' : 0 ≤ c0 * d1 + c1 * d0 - a0 * b1 - a1 * b0 := by
        nlinarith
      linarith

private lemma ahlswede_daykin {α : Type} [DecidableEq α] (U : Finset α)
    (a b c d : Finset α → ℝ)
    (ha : ∀ S ∈ U.powerset, 0 ≤ a S)
    (hb : ∀ S ∈ U.powerset, 0 ≤ b S)
    (hc : ∀ S ∈ U.powerset, 0 ≤ c S)
    (hd : ∀ S ∈ U.powerset, 0 ≤ d S)
    (hcond : ∀ A ∈ U.powerset, ∀ B ∈ U.powerset, a A * b B ≤ c (A ∪ B) * d (A ∩ B)) :
    (∑ A ∈ U.powerset, a A) * (∑ B ∈ U.powerset, b B) ≤
      (∑ C ∈ U.powerset, c C) * (∑ D ∈ U.powerset, d D) := by
  induction U using Finset.induction generalizing a b c d with
  | empty =>
    simpa using hcond ∅ (by simp) ∅ (by simp)
  | insert x U hx ih =>
    have hsplit : ∀ f : Finset α → ℝ,
        ∑ S ∈ (insert x U).powerset, f S =
          ∑ S ∈ U.powerset, (f S + f (insert x S)) := by
      intro f
      rw [Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image]
        · rw [← Finset.sum_add_distrib]
        · intro A hA B hB hEq
          have hxA : x ∉ A := fun h => hx (Finset.mem_powerset.mp hA h)
          have hxB : x ∉ B := fun h => hx (Finset.mem_powerset.mp hB h)
          have := congrArg (fun S => S.erase x) hEq
          simpa [Finset.erase_insert hxA, Finset.erase_insert hxB] using this
      · rw [Finset.disjoint_left]
        intro S hSU hSim
        rcases Finset.mem_image.mp hSim with ⟨T, _, rfl⟩
        exact hx (Finset.mem_powerset.mp hSU (Finset.mem_insert_self x T))
    rw [hsplit a, hsplit b, hsplit c, hsplit d]
    apply ih
    · intro S hS
      have h1 : S ∈ (insert x U).powerset :=
        Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.mem_powerset.mp hS) (Finset.subset_insert x U))
      have h2 : insert x S ∈ (insert x U).powerset :=
        Finset.mem_powerset.mpr (Finset.insert_subset_insert x (Finset.mem_powerset.mp hS))
      exact add_nonneg (ha S h1) (ha (insert x S) h2)
    · intro S hS
      have h1 : S ∈ (insert x U).powerset :=
        Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.mem_powerset.mp hS) (Finset.subset_insert x U))
      have h2 : insert x S ∈ (insert x U).powerset :=
        Finset.mem_powerset.mpr (Finset.insert_subset_insert x (Finset.mem_powerset.mp hS))
      exact add_nonneg (hb S h1) (hb (insert x S) h2)
    · intro S hS
      have h1 : S ∈ (insert x U).powerset :=
        Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.mem_powerset.mp hS) (Finset.subset_insert x U))
      have h2 : insert x S ∈ (insert x U).powerset :=
        Finset.mem_powerset.mpr (Finset.insert_subset_insert x (Finset.mem_powerset.mp hS))
      exact add_nonneg (hc S h1) (hc (insert x S) h2)
    · intro S hS
      have h1 : S ∈ (insert x U).powerset :=
        Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.mem_powerset.mp hS) (Finset.subset_insert x U))
      have h2 : insert x S ∈ (insert x U).powerset :=
        Finset.mem_powerset.mpr (Finset.insert_subset_insert x (Finset.mem_powerset.mp hS))
      exact add_nonneg (hd S h1) (hd (insert x S) h2)
    · intro A hA B hB
      have hAsub := Finset.mem_powerset.mp hA
      have hBsub := Finset.mem_powerset.mp hB
      have hxA : x ∉ A := fun h => hx (hAsub h)
      have hxB : x ∉ B := fun h => hx (hBsub h)
      have hA0 : A ∈ (insert x U).powerset :=
        Finset.mem_powerset.mpr (Finset.Subset.trans hAsub (Finset.subset_insert x U))
      have hA1 : insert x A ∈ (insert x U).powerset :=
        Finset.mem_powerset.mpr (Finset.insert_subset_insert x hAsub)
      have hB0 : B ∈ (insert x U).powerset :=
        Finset.mem_powerset.mpr (Finset.Subset.trans hBsub (Finset.subset_insert x U))
      have hB1 : insert x B ∈ (insert x U).powerset :=
        Finset.mem_powerset.mpr (Finset.insert_subset_insert x hBsub)
      have hAB0 : A ∪ B ∈ (insert x U).powerset :=
        Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.union_subset hAsub hBsub) (Finset.subset_insert x U))
      have hAB1 : insert x (A ∪ B) ∈ (insert x U).powerset :=
        Finset.mem_powerset.mpr (Finset.insert_subset_insert x (Finset.union_subset hAsub hBsub))
      have hAiB0 : A ∩ B ∈ (insert x U).powerset :=
        Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.inter_subset_left.trans hAsub) (Finset.subset_insert x U))
      have hAiB1 : insert x (A ∩ B) ∈ (insert x U).powerset :=
        Finset.mem_powerset.mpr (Finset.insert_subset_insert x (Finset.inter_subset_left.trans hAsub))
      have hu01 : A ∪ insert x B = insert x (A ∪ B) := by ext y; simp
      have hi01 : A ∩ insert x B = A ∩ B := by
        ext y; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hyA, rfl | hyB⟩
          · exact (hxA hyA).elim
          · exact ⟨hyA, hyB⟩
        · rintro ⟨hyA, hyB⟩; exact ⟨hyA, Or.inr hyB⟩
      have hu10 : insert x A ∪ B = insert x (A ∪ B) := by ext y; simp
      have hi10 : insert x A ∩ B = A ∩ B := by
        ext y; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hyA, hyB⟩
          · exact (hxB hyB).elim
          · exact ⟨hyA, hyB⟩
        · rintro ⟨hyA, hyB⟩; exact ⟨Or.inr hyA, hyB⟩
      have hu11 : insert x A ∪ insert x B = insert x (A ∪ B) := by ext y; simp
      have hi11 : insert x A ∩ insert x B = insert x (A ∩ B) := by ext y; simp; tauto
      apply ad_scalar (ha A hA0) (ha _ hA1) (hb B hB0) (hb _ hB1)
        (hc _ hAB0) (hc _ hAB1) (hd _ hAiB0) (hd _ hAiB1)
      · exact hcond A hA0 B hB0
      · simpa [hu01, hi01] using hcond A hA0 (insert x B) hB1
      · simpa [hu10, hi10] using hcond (insert x A) hA1 B hB0
      · simpa [hu11, hi11] using hcond (insert x A) hA1 (insert x B) hB1

private lemma fkg_inc_nonneg {α : Type} [DecidableEq α] (U : Finset α)
    (w f g : Finset α → ℝ)
    (hw : ∀ S ∈ U.powerset, 0 ≤ w S)
    (hlog : ∀ A ∈ U.powerset, ∀ B ∈ U.powerset, w A * w B ≤ w (A ∪ B) * w (A ∩ B))
    (hf0 : ∀ S ∈ U.powerset, 0 ≤ f S)
    (hg0 : ∀ S ∈ U.powerset, 0 ≤ g S)
    (hf : ∀ A ∈ U.powerset, ∀ B ∈ U.powerset, A ⊆ B → f A ≤ f B)
    (hg : ∀ A ∈ U.powerset, ∀ B ∈ U.powerset, A ⊆ B → g A ≤ g B) :
    (∑ S ∈ U.powerset, w S * f S) * (∑ S ∈ U.powerset, w S * g S) ≤
      (∑ S ∈ U.powerset, w S * f S * g S) * (∑ S ∈ U.powerset, w S) := by
  apply ahlswede_daykin U (fun S => w S * f S) (fun S => w S * g S)
    (fun S => w S * f S * g S) w
  · intro S hS; exact mul_nonneg (hw S hS) (hf0 S hS)
  · intro S hS; exact mul_nonneg (hw S hS) (hg0 S hS)
  · intro S hS; exact mul_nonneg (mul_nonneg (hw S hS) (hf0 S hS)) (hg0 S hS)
  · exact hw
  · intro A hA B hB
    have hAB : A ∪ B ∈ U.powerset :=
      Finset.mem_powerset.mpr (Finset.union_subset (Finset.mem_powerset.mp hA) (Finset.mem_powerset.mp hB))
    have h1 : f A ≤ f (A ∪ B) := hf A hA (A ∪ B) hAB Finset.subset_union_left
    have h2 : g B ≤ g (A ∪ B) := hg B hB (A ∪ B) hAB Finset.subset_union_right
    have hfg : f A * g B ≤ f (A ∪ B) * g (A ∪ B) :=
      mul_le_mul h1 h2 (hg0 B hB) (le_trans (hf0 A hA) h1)
    have hwl := hlog A hA B hB
    have hprod : (w A * w B) * (f A * g B) ≤ (w (A ∪ B) * w (A ∩ B)) * (f (A ∪ B) * g (A ∪ B)) :=
      mul_le_mul hwl hfg (mul_nonneg (hf0 A hA) (hg0 B hB))
        (mul_nonneg (hw (A ∪ B) hAB) (hw (A ∩ B)
          (Finset.mem_powerset.mpr (Finset.inter_subset_left.trans (Finset.mem_powerset.mp hA)))))
    linarith

private lemma fkg_dec_nonneg {α : Type} [DecidableEq α] (U : Finset α)
    (w f g : Finset α → ℝ)
    (hw : ∀ S ∈ U.powerset, 0 ≤ w S)
    (hlog : ∀ A ∈ U.powerset, ∀ B ∈ U.powerset, w A * w B ≤ w (A ∪ B) * w (A ∩ B))
    (hf0 : ∀ S ∈ U.powerset, 0 ≤ f S)
    (hg0 : ∀ S ∈ U.powerset, 0 ≤ g S)
    (hf : ∀ A ∈ U.powerset, ∀ B ∈ U.powerset, A ⊆ B → f B ≤ f A)
    (hg : ∀ A ∈ U.powerset, ∀ B ∈ U.powerset, A ⊆ B → g B ≤ g A) :
    (∑ S ∈ U.powerset, w S * f S) * (∑ S ∈ U.powerset, w S * g S) ≤
      (∑ S ∈ U.powerset, w S) * (∑ S ∈ U.powerset, w S * f S * g S) := by
  apply ahlswede_daykin U (fun S => w S * f S) (fun S => w S * g S)
    w (fun S => w S * f S * g S)
  · intro S hS; exact mul_nonneg (hw S hS) (hf0 S hS)
  · intro S hS; exact mul_nonneg (hw S hS) (hg0 S hS)
  · exact hw
  · intro S hS; exact mul_nonneg (mul_nonneg (hw S hS) (hf0 S hS)) (hg0 S hS)
  · intro A hA B hB
    have hAiB : A ∩ B ∈ U.powerset :=
      Finset.mem_powerset.mpr (Finset.inter_subset_left.trans (Finset.mem_powerset.mp hA))
    have h1 : f A ≤ f (A ∩ B) := hf (A ∩ B) hAiB A hA Finset.inter_subset_left
    have h2 : g B ≤ g (A ∩ B) := hg (A ∩ B) hAiB B hB Finset.inter_subset_right
    have hfg : f A * g B ≤ f (A ∩ B) * g (A ∩ B) :=
      mul_le_mul h1 h2 (hg0 B hB) (le_trans (hf0 A hA) h1)
    have hwl := hlog A hA B hB
    have hAB : A ∪ B ∈ U.powerset :=
      Finset.mem_powerset.mpr (Finset.union_subset (Finset.mem_powerset.mp hA) (Finset.mem_powerset.mp hB))
    have hprod : (w A * w B) * (f A * g B) ≤ (w (A ∪ B) * w (A ∩ B)) * (f (A ∩ B) * g (A ∩ B)) :=
      mul_le_mul hwl hfg (mul_nonneg (hf0 A hA) (hg0 B hB))
        (mul_nonneg (hw (A ∪ B) hAB) (hw (A ∩ B) hAiB))
    linarith

private lemma holley_inc_nonneg {α : Type} [DecidableEq α] (U : Finset α)
    (w1 w2 f : Finset α → ℝ)
    (hw1 : ∀ S ∈ U.powerset, 0 ≤ w1 S)
    (hw2 : ∀ S ∈ U.powerset, 0 ≤ w2 S)
    (hdom : ∀ A ∈ U.powerset, ∀ B ∈ U.powerset, w1 A * w2 B ≤ w2 (A ∪ B) * w1 (A ∩ B))
    (hf0 : ∀ S ∈ U.powerset, 0 ≤ f S)
    (hf : ∀ A ∈ U.powerset, ∀ B ∈ U.powerset, A ⊆ B → f A ≤ f B) :
    (∑ S ∈ U.powerset, w1 S * f S) * (∑ S ∈ U.powerset, w2 S) ≤
      (∑ S ∈ U.powerset, w2 S * f S) * (∑ S ∈ U.powerset, w1 S) := by
  apply ahlswede_daykin U (fun S => w1 S * f S) w2 (fun S => w2 S * f S) w1
  · intro S hS; exact mul_nonneg (hw1 S hS) (hf0 S hS)
  · exact hw2
  · intro S hS; exact mul_nonneg (hw2 S hS) (hf0 S hS)
  · exact hw1
  · intro A hA B hB
    have hAB : A ∪ B ∈ U.powerset :=
      Finset.mem_powerset.mpr (Finset.union_subset (Finset.mem_powerset.mp hA) (Finset.mem_powerset.mp hB))
    have hAiB : A ∩ B ∈ U.powerset :=
      Finset.mem_powerset.mpr (Finset.inter_subset_left.trans (Finset.mem_powerset.mp hA))
    have h1 : f A ≤ f (A ∪ B) := hf A hA (A ∪ B) hAB Finset.subset_union_left
    have hwl := hdom A hA B hB
    have hprod : (w1 A * w2 B) * f A ≤ (w2 (A ∪ B) * w1 (A ∩ B)) * f (A ∪ B) :=
      mul_le_mul hwl h1 (hf0 A hA) (mul_nonneg (hw2 (A ∪ B) hAB) (hw1 (A ∩ B) hAiB))
    linarith

private lemma powerset_union_sum {α : Type} [DecidableEq α] {W P : Finset α} (hdisj : Disjoint W P)
    (F : Finset α → ℝ) :
    ∑ S ∈ (W ∪ P).powerset, F S =
      ∑ Z ∈ W.powerset, ∑ T ∈ P.powerset, F (Z ∪ T) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun S _ => (S ∩ W, S ∩ P)) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_product, Finset.mem_powerset]
    exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
  · intro S1 hS1 S2 hS2 hEq
    have h1 : S1 ∩ W = S2 ∩ W := (Prod.ext_iff.mp hEq).1
    have h2 : S1 ∩ P = S2 ∩ P := (Prod.ext_iff.mp hEq).2
    have hs1 : S1 ⊆ W ∪ P := Finset.mem_powerset.mp hS1
    have hs2 : S2 ⊆ W ∪ P := Finset.mem_powerset.mp hS2
    have he1 : S1 = (S1 ∩ W) ∪ (S1 ∩ P) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun hx => by rcases Finset.mem_union.mp (hs1 hx) with h | h <;> [exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, h⟩],
        fun h => by rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx⟩
    have he2 : S2 = (S2 ∩ W) ∪ (S2 ∩ P) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun hx => by rcases Finset.mem_union.mp (hs2 hx) with h | h <;> [exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, h⟩],
        fun h => by rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx⟩
    rw [he1, he2, h1, h2]
  · intro ⟨Z, T⟩ hZT
    simp only [Finset.mem_product, Finset.mem_powerset] at hZT
    refine ⟨Z ∪ T, Finset.mem_powerset.mpr (Finset.union_subset_union hZT.1 hZT.2), ?_⟩
    ext x
    · simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun h => by rcases h with ⟨hZ | hT, hW⟩; exact hZ; exact (Finset.disjoint_left.mp hdisj hW (hZT.2 hT)).elim,
        fun hZ => ⟨Or.inl hZ, hZT.1 hZ⟩⟩
    · simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun h => by rcases h with ⟨hZ | hT, hP⟩; exact (Finset.disjoint_left.mp hdisj (hZT.1 hZ) hP).elim; exact hT,
        fun hT => ⟨Or.inr hT, hZT.2 hT⟩⟩
  · intro S hS
    have hs : S ⊆ W ∪ P := Finset.mem_powerset.mp hS
    congr 1
    ext x; simp only [Finset.mem_union, Finset.mem_inter]
    exact ⟨fun hx => by rcases Finset.mem_union.mp (hs hx) with h | h <;> [exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, h⟩],
      fun h => by rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx⟩

/-- Strict FKG conditioning lemma via Law of Total Covariance:
    if `f, g` depend only on `P` and have strict positive covariance given `Z0 ∈ W.powerset`,
    then they have strict positive covariance unconditionally on `W ∪ P`. -/
private lemma fkg_strict_of_cond {α : Type} [DecidableEq α] {W P : Finset α}
    (hdisj : Disjoint W P) (w f g : Finset α → ℝ)
    (hw : ∀ S ∈ (W ∪ P).powerset, 0 ≤ w S)
    (hlog : ∀ A ∈ (W ∪ P).powerset, ∀ B ∈ (W ∪ P).powerset, w A * w B ≤ w (A ∪ B) * w (A ∩ B))
    (hf0 : ∀ T ∈ P.powerset, 0 ≤ f T)
    (hg0 : ∀ T ∈ P.powerset, 0 ≤ g T)
    (hf : ∀ A ∈ P.powerset, ∀ B ∈ P.powerset, A ⊆ B → f A ≤ f B)
    (hg : ∀ A ∈ P.powerset, ∀ B ∈ P.powerset, A ⊆ B → g A ≤ g B)
    (hf_dep : ∀ Z ∈ W.powerset, ∀ T ∈ P.powerset, f (Z ∪ T) = f T)
    (hg_dep : ∀ Z ∈ W.powerset, ∀ T ∈ P.powerset, g (Z ∪ T) = g T)
    (Z0 : Finset α) (hZ0 : Z0 ∈ W.powerset)
    (hstrict : (∑ T ∈ P.powerset, w (Z0 ∪ T) * f T) * (∑ T ∈ P.powerset, w (Z0 ∪ T) * g T) <
      (∑ T ∈ P.powerset, w (Z0 ∪ T) * f T * g T) * (∑ T ∈ P.powerset, w (Z0 ∪ T))) :
    (∑ S ∈ (W ∪ P).powerset, w S * f S) * (∑ S ∈ (W ∪ P).powerset, w S * g S) <
      (∑ S ∈ (W ∪ P).powerset, w S * f S * g S) * (∑ S ∈ (W ∪ P).powerset, w S) := by
  let wM : Finset α → ℝ := fun Z => ∑ T ∈ P.powerset, w (Z ∪ T)
  have hmemWP : ∀ Z ∈ W.powerset, ∀ T ∈ P.powerset, Z ∪ T ∈ (W ∪ P).powerset := fun Z hZ T hT =>
    Finset.mem_powerset.mpr (Finset.union_subset_union (Finset.mem_powerset.mp hZ) (Finset.mem_powerset.mp hT))
  have hwM_nn : ∀ Z ∈ W.powerset, 0 ≤ wM Z := fun Z hZ =>
    Finset.sum_nonneg fun T hT => hw _ (hmemWP Z hZ T hT)
  have hdisj_union_inter : ∀ Z1 ∈ W.powerset, ∀ Z2 ∈ W.powerset,
      ∀ A ∈ P.powerset, ∀ B ∈ P.powerset,
        (Z1 ∪ A) ∪ (Z2 ∪ B) = (Z1 ∪ Z2) ∪ (A ∪ B) ∧
        (Z1 ∪ A) ∩ (Z2 ∪ B) = (Z1 ∩ Z2) ∪ (A ∩ B) := by
    intro Z1 hZ1 Z2 hZ2 A hA B hB
    constructor
    · ext x; simp; tauto
    · ext x; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h1, h2 | h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact (Finset.disjoint_left.mp hdisj (Finset.mem_powerset.mp hZ1 h1) (Finset.mem_powerset.mp hB h2)).elim
        · exact (Finset.disjoint_left.mp hdisj (Finset.mem_powerset.mp hZ2 h2) (Finset.mem_powerset.mp hA h1)).elim
        · exact Or.inr ⟨h1, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨Or.inl h1, Or.inl h2⟩
        · exact ⟨Or.inr h1, Or.inr h2⟩
  have hwM_log : ∀ Z1 ∈ W.powerset, ∀ Z2 ∈ W.powerset, wM Z1 * wM Z2 ≤ wM (Z1 ∪ Z2) * wM (Z1 ∩ Z2) := by
    intro Z1 hZ1 Z2 hZ2
    have hZ12u : Z1 ∪ Z2 ∈ W.powerset :=
      Finset.mem_powerset.mpr (Finset.union_subset (Finset.mem_powerset.mp hZ1) (Finset.mem_powerset.mp hZ2))
    have hZ12i : Z1 ∩ Z2 ∈ W.powerset :=
      Finset.mem_powerset.mpr (Finset.inter_subset_left.trans (Finset.mem_powerset.mp hZ1))
    apply ahlswede_daykin P (fun T => w (Z1 ∪ T)) (fun T => w (Z2 ∪ T))
      (fun T => w ((Z1 ∪ Z2) ∪ T)) (fun T => w ((Z1 ∩ Z2) ∪ T))
    · intro T hT; exact hw _ (hmemWP Z1 hZ1 T hT)
    · intro T hT; exact hw _ (hmemWP Z2 hZ2 T hT)
    · intro T hT; exact hw _ (hmemWP _ hZ12u T hT)
    · intro T hT; exact hw _ (hmemWP _ hZ12i T hT)
    · intro A hA B hB
      have ⟨hu, hi⟩ := hdisj_union_inter Z1 hZ1 Z2 hZ2 A hA B hB
      rw [← hu, ← hi]
      exact hlog _ (hmemWP Z1 hZ1 A hA) _ (hmemWP Z2 hZ2 B hB)
  let condE : (Finset α → ℝ) → Finset α → ℝ := fun h Z =>
    (∑ T ∈ P.powerset, w (Z ∪ T) * h T) / wM Z
  have hcondE_mono : ∀ h : Finset α → ℝ,
      (∀ T ∈ P.powerset, 0 ≤ h T) →
      (∀ A ∈ P.powerset, ∀ B ∈ P.powerset, A ⊆ B → h A ≤ h B) →
      ∀ Z1 ∈ W.powerset, ∀ Z2 ∈ W.powerset, Z1 ⊆ Z2 → 0 < wM Z1 → 0 < wM Z2 →
        condE h Z1 ≤ condE h Z2 := by
    intro h hh0 hh Z1 hZ1 Z2 hZ2 hsub hpos1 hpos2
    unfold condE
    rw [div_le_div_iff₀ hpos1 hpos2]
    apply holley_inc_nonneg P (fun T => w (Z1 ∪ T)) (fun T => w (Z2 ∪ T)) h
    · intro T hT; exact hw _ (hmemWP Z1 hZ1 T hT)
    · intro T hT; exact hw _ (hmemWP Z2 hZ2 T hT)
    · intro A hA B hB
      have ⟨hu, hi⟩ := hdisj_union_inter Z1 hZ1 Z2 hZ2 A hA B hB
      have hZ12u : Z1 ∪ Z2 = Z2 := Finset.union_eq_right.mpr hsub
      have hZ12i : Z1 ∩ Z2 = Z1 := Finset.inter_eq_left.mpr hsub
      rw [hZ12u] at hu
      rw [hZ12i] at hi
      rw [← hu, ← hi]
      exact hlog _ (hmemWP Z1 hZ1 A hA) _ (hmemWP Z2 hZ2 B hB)
    · exact hh0
    · exact hh
  -- Extend condE h to a monotone nonnegative function on all of W.powerset
  classical
  let extE : (Finset α → ℝ) → Finset α → ℝ := fun h Z =>
    let S := W.powerset.filter (fun Z' => Z' ⊆ Z ∧ 0 < wM Z')
    if hne : S.Nonempty then (S.image (condE h)).max' (hne.image _) else 0
  have hextE_nn : ∀ h : Finset α → ℝ, (∀ T ∈ P.powerset, 0 ≤ h T) →
      ∀ Z ∈ W.powerset, 0 ≤ extE h Z := by
    intro h hh0 Z _
    dsimp only [extE]
    split_ifs with hne
    · obtain ⟨Z', hZ'⟩ := hne
      have hZ'm : condE h Z' ∈ (W.powerset.filter (fun Z' => Z' ⊆ Z ∧ 0 < wM Z')).image (condE h) :=
        Finset.mem_image_of_mem _ hZ'
      refine le_trans ?_ (Finset.le_max' _ _ hZ'm)
      have hZ'W : Z' ∈ W.powerset := (Finset.mem_filter.mp hZ').1
      have hZ'p : 0 < wM Z' := (Finset.mem_filter.mp hZ').2.2
      exact div_nonneg (Finset.sum_nonneg fun T hT => mul_nonneg (hw _ (hmemWP Z' hZ'W T hT)) (hh0 T hT)) (le_of_lt hZ'p)
    · exact le_rfl
  have hextE_mono : ∀ h : Finset α → ℝ, (∀ T ∈ P.powerset, 0 ≤ h T) →
      ∀ Z1 ∈ W.powerset, ∀ Z2 ∈ W.powerset, Z1 ⊆ Z2 → extE h Z1 ≤ extE h Z2 := by
    intro h hh0 Z1 hZ1 Z2 hZ2 hsub
    dsimp only [extE]
    by_cases hne1 : (W.powerset.filter (fun Z' => Z' ⊆ Z1 ∧ 0 < wM Z')).Nonempty
    · have hne2 : (W.powerset.filter (fun Z' => Z' ⊆ Z2 ∧ 0 < wM Z')).Nonempty := by
        obtain ⟨Z', hZ'⟩ := hne1
        have hZ'f := Finset.mem_filter.mp hZ'
        exact ⟨Z', Finset.mem_filter.mpr ⟨hZ'f.1, hZ'f.2.1.trans hsub, hZ'f.2.2⟩⟩
      rw [dite_eq_left_of_eq_true (eq_true hne1), dite_eq_left_of_eq_true (eq_true hne2)]
      rw [Finset.max'_le_iff]
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨Z', hZ', rfl⟩
      have hZ'f := Finset.mem_filter.mp hZ'
      have hZ'2 : Z' ∈ W.powerset.filter (fun Z' => Z' ⊆ Z2 ∧ 0 < wM Z') :=
        Finset.mem_filter.mpr ⟨hZ'f.1, hZ'f.2.1.trans hsub, hZ'f.2.2⟩
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hZ'2)
    · rw [dite_eq_right_of_eq_false (eq_false hne1)]
      by_cases hne2 : (W.powerset.filter (fun Z' => Z' ⊆ Z2 ∧ 0 < wM Z')).Nonempty
      · rw [dite_eq_left_of_eq_true (eq_true hne2)]
        obtain ⟨Z', hZ'⟩ := hne2
        have hZ'f := Finset.mem_filter.mp hZ'
        refine le_trans ?_ (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hZ'))
        exact div_nonneg (Finset.sum_nonneg fun T hT => mul_nonneg (hw _ (hmemWP Z' hZ'f.1 T hT)) (hh0 T hT)) (le_of_lt hZ'f.2.2)
      · rw [dite_eq_right_of_eq_false (eq_false hne2)]
  have hextE_eq : ∀ h : Finset α → ℝ,
      (∀ T ∈ P.powerset, 0 ≤ h T) →
      (∀ A ∈ P.powerset, ∀ B ∈ P.powerset, A ⊆ B → h A ≤ h B) →
      ∀ Z ∈ W.powerset, 0 < wM Z → extE h Z = condE h Z := by
    intro h hh0 hh Z hZ hpos
    dsimp only [extE]
    have hZmem : Z ∈ W.powerset.filter (fun Z' => Z' ⊆ Z ∧ 0 < wM Z') :=
      Finset.mem_filter.mpr ⟨hZ, Finset.Subset.refl _, hpos⟩
    have hne : (W.powerset.filter (fun Z' => Z' ⊆ Z ∧ 0 < wM Z')).Nonempty := ⟨Z, hZmem⟩
    rw [dite_eq_left_of_eq_true (eq_true hne)]
    apply le_antisymm
    · rw [Finset.max'_le_iff]
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨Z', hZ', rfl⟩
      have hZ'f := Finset.mem_filter.mp hZ'
      exact hcondE_mono h hh0 hh Z' hZ'f.1 Z hZ hZ'f.2.1 hZ'f.2.2 hpos
    · exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hZmem)
  -- Check wM Z0 > 0 from hstrict
  have hwM_Z0_pos : 0 < wM Z0 := by
    by_contra hle
    have hz : wM Z0 = 0 := le_antisymm (not_lt.mp hle) (hwM_nn Z0 hZ0)
    have hall0 : ∀ T ∈ P.powerset, w (Z0 ∪ T) = 0 := by
      have hsum0 : ∑ T ∈ P.powerset, w (Z0 ∪ T) = 0 := hz
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun T hT => hw _ (hmemWP Z0 hZ0 T hT))).mp hsum0
    have hlhs : (∑ T ∈ P.powerset, w (Z0 ∪ T) * f T) * (∑ T ∈ P.powerset, w (Z0 ∪ T) * g T) = 0 := by
      rw [Finset.sum_eq_zero (fun T hT => by rw [hall0 T hT, zero_mul]), zero_mul]
    have hrhs : (∑ T ∈ P.powerset, w (Z0 ∪ T) * f T * g T) * (∑ T ∈ P.powerset, w (Z0 ∪ T)) = 0 := by
      have hsum0 : ∑ T ∈ P.powerset, w (Z0 ∪ T) = 0 := hz
      rw [hsum0, mul_zero]
    linarith
  have hZtot_pos : 0 < ∑ Z ∈ W.powerset, wM Z :=
    lt_of_lt_of_le hwM_Z0_pos (Finset.single_le_sum hwM_nn hZ0)
  -- Express sums over (W ∪ P).powerset via W.powerset
  have hsum_w : ∑ S ∈ (W ∪ P).powerset, w S = ∑ Z ∈ W.powerset, wM Z :=
    powerset_union_sum hdisj w
  have hsum_wf : ∑ S ∈ (W ∪ P).powerset, w S * f S = ∑ Z ∈ W.powerset, wM Z * extE f Z := by
    rw [powerset_union_sum hdisj]
    refine Finset.sum_congr rfl fun Z hZ => ?_
    have hrew : ∑ T ∈ P.powerset, w (Z ∪ T) * f (Z ∪ T) = ∑ T ∈ P.powerset, w (Z ∪ T) * f T :=
      Finset.sum_congr rfl fun T hT => by rw [hf_dep Z hZ T hT]
    rw [hrew]
    by_cases hp : 0 < wM Z
    · rw [hextE_eq f hf0 hf Z hZ hp]; unfold condE; field_simp [ne_of_gt hp]
    · have hz : wM Z = 0 := le_antisymm (not_lt.mp hp) (hwM_nn Z hZ)
      have hall0 : ∀ T ∈ P.powerset, w (Z ∪ T) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun T hT => hw _ (hmemWP Z hZ T hT))).mp hz
      rw [hz, zero_mul, Finset.sum_eq_zero (fun T hT => by rw [hall0 T hT, zero_mul])]
  have hsum_wg : ∑ S ∈ (W ∪ P).powerset, w S * g S = ∑ Z ∈ W.powerset, wM Z * extE g Z := by
    rw [powerset_union_sum hdisj]
    refine Finset.sum_congr rfl fun Z hZ => ?_
    have hrew : ∑ T ∈ P.powerset, w (Z ∪ T) * g (Z ∪ T) = ∑ T ∈ P.powerset, w (Z ∪ T) * g T :=
      Finset.sum_congr rfl fun T hT => by rw [hg_dep Z hZ T hT]
    rw [hrew]
    by_cases hp : 0 < wM Z
    · rw [hextE_eq g hg0 hg Z hZ hp]; unfold condE; field_simp [ne_of_gt hp]
    · have hz : wM Z = 0 := le_antisymm (not_lt.mp hp) (hwM_nn Z hZ)
      have hall0 : ∀ T ∈ P.powerset, w (Z ∪ T) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun T hT => hw _ (hmemWP Z hZ T hT))).mp hz
      rw [hz, zero_mul, Finset.sum_eq_zero (fun T hT => by rw [hall0 T hT, zero_mul])]
  have hsum_wfg : ∑ S ∈ (W ∪ P).powerset, w S * f S * g S =
      ∑ Z ∈ W.powerset, ∑ T ∈ P.powerset, w (Z ∪ T) * f T * g T := by
    rw [powerset_union_sum hdisj]
    refine Finset.sum_congr rfl fun Z hZ => Finset.sum_congr rfl fun T hT => ?_
    rw [hf_dep Z hZ T hT, hg_dep Z hZ T hT]
  -- Pointwise conditional covariance ≥ 0, and > 0 at Z0
  have hcond_ge : ∀ Z ∈ W.powerset,
      wM Z * extE f Z * extE g Z ≤ ∑ T ∈ P.powerset, w (Z ∪ T) * f T * g T := by
    intro Z hZ
    by_cases hp : 0 < wM Z
    · rw [hextE_eq f hf0 hf Z hZ hp, hextE_eq g hg0 hg Z hZ hp]
      unfold condE
      have hfkg := fkg_inc_nonneg P (fun T => w (Z ∪ T)) f g
        (fun T hT => hw _ (hmemWP Z hZ T hT))
        (fun A hA B hB => by
          have ⟨hu, hi⟩ := hdisj_union_inter Z hZ Z hZ A hA B hB
          rw [Finset.union_idempotent] at hu
          rw [Finset.inter_self] at hi
          rw [← hu, ← hi]
          exact hlog _ (hmemWP Z hZ A hA) _ (hmemWP Z hZ B hB))
        hf0 hg0 hf hg
      have hne : wM Z ≠ 0 := ne_of_gt hp
      have hrew : wM Z * ((∑ T ∈ P.powerset, w (Z ∪ T) * f T) / wM Z) *
          ((∑ T ∈ P.powerset, w (Z ∪ T) * g T) / wM Z) =
          ((∑ T ∈ P.powerset, w (Z ∪ T) * f T) * (∑ T ∈ P.powerset, w (Z ∪ T) * g T)) / wM Z := by
        field_simp [hne]
      rw [hrew, div_le_iff₀ hp]
      exact hfkg
    · have hz : wM Z = 0 := le_antisymm (not_lt.mp hp) (hwM_nn Z hZ)
      rw [hz, zero_mul, zero_mul]
      exact Finset.sum_nonneg fun T hT => mul_nonneg (mul_nonneg (hw _ (hmemWP Z hZ T hT)) (hf0 T hT)) (hg0 T hT)
  have hcond_gt_Z0 : wM Z0 * extE f Z0 * extE g Z0 < ∑ T ∈ P.powerset, w (Z0 ∪ T) * f T * g T := by
    rw [hextE_eq f hf0 hf Z0 hZ0 hwM_Z0_pos, hextE_eq g hg0 hg Z0 hZ0 hwM_Z0_pos]
    unfold condE
    have hne : wM Z0 ≠ 0 := ne_of_gt hwM_Z0_pos
    have hrew : wM Z0 * ((∑ T ∈ P.powerset, w (Z0 ∪ T) * f T) / wM Z0) *
        ((∑ T ∈ P.powerset, w (Z0 ∪ T) * g T) / wM Z0) =
        ((∑ T ∈ P.powerset, w (Z0 ∪ T) * f T) * (∑ T ∈ P.powerset, w (Z0 ∪ T) * g T)) / wM Z0 := by
      field_simp [hne]
    rw [hrew, div_lt_iff₀ hwM_Z0_pos]
    exact hstrict
  have hsum_strict : ∑ Z ∈ W.powerset, wM Z * extE f Z * extE g Z <
      ∑ Z ∈ W.powerset, ∑ T ∈ P.powerset, w (Z ∪ T) * f T * g T :=
    Finset.sum_lt_sum hcond_ge ⟨Z0, hZ0, hcond_gt_Z0⟩
  -- FKG on W.powerset with weight wM
  have hfkgW := fkg_inc_nonneg W wM (extE f) (extE g) hwM_nn hwM_log
    (hextE_nn f hf0) (hextE_nn g hg0) (hextE_mono f hf0) (hextE_mono g hg0)
  rw [hsum_w, hsum_wf, hsum_wg, hsum_wfg]
  calc (∑ Z ∈ W.powerset, wM Z * extE f Z) * (∑ Z ∈ W.powerset, wM Z * extE g Z)
      ≤ (∑ Z ∈ W.powerset, wM Z * extE f Z * extE g Z) * (∑ Z ∈ W.powerset, wM Z) := hfkgW
    _ < (∑ Z ∈ W.powerset, ∑ T ∈ P.powerset, w (Z ∪ T) * f T * g T) * (∑ Z ∈ W.powerset, wM Z) :=
        mul_lt_mul_of_pos_right hsum_strict hZtot_pos


/-! ### Part A2: Bipartite hard-core model, path covariance, and Lemma 1 (`claim_8`) -/

/-- Vertex `v` is uncovered in independent set `I` if no neighbor of `v` belongs to `I`. -/
def isUncovered {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : Finset V) (v : V) : Prop :=
  ∀ w ∈ I, ¬ G.Adj v w

instance instDecidableIsUncovered {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : Finset V) (v : V) : Decidable (isUncovered G I v) := by
  unfold isUncovered
  infer_instance

/-- Probability that `S ⊆ I` in the hard-core model on `G` at fugacity `lam`. -/
noncomputable def probIndepSub {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (S : Finset V) : ℝ :=
  (∑ I ∈ (indepSets G).filter (fun I => S ⊆ I), lam ^ I.card) / indepPoly G lam

/-- Probability that every vertex in `S` is uncovered in the hard-core model on `G` at fugacity `lam`. -/
noncomputable def probUncovSub {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (S : Finset V) : ℝ :=
  (∑ I ∈ (indepSets G).filter (fun I => ∀ v ∈ S, isUncovered G I v), lam ^ I.card) / indepPoly G lam

/-- Bipartite lattice involution flipping membership on the `false` side `O`. -/
def bipMap {V : Type} [Fintype V] [DecidableEq V] (c : V → Bool) (S : Finset V) : Finset V :=
  (S ∩ Finset.univ.filter (fun v => c v = true)) ∪
    (Finset.univ.filter (fun v => c v = false) \ S)

private lemma mem_bipMap {V : Type} [Fintype V] [DecidableEq V] (c : V → Bool)
    (S : Finset V) (v : V) :
    v ∈ bipMap c S ↔ (c v = true ∧ v ∈ S) ∨ (c v = false ∧ v ∉ S) := by
  unfold bipMap
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter,
    Finset.mem_univ, true_and]
  tauto

private lemma bipMap_invol {V : Type} [Fintype V] [DecidableEq V] (c : V → Bool)
    (S : Finset V) : bipMap c (bipMap c S) = S := by
  ext v
  rw [mem_bipMap, mem_bipMap]
  cases hc : c v <;> simp

private lemma bipMap_indep_iff {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool)
    (hc : ∀ x y : V, G.Adj x y → c x ≠ c y) (S : Finset V) :
    IsIndep G (bipMap c S) ↔
      ∀ x y : V, G.Adj x y → c x = true → x ∈ S → y ∈ S := by
  constructor
  · intro hind x y hxy hcx hxS
    have hcy : c y = false := by
      have hne := hc x y hxy
      rw [hcx] at hne
      cases hy : c y
      · rfl
      · exact (hne hy.symm).elim
    by_contra hyS
    have hxI : x ∈ bipMap c S := (mem_bipMap c S x).mpr (Or.inl ⟨hcx, hxS⟩)
    have hyI : y ∈ bipMap c S := (mem_bipMap c S y).mpr (Or.inr ⟨hcy, hyS⟩)
    exact hind x hxI y hyI hxy
  · intro h x hx y hy hxy
    have hne := hc x y hxy
    rcases (mem_bipMap c S x).mp hx with ⟨hcx, hxS⟩ | ⟨hcx, hxS⟩
    · rcases (mem_bipMap c S y).mp hy with ⟨hcy, _⟩ | ⟨hcy, hyS⟩
      · exact hne (by rw [hcx, hcy])
      · exact hyS (h x y hxy hcx hxS)
    · rcases (mem_bipMap c S y).mp hy with ⟨hcy, hyS⟩ | ⟨hcy, _⟩
      · exact hxS (h y x hxy.symm hcy hyS)
      · exact hne (by rw [hcx, hcy])

private lemma bipMap_card_union_inter {V : Type} [Fintype V] [DecidableEq V]
    (c : V → Bool) (A B : Finset V) :
    (bipMap c (A ∪ B)).card + (bipMap c (A ∩ B)).card =
      (bipMap c A).card + (bipMap c B).card := by
  let E := Finset.univ.filter (fun v => c v = true)
  let O := Finset.univ.filter (fun v => c v = false)
  have hdisj : ∀ S : Finset V, Disjoint (S ∩ E) (O \ S) := fun S => by
    rw [Finset.disjoint_left]
    intro v h1 h2
    have h1' := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
    have h2' := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2
    rw [h1'] at h2'; exact Bool.noConfusion h2'
  have hcard : ∀ S : Finset V, (bipMap c S).card + (S ∩ O).card = (S ∩ E).card + O.card := by
    intro S
    have h1 : (bipMap c S).card = (S ∩ E).card + (O \ S).card :=
      Finset.card_union_of_disjoint (hdisj S)
    have h2 : (O \ S).card + (S ∩ O).card = O.card := by
      have hu : (O \ S) ∪ (S ∩ O) = O := by ext x; simp; tauto
      have hd : Disjoint (O \ S) (S ∩ O) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).1
      rw [← Finset.card_union_of_disjoint hd, hu]
    omega
  have hE : ((A ∪ B) ∩ E).card + ((A ∩ B) ∩ E).card = (A ∩ E).card + (B ∩ E).card := by
    have h1 : (A ∪ B) ∩ E = (A ∩ E) ∪ (B ∩ E) := Finset.union_inter_distrib_right A B E
    have h2 : (A ∩ B) ∩ E = (A ∩ E) ∩ (B ∩ E) := by ext x; simp
    rw [h1, h2]
    exact Finset.card_union_add_card_inter (A ∩ E) (B ∩ E)
  have hO : ((A ∪ B) ∩ O).card + ((A ∩ B) ∩ O).card = (A ∩ O).card + (B ∩ O).card := by
    have h1 : (A ∪ B) ∩ O = (A ∩ O) ∪ (B ∩ O) := Finset.union_inter_distrib_right A B O
    have h2 : (A ∩ B) ∩ O = (A ∩ O) ∩ (B ∩ O) := by ext x; simp
    rw [h1, h2]
    exact Finset.card_union_add_card_inter (A ∩ O) (B ∩ O)
  have hcAB := hcard (A ∪ B)
  have hcAiB := hcard (A ∩ B)
  have hcA := hcard A
  have hcB := hcard B
  omega

/-- Hard-core weight pushed forward to the bipartite lattice via `bipMap c`. -/
noncomputable def bipWeight {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) (lam : ℝ) (S : Finset V) : ℝ :=
  if IsIndep G (bipMap c S) then lam ^ (bipMap c S).card else 0

private lemma bipWeight_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) {lam : ℝ} (hlam : 0 ≤ lam)
    (S : Finset V) : 0 ≤ bipWeight G c lam S := by
  unfold bipWeight
  split_ifs
  · exact pow_nonneg hlam _
  · exact le_rfl

private lemma bipWeight_log_supermod {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool)
    (hc : ∀ x y : V, G.Adj x y → c x ≠ c y) {lam : ℝ} (hlam : 0 ≤ lam)
    (A B : Finset V) :
    bipWeight G c lam A * bipWeight G c lam B ≤
      bipWeight G c lam (A ∪ B) * bipWeight G c lam (A ∩ B) := by
  unfold bipWeight
  by_cases hA : IsIndep G (bipMap c A)
  · by_cases hB : IsIndep G (bipMap c B)
    · have hAuB : IsIndep G (bipMap c (A ∪ B)) := by
        rw [bipMap_indep_iff G c hc] at hA hB ⊢
        intro x y hxy hcx hxAB
        rcases Finset.mem_union.mp hxAB with hxA | hxB
        · exact Finset.mem_union_left _ (hA x y hxy hcx hxA)
        · exact Finset.mem_union_right _ (hB x y hxy hcx hxB)
      have hAiB : IsIndep G (bipMap c (A ∩ B)) := by
        rw [bipMap_indep_iff G c hc] at hA hB ⊢
        intro x y hxy hcx hxAB
        rcases Finset.mem_inter.mp hxAB with ⟨hxA, hxB⟩
        exact Finset.mem_inter.mpr ⟨hA x y hxy hcx hxA, hB x y hxy hcx hxB⟩
      simp only [hA, hB, hAuB, hAiB, ↓reduceIte]
      rw [← pow_add, ← pow_add, bipMap_card_union_inter]
    · simp only [hA, hB, ↓reduceIte, mul_zero]
      split_ifs <;> positivity
  · simp only [hA, ↓reduceIte, zero_mul]
    split_ifs <;> positivity

private lemma sum_bipWeight_eq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) (lam : ℝ) (f : Finset V → ℝ) :
    ∑ S ∈ (Finset.univ : Finset V).powerset, bipWeight G c lam S * f (bipMap c S) =
      ∑ I ∈ indepSets G, lam ^ I.card * f I := by
  have h1 : ∑ S ∈ (Finset.univ : Finset V).powerset, bipWeight G c lam S * f (bipMap c S) =
      ∑ S ∈ (Finset.univ : Finset (Finset V)),
        if IsIndep G (bipMap c S) then lam ^ (bipMap c S).card * f (bipMap c S) else 0 := by
    rw [Finset.powerset_univ]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold bipWeight
    split_ifs <;> ring
  rw [h1, ← Finset.sum_filter]
  refine Finset.sum_bij (fun S _ => bipMap c S) ?_ ?_ ?_ ?_
  · intro S hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2⟩
  · intro S1 _ S2 _ hEq
    have := congrArg (bipMap c) hEq
    simpa [bipMap_invol] using this
  · intro I hI
    refine ⟨bipMap c I, ?_, bipMap_invol c I⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [bipMap_invol]; exact (Finset.mem_filter.mp hI).2⟩
  · intro _ _; rfl

private lemma sum_bipWeight_filter {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) (lam : ℝ)
    (P : Finset V → Prop) [DecidablePred P] :
    ∑ S ∈ (Finset.univ : Finset V).powerset,
        bipWeight G c lam S * (if P (bipMap c S) then (1 : ℝ) else 0) =
      ∑ I ∈ (indepSets G).filter P, lam ^ I.card := by
  have h := sum_bipWeight_eq G c lam (fun I => if P I then (1 : ℝ) else 0)
  rw [h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun I _ => by split_ifs <;> ring

/-- Path independence polynomial `P_{P_n}(lam)` satisfying `a_0 = 1, a_1 = 1 + lam, a_{k+2} = a_{k+1} + lam * a_k`. -/
def pathPoly (lam : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1 + lam
  | k + 2 => pathPoly lam (k + 1) + lam * pathPoly lam k

private lemma pathPoly_cassini (lam : ℝ) (k : ℕ) :
    pathPoly lam (k + 2) * pathPoly lam k - (pathPoly lam (k + 1)) ^ 2 =
      (-1 : ℝ) ^ (k + 1) * lam ^ (k + 2) := by
  induction k with
  | zero =>
    simp only [pathPoly]
    ring
  | succ k ih =>
    have h1 : pathPoly lam (k + 3) = pathPoly lam (k + 2) + lam * pathPoly lam (k + 1) := rfl
    have h2 : pathPoly lam (k + 2) = pathPoly lam (k + 1) + lam * pathPoly lam k := rfl
    rw [h1]
    calc (pathPoly lam (k + 2) + lam * pathPoly lam (k + 1)) * pathPoly lam (k + 1) -
          (pathPoly lam (k + 2)) ^ 2
        = pathPoly lam (k + 2) * (pathPoly lam (k + 1) - pathPoly lam (k + 2)) +
          lam * (pathPoly lam (k + 1)) ^ 2 := by ring
      _ = pathPoly lam (k + 2) * (-lam * pathPoly lam k) + lam * (pathPoly lam (k + 1)) ^ 2 := by
          rw [h2]; ring
      _ = -lam * (pathPoly lam (k + 2) * pathPoly lam k - (pathPoly lam (k + 1)) ^ 2) := by ring
      _ = -lam * ((-1 : ℝ) ^ (k + 1) * lam ^ (k + 2)) := by rw [ih]
      _ = (-1 : ℝ) ^ (k + 2) * lam ^ (k + 3) := by rw [pow_succ, pow_succ]; ring

private lemma pathPoly_even_cov (lam : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    (if m = 1 then lam ^ 2 else lam ^ 2 * pathPoly lam (2 * m - 3)) * pathPoly lam (2 * m + 1) -
      (lam * pathPoly lam (2 * m - 1)) ^ 2 = lam ^ (2 * m + 1) := by
  by_cases hm1 : m = 1
  · subst hm1
    simp only [↓reduceIte, Nat.mul_one]
    have h3 : pathPoly lam 3 = 1 + 3 * lam + lam ^ 2 := by simp [pathPoly]; ring
    have h1 : pathPoly lam 1 = 1 + lam := rfl
    rw [h3, h1]; ring
  · simp only [hm1, ↓reduceIte]
    have hm2 : 2 ≤ m := by omega
    set k := 2 * m - 3
    have hk0 : 2 * m - 1 = k + 2 := by omega
    have hk1 : 2 * m = k + 3 := by omega
    have hk2 : 2 * m + 1 = k + 4 := by omega
    have hkeven : Even (k + 1) := ⟨m - 1, by omega⟩
    rw [hk0, hk2]
    have hp4 : pathPoly lam (k + 4) = pathPoly lam (k + 3) + lam * pathPoly lam (k + 2) := rfl
    have hp3 : pathPoly lam (k + 3) = pathPoly lam (k + 2) + lam * pathPoly lam (k + 1) := rfl
    have hp2 : pathPoly lam (k + 2) = pathPoly lam (k + 1) + lam * pathPoly lam k := rfl
    have hcas := pathPoly_cassini lam k
    have hneg : (-1 : ℝ) ^ (k + 1) = 1 := hkeven.neg_one_pow
    rw [hneg, one_mul] at hcas
    have hcancel : pathPoly lam (k + 4) * pathPoly lam k - (pathPoly lam (k + 2)) ^ 2 =
        pathPoly lam (k + 2) * pathPoly lam k - (pathPoly lam (k + 1)) ^ 2 := by
      linear_combination pathPoly lam k * hp4 + pathPoly lam k * hp3 -
        (pathPoly lam (k + 2) + pathPoly lam (k + 1)) * hp2
    have hmul : lam ^ 2 * pathPoly lam k * pathPoly lam (k + 4) - (lam * pathPoly lam (k + 2)) ^ 2 =
        lam ^ 2 * (pathPoly lam (k + 2) * pathPoly lam k - (pathPoly lam (k + 1)) ^ 2) := by
      linear_combination lam ^ 2 * hcancel
    rw [hmul, hcas, ← pow_add]
    congr 1; omega

/-- Path independent sets on `Fin n`. -/
def pathIndep (n : ℕ) (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i.val + 1 ≠ j.val

instance instDecidablePathIndep (n : ℕ) (S : Finset (Fin n)) : Decidable (pathIndep n S) := by
  unfold pathIndep
  infer_instance

private lemma sum_pathIndep (n : ℕ) (lam : ℝ) :
    ∑ S ∈ Finset.univ.filter (pathIndep n), lam ^ S.card = pathPoly lam n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      have hfilt : Finset.univ.filter (pathIndep 0) = {∅} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun _ => Finset.eq_empty_of_isEmpty S, fun _ i => Fin.elim0 i⟩
      rw [hfilt]; simp [pathPoly]
    | 1 =>
      have hfilt : Finset.univ.filter (pathIndep 1) = {∅, {(0 : Fin 1)}} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro _
          by_cases h0 : (0 : Fin 1) ∈ S
          · right; ext x; fin_cases x; simp [h0]
          · left; ext x; fin_cases x; simp [h0]
        · rintro (rfl | rfl) <;> intro i hi j hj
          · simp at hi
          · simp at hi hj; rw [hi, hj]; decide
      rw [hfilt, Finset.sum_pair]
      · simp [pathPoly]
      · intro h; exact Finset.singleton_ne_empty _ h.symm
    | k + 2 =>
      let last : Fin (k + 2) := ⟨k + 1, by omega⟩
      let prev : Fin (k + 2) := ⟨k, by omega⟩
      let A := (Finset.univ.filter (pathIndep (k + 2))).filter (fun S => last ∉ S)
      let B := (Finset.univ.filter (pathIndep (k + 2))).filter (fun S => last ∈ S)
      have hsplit : ∑ S ∈ Finset.univ.filter (pathIndep (k + 2)), lam ^ S.card =
          (∑ S ∈ A, lam ^ S.card) + (∑ S ∈ B, lam ^ S.card) := by
        rw [← Finset.sum_union]
        · congr 1; ext S; simp only [A, B, Finset.mem_union, Finset.mem_filter]; tauto
        · rw [Finset.disjoint_left]; intro S h1 h2
          exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hA : ∑ S ∈ A, lam ^ S.card = pathPoly lam (k + 1) := by
        rw [← ih (k + 1) (by omega)]
        refine Finset.sum_bij (fun S _ => S.image Fin.castSucc) ?_ ?_ ?_ ?_ |>.symm
        · intro S hS
          have hp := (Finset.mem_filter.mp hS).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · intro i hi j hj
            rcases Finset.mem_image.mp hi with ⟨i', hi', rfl⟩
            rcases Finset.mem_image.mp hj with ⟨j', hj', rfl⟩
            exact hp i' hi' j' hj'
          · intro hmem
            rcases Finset.mem_image.mp hmem with ⟨i', _, hEq⟩
            have : i'.val = k + 1 := congrArg Fin.val hEq
            omega
        · intro S1 _ S2 _ hEq
          ext x
          have := Finset.ext_iff.mp hEq (Fin.castSucc x)
          simp only [Finset.mem_image] at this
          constructor
          · intro hx
            obtain ⟨y, hy, hxy⟩ := this.mp ⟨x, hx, rfl⟩
            exact (Fin.castSucc_injective _ hxy) ▸ hy
          · intro hx
            obtain ⟨y, hy, hxy⟩ := this.mpr ⟨x, hx, rfl⟩
            exact (Fin.castSucc_injective _ hxy) ▸ hy
        · intro S hS
          have hSf := Finset.mem_filter.mp hS
          have hp := (Finset.mem_filter.mp hSf.1).2
          have hnot : last ∉ S := hSf.2
          let T : Finset (Fin (k + 1)) := Finset.univ.filter (fun x => Fin.castSucc x ∈ S)
          refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · intro i hi j hj
            exact hp _ (Finset.mem_filter.mp hi).2 _ (Finset.mem_filter.mp hj).2
          · ext x
            simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨y, hy, rfl⟩; exact hy
            · intro hx
              have hlt : x.val < k + 1 := by
                have hne : x ≠ last := fun h => hnot (h ▸ hx)
                have := x.isLt
                have : x.val ≠ k + 1 := fun hv => hne (Fin.ext hv)
                omega
              exact ⟨⟨x.val, hlt⟩, by simpa using hx, by ext; rfl⟩
        · intro S _
          rw [Finset.card_image_of_injective _ (Fin.castSucc_injective _)]
      have hB : ∑ S ∈ B, lam ^ S.card = lam * pathPoly lam k := by
        rw [← ih k (by omega), Finset.mul_sum]
        let emb : Fin k → Fin (k + 2) := fun x => ⟨x.val, by omega⟩
        have hemb_inj : Function.Injective emb := fun x y h => Fin.ext (by
          have hv : (emb x).val = (emb y).val := congrArg Fin.val h
          simpa [emb] using hv)
        refine Finset.sum_bij (fun S _ => insert last (S.image emb)) ?_ ?_ ?_ ?_ |>.symm
        · intro S hS
          have hp := (Finset.mem_filter.mp hS).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_insert_self _ _⟩
          intro i hi j hj
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · rcases Finset.mem_insert.mp hj with rfl | hj'
            · simp [last]
            · rcases Finset.mem_image.mp hj' with ⟨j', _, rfl⟩
              simp [last, emb]; omega
          · rcases Finset.mem_image.mp hi' with ⟨i', hi'', rfl⟩
            rcases Finset.mem_insert.mp hj with rfl | hj'
            · simp [last, emb]; omega
            · rcases Finset.mem_image.mp hj' with ⟨j', hj'', rfl⟩
              exact hp i' hi'' j' hj''
        · intro S1 _ S2 _ hEq
          have hnot1 : last ∉ S1.image emb := by
            intro hm; rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩
            have : x.val = k + 1 := congrArg Fin.val hx; omega
          have hnot2 : last ∉ S2.image emb := by
            intro hm; rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩
            have : x.val = k + 1 := congrArg Fin.val hx; omega
          have him : S1.image emb = S2.image emb := by
            have := congrArg (fun X => X.erase last) hEq
            simpa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] using this
          ext x
          have := Finset.ext_iff.mp him (emb x)
          simp only [Finset.mem_image] at this
          constructor
          · intro hx
            obtain ⟨y, hy, hxy⟩ := this.mp ⟨x, hx, rfl⟩
            exact (hemb_inj hxy) ▸ hy
          · intro hx
            obtain ⟨y, hy, hxy⟩ := this.mpr ⟨x, hx, rfl⟩
            exact (hemb_inj hxy) ▸ hy
        · intro S hS
          have hSf := Finset.mem_filter.mp hS
          have hp := (Finset.mem_filter.mp hSf.1).2
          have hlast : last ∈ S := hSf.2
          have hnotprev : prev ∉ S := fun hprev => hp prev hprev last hlast rfl
          let T : Finset (Fin k) := Finset.univ.filter (fun x => emb x ∈ S)
          refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · intro i hi j hj
            exact hp _ (Finset.mem_filter.mp hi).2 _ (Finset.mem_filter.mp hj).2
          · ext x
            simp only [T, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro (rfl | ⟨y, hy, rfl⟩)
              · exact hlast
              · exact hy
            · intro hx
              by_cases hxl : x = last
              · exact Or.inl hxl
              · right
                have hxp : x ≠ prev := fun h => hnotprev (h ▸ hx)
                have hlt : x.val < k := by
                  have := x.isLt
                  have h1 : x.val ≠ k + 1 := fun hv => hxl (Fin.ext hv)
                  have h2 : x.val ≠ k := fun hv => hxp (Fin.ext hv)
                  omega
                exact ⟨⟨x.val, hlt⟩, by simpa [emb] using hx, by ext; rfl⟩
        · intro S _
          have hnot : last ∉ S.image emb := by
            intro hm; rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩
            have : x.val = k + 1 := congrArg Fin.val hx; omega
          rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hemb_inj, pow_succ]
          ring
      rw [hsplit, hA, hB]; rfl

/-- Endpoint-filtered sums for `pathIndep (L + 1)` with `L ≥ 2`. -/
private lemma pathIndep_endpoint_cov (L : ℕ) (hL : 2 ≤ L) (hEven : Even L)
    {lam : ℝ} (hlam : 0 < lam) :
    let Iset := Finset.univ.filter (pathIndep (L + 1))
    let v0 : Fin (L + 1) := ⟨0, by omega⟩
    let vL : Fin (L + 1) := ⟨L, by omega⟩
    (∑ S ∈ Iset.filter (fun S => v0 ∈ S), lam ^ S.card) *
      (∑ S ∈ Iset.filter (fun S => vL ∈ S), lam ^ S.card) <
    (∑ S ∈ Iset.filter (fun S => v0 ∈ S ∧ vL ∈ S), lam ^ S.card) *
      (∑ S ∈ Iset, lam ^ S.card) := by
  intro Iset v0 vL
  have htot : ∑ S ∈ Iset, lam ^ S.card = pathPoly lam (L + 1) := sum_pathIndep (L + 1) lam
  have hv0 : ∑ S ∈ Iset.filter (fun S => v0 ∈ S), lam ^ S.card = lam * pathPoly lam (L - 1) := by
    rw [← sum_pathIndep (L - 1) lam, Finset.mul_sum]
    let emb : Fin (L - 1) → Fin (L + 1) := fun x => ⟨x.val + 2, by omega⟩
    have hemb_inj : Function.Injective emb := fun x y h => Fin.ext (by
      have hv : (emb x).val = (emb y).val := congrArg Fin.val h
      simp only [emb] at hv; omega)
    refine Finset.sum_bij (fun S _ => insert v0 (S.image emb)) ?_ ?_ ?_ ?_ |>.symm
    · intro S hS
      have hp := (Finset.mem_filter.mp hS).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_insert_self _ _⟩
      intro i hi j hj
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · rcases Finset.mem_insert.mp hj with rfl | hj'
        · simp [v0]
        · rcases Finset.mem_image.mp hj' with ⟨j', _, rfl⟩
          simp [v0, emb]
      · rcases Finset.mem_image.mp hi' with ⟨i', hi'', rfl⟩
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · simp [v0, emb]
        · rcases Finset.mem_image.mp hj' with ⟨j', hj'', rfl⟩
          have := hp i' hi'' j' hj''
          simp [emb]; omega
    · intro S1 _ S2 _ hEq
      have hnot1 : v0 ∉ S1.image emb := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩
        have := congrArg Fin.val hx; simp [v0, emb] at this
      have hnot2 : v0 ∉ S2.image emb := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩
        have := congrArg Fin.val hx; simp [v0, emb] at this
      have him : S1.image emb = S2.image emb := by
        have := congrArg (fun X => X.erase v0) hEq
        simpa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] using this
      ext x
      have := Finset.ext_iff.mp him (emb x)
      simp only [Finset.mem_image] at this
      exact ⟨fun hx => by obtain ⟨y, hy, hxy⟩ := this.mp ⟨x, hx, rfl⟩; exact (hemb_inj hxy) ▸ hy,
        fun hx => by obtain ⟨y, hy, hxy⟩ := this.mpr ⟨x, hx, rfl⟩; exact (hemb_inj hxy) ▸ hy⟩
    · intro S hS
      have hSf := Finset.mem_filter.mp hS
      have hp := (Finset.mem_filter.mp hSf.1).2
      have hv0S : v0 ∈ S := hSf.2
      have hv1not : (⟨1, by omega⟩ : Fin (L + 1)) ∉ S := fun h1 => hp v0 hv0S ⟨1, by omega⟩ h1 rfl
      let T : Finset (Fin (L - 1)) := Finset.univ.filter (fun x => emb x ∈ S)
      refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · intro i hi j hj
        have := hp _ (Finset.mem_filter.mp hi).2 _ (Finset.mem_filter.mp hj).2
        simp [emb] at this; omega
      · ext x
        simp only [T, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨y, hy, rfl⟩)
          · exact hv0S
          · exact hy
        · intro hx
          by_cases hx0 : x = v0
          · exact Or.inl hx0
          · right
            have hx1 : x ≠ ⟨1, by omega⟩ := fun h => hv1not (h ▸ hx)
            have hge2 : 2 ≤ x.val := by
              have hne0 : x.val ≠ 0 := fun h => hx0 (Fin.ext h)
              have hne1 : x.val ≠ 1 := fun h => hx1 (Fin.ext h)
              omega
            refine ⟨⟨x.val - 2, by omega⟩, ?_, by ext; simp [emb]; omega⟩
            have heq : emb ⟨x.val - 2, by omega⟩ = x := by ext; simp [emb]; omega
            rw [heq]; exact hx
    · intro S _
      have hnot : v0 ∉ S.image emb := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩
        have := congrArg Fin.val hx; simp [v0, emb] at this
      rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hemb_inj, pow_succ]
      ring
  have hvL : ∑ S ∈ Iset.filter (fun S => vL ∈ S), lam ^ S.card = lam * pathPoly lam (L - 1) := by
    rw [← sum_pathIndep (L - 1) lam, Finset.mul_sum]
    let emb : Fin (L - 1) → Fin (L + 1) := fun x => ⟨x.val, by omega⟩
    have hemb_inj : Function.Injective emb := fun x y h => Fin.ext (by
      have hv : (emb x).val = (emb y).val := congrArg Fin.val h
      simpa [emb] using hv)
    refine Finset.sum_bij (fun S _ => insert vL (S.image emb)) ?_ ?_ ?_ ?_ |>.symm
    · intro S hS
      have hp := (Finset.mem_filter.mp hS).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_insert_self _ _⟩
      intro i hi j hj
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · rcases Finset.mem_insert.mp hj with rfl | hj'
        · simp [vL]
        · rcases Finset.mem_image.mp hj' with ⟨j', _, rfl⟩
          simp [vL, emb]; omega
      · rcases Finset.mem_image.mp hi' with ⟨i', hi'', rfl⟩
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · simp [vL, emb]; omega
        · rcases Finset.mem_image.mp hj' with ⟨j', hj'', rfl⟩
          exact hp i' hi'' j' hj''
    · intro S1 _ S2 _ hEq
      have hnot1 : vL ∉ S1.image emb := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩
        have : x.val = L := congrArg Fin.val hx; omega
      have hnot2 : vL ∉ S2.image emb := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩
        have : x.val = L := congrArg Fin.val hx; omega
      have him : S1.image emb = S2.image emb := by
        have := congrArg (fun X => X.erase vL) hEq
        simpa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] using this
      ext x
      have := Finset.ext_iff.mp him (emb x)
      simp only [Finset.mem_image] at this
      exact ⟨fun hx => by obtain ⟨y, hy, hxy⟩ := this.mp ⟨x, hx, rfl⟩; exact (hemb_inj hxy) ▸ hy,
        fun hx => by obtain ⟨y, hy, hxy⟩ := this.mpr ⟨x, hx, rfl⟩; exact (hemb_inj hxy) ▸ hy⟩
    · intro S hS
      have hSf := Finset.mem_filter.mp hS
      have hp := (Finset.mem_filter.mp hSf.1).2
      have hvLS : vL ∈ S := hSf.2
      have hvLm1not : (⟨L - 1, by omega⟩ : Fin (L + 1)) ∉ S := fun h1 =>
        hp ⟨L - 1, by omega⟩ h1 vL hvLS (by simp [vL]; omega)
      let T : Finset (Fin (L - 1)) := Finset.univ.filter (fun x => emb x ∈ S)
      refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · intro i hi j hj
        exact hp _ (Finset.mem_filter.mp hi).2 _ (Finset.mem_filter.mp hj).2
      · ext x
        simp only [T, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨y, hy, rfl⟩)
          · exact hvLS
          · exact hy
        · intro hx
          by_cases hxL : x = vL
          · exact Or.inl hxL
          · right
            have hxLm1 : x ≠ ⟨L - 1, by omega⟩ := fun h => hvLm1not (h ▸ hx)
            have hlt : x.val < L - 1 := by
              have := x.isLt
              have hne1 : x.val ≠ L := fun h => hxL (Fin.ext h)
              have hne2 : x.val ≠ L - 1 := fun h => hxLm1 (Fin.ext h)
              omega
            exact ⟨⟨x.val, hlt⟩, by simpa [emb] using hx, by ext; rfl⟩
    · intro S _
      have hnot : vL ∉ S.image emb := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩
        have : x.val = L := congrArg Fin.val hx; omega
      rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hemb_inj, pow_succ]
      ring
  obtain ⟨m, hmEq⟩ := hEven
  have hmL : L = 2 * m := by omega
  have hm1 : 1 ≤ m := by omega
  have hboth : ∑ S ∈ Iset.filter (fun S => v0 ∈ S ∧ vL ∈ S), lam ^ S.card =
      if m = 1 then lam ^ 2 else lam ^ 2 * pathPoly lam (2 * m - 3) := by
    by_cases hm1eq : m = 1
    · simp only [hm1eq, ↓reduceIte]
      have hL2 : L = 2 := by omega
      have hsing : Iset.filter (fun S => v0 ∈ S ∧ vL ∈ S) = {{v0, vL}} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hSI, hv0S, hvLS⟩
          have hp := (Finset.mem_filter.mp hSI).2
          have hv1not : (⟨1, by omega⟩ : Fin (L + 1)) ∉ S := fun h1 => hp v0 hv0S ⟨1, by omega⟩ h1 rfl
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hx
            have hlt := x.isLt
            have hne1 : x.val ≠ 1 := fun h => hv1not ((Fin.ext h : x = ⟨1, by omega⟩) ▸ hx)
            have hcases : x.val = 0 ∨ x.val = L := by omega
            rcases hcases with h0 | hL'
            · exact Or.inl (Fin.ext h0)
            · exact Or.inr (Fin.ext hL')
          · rintro (rfl | rfl); exact hv0S; exact hvLS
        · rintro rfl
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_insert_self _ _,
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
          intro i hi j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
          rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [v0, vL]
          omega
      rw [hsing, Finset.sum_singleton, Finset.card_pair]
      intro hEq; have : 0 = L := congrArg Fin.val hEq; omega
    · simp only [hm1eq, ↓reduceIte]
      have hL4 : 4 ≤ L := by omega
      have hsub : 2 * m - 3 = L - 3 := by omega
      rw [hsub, ← sum_pathIndep (L - 3) lam, Finset.mul_sum]
      let emb : Fin (L - 3) → Fin (L + 1) := fun x => ⟨x.val + 2, by omega⟩
      have hemb_inj : Function.Injective emb := fun x y h => Fin.ext (by
        have hv : (emb x).val = (emb y).val := congrArg Fin.val h
        simp only [emb] at hv; omega)
      refine Finset.sum_bij (fun S _ => insert v0 (insert vL (S.image emb))) ?_ ?_ ?_ ?_ |>.symm
      · intro S hS
        have hp := (Finset.mem_filter.mp hS).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
        intro i hi j hj
        simp only [Finset.mem_insert] at hi hj
        rcases hi with rfl | rfl | hi'
        · rcases hj with rfl | rfl | hj'
          · simp [v0]
          · simp [v0, vL]; omega
          · rcases Finset.mem_image.mp hj' with ⟨j', _, rfl⟩; simp [v0, emb]
        · rcases hj with rfl | rfl | hj'
          · simp [v0, vL]
          · simp [vL]
          · rcases Finset.mem_image.mp hj' with ⟨j', _, rfl⟩; simp [vL, emb]; omega
        · rcases Finset.mem_image.mp hi' with ⟨i', hi'', rfl⟩
          rcases hj with rfl | rfl | hj'
          · simp [v0, emb]
          · simp [vL, emb]; omega
          · rcases Finset.mem_image.mp hj' with ⟨j', hj'', rfl⟩
            have := hp i' hi'' j' hj''; simp [emb]; omega
      · intro S1 _ S2 _ hEq
        have hv0nL : v0 ≠ vL := fun h => by have := congrArg Fin.val h; simp [v0, vL] at this; omega
        have hnot1a : v0 ∉ insert vL (S1.image emb) := by
          simp only [Finset.mem_insert, Finset.mem_image, not_or]
          refine ⟨hv0nL, ?_⟩
          rintro ⟨x, _, hx⟩; have := congrArg Fin.val hx; simp [v0, emb] at this
        have hnot2a : v0 ∉ insert vL (S2.image emb) := by
          simp only [Finset.mem_insert, Finset.mem_image, not_or]
          refine ⟨hv0nL, ?_⟩
          rintro ⟨x, _, hx⟩; have := congrArg Fin.val hx; simp [v0, emb] at this
        have hnot1b : vL ∉ S1.image emb := by
          rintro hm; rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩
          have : x.val + 2 = L := congrArg Fin.val hx; omega
        have hnot2b : vL ∉ S2.image emb := by
          rintro hm; rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩
          have : x.val + 2 = L := congrArg Fin.val hx; omega
        have h1 : insert vL (S1.image emb) = insert vL (S2.image emb) := by
          have := congrArg (fun X => X.erase v0) hEq
          simpa [Finset.erase_insert hnot1a, Finset.erase_insert hnot2a] using this
        have him : S1.image emb = S2.image emb := by
          have := congrArg (fun X => X.erase vL) h1
          simpa [Finset.erase_insert hnot1b, Finset.erase_insert hnot2b] using this
        ext x
        have := Finset.ext_iff.mp him (emb x)
        simp only [Finset.mem_image] at this
        exact ⟨fun hx => by obtain ⟨y, hy, hxy⟩ := this.mp ⟨x, hx, rfl⟩; exact (hemb_inj hxy) ▸ hy,
          fun hx => by obtain ⟨y, hy, hxy⟩ := this.mpr ⟨x, hx, rfl⟩; exact (hemb_inj hxy) ▸ hy⟩
      · intro S hS
        have hSf := Finset.mem_filter.mp hS
        have hp := (Finset.mem_filter.mp hSf.1).2
        have hv0S : v0 ∈ S := hSf.2.1
        have hvLS : vL ∈ S := hSf.2.2
        have hv1not : (⟨1, by omega⟩ : Fin (L + 1)) ∉ S := fun h1 => hp v0 hv0S ⟨1, by omega⟩ h1 rfl
        have hvLm1not : (⟨L - 1, by omega⟩ : Fin (L + 1)) ∉ S := fun h1 =>
          hp ⟨L - 1, by omega⟩ h1 vL hvLS (by simp [vL]; omega)
        let T : Finset (Fin (L - 3)) := Finset.univ.filter (fun x => emb x ∈ S)
        refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · intro i hi j hj
          have := hp _ (Finset.mem_filter.mp hi).2 _ (Finset.mem_filter.mp hj).2
          simp [emb] at this; omega
        · ext x
          simp only [T, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (rfl | rfl | ⟨y, hy, rfl⟩)
            · exact hv0S
            · exact hvLS
            · exact hy
          · intro hx
            by_cases hx0 : x = v0
            · exact Or.inl hx0
            · by_cases hxL : x = vL
              · exact Or.inr (Or.inl hxL)
              · right; right
                have hx1 : x ≠ ⟨1, by omega⟩ := fun h => hv1not (h ▸ hx)
                have hxLm1 : x ≠ ⟨L - 1, by omega⟩ := fun h => hvLm1not (h ▸ hx)
                have hbounds : 2 ≤ x.val ∧ x.val < L - 1 := by
                  have := x.isLt
                  have h0 : x.val ≠ 0 := fun h => hx0 (Fin.ext h)
                  have h1 : x.val ≠ 1 := fun h => hx1 (Fin.ext h)
                  have h2 : x.val ≠ L := fun h => hxL (Fin.ext h)
                  have h3 : x.val ≠ L - 1 := fun h => hxLm1 (Fin.ext h)
                  omega
                refine ⟨⟨x.val - 2, by omega⟩, ?_, by ext; simp [emb]; omega⟩
                have heq : emb ⟨x.val - 2, by omega⟩ = x := by ext; simp [emb]; omega
                rw [heq]; exact hx
      · intro S _
        have hv0nL : v0 ≠ vL := fun h => by have := congrArg Fin.val h; simp [v0, vL] at this; omega
        have hnot1 : v0 ∉ insert vL (S.image emb) := by
          simp only [Finset.mem_insert, Finset.mem_image, not_or]
          refine ⟨hv0nL, ?_⟩
          rintro ⟨x, _, hx⟩; have := congrArg Fin.val hx; simp [v0, emb] at this
        have hnot2 : vL ∉ S.image emb := by
          rintro hm; rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩
          have : x.val + 2 = L := congrArg Fin.val hx; omega
        rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
          Finset.card_image_of_injective _ hemb_inj, pow_succ, pow_succ]
        ring
  rw [htot, hv0, hvL, hboth, hmL]
  have hcov := pathPoly_even_cov lam m hm1
  have hpos : (0 : ℝ) < lam ^ (2 * m + 1) := pow_pos hlam _
  nlinarith

/-- Build a walk of length `k` from a sequence of adjacent vertices. -/
private def walkOfSeq {V : Type} (G : SimpleGraph V) (f : ℕ → V) :
    ∀ k : ℕ, (∀ i < k, G.Adj (f i) (f (i + 1))) → G.Walk (f 0) (f k)
  | 0, _ => SimpleGraph.Walk.nil
  | k + 1, hadj =>
    (walkOfSeq G f k (fun i hi => hadj i (by omega))).concat (hadj k (by omega))

private lemma walkOfSeq_length {V : Type} (G : SimpleGraph V) (f : ℕ → V) (k : ℕ)
    (hadj : ∀ i < k, G.Adj (f i) (f (i + 1))) :
    (walkOfSeq G f k hadj).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [walkOfSeq, SimpleGraph.Walk.length_concat, ih]

private lemma walkOfSeq_exists_length {V : Type} (G : SimpleGraph V) (f : ℕ → V) (k : ℕ)
    {u1 u2 : V} (h0 : f 0 = u1) (hL : f k = u2) (hadj : ∀ i < k, G.Adj (f i) (f (i + 1))) :
    ∃ q : G.Walk u1 u2, q.length = k := by
  subst h0; subst hL
  exact ⟨walkOfSeq G f k hadj, walkOfSeq_length G f k hadj⟩

/-- Existence of a chordless shortest path between two reachable vertices. -/
private lemma exists_chordless_path {V : Type} (G : SimpleGraph V) {u1 u2 : V}
    (hreach : G.Reachable u1 u2) :
    ∃ (L : ℕ) (v : Fin (L + 1) → V),
      v ⟨0, by omega⟩ = u1 ∧
      v ⟨L, by omega⟩ = u2 ∧
      Function.Injective v ∧
      ∀ i j : Fin (L + 1), G.Adj (v i) (v j) ↔ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  classical
  have hEx : ∃ n : ℕ, ∃ p : G.Walk u1 u2, p.length = n := by
    obtain ⟨p⟩ := hreach; exact ⟨p.length, p, rfl⟩
  let L := Nat.find hEx
  obtain ⟨p, hpL⟩ := Nat.find_spec hEx
  have hmin : ∀ n < L, ¬ ∃ q : G.Walk u1 u2, q.length = n := fun n hn => Nat.find_min hEx hn
  let f : ℕ → V := fun i => p.getVert i
  have hf0 : f 0 = u1 := p.getVert_zero
  have hfL : f L = u2 := by dsimp only [f, L]; rw [← hpL]; exact p.getVert_length
  have hfadj : ∀ i < L, G.Adj (f i) (f (i + 1)) := fun i hi =>
    p.adj_getVert_succ (hpL.symm ▸ hi)
  have hfinj : ∀ a b : ℕ, a < b → b ≤ L → f a ≠ f b := by
    intro a b hab hbL hEq
    let g : ℕ → V := fun i => if i ≤ a then f i else f (i + (b - a))
    have hgadj : ∀ i < L - (b - a), G.Adj (g i) (g (i + 1)) := by
      intro i hi
      dsimp only [g]
      by_cases hia : i < a
      · have h1 : i ≤ a := by omega
        have h2 : i + 1 ≤ a := by omega
        simp only [h1, h2, ↓reduceIte]
        exact hfadj i (by omega)
      · by_cases hia' : i = a
        · subst hia'
          have h1 : i ≤ i := le_rfl
          have h2 : ¬ i + 1 ≤ i := by omega
          simp only [h1, h2, ↓reduceIte, hEq]
          have hidx : i + 1 + (b - i) = b + 1 := by omega
          rw [hidx]
          exact hfadj b (by omega)
        · have h1 : ¬ i ≤ a := by omega
          have h2 : ¬ i + 1 ≤ a := by omega
          simp only [h1, h2, ↓reduceIte]
          have hidx : i + 1 + (b - a) = (i + (b - a)) + 1 := by omega
          rw [hidx]
          exact hfadj (i + (b - a)) (by omega)
    have hg0 : g 0 = u1 := by simp [g, hf0]
    have hgL : g (L - (b - a)) = u2 := by
      dsimp only [g]
      by_cases hca : L - (b - a) ≤ a
      · have hbe : b = L := by omega
        have hae : a = L - (b - a) := by omega
        simp only [hca, ↓reduceIte]
        rw [← hae, hEq, hbe, hfL]
      · simp only [hca, ↓reduceIte]
        have hidx : L - (b - a) + (b - a) = L := by omega
        rw [hidx, hfL]
    exact hmin (L - (b - a)) (by omega) (walkOfSeq_exists_length G g (L - (b - a)) hg0 hgL hgadj)
  have hnochord : ∀ a b : ℕ, a + 2 ≤ b → b ≤ L → ¬ G.Adj (f a) (f b) := by
    intro a b hab hbL hchord
    let g : ℕ → V := fun i => if i ≤ a then f i else f (i + (b - a - 1))
    have hgadj : ∀ i < L - (b - a - 1), G.Adj (g i) (g (i + 1)) := by
      intro i hi
      dsimp only [g]
      by_cases hia : i < a
      · have h1 : i ≤ a := by omega
        have h2 : i + 1 ≤ a := by omega
        simp only [h1, h2, ↓reduceIte]
        exact hfadj i (by omega)
      · by_cases hia' : i = a
        · subst hia'
          have h1 : i ≤ i := le_rfl
          have h2 : ¬ i + 1 ≤ i := by omega
          simp only [h1, h2, ↓reduceIte]
          have hidx : i + 1 + (b - i - 1) = b := by omega
          rw [hidx]; exact hchord
        · have h1 : ¬ i ≤ a := by omega
          have h2 : ¬ i + 1 ≤ a := by omega
          simp only [h1, h2, ↓reduceIte]
          have hidx : i + 1 + (b - a - 1) = (i + (b - a - 1)) + 1 := by omega
          rw [hidx]
          exact hfadj (i + (b - a - 1)) (by omega)
    have hg0 : g 0 = u1 := by simp [g, hf0]
    have hgL : g (L - (b - a - 1)) = u2 := by
      dsimp only [g]
      have hnot : ¬ L - (b - a - 1) ≤ a := by omega
      simp only [hnot, ↓reduceIte]
      have hidx : L - (b - a - 1) + (b - a - 1) = L := by omega
      rw [hidx, hfL]
    exact hmin (L - (b - a - 1)) (by omega) (walkOfSeq_exists_length G g (L - (b - a - 1)) hg0 hgL hgadj)
  refine ⟨L, fun i => f i.val, hf0, hfL, ?_, ?_⟩
  · intro i j hEq
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hfinj i.val j.val hlt (by omega) hEq
    · exact hfinj j.val i.val hgt (by omega) hEq.symm
  · intro i j
    constructor
    · intro hadj
      have hne : i.val ≠ j.val := fun h => by
        dsimp only at hadj
        rw [h] at hadj
        exact G.irrefl hadj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · by_cases h1 : i.val + 1 = j.val
        · exact Or.inl h1
        · exact (hnochord i.val j.val (by omega) (by omega) hadj).elim
      · by_cases h1 : j.val + 1 = i.val
        · exact Or.inr h1
        · exact (hnochord j.val i.val (by omega) (by omega) hadj.symm).elim
    · rintro (h | h)
      · dsimp only; rw [← h]; exact hfadj i.val (by omega)
      · dsimp only; rw [← h]; exact (hfadj j.val (by omega)).symm

/-- Pairwise strict positive correlation in a bipartite graph for two distinct vertices on side `true`
    in the same connected component (`lam > 0`). -/
private lemma bipartite_pair_strict {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool)
    (hc : ∀ x y : V, G.Adj x y → c x ≠ c y) {lam : ℝ} (hlam : 0 < lam)
    {u1 u2 : V} (hcu1 : c u1 = true) (hcu2 : c u2 = true)
    (hne : u1 ≠ u2) (hreach : G.Reachable u1 u2) :
    probIndepSub G lam {u1} * probIndepSub G lam {u2} < probIndepSub G lam {u1, u2} := by
  obtain ⟨L, v, hv0, hvL, hvinj, hvadj⟩ := exists_chordless_path G hreach
  have hcol : ∀ k : Fin (L + 1), c (v k) = if k.val % 2 = 0 then true else false := by
    intro ⟨k, hk⟩
    induction k with
    | zero => simpa using (hv0.symm ▸ hcu1)
    | succ k ih =>
      have ih' := ih (by omega)
      have hadj : G.Adj (v ⟨k, by omega⟩) (v ⟨k + 1, hk⟩) := (hvadj _ _).mpr (Or.inl rfl)
      have hdiff := hc _ _ hadj
      rw [ih'] at hdiff
      by_cases hp : k % 2 = 0
      · have hp1 : (k + 1) % 2 ≠ 0 := by omega
        simp only [hp, ↓reduceIte] at hdiff
        simp only [hp1, ↓reduceIte]
        cases hcv : c (v ⟨k + 1, hk⟩) <;> simp [hcv] at hdiff ⊢
      · have hp1 : (k + 1) % 2 = 0 := by omega
        simp only [hp, ↓reduceIte] at hdiff
        simp only [hp1, ↓reduceIte]
        cases hcv : c (v ⟨k + 1, hk⟩) <;> simp [hcv] at hdiff ⊢
  have hLeven : Even L := by
    have hLcol := hcol ⟨L, by omega⟩
    rw [hvL, hcu2] at hLcol
    have hmod : L % 2 = 0 := by
      by_contra hodd
      simp [hodd] at hLcol
    exact Nat.even_iff.mpr hmod
  have hLge2 : 2 ≤ L := by
    have hLne0 : L ≠ 0 := by
      intro h0; subst h0; exact hne (hv0.symm.trans hvL)
    obtain ⟨m, hm⟩ := hLeven; omega
  let P : Finset V := Finset.univ.image v
  let W : Finset V := Finset.univ \ P
  have hdisj : Disjoint W P := Finset.sdiff_disjoint
  have hWP : W ∪ P = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ P)
  let f : Finset V → ℝ := fun S => if u1 ∈ S then 1 else 0
  let g : Finset V → ℝ := fun S => if u2 ∈ S then 1 else 0
  have hu1P : u1 ∈ P := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, hv0⟩
  have hu2P : u2 ∈ P := Finset.mem_image.mpr ⟨⟨L, by omega⟩, Finset.mem_univ _, hvL⟩
  have hZ0 : W.filter (fun w => c w = false) ∈ W.powerset :=
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  let Z0 : Finset V := W.filter (fun w => c w = false)
  -- Show strict covariance on P given Z0
  have hcond_strict :
      (∑ T ∈ P.powerset, bipWeight G c lam (Z0 ∪ T) * f T) *
        (∑ T ∈ P.powerset, bipWeight G c lam (Z0 ∪ T) * g T) <
      (∑ T ∈ P.powerset, bipWeight G c lam (Z0 ∪ T) * f T * g T) *
        (∑ T ∈ P.powerset, bipWeight G c lam (Z0 ∪ T)) := by
    -- Biject T ∈ P.powerset with S ⊆ Fin (L + 1) via `J = bipMap c (Z0 ∪ T)` = `S.image v`
    have hZ0_bip : ∀ T ∈ P.powerset, bipMap c (Z0 ∪ T) ⊆ P := by
      intro T hT x hx
      have hTP := Finset.mem_powerset.mp hT
      by_contra hxP
      have hxW : x ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxP⟩
      rcases (mem_bipMap c (Z0 ∪ T) x).mp hx with ⟨hcx, hxZT⟩ | ⟨hcx, hxZT⟩
      · rcases Finset.mem_union.mp hxZT with hxZ | hxT
        · have := (Finset.mem_filter.mp hxZ).2; rw [hcx] at this; exact Bool.noConfusion this
        · exact hxP (hTP hxT)
      · exact hxZT (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxW, hcx⟩))
    -- Express each sum over P.powerset as sum over pathIndep (L + 1)
    let toT : Finset (Fin (L + 1)) → Finset V := fun S => (bipMap c (S.image v)) ∩ P
    have htoT_mem : ∀ S : Finset (Fin (L + 1)), toT S ∈ P.powerset := fun S =>
      Finset.mem_powerset.mpr Finset.inter_subset_right
    have htoT_bip : ∀ S : Finset (Fin (L + 1)), bipMap c (Z0 ∪ toT S) = S.image v := by
      intro S
      ext x
      rw [mem_bipMap]
      by_cases hxP : x ∈ P
      · have hxnotZ0 : x ∉ Z0 := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hxP
        simp only [Finset.mem_union, hxnotZ0, false_or, toT, Finset.mem_inter, hxP, and_true,
          mem_bipMap]
        cases hc' : c x <;> simp
      · have hxW : x ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxP⟩
        have hxnotS : x ∉ S.image v := fun h => hxP (by
          rcases Finset.mem_image.mp h with ⟨i, _, rfl⟩
          exact Finset.mem_image_of_mem v (Finset.mem_univ i))
        have hxnotT : x ∉ toT S := fun h => hxP (Finset.mem_inter.mp h).2
        simp only [Finset.mem_union, hxnotT, or_false, Z0, Finset.mem_filter, hxW, true_and,
          hxnotS, iff_false]
        cases hc' : c x <;> simp
    have htoT_indep : ∀ S : Finset (Fin (L + 1)),
        IsIndep G (S.image v) ↔ pathIndep (L + 1) S := by
      intro S
      constructor
      · intro hI i hi j hj hij
        exact hI (v i) (Finset.mem_image_of_mem v hi) (v j) (Finset.mem_image_of_mem v hj)
          ((hvadj i j).mpr (Or.inl hij))
      · intro hp x hx y hy hxy
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
        rcases (hvadj i j).mp hxy with h | h
        · exact hp i hi j hj h
        · exact hp j hj i hi h
    have hsum_transfer : ∀ h : Finset V → ℝ,
        ∑ T ∈ P.powerset, bipWeight G c lam (Z0 ∪ T) * h T =
          ∑ S ∈ Finset.univ.filter (pathIndep (L + 1)), lam ^ S.card * h (toT S) := by
      intro h
      have hbij : ∑ T ∈ P.powerset, bipWeight G c lam (Z0 ∪ T) * h T =
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin (L + 1)))),
            bipWeight G c lam (Z0 ∪ toT S) * h (toT S) := by
        refine Finset.sum_bij (fun S _ => toT S) (fun S _ => htoT_mem S) ?_ ?_ (fun _ _ => rfl) |>.symm
        · intro S1 _ S2 _ hEq
          have h1 := htoT_bip S1
          have h2 := htoT_bip S2
          rw [hEq] at h1
          have him : S1.image v = S2.image v := h1.symm.trans h2
          ext i
          have := Finset.ext_iff.mp him (v i)
          simp only [Finset.mem_image] at this
          exact ⟨fun hi => by obtain ⟨j, hj, hji⟩ := this.mp ⟨i, hi, rfl⟩; exact (hvinj hji) ▸ hj,
            fun hi => by obtain ⟨j, hj, hji⟩ := this.mpr ⟨i, hi, rfl⟩; exact (hvinj hji) ▸ hj⟩
        · intro T hT
          let S : Finset (Fin (L + 1)) := Finset.univ.filter (fun i => v i ∈ bipMap c (Z0 ∪ T))
          refine ⟨S, Finset.mem_univ _, ?_⟩
          have hSim : S.image v = bipMap c (Z0 ∪ T) := by
            ext x
            simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, hi, rfl⟩; exact hi
            · intro hx
              have hxP := hZ0_bip T hT hx
              rcases Finset.mem_image.mp hxP with ⟨i, _, rfl⟩
              exact ⟨i, hx, rfl⟩
          dsimp only [toT]
          rw [hSim, bipMap_invol]
          ext x
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hxZ | hxT, hxP⟩
            · exact ((Finset.mem_sdiff.mp (Finset.mem_filter.mp hxZ).1).2 hxP).elim
            · exact hxT
          · intro hxT; exact ⟨Or.inr hxT, Finset.mem_powerset.mp hT hxT⟩
      rw [hbij]
      have hfilt : ∑ S ∈ (Finset.univ : Finset (Finset (Fin (L + 1)))),
            bipWeight G c lam (Z0 ∪ toT S) * h (toT S) =
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin (L + 1)))),
            if pathIndep (L + 1) S then lam ^ S.card * h (toT S) else 0 := by
        refine Finset.sum_congr rfl fun S _ => ?_
        unfold bipWeight
        rw [htoT_bip S, Finset.card_image_of_injective S hvinj]
        by_cases hI : IsIndep G (S.image v)
        · have hp := (htoT_indep S).mp hI
          simp [hI, hp]
        · have hp : ¬ pathIndep (L + 1) S := fun hp => hI ((htoT_indep S).mpr hp)
          simp [hI, hp]
      rw [hfilt, ← Finset.sum_filter]
    have hfu1 : ∀ S : Finset (Fin (L + 1)), f (toT S) = if (⟨0, by omega⟩ : Fin (L + 1)) ∈ S then 1 else 0 := by
      intro S
      dsimp only [f, toT]
      have hiff : u1 ∈ bipMap c (S.image v) ∩ P ↔ (⟨0, by omega⟩ : Fin (L + 1)) ∈ S := by
        rw [Finset.mem_inter, mem_bipMap]
        simp only [hu1P, and_true, hcu1, true_and, Bool.true_eq_false, false_and, or_false,
          Finset.mem_image]
        exact ⟨fun ⟨i, hi, hv⟩ => (hvinj (hv.trans hv0.symm)) ▸ hi, fun h => ⟨⟨0, by omega⟩, h, hv0⟩⟩
      by_cases h0 : (⟨0, by omega⟩ : Fin (L + 1)) ∈ S
      · simp only [hiff.mpr h0, h0, ↓reduceIte]
      · simp only [show u1 ∉ bipMap c (S.image v) ∩ P from fun h => h0 (hiff.mp h), h0, ↓reduceIte]
    have hgu2 : ∀ S : Finset (Fin (L + 1)), g (toT S) = if (⟨L, by omega⟩ : Fin (L + 1)) ∈ S then 1 else 0 := by
      intro S
      dsimp only [g, toT]
      have hiff : u2 ∈ bipMap c (S.image v) ∩ P ↔ (⟨L, by omega⟩ : Fin (L + 1)) ∈ S := by
        rw [Finset.mem_inter, mem_bipMap]
        simp only [hu2P, and_true, hcu2, true_and, Bool.true_eq_false, false_and, or_false,
          Finset.mem_image]
        exact ⟨fun ⟨i, hi, hv⟩ => (hvinj (hv.trans hvL.symm)) ▸ hi, fun h => ⟨⟨L, by omega⟩, h, hvL⟩⟩
      simp [hiff]
    have h1 := hsum_transfer f
    have h2 := hsum_transfer g
    have h3 : ∑ T ∈ P.powerset, bipWeight G c lam (Z0 ∪ T) * f T * g T =
        ∑ S ∈ Finset.univ.filter (pathIndep (L + 1)), lam ^ S.card * (f (toT S) * g (toT S)) := by
      have := hsum_transfer (fun T => f T * g T)
      simpa [mul_assoc] using this
    have h4 : ∑ T ∈ P.powerset, bipWeight G c lam (Z0 ∪ T) =
        ∑ S ∈ Finset.univ.filter (pathIndep (L + 1)), lam ^ S.card := by
      have := hsum_transfer (fun _ => 1)
      simpa using this
    rw [h1, h2, h3, h4]
    have hs1 : ∑ S ∈ Finset.univ.filter (pathIndep (L + 1)), lam ^ S.card * f (toT S) =
        ∑ S ∈ (Finset.univ.filter (pathIndep (L + 1))).filter (fun S => (⟨0, by omega⟩ : Fin (L + 1)) ∈ S),
          lam ^ S.card := by
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => by rw [hfu1 S]; split_ifs <;> ring
    have hs2 : ∑ S ∈ Finset.univ.filter (pathIndep (L + 1)), lam ^ S.card * g (toT S) =
        ∑ S ∈ (Finset.univ.filter (pathIndep (L + 1))).filter (fun S => (⟨L, by omega⟩ : Fin (L + 1)) ∈ S),
          lam ^ S.card := by
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => by rw [hgu2 S]; split_ifs <;> ring
    have hs3 : ∑ S ∈ Finset.univ.filter (pathIndep (L + 1)), lam ^ S.card * (f (toT S) * g (toT S)) =
        ∑ S ∈ (Finset.univ.filter (pathIndep (L + 1))).filter
          (fun S => (⟨0, by omega⟩ : Fin (L + 1)) ∈ S ∧ (⟨L, by omega⟩ : Fin (L + 1)) ∈ S),
          lam ^ S.card := by
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => by
        rw [hfu1 S, hgu2 S]
        by_cases ha : (⟨0, by omega⟩ : Fin (L + 1)) ∈ S <;>
          by_cases hb : (⟨L, by omega⟩ : Fin (L + 1)) ∈ S
        · simp only [ha, hb, and_self, ↓reduceIte]; ring
        · simp only [ha, hb, and_false, ↓reduceIte]; ring
        · simp only [ha, hb, false_and, ↓reduceIte]; ring
        · simp only [ha, hb, and_self, ↓reduceIte]; ring
    rw [hs1, hs2, hs3]
    exact pathIndep_endpoint_cov L hLge2 hLeven hlam
  -- Apply fkg_strict_of_cond!
  have hmain := fkg_strict_of_cond hdisj (bipWeight G c lam) f g
    (fun S _ => bipWeight_nonneg G c (le_of_lt hlam) S)
    (fun A _ B _ => bipWeight_log_supermod G c hc (le_of_lt hlam) A B)
    (fun T _ => by dsimp only [f]; split_ifs <;> norm_num)
    (fun T _ => by dsimp only [g]; split_ifs <;> norm_num)
    (fun A _ B _ hAB => by dsimp only [f]; split_ifs with h1 h2 <;> [exact le_rfl; exact (h2 (hAB h1)).elim; norm_num; exact le_rfl])
    (fun A _ B _ hAB => by dsimp only [g]; split_ifs with h1 h2 <;> [exact le_rfl; exact (h2 (hAB h1)).elim; norm_num; exact le_rfl])
    (fun Z hZ T _ => by
      dsimp only [f]
      have hnot : u1 ∉ Z := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_powerset.mp hZ h) hu1P
      simp [Finset.mem_union, hnot])
    (fun Z hZ T _ => by
      dsimp only [g]
      have hnot : u2 ∉ Z := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_powerset.mp hZ h) hu2P
      simp [Finset.mem_union, hnot])
    Z0 hZ0 hcond_strict
  rw [hWP] at hmain
  -- Translate sums back to indepSets G
  have htot : ∑ S ∈ (Finset.univ : Finset V).powerset, bipWeight G c lam S = indepPoly G lam := by
    have := sum_bipWeight_eq G c lam (fun _ => 1)
    simpa [indepPoly] using this
  have h1 : ∑ S ∈ (Finset.univ : Finset V).powerset, bipWeight G c lam S * f S =
      ∑ I ∈ (indepSets G).filter (fun I => ({u1} : Finset V) ⊆ I), lam ^ I.card := by
    rw [← sum_bipWeight_filter G c lam (fun I => ({u1} : Finset V) ⊆ I)]
    refine Finset.sum_congr rfl fun S _ => ?_
    dsimp only [f]
    have hiff : ({u1} : Finset V) ⊆ bipMap c S ↔ u1 ∈ S := by
      rw [Finset.singleton_subset_iff, mem_bipMap]; simp [hcu1]
    simp [hiff]
  have h2 : ∑ S ∈ (Finset.univ : Finset V).powerset, bipWeight G c lam S * g S =
      ∑ I ∈ (indepSets G).filter (fun I => ({u2} : Finset V) ⊆ I), lam ^ I.card := by
    rw [← sum_bipWeight_filter G c lam (fun I => ({u2} : Finset V) ⊆ I)]
    refine Finset.sum_congr rfl fun S _ => ?_
    dsimp only [g]
    have hiff : ({u2} : Finset V) ⊆ bipMap c S ↔ u2 ∈ S := by
      rw [Finset.singleton_subset_iff, mem_bipMap]; simp [hcu2]
    simp [hiff]
  have h12 : ∑ S ∈ (Finset.univ : Finset V).powerset, bipWeight G c lam S * f S * g S =
      ∑ I ∈ (indepSets G).filter (fun I => ({u1, u2} : Finset V) ⊆ I), lam ^ I.card := by
    rw [← sum_bipWeight_filter G c lam (fun I => ({u1, u2} : Finset V) ⊆ I)]
    refine Finset.sum_congr rfl fun S _ => ?_
    dsimp only [f, g]
    have hu1' : u1 ∈ bipMap c S ↔ u1 ∈ S := by rw [mem_bipMap]; simp [hcu1]
    have hu2' : u2 ∈ bipMap c S ↔ u2 ∈ S := by rw [mem_bipMap]; simp [hcu2]
    have hsub : ({u1, u2} : Finset V) ⊆ bipMap c S ↔ u1 ∈ S ∧ u2 ∈ S := by
      simp [Finset.insert_subset_iff, hu1', hu2']
    by_cases ha : u1 ∈ S <;> by_cases hb : u2 ∈ S <;> simp [hsub, ha, hb]
  rw [htot, h1, h2, h12] at hmain
  unfold probIndepSub
  have hPG_pos : 0 < indepPoly G lam := indepPoly_pos G (le_of_lt hlam)
  have hPG2 : 0 < indepPoly G lam ^ 2 := sq_pos_of_pos hPG_pos
  rw [div_mul_div_comm, ← sq, div_lt_iff₀ hPG2]
  have hrew : (∑ I ∈ (indepSets G).filter (fun I => ({u1, u2} : Finset V) ⊆ I), lam ^ I.card) /
      indepPoly G lam * indepPoly G lam ^ 2 =
      (∑ I ∈ (indepSets G).filter (fun I => ({u1, u2} : Finset V) ⊆ I), lam ^ I.card) *
        indepPoly G lam := by
    field_simp [ne_of_gt hPG_pos]
  rw [hrew]
  exact hmain

/-- Relation between `probIndepSub` and `probUncovSub` for any independent set `S`:
    `Pr[S ⊆ I] = (lam / (1 + lam)) ^ |S| * Pr[S ⊆ U]`. -/
private lemma probIndepSub_eq_probUncovSub {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam : ℝ} (hlam : 0 ≤ lam)
    (S : Finset V) (hSindep : IsIndep G S) :
    (1 + lam) ^ S.card * probIndepSub G lam S = lam ^ S.card * probUncovSub G lam S := by
  unfold probIndepSub probUncovSub
  have hPG_pos : 0 < indepPoly G lam := indepPoly_pos G hlam
  rw [mul_div_assoc', mul_div_assoc']
  congr 1
  -- Biject `{I ∈ indepSets G | S ⊆ I}` with `{J ∈ indepSets G | J ∩ S = ∅ ∧ ∀ v ∈ S, isUncovered G J v}` via `J = I \ S`
  let base := (indepSets G).filter (fun J => Disjoint J S ∧ ∀ v ∈ S, isUncovered G J v)
  have hL : ∑ I ∈ (indepSets G).filter (fun I => S ⊆ I), lam ^ I.card =
      lam ^ S.card * ∑ J ∈ base, lam ^ J.card := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun J _ => J ∪ S) ?_ ?_ ?_ ?_ |>.symm
    · intro J hJ
      have hJf := Finset.mem_filter.mp hJ
      have hJI := (Finset.mem_filter.mp hJf.1).2
      have hJunc := hJf.2.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.subset_union_right⟩
      intro x hx y hy hxy
      rcases Finset.mem_union.mp hx with hxJ | hxS <;> rcases Finset.mem_union.mp hy with hyJ | hyS
      · exact hJI x hxJ y hyJ hxy
      · exact hJunc y hyS x hxJ hxy.symm
      · exact hJunc x hxS y hyJ hxy
      · exact hSindep x hxS y hyS hxy
    · intro J1 hJ1 J2 hJ2 hEq
      have hd1 := (Finset.mem_filter.mp hJ1).2.1
      have hd2 := (Finset.mem_filter.mp hJ2).2.1
      have := congrArg (fun X => X \ S) hEq
      simpa [Finset.union_sdiff_cancel_right hd1, Finset.union_sdiff_cancel_right hd2] using this
    · intro I hI
      have hIf := Finset.mem_filter.mp hI
      have hII := (Finset.mem_filter.mp hIf.1).2
      have hSI := hIf.2
      refine ⟨I \ S, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.sdiff_disjoint, ?_⟩, Finset.sdiff_union_of_subset hSI⟩
      · intro x hx y hy; exact hII x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1
      · intro v hv w hw; exact hII v (hSI hv) w (Finset.mem_sdiff.mp hw).1
    · intro J hJ
      have hd := (Finset.mem_filter.mp hJ).2.1
      rw [Finset.card_union_of_disjoint hd, pow_add]; ring
  have hR : ∑ I ∈ (indepSets G).filter (fun I => ∀ v ∈ S, isUncovered G I v), lam ^ I.card =
      (1 + lam) ^ S.card * ∑ J ∈ base, lam ^ J.card := by
    have hpow : (1 + lam) ^ S.card = ∑ T ∈ S.powerset, lam ^ T.card := by
      clear hL base hSindep
      induction S using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.card_insert_of_notMem ha, Finset.powerset_insert, Finset.sum_union]
        · rw [Finset.sum_image]
          · have h2 : ∑ x ∈ s.powerset, lam ^ (insert a x).card = lam * ∑ x ∈ s.powerset, lam ^ x.card := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x hx => ?_
              have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
              rw [Finset.card_insert_of_notMem hax, pow_succ]; ring
            rw [h2, ← ih, pow_succ]; ring
          · intro x hx y hy hEq
            have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
            have hay : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
            have := congrArg (fun X => X.erase a) hEq
            simpa [Finset.erase_insert hax, Finset.erase_insert hay] using this
        · rw [Finset.disjoint_left]; intro x hx him
          rcases Finset.mem_image.mp him with ⟨y, _, rfl⟩
          exact ha (Finset.mem_powerset.mp hx (Finset.mem_insert_self a y))
    rw [hpow, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => p.2 ∪ p.1) ?_ ?_ ?_ ?_ |>.symm
    · intro ⟨T, J⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hT, hJ⟩
      have hTS := Finset.mem_powerset.mp hT
      have hJf := Finset.mem_filter.mp hJ
      have hJI := (Finset.mem_filter.mp hJf.1).2
      have hJunc := hJf.2.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · intro x hx y hy hxy
        rcases Finset.mem_union.mp hx with hxJ | hxT <;> rcases Finset.mem_union.mp hy with hyJ | hyT
        · exact hJI x hxJ y hyJ hxy
        · exact hJunc y (hTS hyT) x hxJ hxy.symm
        · exact hJunc x (hTS hxT) y hyJ hxy
        · exact hSindep x (hTS hxT) y (hTS hyT) hxy
      · intro v hv w hw hvw
        rcases Finset.mem_union.mp hw with hwJ | hwT
        · exact hJunc v hv w hwJ hvw
        · exact hSindep v hv w (hTS hwT) hvw
    · intro ⟨T1, J1⟩ hp1 ⟨T2, J2⟩ hp2 hEq
      rcases Finset.mem_product.mp hp1 with ⟨hT1, hJ1⟩
      rcases Finset.mem_product.mp hp2 with ⟨hT2, hJ2⟩
      have hTS1 := Finset.mem_powerset.mp hT1
      have hTS2 := Finset.mem_powerset.mp hT2
      have hd1 := (Finset.mem_filter.mp hJ1).2.1
      have hd2 := (Finset.mem_filter.mp hJ2).2.1
      have hJeq : J1 = J2 := by
        have := congrArg (fun X => X \ S) hEq
        have hs1 : (J1 ∪ T1) \ S = J1 := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨h1 | h2, hS⟩
            · exact h1
            · exact (hS (hTS1 h2)).elim
          · intro h1; exact ⟨Or.inl h1, Finset.disjoint_left.mp hd1 h1⟩
        have hs2 : (J2 ∪ T2) \ S = J2 := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨h1 | h2, hS⟩
            · exact h1
            · exact (hS (hTS2 h2)).elim
          · intro h1; exact ⟨Or.inl h1, Finset.disjoint_left.mp hd2 h1⟩
        rw [hs1, hs2] at this; exact this
      have hTeq : T1 = T2 := by
        have := congrArg (fun X => X ∩ S) hEq
        have hi1 : (J1 ∪ T1) ∩ S = T1 := by
          ext x; simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨h1 | h2, hS⟩
            · exact (Finset.disjoint_left.mp hd1 h1 hS).elim
            · exact h2
          · intro h2; exact ⟨Or.inr h2, hTS1 h2⟩
        have hi2 : (J2 ∪ T2) ∩ S = T2 := by
          ext x; simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨h1 | h2, hS⟩
            · exact (Finset.disjoint_left.mp hd2 h1 hS).elim
            · exact h2
          · intro h2; exact ⟨Or.inr h2, hTS2 h2⟩
        rw [hi1, hi2] at this; exact this
      exact Prod.ext hTeq hJeq
    · intro I hI
      have hIf := Finset.mem_filter.mp hI
      have hII := (Finset.mem_filter.mp hIf.1).2
      have hIunc := hIf.2
      refine ⟨(I ∩ S, I \ S), Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.sdiff_disjoint, ?_⟩⟩, ?_⟩
      · intro x hx y hy; exact hII x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1
      · intro v hv w hw; exact hIunc v hv w (Finset.mem_sdiff.mp hw).1
      · ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    · intro ⟨T, J⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hT, hJ⟩
      have hd : Disjoint J T := Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hT) (Finset.mem_filter.mp hJ).2.1
      rw [Finset.card_union_of_disjoint hd, pow_add]; ring
  rw [hL, hR]; ring

/-- Non-strict FKG product bound for any subset `S` on side `true` in a bipartite graph (`lam ≥ 0`). -/
private lemma bipartite_prod_ge {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool)
    (hc : ∀ x y : V, G.Adj x y → c x ≠ c y) {lam : ℝ} (hlam : 0 ≤ lam)
    (S : Finset V) (hS : ∀ v ∈ S, c v = true) :
    ∏ v ∈ S, probIndepSub G lam {v} ≤ probIndepSub G lam S := by
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, probIndepSub, Finset.empty_subset, Finset.filter_true]
    change (1 : ℝ) ≤ indepPoly G lam / indepPoly G lam
    rw [div_self (ne_of_gt (indepPoly_pos G hlam))]
  | insert a T ha ih =>
    have hca : c a = true := hS a (Finset.mem_insert_self a T)
    have hT : ∀ v ∈ T, c v = true := fun v hv => hS v (Finset.mem_insert_of_mem hv)
    have ihT := ih hT
    rw [Finset.prod_insert ha]
    have hstep : probIndepSub G lam {a} * probIndepSub G lam T ≤ probIndepSub G lam (insert a T) := by
      let f : Finset V → ℝ := fun X => if a ∈ X then 1 else 0
      let g : Finset V → ℝ := fun X => if T ⊆ X then 1 else 0
      have hfkg := fkg_inc_nonneg (Finset.univ : Finset V) (bipWeight G c lam) f g
        (fun X _ => bipWeight_nonneg G c hlam X)
        (fun A _ B _ => bipWeight_log_supermod G c hc hlam A B)
        (fun X _ => by dsimp only [f]; split_ifs <;> norm_num)
        (fun X _ => by dsimp only [g]; split_ifs <;> norm_num)
        (fun A _ B _ hAB => by dsimp only [f]; split_ifs with h1 h2 <;> [exact le_rfl; exact (h2 (hAB h1)).elim; norm_num; exact le_rfl])
        (fun A _ B _ hAB => by dsimp only [g]; split_ifs with h1 h2 <;> [exact le_rfl; exact (h2 (h1.trans hAB)).elim; norm_num; exact le_rfl])
      have htot : ∑ X ∈ (Finset.univ : Finset V).powerset, bipWeight G c lam X = indepPoly G lam := by
        simpa [indepPoly] using sum_bipWeight_eq G c lam (fun _ => 1)
      have h1 : ∑ X ∈ (Finset.univ : Finset V).powerset, bipWeight G c lam X * f X =
          ∑ I ∈ (indepSets G).filter (fun I => ({a} : Finset V) ⊆ I), lam ^ I.card := by
        rw [← sum_bipWeight_filter G c lam (fun I => ({a} : Finset V) ⊆ I)]
        refine Finset.sum_congr rfl fun X _ => ?_
        dsimp only [f]
        have hiff : ({a} : Finset V) ⊆ bipMap c X ↔ a ∈ X := by
          rw [Finset.singleton_subset_iff, mem_bipMap]; simp [hca]
        simp [hiff]
      have h2 : ∑ X ∈ (Finset.univ : Finset V).powerset, bipWeight G c lam X * g X =
          ∑ I ∈ (indepSets G).filter (fun I => T ⊆ I), lam ^ I.card := by
        rw [← sum_bipWeight_filter G c lam (fun I => T ⊆ I)]
        refine Finset.sum_congr rfl fun X _ => ?_
        dsimp only [g]
        have hiff : T ⊆ bipMap c X ↔ T ⊆ X := by
          constructor <;> intro hsub v hv
          · have := (mem_bipMap c X v).mp (hsub hv); simp [hT v hv] at this; exact this
          · exact (mem_bipMap c X v).mpr (Or.inl ⟨hT v hv, hsub hv⟩)
        simp [hiff]
      have h12 : ∑ X ∈ (Finset.univ : Finset V).powerset, bipWeight G c lam X * f X * g X =
          ∑ I ∈ (indepSets G).filter (fun I => insert a T ⊆ I), lam ^ I.card := by
        rw [← sum_bipWeight_filter G c lam (fun I => insert a T ⊆ I)]
        refine Finset.sum_congr rfl fun X _ => ?_
        dsimp only [f, g]
        have ha' : a ∈ bipMap c X ↔ a ∈ X := by rw [mem_bipMap]; simp [hca]
        have hT' : T ⊆ bipMap c X ↔ T ⊆ X := by
          constructor <;> intro hsub v hv
          · have := (mem_bipMap c X v).mp (hsub hv); simp [hT v hv] at this; exact this
          · exact (mem_bipMap c X v).mpr (Or.inl ⟨hT v hv, hsub hv⟩)
        have hsub : insert a T ⊆ bipMap c X ↔ a ∈ X ∧ T ⊆ X := by
          rw [Finset.insert_subset_iff, ha', hT']
        by_cases hA : a ∈ X <;> by_cases hB : T ⊆ X <;> simp [hsub, hA, hB]
      rw [htot, h1, h2, h12] at hfkg
      unfold probIndepSub
      have hPG_pos : 0 < indepPoly G lam := indepPoly_pos G hlam
      have hPG2 : 0 < indepPoly G lam ^ 2 := sq_pos_of_pos hPG_pos
      rw [div_mul_div_comm, ← sq, div_le_iff₀ hPG2]
      have hrew : (∑ I ∈ (indepSets G).filter (fun I => insert a T ⊆ I), lam ^ I.card) /
          indepPoly G lam * indepPoly G lam ^ 2 =
          (∑ I ∈ (indepSets G).filter (fun I => insert a T ⊆ I), lam ^ I.card) * indepPoly G lam := by
        field_simp [ne_of_gt hPG_pos]
      rw [hrew]; exact hfkg
    have hpa_nn : 0 ≤ probIndepSub G lam {a} :=
      div_nonneg (Finset.sum_nonneg fun I _ => pow_nonneg hlam _) (le_of_lt (indepPoly_pos G hlam))
    exact le_trans (mul_le_mul_of_nonneg_left ihT hpa_nn) hstep

/-- Lemma 1: Positive correlation of vertex occupancies and uncovered events on the same side
    of a bipartite graph in the hard-core model, with strictness when `lam > 0` and at least two
    of the distinct vertices lie in the same connected component. -/
def claim_8 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → Bool), (∀ x y : V, G.Adj x y → c x ≠ c y) →
    ∀ (r : ℕ), 2 ≤ r →
    ∀ (u : Fin r → V), Function.Injective u → (∀ i : Fin r, c (u i) = true) →
    ∀ (lam : ℝ), 0 ≤ lam →
      let S : Finset V := Finset.univ.image u
      (∏ i : Fin r, probIndepSub G lam {u i} ≤ probIndepSub G lam S ∧
       ∏ i : Fin r, probUncovSub G lam {u i} ≤ probUncovSub G lam S) ∧
      (0 < lam → (∃ i j : Fin r, i ≠ j ∧ G.Reachable (u i) (u j)) →
        ∏ i : Fin r, probIndepSub G lam {u i} < probIndepSub G lam S ∧
        ∏ i : Fin r, probUncovSub G lam {u i} < probUncovSub G lam S)

theorem prove_claim_8 : claim_8 := by
  intro V _ _ G _ c hc r hr u huinj hcu lam hlam S
  have hS_true : ∀ v ∈ S, c v = true := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact hcu i
  have hS_indep : IsIndep G S := by
    intro x hx y hy hxy
    exact hc x y hxy (by rw [hS_true x hx, hS_true y hy])
  have hS_card : S.card = r := by
    simpa [S] using Finset.card_image_of_injective Finset.univ huinj
  have hprod_I_eq : ∏ i : Fin r, probIndepSub G lam {u i} = ∏ v ∈ S, probIndepSub G lam {v} := by
    dsimp only [S]
    rw [Finset.prod_image (fun x _ y _ h => huinj h)]
  have hprod_U_eq : ∏ i : Fin r, probUncovSub G lam {u i} = ∏ v ∈ S, probUncovSub G lam {v} := by
    dsimp only [S]
    rw [Finset.prod_image (fun x _ y _ h => huinj h)]
  have hI_le : ∏ i : Fin r, probIndepSub G lam {u i} ≤ probIndepSub G lam S := by
    rw [hprod_I_eq]; exact bipartite_prod_ge G c hc hlam S hS_true
  have hrel_S : (1 + lam) ^ r * probIndepSub G lam S = lam ^ r * probUncovSub G lam S := by
    simpa [hS_card] using probIndepSub_eq_probUncovSub G hlam S hS_indep
  have hrel_prod : (1 + lam) ^ r * (∏ i : Fin r, probIndepSub G lam {u i}) =
      lam ^ r * (∏ i : Fin r, probUncovSub G lam {u i}) := by
    have h1 : ∀ i : Fin r, (1 + lam) * probIndepSub G lam {u i} = lam * probUncovSub G lam {u i} := by
      intro i
      have hsing : IsIndep G {u i} := by
        intro x hx y hy; simp at hx hy; subst hx; subst hy; exact G.irrefl
      simpa using probIndepSub_eq_probUncovSub G hlam {u i} hsing
    have hprod_eq : ∏ i : Fin r, ((1 + lam) * probIndepSub G lam {u i}) =
        ∏ i : Fin r, (lam * probUncovSub G lam {u i}) :=
      Finset.prod_congr rfl (fun i _ => h1 i)
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod_eq
    exact hprod_eq
  have hU_le : ∏ i : Fin r, probUncovSub G lam {u i} ≤ probUncovSub G lam S := by
    by_cases hlam0 : lam = 0
    · subst hlam0
      have hPG : indepPoly G 0 = 1 := by
        unfold indepPoly
        have h0 : (∅ : Finset V) ∈ indepSets G := by simp [indepSets, IsIndep]
        rw [Finset.sum_eq_single ∅]
        · simp
        · intro I _ hIne
          have hcpos : I.card ≠ 0 := fun h => hIne (Finset.card_eq_zero.mp h)
          exact zero_pow hcpos
        · intro h; exact (h h0).elim
      have hU1 : ∀ T : Finset V, probUncovSub G 0 T = 1 := by
        intro T
        unfold probUncovSub
        rw [hPG, div_one]
        have h0 : (∅ : Finset V) ∈ (indepSets G).filter (fun I => ∀ v ∈ T, isUncovered G I v) :=
          Finset.mem_filter.mpr ⟨by simp [indepSets, IsIndep], fun _ _ _ hw => by simp at hw⟩
        rw [Finset.sum_eq_single ∅]
        · simp
        · intro I _ hIne
          have hcpos : I.card ≠ 0 := fun h => hIne (Finset.card_eq_zero.mp h)
          exact zero_pow hcpos
        · intro h; exact (h h0).elim
      simp [hU1]
    · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hlam0)
      have hpow_pos : 0 < lam ^ r := pow_pos hlam_pos r
      have h1pow_pos : 0 < (1 + lam) ^ r := pow_pos (by linarith) r
      have hmul : lam ^ r * (∏ i : Fin r, probUncovSub G lam {u i}) ≤ lam ^ r * probUncovSub G lam S := by
        rw [← hrel_prod, ← hrel_S]
        exact mul_le_mul_of_nonneg_left hI_le (le_of_lt h1pow_pos)
      exact le_of_mul_le_mul_left hmul hpow_pos
  refine ⟨⟨hI_le, hU_le⟩, fun hlam_pos ⟨i0, j0, hij, hreach⟩ => ?_⟩
  have hu_ne : u i0 ≠ u j0 := fun h => hij (huinj h)
  have hpair_lt : probIndepSub G lam {u i0} * probIndepSub G lam {u j0} <
      probIndepSub G lam {u i0, u j0} :=
    bipartite_pair_strict G c hc hlam_pos (hcu i0) (hcu j0) hu_ne hreach
  let P2 : Finset V := {u i0, u j0}
  let R : Finset V := S \ P2
  have hP2sub : P2 ⊆ S := by
    intro x hx; simp only [P2, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_image_of_mem u (Finset.mem_univ _)
  have hP2R : P2 ∪ R = S := Finset.union_sdiff_of_subset hP2sub
  have hdisjPR : Disjoint P2 R := Finset.disjoint_sdiff
  have hRtrue : ∀ v ∈ R, c v = true := fun v hv => hS_true v (Finset.mem_sdiff.mp hv).1
  have hP2true : ∀ v ∈ P2, c v = true := fun v hv => hS_true v (hP2sub hv)
  -- Step 1: FKG on P2 and R gives Pr[P2 ⊆ I] * Pr[R ⊆ I] ≤ Pr[S ⊆ I]
  have hfkg_PR : probIndepSub G lam P2 * probIndepSub G lam R ≤ probIndepSub G lam S := by
    let f : Finset V → ℝ := fun X => if P2 ⊆ X then 1 else 0
    let g : Finset V → ℝ := fun X => if R ⊆ X then 1 else 0
    have hfkg := fkg_inc_nonneg (Finset.univ : Finset V) (bipWeight G c lam) f g
      (fun X _ => bipWeight_nonneg G c (le_of_lt hlam_pos) X)
      (fun A _ B _ => bipWeight_log_supermod G c hc (le_of_lt hlam_pos) A B)
      (fun X _ => by dsimp only [f]; split_ifs <;> norm_num)
      (fun X _ => by dsimp only [g]; split_ifs <;> norm_num)
      (fun A _ B _ hAB => by dsimp only [f]; split_ifs with h1 h2 <;> [exact le_rfl; exact (h2 (h1.trans hAB)).elim; norm_num; exact le_rfl])
      (fun A _ B _ hAB => by dsimp only [g]; split_ifs with h1 h2 <;> [exact le_rfl; exact (h2 (h1.trans hAB)).elim; norm_num; exact le_rfl])
    have hsub_iff : ∀ (T : Finset V), (∀ v ∈ T, c v = true) → ∀ X : Finset V,
        T ⊆ bipMap c X ↔ T ⊆ X := fun T hT X => by
      constructor <;> intro hs v hv
      · have := (mem_bipMap c X v).mp (hs hv); simp [hT v hv] at this; exact this
      · exact (mem_bipMap c X v).mpr (Or.inl ⟨hT v hv, hs hv⟩)
    have htot : ∑ X ∈ (Finset.univ : Finset V).powerset, bipWeight G c lam X = indepPoly G lam := by
      simpa [indepPoly] using sum_bipWeight_eq G c lam (fun _ => 1)
    have h1 : ∑ X ∈ (Finset.univ : Finset V).powerset, bipWeight G c lam X * f X =
        ∑ I ∈ (indepSets G).filter (fun I => P2 ⊆ I), lam ^ I.card := by
      rw [← sum_bipWeight_filter G c lam (fun I => P2 ⊆ I)]
      exact Finset.sum_congr rfl fun X _ => by dsimp only [f]; simp [hsub_iff P2 hP2true X]
    have h2 : ∑ X ∈ (Finset.univ : Finset V).powerset, bipWeight G c lam X * g X =
        ∑ I ∈ (indepSets G).filter (fun I => R ⊆ I), lam ^ I.card := by
      rw [← sum_bipWeight_filter G c lam (fun I => R ⊆ I)]
      exact Finset.sum_congr rfl fun X _ => by dsimp only [g]; simp [hsub_iff R hRtrue X]
    have h12 : ∑ X ∈ (Finset.univ : Finset V).powerset, bipWeight G c lam X * f X * g X =
        ∑ I ∈ (indepSets G).filter (fun I => S ⊆ I), lam ^ I.card := by
      rw [← sum_bipWeight_filter G c lam (fun I => S ⊆ I)]
      refine Finset.sum_congr rfl fun X _ => ?_
      dsimp only [f, g]
      have hS' : S ⊆ bipMap c X ↔ P2 ⊆ X ∧ R ⊆ X := by
        rw [← hP2R, Finset.union_subset_iff, hsub_iff P2 hP2true X, hsub_iff R hRtrue X]
      by_cases hA : P2 ⊆ X <;> by_cases hB : R ⊆ X <;> simp [hS', hA, hB]
    rw [htot, h1, h2, h12] at hfkg
    unfold probIndepSub
    have hPG_pos : 0 < indepPoly G lam := indepPoly_pos G (le_of_lt hlam_pos)
    have hPG2 : 0 < indepPoly G lam ^ 2 := sq_pos_of_pos hPG_pos
    rw [div_mul_div_comm, ← sq, div_le_iff₀ hPG2]
    have hrew : (∑ I ∈ (indepSets G).filter (fun I => S ⊆ I), lam ^ I.card) /
        indepPoly G lam * indepPoly G lam ^ 2 =
        (∑ I ∈ (indepSets G).filter (fun I => S ⊆ I), lam ^ I.card) * indepPoly G lam := by
      field_simp [ne_of_gt hPG_pos]
    rw [hrew]; exact hfkg
  -- Step 2: Every singleton probIndepSub G lam {v} > 0
  have hp_pos : ∀ v : V, 0 < probIndepSub G lam {v} := by
    intro v
    unfold probIndepSub
    apply div_pos _ (indepPoly_pos G (le_of_lt hlam_pos))
    have hmem : ({v} : Finset V) ∈ (indepSets G).filter (fun I => {v} ⊆ I) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.Subset.refl _⟩
      intro x hx y hy; simp at hx hy; subst hx; subst hy; exact G.irrefl
    calc (0 : ℝ) < lam ^ ({v} : Finset V).card := by simp [hlam_pos]
      _ ≤ ∑ I ∈ (indepSets G).filter (fun I => {v} ⊆ I), lam ^ I.card :=
          Finset.single_le_sum (fun I _ => pow_nonneg (le_of_lt hlam_pos) _) hmem
  have hprodR_pos : 0 < ∏ v ∈ R, probIndepSub G lam {v} := Finset.prod_pos (fun v _ => hp_pos v)
  have hprodR_le : ∏ v ∈ R, probIndepSub G lam {v} ≤ probIndepSub G lam R :=
    bipartite_prod_ge G c hc (le_of_lt hlam_pos) R hRtrue
  have hI_lt : ∏ i : Fin r, probIndepSub G lam {u i} < probIndepSub G lam S := by
    rw [hprod_I_eq]
    conv_lhs => rw [← hP2R, Finset.prod_union hdisjPR]
    have hP2prod : ∏ v ∈ P2, probIndepSub G lam {v} =
        probIndepSub G lam {u i0} * probIndepSub G lam {u j0} := by
      dsimp only [P2]; rw [Finset.prod_pair hu_ne]
    rw [hP2prod]
    calc (probIndepSub G lam {u i0} * probIndepSub G lam {u j0}) * ∏ v ∈ R, probIndepSub G lam {v}
        < probIndepSub G lam P2 * ∏ v ∈ R, probIndepSub G lam {v} :=
          mul_lt_mul_of_pos_right hpair_lt hprodR_pos
      _ ≤ probIndepSub G lam P2 * probIndepSub G lam R :=
          mul_le_mul_of_nonneg_left hprodR_le
            (div_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg (le_of_lt hlam_pos) _)
              (le_of_lt (indepPoly_pos G (le_of_lt hlam_pos))))
      _ ≤ probIndepSub G lam S := hfkg_PR
  have hU_lt : ∏ i : Fin r, probUncovSub G lam {u i} < probUncovSub G lam S := by
    have hpow_pos : 0 < lam ^ r := pow_pos hlam_pos r
    have h1pow_pos : 0 < (1 + lam) ^ r := pow_pos (by linarith) r
    have hmul : lam ^ r * (∏ i : Fin r, probUncovSub G lam {u i}) < lam ^ r * probUncovSub G lam S := by
      rw [← hrel_prod, ← hrel_S]
      exact mul_lt_mul_of_pos_left hI_lt h1pow_pos
    exact lt_of_mul_lt_mul_left hmul (le_of_lt hpow_pos)
  exact ⟨hI_lt, hU_lt⟩


/-! ### Part A3: No cut-vertex in finite vertex-transitive graphs and Theorem 2 (`claim_2`) -/

/-- Induced subgraph obtained by deleting a single vertex `v0`. -/
def delVert {V : Type} (G : SimpleGraph V) (v0 : V) : SimpleGraph {x : V // x ≠ v0} where
  Adj x y := G.Adj x.1 y.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => G.irrefl h⟩

instance instDecidableRelDelVert {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (v0 : V) :
    DecidableRel (delVert G v0).Adj := fun x y => inferInstanceAs (Decidable (G.Adj x.1 y.1))

/-- If `x ≠ v` and `p : G.Walk x v`, then every vertex along `p` strictly before the first visit to `v`
    is reachable from `x` in `delVert G v`, and if `w` is not reachable from `x` in `delVert G v`,
    then `x` is reachable from `v` in `delVert G w`. -/
private lemma walk_reach_delVert_other {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {x v w : V} (hxv : x ≠ v) (hwv : w ≠ v)
    (p : G.Walk x v)
    (hnot : ¬ (delVert G v).Reachable ⟨x, hxv⟩ ⟨w, hwv⟩) :
    (delVert G w).Reachable ⟨x, fun h => hnot (h ▸ SimpleGraph.Reachable.refl _)⟩ ⟨v, hwv.symm⟩ := by
  induction p with
  | nil => exact (hxv rfl).elim
  | @cons a b c hab p' ih =>
    have haw : a ≠ w := fun h => hnot (h ▸ SimpleGraph.Reachable.refl _)
    by_cases hbc : b = c
    · subst hbc
      have hbw : b ≠ w := hwv.symm
      exact SimpleGraph.Adj.reachable (show (delVert G w).Adj ⟨a, haw⟩ ⟨b, hbw⟩ from hab)
    · have hnot_b : ¬ (delVert G c).Reachable ⟨b, hbc⟩ ⟨w, hwv⟩ := by
        intro hrb
        have hstep : (delVert G c).Reachable ⟨a, hxv⟩ ⟨b, hbc⟩ :=
          SimpleGraph.Adj.reachable (show (delVert G c).Adj ⟨a, hxv⟩ ⟨b, hbc⟩ from hab)
        exact hnot (hstep.trans hrb)
      have hbw : b ≠ w := fun h => hnot_b (h ▸ SimpleGraph.Reachable.refl _)
      have hstep : (delVert G w).Reachable ⟨a, haw⟩ ⟨b, hbw⟩ :=
        SimpleGraph.Adj.reachable (show (delVert G w).Adj ⟨a, haw⟩ ⟨b, hbw⟩ from hab)
      exact hstep.trans (ih hbc hwv hnot_b)

/-- In a finite vertex-transitive graph, deleting a vertex `v0` does not disconnect its own
    connected component: any two vertices `u1, u2 ≠ v0` reachable from `v0` in `G` remain
    reachable from each other in `delVert G v0`. -/
private lemma vertex_transitive_no_cut {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hvt : ∀ u v : V, ∃ f : G ≃g G, f u = v)
    (v0 : V) {u1 u2 : V} (hu1 : u1 ≠ v0) (hu2 : u2 ≠ v0)
    (hr1 : G.Reachable v0 u1) (hr2 : G.Reachable v0 u2) :
    (delVert G v0).Reachable ⟨u1, hu1⟩ ⟨u2, hu2⟩ := by
  classical
  by_contra hnot0
  -- Define bad triples: `v`, `u ≠ v`, `z ≠ v` all in `v`'s component of `G`,
  -- with `u` and `z` disconnected in `delVert G v`.
  let compOf : ∀ (v u : V), u ≠ v → Finset V := fun v u huv =>
    Finset.univ.filter (fun x => ∃ hx : x ≠ v, (delVert G v).Reachable ⟨u, huv⟩ ⟨x, hx⟩)
  let badCard (k : ℕ) : Prop :=
    ∃ (v u z : V) (huv : u ≠ v) (hzv : z ≠ v),
      G.Reachable v u ∧ G.Reachable v z ∧
      ¬ (delVert G v).Reachable ⟨u, huv⟩ ⟨z, hzv⟩ ∧
      (compOf v u huv).card = k
  have hEx : ∃ k : ℕ, badCard k :=
    ⟨(compOf v0 u1 hu1).card, v0, u1, u2, hu1, hu2, hr1, hr2, hnot0, rfl⟩
  let kmin := Nat.find hEx
  obtain ⟨v, u, z, huv, hzv, hrvu, hrvz, hnot_uz, hcard⟩ := Nat.find_spec hEx
  have hmin : ∀ k < kmin, ¬ badCard k := fun k hk => Nat.find_min hEx hk
  set C := compOf v u huv
  have huC : u ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, SimpleGraph.Reachable.refl _⟩
  -- Pick `w = u ∈ C`. By vertex-transitivity, there is an automorphism `f` sending `v` to `u`.
  obtain ⟨f, hfv⟩ := hvt v u
  -- Therefore `f u` and `f z` witness that `u` is also a cut-vertex of its component!
  have hf_ne_u : f u ≠ u := fun h => huv (f.injective (h.trans hfv.symm))
  have hf_ne_z : f z ≠ u := fun h => hzv (f.injective (h.trans hfv.symm))
  have hf_reach : ∀ {a b : V}, G.Reachable a b → G.Reachable (f a) (f b) := by
    intro a b hr; obtain ⟨p⟩ := hr; exact ⟨p.map f.toHom⟩
  have hru_fu : G.Reachable u (f u) := by
    have h1 := hf_reach hrvu; rw [hfv] at h1; exact h1
  have hru_fz : G.Reachable u (f z) := by
    have h1 := hf_reach hrvz; rw [hfv] at h1; exact h1
  have hnot_fufz : ¬ (delVert G u).Reachable ⟨f u, hf_ne_u⟩ ⟨f z, hf_ne_z⟩ := by
    intro hr
    obtain ⟨p⟩ := hr
    -- Pull back walk along `f.symm` to `delVert G v`
    let g : delVert G u →g delVert G v :=
      { toFun := fun x => ⟨f.symm x.1, fun h => x.2 (by
          have h' := congrArg f h
          rw [f.apply_symm_apply, hfv] at h'
          exact h')⟩
        map_rel' := fun {a b} hab => (f.symm.map_rel_iff).mpr hab }
    have hback : (delVert G v).Reachable (g ⟨f u, hf_ne_u⟩) (g ⟨f z, hf_ne_z⟩) := ⟨p.map g⟩
    have h1 : g ⟨f u, hf_ne_u⟩ = ⟨u, huv⟩ := Subtype.ext (f.symm_apply_apply u)
    have h2 : g ⟨f z, hf_ne_z⟩ = ⟨z, hzv⟩ := Subtype.ext (f.symm_apply_apply z)
    rw [h1, h2] at hback
    exact hnot_uz hback
  -- Either `f u` or `f z` is NOT reachable from `v` in `delVert G u`
  have hvu : v ≠ u := huv.symm
  have hnot_some : ∃ y : V, ∃ hyu : y ≠ u, G.Reachable u y ∧
      ¬ (delVert G u).Reachable ⟨v, hvu⟩ ⟨y, hyu⟩ := by
    by_cases h1 : (delVert G u).Reachable ⟨v, hvu⟩ ⟨f u, hf_ne_u⟩
    · refine ⟨f z, hf_ne_z, hru_fz, fun h2 => hnot_fufz (h1.symm.trans h2)⟩
    · exact ⟨f u, hf_ne_u, hru_fu, h1⟩
  obtain ⟨y, hyu, hruy, hnot_vy⟩ := hnot_some
  -- Let `D = compOf u y hyu`. Show every `x ∈ D` belongs to `C` and `x ≠ u`!
  set D := compOf u y hyu
  have hDsub : D ⊆ C.erase u := by
    intro x hxD
    obtain ⟨_, hxu, hxy⟩ := Finset.mem_filter.mp hxD
    refine Finset.mem_erase.mpr ⟨hxu, ?_⟩
    -- If `x ∉ C`, we show `x` is reachable from `v` in `delVert G u`, contradicting `hnot_vy`!
    by_contra hxnotC
    have hxv : x ≠ v := by
      intro hEq; subst hEq
      exact hnot_vy hxy.symm
    have hnot_ux : ¬ (delVert G v).Reachable ⟨u, huv⟩ ⟨x, hxv⟩ := fun hr =>
      hxnotC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv, hr⟩)
    -- `x` is reachable from `v` in `G`: `v → u → y → x`
    have hrxv : G.Reachable x v := by
      have hrux : G.Reachable u x := by
        have hyx : G.Reachable y x := by
          obtain ⟨p⟩ := hxy
          exact ⟨p.map ⟨Subtype.val, fun h => h⟩⟩
        exact hruy.trans hyx
      exact (hrvu.trans hrux).symm
    obtain ⟨pxv⟩ := hrxv
    have hnot_xu : ¬ (delVert G v).Reachable ⟨x, hxv⟩ ⟨u, huv⟩ := fun hr => hnot_ux hr.symm
    have hreach_xu := walk_reach_delVert_other G hxv huv pxv hnot_xu
    -- Now `v` reaches `x` in `delVert G u`, and `x` reaches `y` in `delVert G u`!
    exact hnot_vy (hreach_xu.symm.trans hxy.symm)
  have hDlt : D.card < kmin := by
    dsimp only [kmin]
    rw [← hcard]
    calc D.card ≤ (C.erase u).card := Finset.card_le_card hDsub
      _ < C.card := Finset.card_erase_lt_of_mem huC
  have hruv : G.Reachable u v := hrvu.symm
  exact hmin D.card hDlt ⟨u, y, v, hyu, hvu, hruy, hruv, fun hr => hnot_vy hr.symm, rfl⟩

/-- Unique solution `alpha ∈ (0, 1/2)` of `alpha / (lam * (1 - alpha)) = ((1 - 2 * alpha) / (1 - alpha)) ^ d`. -/
def IsTreeOccFrac (d : ℕ) (lam alpha : ℝ) : Prop :=
  0 < alpha ∧ alpha < 1 / 2 ∧
    alpha / (lam * (1 - alpha)) = ((1 - 2 * alpha) / (1 - alpha)) ^ d

private lemma exists_treeOccFrac (d : ℕ) (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam) :
    ∃ aT : ℝ, IsTreeOccFrac d lam aT := by
  let h : ℝ → ℝ := fun a => a / (lam * (1 - a)) - ((1 - 2 * a) / (1 - a)) ^ d
  have hcont : ContinuousOn h (Set.Icc 0 (1 / 2)) := by
    have hden : ∀ a ∈ Set.Icc (0 : ℝ) (1 / 2), 1 - a ≠ 0 := fun a ha => by linarith [ha.2]
    have hden2 : ∀ a ∈ Set.Icc (0 : ℝ) (1 / 2), lam * (1 - a) ≠ 0 := fun a ha =>
      mul_ne_zero (ne_of_gt hlam) (hden a ha)
    refine ContinuousOn.sub ?_ ?_
    · exact continuousOn_id.div (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)) hden2
    · exact ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).div
        (continuousOn_const.sub continuousOn_id) hden).pow d
  have h0 : h 0 = -1 := by
    simp only [h]; norm_num
  have hhalf : h (1 / 2) = 1 / lam := by
    simp only [h]
    have hpow : ((1 - 2 * (1 / 2 : ℝ)) / (1 - 1 / 2)) ^ d = 0 := by
      rw [show (1 - 2 * (1 / 2 : ℝ)) / (1 - 1 / 2) = 0 by norm_num, zero_pow (by omega)]
    rw [hpow, sub_zero]
    field_simp [ne_of_gt hlam]
    ring
  have hmem : (0 : ℝ) ∈ Set.Ioo (h 0) (h (1 / 2)) := by
    rw [h0, hhalf]; exact ⟨by norm_num, div_pos one_pos hlam⟩
  have hsub := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2) hcont
  obtain ⟨aT, haT_mem, haT_eq⟩ := hsub hmem
  exact ⟨aT, haT_mem.1, haT_mem.2, sub_eq_zero.mp haT_eq⟩

private lemma treeOccFrac_lt_of_ineq {d : ℕ} {lam aT alpha : ℝ} (hlam : 0 < lam)
    (haT : IsTreeOccFrac d lam aT) (halpha0 : 0 < alpha) (halpha1 : alpha < 1 / 2)
    (hineq : ((1 - 2 * alpha) / (1 - alpha)) ^ d < alpha / (lam * (1 - alpha))) :
    aT < alpha := by
  by_contra hle
  have hle' : alpha ≤ aT := not_lt.mp hle
  have h1a : 0 < 1 - alpha := by linarith
  have h1t : 0 < 1 - aT := by linarith [haT.2.1]
  have hL : alpha / (lam * (1 - alpha)) ≤ aT / (lam * (1 - aT)) := by
    rw [div_le_div_iff₀ (mul_pos hlam h1a) (mul_pos hlam h1t)]
    nlinarith
  have hbase_nn : 0 ≤ (1 - 2 * aT) / (1 - aT) := div_nonneg (by linarith [haT.2.1]) (le_of_lt h1t)
  have hbase_le : (1 - 2 * aT) / (1 - aT) ≤ (1 - 2 * alpha) / (1 - alpha) := by
    rw [div_le_div_iff₀ h1t h1a]
    nlinarith
  have hR : ((1 - 2 * aT) / (1 - aT)) ^ d ≤ ((1 - 2 * alpha) / (1 - alpha)) ^ d :=
    pow_le_pow_left₀ hbase_nn hbase_le d
  linarith [haT.2.2]

/-- Theorem 2: For any `d`-regular (`d ≥ 2`), vertex-transitive, bipartite graph `G` and `lam > 0`,
    `alpha_G(lam) > alpha_{T_d}(lam)`. -/
def claim_2 : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree d →
    (∀ u v : V, ∃ f : G ≃g G, f u = v) →
    (∃ c : V → Bool, ∀ x y : V, G.Adj x y → c x ≠ c y) →
    ∀ (lam : ℝ), 0 < lam →
      ∃ aT : ℝ, IsTreeOccFrac d lam aT ∧ aT < occFrac G lam

theorem prove_claim_2 : claim_2 := by
  intro d hd V _ _ _ G _ hreg hvt ⟨c0, hc0⟩ lam hlam
  obtain ⟨aT, haT⟩ := exists_treeOccFrac d (by omega) hlam
  refine ⟨aT, haT, ?_⟩
  set alpha := occFrac G lam
  have hPG_pos : 0 < indepPoly G lam := indepPoly_pos G (le_of_lt hlam)
  -- Step 1: By vertex transitivity, every vertex has `p_v = alpha`
  have hp_eq : ∀ u v : V, probIndepSub G lam {u} = probIndepSub G lam {v} := by
    intro u v
    obtain ⟨f, hfu⟩ := hvt u v
    unfold probIndepSub
    congr 1
    refine Finset.sum_bij (fun I _ => I.image f) ?_ ?_ ?_ ?_
    · intro I hI
      have hIf := Finset.mem_filter.mp hI
      have hII := (Finset.mem_filter.mp hIf.1).2
      have huI : u ∈ I := Finset.singleton_subset_iff.mp hIf.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · intro x hx y hy hxy
        rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
        exact hII a ha b hb ((f.map_rel_iff).mp hxy)
      · rw [Finset.singleton_subset_iff, ← hfu]
        exact Finset.mem_image_of_mem f huI
    · intro I1 _ I2 _ hEq
      ext x
      have := Finset.ext_iff.mp hEq (f x)
      simp only [Finset.mem_image] at this
      exact ⟨fun hx => by obtain ⟨y, hy, hyx⟩ := this.mp ⟨x, hx, rfl⟩; exact (f.injective hyx) ▸ hy,
        fun hx => by obtain ⟨y, hy, hyx⟩ := this.mpr ⟨x, hx, rfl⟩; exact (f.injective hyx) ▸ hy⟩
    · intro J hJ
      have hJf := Finset.mem_filter.mp hJ
      have hJI := (Finset.mem_filter.mp hJf.1).2
      have hvJ : v ∈ J := Finset.singleton_subset_iff.mp hJf.2
      refine ⟨J.image f.symm, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩
      · intro x hx y hy hxy
        rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
        exact hJI a ha b hb ((f.symm.map_rel_iff).mp hxy)
      · rw [Finset.singleton_subset_iff]
        have : f.symm v = u := by rw [← hfu]; exact f.symm_apply_apply u
        rw [← this]; exact Finset.mem_image_of_mem f.symm hvJ
      · ext x; simp only [Finset.mem_image]
        exact ⟨fun ⟨y, ⟨z, hz, hzy⟩, hyx⟩ => by rw [← hyx, ← hzy, f.apply_symm_apply]; exact hz,
          fun hx => ⟨f.symm x, ⟨x, hx, rfl⟩, f.apply_symm_apply x⟩⟩
    · intro I _; rw [Finset.card_image_of_injective _ f.injective]
  have hp_eq_alpha : ∀ v : V, probIndepSub G lam {v} = alpha := by
    intro v0
    have hsum_card : ∑ I ∈ indepSets G, (I.card : ℝ) * lam ^ I.card =
        ∑ v : V, ∑ I ∈ (indepSets G).filter (fun I => ({v} : Finset V) ⊆ I), lam ^ I.card := by
      have h1 : ∀ I ∈ indepSets G, (I.card : ℝ) * lam ^ I.card = ∑ v : V, if v ∈ I then lam ^ I.card else 0 := by
        intro I _
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun I _ => by simp
    have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
    have hV_ne : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt hV_pos
    have halpha_avg : alpha = (1 / (Fintype.card V : ℝ)) * ∑ v : V, probIndepSub G lam {v} := by
      unfold alpha occFrac probIndepSub
      rw [hsum_card, ← Finset.sum_div]
      ring
    rw [halpha_avg]
    have hconst : ∑ v : V, probIndepSub G lam {v} = (Fintype.card V : ℝ) * probIndepSub G lam {v0} := by
      rw [Finset.sum_congr rfl (fun v _ => hp_eq v v0), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hconst]
    field_simp [hV_ne]
  have hq_eq_alpha : ∀ v : V, probUncovSub G lam {v} = ((1 + lam) / lam) * alpha := by
    intro v
    have hsing : IsIndep G {v} := by
      intro x hx y hy; simp at hx hy; subst hx; subst hy; exact G.irrefl
    have hrel := probIndepSub_eq_probUncovSub G (le_of_lt hlam) {v} hsing
    simp only [Finset.card_singleton, pow_one, hp_eq_alpha v] at hrel
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam
    field_simp [hlam_ne]
    linarith
  -- Step 2: Show `0 < alpha < 1/2`
  obtain ⟨v0⟩ := ‹Nonempty V›
  have hdeg_v0 : (G.neighborFinset v0).card = d := hreg v0
  obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v0).card)
  have hv0w0 : G.Adj v0 w0 := (SimpleGraph.mem_neighborFinset G v0 w0).mp hw0
  have halpha_pos : 0 < alpha := by
    rw [← hp_eq_alpha v0]
    unfold probIndepSub
    apply div_pos _ hPG_pos
    have hmem : ({v0} : Finset V) ∈ (indepSets G).filter (fun I => {v0} ⊆ I) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.Subset.refl _⟩
      intro x hx y hy; simp at hx hy; subst hx; subst hy; exact G.irrefl
    calc (0 : ℝ) < lam ^ ({v0} : Finset V).card := by simp [hlam]
      _ ≤ _ := Finset.single_le_sum (fun _ _ => pow_nonneg (le_of_lt hlam) _) hmem
  have halpha_lt_half : alpha < 1 / 2 := by
    let Sv := (indepSets G).filter (fun I => ({v0} : Finset V) ⊆ I)
    let Sw := (indepSets G).filter (fun I => ({w0} : Finset V) ⊆ I)
    have hdisj : Disjoint Sv Sw := by
      rw [Finset.disjoint_left]; intro I hIv hIw
      have hII := (Finset.mem_filter.mp (Finset.mem_filter.mp hIv).1).2
      exact hII v0 (Finset.singleton_subset_iff.mp (Finset.mem_filter.mp hIv).2)
        w0 (Finset.singleton_subset_iff.mp (Finset.mem_filter.mp hIw).2) hv0w0
    have h0mem : (∅ : Finset V) ∈ indepSets G \ (Sv ∪ Sw) := by
      simp [Sv, Sw, indepSets, IsIndep]
    have hsub : Sv ∪ Sw ⊆ indepSets G := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsum_split : (∑ I ∈ Sv, lam ^ I.card) + (∑ I ∈ Sw, lam ^ I.card) +
        (∑ I ∈ indepSets G \ (Sv ∪ Sw), lam ^ I.card) = indepPoly G lam := by
      rw [← Finset.sum_union hdisj, ← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset hsub]
      rfl
    have hrem_pos : 0 < ∑ I ∈ indepSets G \ (Sv ∪ Sw), lam ^ I.card := by
      calc (0 : ℝ) < lam ^ (∅ : Finset V).card := by simp
        _ ≤ _ := Finset.single_le_sum (fun _ _ => pow_nonneg (le_of_lt hlam) _) h0mem
    have hsum_lt : (∑ I ∈ Sv, lam ^ I.card) + (∑ I ∈ Sw, lam ^ I.card) < indepPoly G lam := by linarith
    have h2a : 2 * alpha = ((∑ I ∈ Sv, lam ^ I.card) + (∑ I ∈ Sw, lam ^ I.card)) / indepPoly G lam := by
      rw [add_div]
      have h1 := hp_eq_alpha v0
      have h2 := hp_eq_alpha w0
      unfold probIndepSub at h1 h2
      linarith
    have h2a_lt : 2 * alpha < 1 := by
      rw [h2a, div_lt_one hPG_pos]; exact hsum_lt
    linarith
  -- Step 3: Orient bipartition `c` so `c v0 = false`, hence all neighbors of `v0` have `c u = true`.
  let c : V → Bool := if c0 v0 = false then c0 else fun x => !c0 x
  have hc : ∀ x y : V, G.Adj x y → c x ≠ c y := by
    intro x y hxy
    dsimp only [c]
    split_ifs
    · exact hc0 x y hxy
    · intro hEq; exact hc0 x y hxy (Bool.not_inj hEq)
  have hcv0 : c v0 = false := by
    dsimp only [c]; split_ifs with h
    · exact h
    · cases h0 : c0 v0
      · exact (h h0).elim
      · simp [h0]
  -- Work on `G' = delVert G v0`
  let V' := {x : V // x ≠ v0}
  let G' : SimpleGraph V' := delVert G v0
  let c' : V' → Bool := fun x => c x.1
  have hc' : ∀ x y : V', G'.Adj x y → c' x ≠ c' y := fun x y hxy => hc x.1 y.1 hxy
  have hPG'_pos : 0 < indepPoly G' lam := indepPoly_pos G' (le_of_lt hlam)
  -- Biject `{I ∈ indepSets G | v0 ∉ I}` with `indepSets G'`
  let liftI : Finset V' → Finset V := fun J => J.image Subtype.val
  have hlift_inj : Function.Injective liftI := by
    intro J1 J2 hEq
    ext x
    have := Finset.ext_iff.mp hEq x.1
    simp only [liftI, Finset.mem_image] at this
    exact ⟨fun hx => by obtain ⟨y, hy, hyx⟩ := this.mp ⟨x, hx, rfl⟩; exact (Subtype.ext hyx) ▸ hy,
      fun hx => by obtain ⟨y, hy, hyx⟩ := this.mpr ⟨x, hx, rfl⟩; exact (Subtype.ext hyx) ▸ hy⟩
  have hlift_card : ∀ J : Finset V', (liftI J).card = J.card := fun J =>
    Finset.card_image_of_injective J Subtype.val_injective
  have hlift_indep : ∀ J : Finset V', IsIndep G (liftI J) ↔ IsIndep G' J := by
    intro J
    constructor
    · intro hI x hx y hy; exact hI x.1 (Finset.mem_image_of_mem _ hx) y.1 (Finset.mem_image_of_mem _ hy)
    · intro hI x hx y hy
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
      exact hI a ha b hb
  have hPG'_eq : indepPoly G' lam = (1 - alpha) * indepPoly G lam := by
    have hsplit : indepPoly G lam =
        (∑ I ∈ (indepSets G).filter (fun I => v0 ∈ I), lam ^ I.card) +
        (∑ I ∈ (indepSets G).filter (fun I => v0 ∉ I), lam ^ I.card) := by
      unfold indepPoly
      rw [← Finset.sum_union]
      · congr 1; ext I; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      · rw [Finset.disjoint_left]; intro I h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hvin : ∑ I ∈ (indepSets G).filter (fun I => v0 ∈ I), lam ^ I.card = alpha * indepPoly G lam := by
      have h := hp_eq_alpha v0
      unfold probIndepSub at h
      have hfilt : (indepSets G).filter (fun I => ({v0} : Finset V) ⊆ I) =
          (indepSets G).filter (fun I => v0 ∈ I) := by
        ext I; simp only [Finset.mem_filter, Finset.singleton_subset_iff]
      rw [hfilt] at h
      exact (div_eq_iff (ne_of_gt hPG_pos)).mp h
    have hvout : ∑ I ∈ (indepSets G).filter (fun I => v0 ∉ I), lam ^ I.card = indepPoly G' lam := by
      unfold indepPoly
      refine Finset.sum_bij (fun J _ => liftI J) ?_ ?_ ?_ ?_ |>.symm
      · intro J hJ
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hlift_indep J).mpr (Finset.mem_filter.mp hJ).2⟩, ?_⟩
        intro hm; rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩; exact x.2 hx
      · intro J1 _ J2 _ hEq; exact hlift_inj hEq
      · intro I hI
        have hIf := Finset.mem_filter.mp hI
        have hII := (Finset.mem_filter.mp hIf.1).2
        have hv0I : v0 ∉ I := hIf.2
        let J : Finset V' := Finset.univ.filter (fun x => x.1 ∈ I)
        refine ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · intro x hx y hy; exact hII x.1 (Finset.mem_filter.mp hx).2 y.1 (Finset.mem_filter.mp hy).2
        · ext x; simp only [liftI, J, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, fun h => hv0I (h ▸ hx)⟩, hx, rfl⟩⟩
      · intro J _; rw [hlift_card]
    linarith
  -- Neighbor set `N0` of `v0` inside `V'`
  let N0 : Finset V' := Finset.univ.filter (fun u => G.Adj v0 u.1)
  have hN0_card : N0.card = d := by
    have hbij : N0.card = (G.neighborFinset v0).card := by
      refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
      · intro u hu; exact (SimpleGraph.mem_neighborFinset G v0 u.1).mpr (Finset.mem_filter.mp hu).2
      · intro u1 _ u2 _ hEq; exact Subtype.ext hEq
      · intro w hw
        have hadj : G.Adj v0 w := (SimpleGraph.mem_neighborFinset G v0 w).mp hw
        exact ⟨⟨w, hadj.ne.symm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
    rw [hbij, hdeg_v0]
  have hN0_true : ∀ u ∈ N0, c' u = true := by
    intro u hu
    have hadj : G.Adj v0 u.1 := (Finset.mem_filter.mp hu).2
    have hne := hc v0 u.1 hadj
    rw [hcv0] at hne
    dsimp only [c']
    cases hcu : c u.1
    · exact (hne hcu.symm).elim
    · rfl
  have hN0_indep : IsIndep G' N0 := by
    intro x hx y hy hxy
    exact hc' x y hxy (by rw [hN0_true x hx, hN0_true y hy])
  -- Step 4: For each `u ∈ N0`, `probUncovSub G' lam {u} = ((1 + lam) / lam) * alpha / (1 - alpha)`
  have hq'_val : ∀ u ∈ N0, probUncovSub G' lam {u} = ((1 + lam) / lam) * alpha / (1 - alpha) := by
    intro u hu
    have huv0 : G.Adj v0 u.1 := (Finset.mem_filter.mp hu).2
    have hnum_eq : ∑ J ∈ (indepSets G').filter (fun J => ∀ x ∈ ({u} : Finset V'), isUncovered G' J x), lam ^ J.card =
        ∑ I ∈ (indepSets G).filter (fun I => ∀ x ∈ ({u.1} : Finset V), isUncovered G I x), lam ^ I.card := by
      refine Finset.sum_bij (fun J _ => liftI J) ?_ ?_ ?_ ?_
      · intro J hJ
        have hJf := Finset.mem_filter.mp hJ
        have hJI := (Finset.mem_filter.mp hJf.1).2
        have hJunc := hJf.2 u (Finset.mem_singleton_self u)
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hlift_indep J).mpr hJI⟩, ?_⟩
        intro x hx w hw
        rw [Finset.mem_singleton.mp hx]
        rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
        exact hJunc y hy
      · intro J1 _ J2 _ hEq; exact hlift_inj hEq
      · intro I hI
        have hIf := Finset.mem_filter.mp hI
        have hII := (Finset.mem_filter.mp hIf.1).2
        have hIunc := hIf.2 u.1 (Finset.mem_singleton_self u.1)
        have hv0I : v0 ∉ I := fun hv => hIunc v0 hv huv0.symm
        let J : Finset V' := Finset.univ.filter (fun x => x.1 ∈ I)
        refine ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩
        · intro x hx y hy; exact hII x.1 (Finset.mem_filter.mp hx).2 y.1 (Finset.mem_filter.mp hy).2
        · intro x hx y hy
          rw [Finset.mem_singleton.mp hx]
          exact hIunc y.1 (Finset.mem_filter.mp hy).2
        · ext x; simp only [liftI, J, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, fun h => hv0I (h ▸ hx)⟩, hx, rfl⟩⟩
      · intro J _; rw [hlift_card]
    unfold probUncovSub
    rw [hnum_eq, hPG'_eq]
    have hqu := hq_eq_alpha u.1
    unfold probUncovSub at hqu
    have h1 : ∑ I ∈ (indepSets G).filter (fun I => ∀ x ∈ ({u.1} : Finset V), isUncovered G I x), lam ^ I.card =
        ((1 + lam) / lam) * alpha * indepPoly G lam :=
      (div_eq_iff (ne_of_gt hPG_pos)).mp hqu
    rw [h1]
    have hne : indepPoly G lam ≠ 0 := ne_of_gt hPG_pos
    have h1a : 1 - alpha ≠ 0 := by linarith
    field_simp [hne, h1a]
  -- Step 5: Define `f u J = if isUncovered G' J u then 1 / (1 + lam) else 1` and show
  -- (∑ J ∈ indepSets G', lam^|J| * ∏ u ∈ N0, f u J) / indepPoly G' lam = alpha / (lam * (1 - alpha))`
  let fVert : V' → Finset V' → ℝ := fun u J => if isUncovered G' J u then 1 / (1 + lam) else 1
  have hLHS_eq : (∑ J ∈ indepSets G', lam ^ J.card * ∏ u ∈ N0, fVert u J) / indepPoly G' lam =
      alpha / (lam * (1 - alpha)) := by
    -- First show `∑ J ∈ indepSets G', lam^|J| * ∏ u ∈ N0, fVert u J = ∑ J0 ∈ indepSets G' with Disjoint J0 N0, lam^|J0|`
    let base := (indepSets G').filter (fun J0 => Disjoint J0 N0)
    let Uof : Finset V' → Finset V' := fun J0 => N0.filter (fun u => isUncovered G' J0 u)
    have hunc_sdiff : ∀ J : Finset V', ∀ u ∈ N0, isUncovered G' J u ↔ isUncovered G' (J \ N0) u := by
      intro J u hu
      constructor
      · intro h w hw; exact h w (Finset.mem_sdiff.mp hw).1
      · intro h w hw hwu
        by_cases hwN : w ∈ N0
        · exact hN0_indep u hu w hwN hwu
        · exact h w (Finset.mem_sdiff.mpr ⟨hw, hwN⟩) hwu
    have hprod_eq : ∀ J : Finset V', ∏ u ∈ N0, fVert u J = (1 / (1 + lam)) ^ (Uof (J \ N0)).card := by
      intro J
      have h1 : ∀ u ∈ N0, fVert u J = if u ∈ Uof (J \ N0) then 1 / (1 + lam) else 1 := by
        intro u hu
        dsimp only [fVert, Uof]
        have hiff : isUncovered G' J u ↔ u ∈ N0.filter (fun u => isUncovered G' (J \ N0) u) := by
          rw [Finset.mem_filter, and_iff_right hu, hunc_sdiff J u hu]
        by_cases h : isUncovered G' J u
        · simp only [h, hiff.mp h, ↓reduceIte]
        · simp only [h, show u ∉ N0.filter (fun u => isUncovered G' (J \ N0) u) from fun hm => h (hiff.mpr hm), ↓reduceIte]
      rw [Finset.prod_congr rfl h1, ← Finset.prod_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.prod_const]
    have hfiber : ∑ J ∈ indepSets G', lam ^ J.card * ∏ u ∈ N0, fVert u J =
        ∑ J0 ∈ base, lam ^ J0.card := by
      -- Biject `indepSets G'` with `Σ J0 ∈ base, (Uof J0).powerset` via (J \ N0, J ∩ N0)`
      have hpow : ∀ S : Finset V', ∑ T ∈ S.powerset, lam ^ T.card = (1 + lam) ^ S.card := by
        intro S
        induction S using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.card_insert_of_notMem ha, Finset.powerset_insert, Finset.sum_union]
          · rw [Finset.sum_image]
            · have h2 : ∑ x ∈ s.powerset, lam ^ (insert a x).card = lam * ∑ x ∈ s.powerset, lam ^ x.card := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x hx => ?_
                have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
                rw [Finset.card_insert_of_notMem hax, pow_succ]; ring
              rw [h2, ih, pow_succ]; ring
            · intro x hx y hy hEq
              have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
              have hay : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
              have := congrArg (fun X => X.erase a) hEq
              simpa [Finset.erase_insert hax, Finset.erase_insert hay] using this
          · rw [Finset.disjoint_left]; intro x hx him
            rcases Finset.mem_image.mp him with ⟨y, _, rfl⟩
            exact ha (Finset.mem_powerset.mp hx (Finset.mem_insert_self a y))
      have hsigma : ∑ J0 ∈ base, lam ^ J0.card =
          ∑ J0 ∈ base, ∑ T ∈ (Uof J0).powerset,
            lam ^ (J0 ∪ T).card * (1 / (1 + lam)) ^ (Uof J0).card := by
        refine Finset.sum_congr rfl fun J0 hJ0 => ?_
        have hd0 := (Finset.mem_filter.mp hJ0).2
        have hterm : ∀ T ∈ (Uof J0).powerset,
            lam ^ (J0 ∪ T).card * (1 / (1 + lam)) ^ (Uof J0).card =
            (lam ^ J0.card * (1 / (1 + lam)) ^ (Uof J0).card) * lam ^ T.card := by
          intro T hT
          have hTN : T ⊆ N0 := (Finset.mem_powerset.mp hT).trans (Finset.filter_subset _ _)
          have hd : Disjoint J0 T := Finset.disjoint_of_subset_right hTN hd0
          rw [Finset.card_union_of_disjoint hd, pow_add]; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hpow]
        have h1l : (1 + lam : ℝ) ≠ 0 := by linarith
        rw [one_div, inv_pow]
        field_simp [h1l]
      rw [hsigma, Finset.sum_sigma']
      refine Finset.sum_bij (fun J _ => ⟨J \ N0, J ∩ N0⟩) ?_ ?_ ?_ ?_
      · intro J hJ
        have hJI := (Finset.mem_filter.mp hJ).2
        refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Finset.sdiff_disjoint⟩, Finset.mem_powerset.mpr ?_⟩
        · intro x hx y hy; exact hJI x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1
        · intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hxJ, hxN⟩
          exact Finset.mem_filter.mpr ⟨hxN, fun w hw => hJI x hxJ w (Finset.mem_sdiff.mp hw).1⟩
      · intro J1 _ J2 _ hEq
        have h1 : J1 \ N0 = J2 \ N0 := congrArg Sigma.fst hEq
        have h2 : J1 ∩ N0 = J2 ∩ N0 := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
        ext x
        by_cases hxN : x ∈ N0
        · have := Finset.ext_iff.mp h2 x; simpa [hxN] using this
        · have := Finset.ext_iff.mp h1 x; simpa [hxN] using this
      · intro ⟨J0, T⟩ hp
        rcases Finset.mem_sigma.mp hp with ⟨hJ0, hT⟩
        have hJ0f := Finset.mem_filter.mp hJ0
        have hJ0I := (Finset.mem_filter.mp hJ0f.1).2
        have hd0 := hJ0f.2
        have hTU := Finset.mem_powerset.mp hT
        have hTN : T ⊆ N0 := hTU.trans (Finset.filter_subset _ _)
        refine ⟨J0 ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · intro x hx y hy hxy
          rcases Finset.mem_union.mp hx with hxJ | hxT <;> rcases Finset.mem_union.mp hy with hyJ | hyT
          · exact hJ0I x hxJ y hyJ hxy
          · exact (Finset.mem_filter.mp (hTU hyT)).2 x hxJ hxy.symm
          · exact (Finset.mem_filter.mp (hTU hxT)).2 y hyJ hxy
          · exact hN0_indep x (hTN hxT) y (hTN hyT) hxy
        · have hs : (J0 ∪ T) \ N0 = J0 := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨h1 | h2, hN⟩; exact h1; exact (hN (hTN h2)).elim
            · intro h1; exact ⟨Or.inl h1, Finset.disjoint_left.mp hd0 h1⟩
          have hi : (J0 ∪ T) ∩ N0 = T := by
            ext x; simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨h1 | h2, hN⟩; exact (Finset.disjoint_left.mp hd0 h1 hN).elim; exact h2
            · intro h2; exact ⟨Or.inr h2, hTN h2⟩
          exact Sigma.ext hs (by simp [hi])
      · intro J _
        rw [hprod_eq J]
        have hu : (J \ N0) ∪ (J ∩ N0) = J := by ext x; simp
        rw [hu]
    -- Second, relate `∑ J0 ∈ base, lam^|J0|` to `alpha * indepPoly G lam / lam`
    have hbase_eq : lam * ∑ J0 ∈ base, lam ^ J0.card = alpha * indepPoly G lam := by
      have hvin : ∑ I ∈ (indepSets G).filter (fun I => v0 ∈ I), lam ^ I.card = alpha * indepPoly G lam := by
        have h := hp_eq_alpha v0
        unfold probIndepSub at h
        have hfilt : (indepSets G).filter (fun I => ({v0} : Finset V) ⊆ I) =
            (indepSets G).filter (fun I => v0 ∈ I) := by
          ext I; simp only [Finset.mem_filter, Finset.singleton_subset_iff]
        rw [hfilt] at h
        exact (div_eq_iff (ne_of_gt hPG_pos)).mp h
      rw [← hvin, Finset.mul_sum]
      refine Finset.sum_bij (fun J0 _ => insert v0 (liftI J0)) ?_ ?_ ?_ ?_
      · intro J0 hJ0
        have hJ0f := Finset.mem_filter.mp hJ0
        have hJ0I := (Finset.mem_filter.mp hJ0f.1).2
        have hd0 := hJ0f.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_insert_self _ _⟩
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact G.irrefl hxy
        · rcases Finset.mem_image.mp hy' with ⟨b, hb, rfl⟩
          exact Finset.disjoint_left.mp hd0 hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩)
        · rcases Finset.mem_image.mp hx' with ⟨a, ha, rfl⟩
          exact Finset.disjoint_left.mp hd0 ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩)
        · exact ((hlift_indep J0).mpr hJ0I) x hx' y hy' hxy
      · intro J1 _ J2 _ hEq
        have hnot1 : v0 ∉ liftI J1 := by rintro hm; rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩; exact x.2 hx
        have hnot2 : v0 ∉ liftI J2 := by rintro hm; rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩; exact x.2 hx
        have hl : liftI J1 = liftI J2 := by
          have := congrArg (fun X => X.erase v0) hEq
          simpa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] using this
        exact hlift_inj hl
      · intro I hI
        have hIf := Finset.mem_filter.mp hI
        have hII := (Finset.mem_filter.mp hIf.1).2
        have hv0I := hIf.2
        let J0 : Finset V' := Finset.univ.filter (fun x => x.1 ∈ I)
        refine ⟨J0, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩
        · intro x hx y hy; exact hII x.1 (Finset.mem_filter.mp hx).2 y.1 (Finset.mem_filter.mp hy).2
        · rw [Finset.disjoint_left]; intro x hxJ hxN
          exact hII v0 hv0I x.1 (Finset.mem_filter.mp hxJ).2 (Finset.mem_filter.mp hxN).2
        · ext x; simp only [Finset.mem_insert, liftI, J0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (rfl | ⟨y, hy, rfl⟩); exact hv0I; exact hy
          · intro hx
            by_cases hxv : x = v0
            · exact Or.inl hxv
            · exact Or.inr ⟨⟨x, hxv⟩, hx, rfl⟩
      · intro J0 _
        have hnot : v0 ∉ liftI J0 := by rintro hm; rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩; exact x.2 hx
        rw [Finset.card_insert_of_notMem hnot, hlift_card, pow_succ]; ring
    rw [hfiber, hPG'_eq]
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam
    have hPG_ne : indepPoly G lam ≠ 0 := ne_of_gt hPG_pos
    have h1a : 1 - alpha ≠ 0 := by linarith
    field_simp [hlam_ne, hPG_ne, h1a]
    linarith
  -- Step 6: Compute each single-factor expectation on `G'`:
  -- (∑ J ∈ indepSets G', lam^|J| * fVert u J) / indepPoly G' lam = (1 - 2 * alpha) / (1 - alpha)`
  have hsingle_exp : ∀ u ∈ N0,
      (∑ J ∈ indepSets G', lam ^ J.card * fVert u J) / indepPoly G' lam = (1 - 2 * alpha) / (1 - alpha) := by
    intro u hu
    have hrew : ∀ J ∈ indepSets G', lam ^ J.card * fVert u J =
        lam ^ J.card - (lam / (1 + lam)) * (if isUncovered G' J u then lam ^ J.card else 0) := by
      intro J _
      dsimp only [fVert]
      split_ifs
      · have h1l : (1 + lam : ℝ) ≠ 0 := by linarith
        field_simp [h1l]; ring
      · ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
    have hfilt : (indepSets G').filter (fun J => isUncovered G' J u) =
        (indepSets G').filter (fun J => ∀ x ∈ ({u} : Finset V'), isUncovered G' J x) := by
      ext J; simp
    rw [hfilt, sub_div, mul_div_assoc]
    have h1 : (∑ J ∈ indepSets G', lam ^ J.card) / indepPoly G' lam = 1 :=
      div_self (ne_of_gt hPG'_pos)
    have h2 : (∑ J ∈ (indepSets G').filter (fun J => ∀ x ∈ ({u} : Finset V'), isUncovered G' J x),
        lam ^ J.card) / indepPoly G' lam = probUncovSub G' lam {u} := rfl
    rw [h1, h2, hq'_val u hu]
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam
    have h1l : 1 + lam ≠ 0 := by linarith
    have h1a : 1 - alpha ≠ 0 := by linarith
    field_simp [hlam_ne, h1l, h1a]
    ring
  -- Step 7: Strict FKG inequality on `G'`!
  -- Push `fVert u` to the bipartite lattice: `F u S = fVert u (bipMap c' S)` is positive & decreasing!
  let F : V' → Finset V' → ℝ := fun u S => fVert u (bipMap c' S)
  have hF_pos : ∀ u ∈ N0, ∀ S : Finset V', 1 / (1 + lam) ≤ F u S := by
    intro u _ S; dsimp only [F, fVert]; split_ifs
    · exact le_rfl
    · rw [div_le_one (by linarith)]; linarith
  have hF_nn : ∀ u ∈ N0, ∀ S : Finset V', 0 ≤ F u S := fun u hu S =>
    le_trans (by positivity) (hF_pos u hu S)
  have hF_dec : ∀ u ∈ N0, ∀ A B : Finset V', A ⊆ B → F u B ≤ F u A := by
    intro u hu A B hAB
    dsimp only [F, fVert]
    have hunc_mono : isUncovered G' (bipMap c' A) u → isUncovered G' (bipMap c' B) u := by
      intro hA w hwB huw
      have hcw : c' w = false := by
        have hne := hc' u w huw
        rw [hN0_true u hu] at hne
        cases hc'w : c' w
        · rfl
        · exact (hne hc'w.symm).elim
      have hw_notB : w ∉ B := by
        have hm := (mem_bipMap c' B w).mp hwB
        simp [hcw] at hm; exact hm
      have hw_notA : w ∉ A := fun h => hw_notB (hAB h)
      have hwA : w ∈ bipMap c' A := (mem_bipMap c' A w).mpr (Or.inr ⟨hcw, hw_notA⟩)
      exact hA w hwA huw
    by_cases hA : isUncovered G' (bipMap c' A) u
    · simp only [hA, hunc_mono hA, ↓reduceIte]; exact le_rfl
    · simp only [hA, ↓reduceIte]
      split_ifs
      · rw [div_le_one (by linarith)]; linarith
      · exact le_rfl
  -- Pick two distinct vertices `u1, u2 ∈ N0` (since `N0.card = d ≥ 2`)
  have hN0_ge2 : 2 ≤ N0.card := by omega
  obtain ⟨u1, hu1, u2, hu2, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < N0.card)
  let R : Finset V' := N0.erase u1 |>.erase u2
  have hu2_er1 : u2 ∈ N0.erase u1 := Finset.mem_erase.mpr ⟨hu12.symm, hu2⟩
  have hN0_decomp : N0 = insert u1 (insert u2 R) := by
    rw [Finset.insert_erase hu2_er1, Finset.insert_erase hu1]
  have hu1_not_ins : u1 ∉ insert u2 R := by
    simp [R, hu12]
  have hu2_not_R : u2 ∉ R := Finset.notMem_erase u2 _
  have hRsub : R ⊆ N0 := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  -- By `vertex_transitive_no_cut`, `u1` and `u2` are reachable in `G' = delVert G v0`!
  have hreach12 : G'.Reachable u1 u2 := by
    have hr1 : G.Reachable v0 u1.1 := SimpleGraph.Adj.reachable (Finset.mem_filter.mp hu1).2
    have hr2 : G.Reachable v0 u2.1 := SimpleGraph.Adj.reachable (Finset.mem_filter.mp hu2).2
    exact vertex_transitive_no_cut G hvt v0 u1.2 u2.2 hr1 hr2
  -- By Lemma 1 (`prove_claim_8` for `r = 2` on `G'`), `u1` and `u2` have strict positive correlation of uncovered events!
  have hunc12_lt : probUncovSub G' lam {u1} * probUncovSub G' lam {u2} < probUncovSub G' lam {u1, u2} := by
    let ufn : Fin 2 → V' := fun i => if i = 0 then u1 else u2
    have hufn_inj : Function.Injective ufn := by
      intro i j hEq; fin_cases i <;> fin_cases j <;> simp [ufn] at hEq ⊢
      · exact (hu12 hEq).elim
      · exact (hu12 hEq.symm).elim
    have hufn_true : ∀ i : Fin 2, c' (ufn i) = true := by
      intro i; fin_cases i
      · exact hN0_true u1 hu1
      · exact hN0_true u2 hu2
    have hlem1 := (prove_claim_8 V' G' c' hc' 2 (le_refl 2) ufn hufn_inj hufn_true lam (le_of_lt hlam)).2
      hlam ⟨0, 1, by decide, hreach12⟩
    have hS : Finset.univ.image ufn = {u1, u2} := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [ufn]
      · rintro (rfl | rfl)
        · exact ⟨0, by simp [ufn]⟩
        · exact ⟨1, by simp [ufn]⟩
    have hprod : ∏ i : Fin 2, probUncovSub G' lam {ufn i} =
        probUncovSub G' lam {u1} * probUncovSub G' lam {u2} := by
      rw [Fin.prod_univ_two]; simp [ufn]
    have h2 := hlem1.2
    rw [hS, hprod] at h2
    exact h2
  -- Translate `hunc12_lt` into strict covariance of `F u1` and `F u2` on `G'`!
  have hcov12_strict :
      (∑ S ∈ (Finset.univ : Finset V').powerset, bipWeight G' c' lam S * F u1 S) *
        (∑ S ∈ (Finset.univ : Finset V').powerset, bipWeight G' c' lam S * F u2 S) <
      (∑ S ∈ (Finset.univ : Finset V').powerset, bipWeight G' c' lam S) *
        (∑ S ∈ (Finset.univ : Finset V').powerset, bipWeight G' c' lam S * F u1 S * F u2 S) := by
    have htot : ∑ S ∈ (Finset.univ : Finset V').powerset, bipWeight G' c' lam S = indepPoly G' lam := by
      simpa [indepPoly] using sum_bipWeight_eq G' c' lam (fun _ => 1)
    have hs1 : ∑ S ∈ (Finset.univ : Finset V').powerset, bipWeight G' c' lam S * F u1 S =
        (1 - (lam / (1 + lam)) * probUncovSub G' lam {u1}) * indepPoly G' lam := by
      rw [sum_bipWeight_eq G' c' lam (fVert u1)]
      have hrew : ∀ J ∈ indepSets G', lam ^ J.card * fVert u1 J =
          lam ^ J.card - (lam / (1 + lam)) * (if isUncovered G' J u1 then lam ^ J.card else 0) := by
        intro J _; dsimp only [fVert]; split_ifs
        · have h1l : (1 + lam : ℝ) ≠ 0 := by linarith
          field_simp [h1l]; ring
        · ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
      unfold probUncovSub indepPoly
      have hfilt : (indepSets G').filter (fun J => isUncovered G' J u1) =
          (indepSets G').filter (fun J => ∀ x ∈ ({u1} : Finset V'), isUncovered G' J x) := by ext J; simp
      rw [hfilt]
      have hne : ∑ I ∈ indepSets G', lam ^ I.card ≠ 0 := ne_of_gt hPG'_pos
      field_simp [hne]
    have hs2 : ∑ S ∈ (Finset.univ : Finset V').powerset, bipWeight G' c' lam S * F u2 S =
        (1 - (lam / (1 + lam)) * probUncovSub G' lam {u2}) * indepPoly G' lam := by
      rw [sum_bipWeight_eq G' c' lam (fVert u2)]
      have hrew : ∀ J ∈ indepSets G', lam ^ J.card * fVert u2 J =
          lam ^ J.card - (lam / (1 + lam)) * (if isUncovered G' J u2 then lam ^ J.card else 0) := by
        intro J _; dsimp only [fVert]; split_ifs
        · have h1l : (1 + lam : ℝ) ≠ 0 := by linarith
          field_simp [h1l]; ring
        · ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
      unfold probUncovSub indepPoly
      have hfilt : (indepSets G').filter (fun J => isUncovered G' J u2) =
          (indepSets G').filter (fun J => ∀ x ∈ ({u2} : Finset V'), isUncovered G' J x) := by ext J; simp
      rw [hfilt]
      have hne : ∑ I ∈ indepSets G', lam ^ I.card ≠ 0 := ne_of_gt hPG'_pos
      field_simp [hne]
    have hs12 : ∑ S ∈ (Finset.univ : Finset V').powerset, bipWeight G' c' lam S * F u1 S * F u2 S =
        (1 - (lam / (1 + lam)) * probUncovSub G' lam {u1} - (lam / (1 + lam)) * probUncovSub G' lam {u2} +
          (lam / (1 + lam)) ^ 2 * probUncovSub G' lam {u1, u2}) * indepPoly G' lam := by
      have hm : ∑ S ∈ (Finset.univ : Finset V').powerset, bipWeight G' c' lam S * F u1 S * F u2 S =
          ∑ S ∈ (Finset.univ : Finset V').powerset, bipWeight G' c' lam S * (fVert u1 (bipMap c' S) * fVert u2 (bipMap c' S)) :=
        Finset.sum_congr rfl fun S _ => by dsimp only [F]; ring
      rw [hm, sum_bipWeight_eq G' c' lam (fun J => fVert u1 J * fVert u2 J)]
      have hrew : ∀ J ∈ indepSets G', lam ^ J.card * (fVert u1 J * fVert u2 J) =
          lam ^ J.card -
          (lam / (1 + lam)) * (if isUncovered G' J u1 then lam ^ J.card else 0) -
          (lam / (1 + lam)) * (if isUncovered G' J u2 then lam ^ J.card else 0) +
          (lam / (1 + lam)) ^ 2 * (if isUncovered G' J u1 ∧ isUncovered G' J u2 then lam ^ J.card else 0) := by
        intro J _
        dsimp only [fVert]
        have h1l : (1 + lam : ℝ) ≠ 0 := by linarith
        by_cases h1 : isUncovered G' J u1 <;> by_cases h2 : isUncovered G' J u2
        · simp only [h1, h2, and_self, ↓reduceIte]; field_simp [h1l]; ring
        · simp only [h1, h2, and_false, ↓reduceIte]; field_simp [h1l]; ring
        · simp only [h1, h2, false_and, ↓reduceIte]; field_simp [h1l]; ring
        · simp only [h1, h2, and_self, ↓reduceIte]; ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter]
      have hf1 : (indepSets G').filter (fun J => isUncovered G' J u1) =
          (indepSets G').filter (fun J => ∀ x ∈ ({u1} : Finset V'), isUncovered G' J x) := by ext J; simp
      have hf2 : (indepSets G').filter (fun J => isUncovered G' J u2) =
          (indepSets G').filter (fun J => ∀ x ∈ ({u2} : Finset V'), isUncovered G' J x) := by ext J; simp
      have hf12 : (indepSets G').filter (fun J => isUncovered G' J u1 ∧ isUncovered G' J u2) =
          (indepSets G').filter (fun J => ∀ x ∈ ({u1, u2} : Finset V'), isUncovered G' J x) := by
        ext J; simp
      rw [hf1, hf2, hf12]
      unfold probUncovSub indepPoly
      have hne : ∑ I ∈ indepSets G', lam ^ I.card ≠ 0 := ne_of_gt hPG'_pos
      field_simp [hne]
    rw [htot, hs1, hs2, hs12]
    have ha_pos : 0 < (lam / (1 + lam)) ^ 2 := sq_pos_of_pos (div_pos hlam (by linarith))
    have hPG2 : 0 < indepPoly G' lam ^ 2 := sq_pos_of_pos hPG'_pos
    nlinarith [mul_pos ha_pos hPG2]
  -- Step 8: Lift strict covariance from (F u1, F u2)` to (F u1, F u2 * H)` where `H = ∏ u ∈ R, F u`
  let H : Finset V' → ℝ := fun S => ∏ u ∈ R, F u S
  let c0 : ℝ := (1 / (1 + lam)) ^ R.card
  have hc0_pos : 0 < c0 := pow_pos (div_pos one_pos (by linarith)) R.card
  have hprod_le_real : ∀ {ι : Type} (s : Finset ι) (a b : ι → ℝ),
      (∀ i ∈ s, 0 ≤ a i) → (∀ i ∈ s, a i ≤ b i) → ∏ i ∈ s, a i ≤ ∏ i ∈ s, b i := by
    intro ι s a b ha hab
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert x t hx ih =>
      rw [Finset.prod_insert hx, Finset.prod_insert hx]
      have h1 : 0 ≤ a x := ha x (Finset.mem_insert_self x t)
      have h2 : a x ≤ b x := hab x (Finset.mem_insert_self x t)
      have h3 : 0 ≤ ∏ i ∈ t, a i := Finset.prod_nonneg (fun i hi => ha i (Finset.mem_insert_of_mem hi))
      have h4 : ∏ i ∈ t, a i ≤ ∏ i ∈ t, b i :=
        ih (fun i hi => ha i (Finset.mem_insert_of_mem hi)) (fun i hi => hab i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul h2 h4 h3 (le_trans h1 h2)
  have hH_ge_c0 : ∀ S : Finset V', c0 ≤ H S := by
    intro S
    dsimp only [H, c0]
    rw [← Finset.prod_const]
    exact hprod_le_real R _ _ (fun _ _ => by positivity) (fun u hu => hF_pos u (hRsub hu) S)
  have hH_dec : ∀ A B : Finset V', A ⊆ B → H B ≤ H A := fun A B hAB =>
    hprod_le_real R _ _ (fun u hu => hF_nn u (hRsub hu) B) (fun u hu => hF_dec u (hRsub hu) A B hAB)
  let G2 : Finset V' → ℝ := fun S => F u2 S * (H S - c0)
  have hG2_nn : ∀ S : Finset V', 0 ≤ G2 S := fun S =>
    mul_nonneg (hF_nn u2 hu2 S) (sub_nonneg.mpr (hH_ge_c0 S))
  have hG2_dec : ∀ A B : Finset V', A ⊆ B → G2 B ≤ G2 A := fun A B hAB =>
    mul_le_mul (hF_dec u2 hu2 A B hAB) (sub_le_sub_right (hH_dec A B hAB) c0)
      (sub_nonneg.mpr (hH_ge_c0 B)) (hF_nn u2 hu2 A)
  have hfkg_rem := fkg_dec_nonneg (Finset.univ : Finset V') (bipWeight G' c' lam) (F u1) G2
    (fun S _ => bipWeight_nonneg G' c' (le_of_lt hlam) S)
    (fun A _ B _ => bipWeight_log_supermod G' c' hc' (le_of_lt hlam) A B)
    (fun S _ => hF_nn u1 hu1 S)
    (fun S _ => hG2_nn S)
    (fun A _ B _ hAB => hF_dec u1 hu1 A B hAB)
    (fun A _ B _ hAB => hG2_dec A B hAB)
  -- Combine `c0 * hcov12_strict` + `hfkg_rem` to get strict inequality for (F u1, F u2 * H)`!
  have hcov_all_strict :
      (∑ S ∈ (Finset.univ : Finset V').powerset, bipWeight G' c' lam S * F u1 S) *
        (∑ S ∈ (Finset.univ : Finset V').powerset, bipWeight G' c' lam S * (F u2 S * H S)) <
      (∑ S ∈ (Finset.univ : Finset V').powerset, bipWeight G' c' lam S) *
        (∑ S ∈ (Finset.univ : Finset V').powerset, bipWeight G' c' lam S * F u1 S * (F u2 S * H S)) := by
    have hsplit1 : ∑ S ∈ (Finset.univ : Finset V').powerset, bipWeight G' c' lam S * (F u2 S * H S) =
        c0 * (∑ S ∈ (Finset.univ : Finset V').powerset, bipWeight G' c' lam S * F u2 S) +
        (∑ S ∈ (Finset.univ : Finset V').powerset, bipWeight G' c' lam S * G2 S) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => by dsimp only [G2]; ring
    have hsplit2 : ∑ S ∈ (Finset.univ : Finset V').powerset, bipWeight G' c' lam S * F u1 S * (F u2 S * H S) =
        c0 * (∑ S ∈ (Finset.univ : Finset V').powerset, bipWeight G' c' lam S * F u1 S * F u2 S) +
        (∑ S ∈ (Finset.univ : Finset V').powerset, bipWeight G' c' lam S * F u1 S * G2 S) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => by dsimp only [G2]; ring
    rw [hsplit1, hsplit2]
    nlinarith [mul_lt_mul_of_pos_left hcov12_strict hc0_pos]
  -- Step 9: Non-strict FKG induction on `T ⊆ N0`: `∏ u ∈ T, E[F u] ≤ E[∏ u ∈ T, F u]`
  have hprod_exp_le : ∀ T : Finset V', T ⊆ N0 →
      ∏ u ∈ T, ((∑ J ∈ indepSets G', lam ^ J.card * fVert u J) / indepPoly G' lam) ≤
        (∑ J ∈ indepSets G', lam ^ J.card * ∏ u ∈ T, fVert u J) / indepPoly G' lam := by
    intro T hTN
    induction T using Finset.induction with
    | empty =>
      simp only [Finset.prod_empty, mul_one]
      change (1 : ℝ) ≤ indepPoly G' lam / indepPoly G' lam
      rw [div_self (ne_of_gt hPG'_pos)]
    | insert a s ha ih =>
      have haN : a ∈ N0 := hTN (Finset.mem_insert_self a s)
      have hsN : s ⊆ N0 := (Finset.subset_insert a s).trans hTN
      have ihs := ih hsN
      rw [Finset.prod_insert ha]
      let gS : Finset V' → ℝ := fun S => ∏ u ∈ s, F u S
      have hgS_nn : ∀ S : Finset V', 0 ≤ gS S := fun S =>
        Finset.prod_nonneg (fun u hu => hF_nn u (hsN hu) S)
      have hgS_dec : ∀ A B : Finset V', A ⊆ B → gS B ≤ gS A := fun A B hAB =>
        hprod_le_real s _ _ (fun u hu => hF_nn u (hsN hu) B) (fun u hu => hF_dec u (hsN hu) A B hAB)
      have hfkg := fkg_dec_nonneg (Finset.univ : Finset V') (bipWeight G' c' lam) (F a) gS
        (fun S _ => bipWeight_nonneg G' c' (le_of_lt hlam) S)
        (fun A _ B _ => bipWeight_log_supermod G' c' hc' (le_of_lt hlam) A B)
        (fun S _ => hF_nn a haN S)
        (fun S _ => hgS_nn S)
        (fun A _ B _ hAB => hF_dec a haN A B hAB)
        (fun A _ B _ hAB => hgS_dec A B hAB)
      have htot : ∑ S ∈ (Finset.univ : Finset V').powerset, bipWeight G' c' lam S = indepPoly G' lam := by
        simpa [indepPoly] using sum_bipWeight_eq G' c' lam (fun _ => 1)
      have h1 : ∑ S ∈ (Finset.univ : Finset V').powerset, bipWeight G' c' lam S * F a S =
          ∑ J ∈ indepSets G', lam ^ J.card * fVert a J := sum_bipWeight_eq G' c' lam (fVert a)
      have h2 : ∑ S ∈ (Finset.univ : Finset V').powerset, bipWeight G' c' lam S * gS S =
          ∑ J ∈ indepSets G', lam ^ J.card * ∏ u ∈ s, fVert u J :=
        sum_bipWeight_eq G' c' lam (fun J => ∏ u ∈ s, fVert u J)
      have h12 : ∑ S ∈ (Finset.univ : Finset V').powerset, bipWeight G' c' lam S * F a S * gS S =
          ∑ J ∈ indepSets G', lam ^ J.card * ∏ u ∈ insert a s, fVert u J := by
        have hm : ∑ S ∈ (Finset.univ : Finset V').powerset, bipWeight G' c' lam S * F a S * gS S =
            ∑ S ∈ (Finset.univ : Finset V').powerset,
              bipWeight G' c' lam S * (fVert a (bipMap c' S) * ∏ u ∈ s, fVert u (bipMap c' S)) :=
          Finset.sum_congr rfl fun S _ => by dsimp only [F, gS]; ring
        rw [hm, sum_bipWeight_eq G' c' lam (fun J => fVert a J * ∏ u ∈ s, fVert u J)]
        refine Finset.sum_congr rfl fun J _ => by rw [Finset.prod_insert ha]
      rw [htot, h1, h2, h12] at hfkg
      have hstep : ((∑ J ∈ indepSets G', lam ^ J.card * fVert a J) / indepPoly G' lam) *
          ((∑ J ∈ indepSets G', lam ^ J.card * ∏ u ∈ s, fVert u J) / indepPoly G' lam) ≤
          (∑ J ∈ indepSets G', lam ^ J.card * ∏ u ∈ insert a s, fVert u J) / indepPoly G' lam := by
        have hPG2 : 0 < indepPoly G' lam ^ 2 := sq_pos_of_pos hPG'_pos
        rw [div_mul_div_comm, ← sq, div_le_iff₀ hPG2]
        have hrew : (∑ J ∈ indepSets G', lam ^ J.card * ∏ u ∈ insert a s, fVert u J) /
            indepPoly G' lam * indepPoly G' lam ^ 2 =
            indepPoly G' lam * ∑ J ∈ indepSets G', lam ^ J.card * ∏ u ∈ insert a s, fVert u J := by
          field_simp [ne_of_gt hPG'_pos]
        rw [hrew]; exact hfkg
      have hfa_nn : 0 ≤ (∑ J ∈ indepSets G', lam ^ J.card * fVert a J) / indepPoly G' lam := by
        rw [hsingle_exp a haN]; exact div_nonneg (by linarith) (by linarith)
      exact le_trans (mul_le_mul_of_nonneg_left ihs hfa_nn) hstep
  -- Step 10: Put Steps 5, 6, 8, 9 together!
  have hstrict_main : ((1 - 2 * alpha) / (1 - alpha)) ^ d < alpha / (lam * (1 - alpha)) := by
    have hprod_RHS : ((1 - 2 * alpha) / (1 - alpha)) ^ d =
        ∏ u ∈ N0, ((∑ J ∈ indepSets G', lam ^ J.card * fVert u J) / indepPoly G' lam) := by
      rw [Finset.prod_congr rfl (fun u hu => hsingle_exp u hu), Finset.prod_const, hN0_card]
    rw [hprod_RHS, ← hLHS_eq]
    have htot : ∑ S ∈ (Finset.univ : Finset V').powerset, bipWeight G' c' lam S = indepPoly G' lam := by
      simpa [indepPoly] using sum_bipWeight_eq G' c' lam (fun _ => 1)
    have h1 : ∑ S ∈ (Finset.univ : Finset V').powerset, bipWeight G' c' lam S * F u1 S =
        ∑ J ∈ indepSets G', lam ^ J.card * fVert u1 J := sum_bipWeight_eq G' c' lam (fVert u1)
    have h2 : ∑ S ∈ (Finset.univ : Finset V').powerset, bipWeight G' c' lam S * (F u2 S * H S) =
        ∑ J ∈ indepSets G', lam ^ J.card * ∏ u ∈ insert u2 R, fVert u J := by
      have hm : ∑ S ∈ (Finset.univ : Finset V').powerset, bipWeight G' c' lam S * (F u2 S * H S) =
          ∑ S ∈ (Finset.univ : Finset V').powerset,
            bipWeight G' c' lam S * (fVert u2 (bipMap c' S) * ∏ u ∈ R, fVert u (bipMap c' S)) :=
        Finset.sum_congr rfl fun S _ => by dsimp only [F, H]
      rw [hm, sum_bipWeight_eq G' c' lam (fun J => fVert u2 J * ∏ u ∈ R, fVert u J)]
      refine Finset.sum_congr rfl fun J _ => by rw [Finset.prod_insert hu2_not_R]
    have h12 : ∑ S ∈ (Finset.univ : Finset V').powerset, bipWeight G' c' lam S * F u1 S * (F u2 S * H S) =
        ∑ J ∈ indepSets G', lam ^ J.card * ∏ u ∈ N0, fVert u J := by
      have hm : ∑ S ∈ (Finset.univ : Finset V').powerset, bipWeight G' c' lam S * F u1 S * (F u2 S * H S) =
          ∑ S ∈ (Finset.univ : Finset V').powerset,
            bipWeight G' c' lam S * (fVert u1 (bipMap c' S) * (fVert u2 (bipMap c' S) * ∏ u ∈ R, fVert u (bipMap c' S))) :=
        Finset.sum_congr rfl fun S _ => by dsimp only [F, H]; ring
      rw [hm, sum_bipWeight_eq G' c' lam (fun J => fVert u1 J * (fVert u2 J * ∏ u ∈ R, fVert u J))]
      refine Finset.sum_congr rfl fun J _ => by
        conv_rhs => rw [hN0_decomp]
        rw [Finset.prod_insert hu1_not_ins, Finset.prod_insert hu2_not_R]
    rw [htot, h1, h2, h12] at hcov_all_strict
    have hstrict_div :
        ((∑ J ∈ indepSets G', lam ^ J.card * fVert u1 J) / indepPoly G' lam) *
          ((∑ J ∈ indepSets G', lam ^ J.card * ∏ u ∈ insert u2 R, fVert u J) / indepPoly G' lam) <
        (∑ J ∈ indepSets G', lam ^ J.card * ∏ u ∈ N0, fVert u J) / indepPoly G' lam := by
      have hPG2 : 0 < indepPoly G' lam ^ 2 := sq_pos_of_pos hPG'_pos
      rw [div_mul_div_comm, ← sq, div_lt_iff₀ hPG2]
      have hrew : (∑ J ∈ indepSets G', lam ^ J.card * ∏ u ∈ N0, fVert u J) /
          indepPoly G' lam * indepPoly G' lam ^ 2 =
          indepPoly G' lam * ∑ J ∈ indepSets G', lam ^ J.card * ∏ u ∈ N0, fVert u J := by
        field_simp [ne_of_gt hPG'_pos]
      rw [hrew]; exact hcov_all_strict
    have hsub2 : insert u2 R ⊆ N0 := Finset.insert_subset hu2 hRsub
    have hle2 := hprod_exp_le (insert u2 R) hsub2
    have hf1_nn : 0 ≤ (∑ J ∈ indepSets G', lam ^ J.card * fVert u1 J) / indepPoly G' lam := by
      rw [hsingle_exp u1 hu1]; exact div_nonneg (by linarith) (by linarith)
    conv_lhs => rw [hN0_decomp, Finset.prod_insert hu1_not_ins]
    calc ((∑ J ∈ indepSets G', lam ^ J.card * fVert u1 J) / indepPoly G' lam) *
            ∏ u ∈ insert u2 R, ((∑ J ∈ indepSets G', lam ^ J.card * fVert u J) / indepPoly G' lam)
        ≤ ((∑ J ∈ indepSets G', lam ^ J.card * fVert u1 J) / indepPoly G' lam) *
            ((∑ J ∈ indepSets G', lam ^ J.card * ∏ u ∈ insert u2 R, fVert u J) / indepPoly G' lam) :=
          mul_le_mul_of_nonneg_left hle2 hf1_nn
      _ < (∑ J ∈ indepSets G', lam ^ J.card * ∏ u ∈ N0, fVert u J) / indepPoly G' lam := hstrict_div
  exact treeOccFrac_lt_of_ineq hlam haT halpha_pos halpha_lt_half hstrict_main

/-! ### Part B1: Convolution, Log-Concavity, Variance Additivity, and Discrete Variance Bound -/

/-- Discrete convolution of two sequences `a, b : ℕ → ℝ`. -/
def seqConv (a b : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), a i * b (k - i)

/-- `m`-fold convolution power of a sequence `a : ℕ → ℝ`. -/
def seqPow (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | m + 1, k => seqConv (seqPow a m) a k

/-- A sequence `a : ℕ → ℝ` is positive and log-concave on `{0, ..., N}` and zero beyond `N`. -/
def IsLogConcaveSeq (N : ℕ) (a : ℕ → ℝ) : Prop :=
  (∀ k ≤ N, 0 < a k) ∧
  (∀ k > N, a k = 0) ∧
  (∀ k : ℕ, 1 ≤ k → k < N → a (k - 1) * a (k + 1) ≤ a k ^ 2)

private lemma logConcave_nonneg {N : ℕ} {a : ℕ → ℝ} (ha : IsLogConcaveSeq N a) (k : ℕ) :
    0 ≤ a k := by
  by_cases hk : k ≤ N
  · exact le_of_lt (ha.1 k hk)
  · rw [ha.2.1 k (by omega)]

private lemma logConcave_ratio_step {N : ℕ} {a : ℕ → ℝ} (ha : IsLogConcaveSeq N a)
    {i j : ℕ} (hij : i < j) :
    a i * a j ≤ a (i + 1) * a (j - 1) := by
  by_cases hjN : N < j
  · rw [ha.2.1 j hjN, mul_zero]
    exact mul_nonneg (logConcave_nonneg ha _) (logConcave_nonneg ha _)
  · have hjle : j ≤ N := by omega
    -- Induction on `d = j - 1 - i`
    obtain ⟨d, hd⟩ : ∃ d : ℕ, j = i + 1 + d := ⟨j - 1 - i, by omega⟩
    subst hd
    induction d with
    | zero => simp [mul_comm]
    | succ d ih =>
      have h1 : i + 1 + d < N := by omega
      have h2 : 1 ≤ i + 1 + d := by omega
      have hlc := ha.2.2 (i + 1 + d) h2 h1
      have hprev := ih (by omega) (by omega) (by omega)
      have hpos : 0 < a (i + 1 + d) := ha.1 (i + 1 + d) (by omega)
      have hsimp1 : i + 1 + (d + 1) - 1 = i + 1 + d := by omega
      have hsimp2 : i + 1 + d - 1 = i + d := by omega
      have hsimp3 : i + 1 + d + 1 = i + 1 + (d + 1) := by omega
      rw [hsimp1]
      rw [hsimp2, hsimp3] at hlc
      rw [hsimp2] at hprev
      have hmul : (a i * a (i + 1 + d)) * (a (i + d) * a (i + 1 + (d + 1))) ≤
          (a (i + 1) * a (i + d)) * (a (i + 1 + d) ^ 2) :=
        mul_le_mul hprev hlc
          (mul_nonneg (logConcave_nonneg ha _) (logConcave_nonneg ha _))
          (mul_nonneg (logConcave_nonneg ha _) (logConcave_nonneg ha _))
      have hpos2 : 0 < a (i + 1 + d) * a (i + d) := mul_pos hpos (ha.1 (i + d) (by omega))
      nlinarith

/-- Zero-extension of `a : ℕ → ℝ` to `ℤ → ℝ`. -/
def zExt (a : ℕ → ℝ) (z : ℤ) : ℝ :=
  if 0 ≤ z then a z.toNat else 0

private lemma zExt_nat (a : ℕ → ℝ) (n : ℕ) : zExt a (n : ℤ) = a n := by
  simp [zExt]

private lemma zExt_neg (a : ℕ → ℝ) {z : ℤ} (hz : z < 0) : zExt a z = 0 := by
  have hnot : ¬ (0 : ℤ) ≤ z := by omega
  simp [zExt, hnot]

private lemma zExt_nonneg {N : ℕ} {a : ℕ → ℝ} (ha : IsLogConcaveSeq N a) (z : ℤ) :
    0 ≤ zExt a z := by
  unfold zExt; split_ifs
  · exact logConcave_nonneg ha _
  · exact le_rfl

private lemma zExt_logConcave_step {N : ℕ} {a : ℕ → ℝ} (ha : IsLogConcaveSeq N a)
    {p q : ℤ} (hpq : p < q) :
    zExt a p * zExt a q ≤ zExt a (p + 1) * zExt a (q - 1) := by
  by_cases hp : p < 0
  · rw [zExt_neg a hp, zero_mul]
    exact mul_nonneg (zExt_nonneg ha _) (zExt_nonneg ha _)
  · have hp0 : 0 ≤ p := by omega
    have hq0 : 0 ≤ q := by omega
    have hp1 : 0 ≤ p + 1 := by omega
    have hq1 : 0 ≤ q - 1 := by omega
    simp only [zExt, hp0, hq0, hp1, hq1, ↓reduceIte]
    have hlt : p.toNat < q.toNat := by omega
    have h1 : (p + 1).toNat = p.toNat + 1 := by omega
    have h2 : (q - 1).toNat = q.toNat - 1 := by omega
    rw [h1, h2]
    exact logConcave_ratio_step ha hlt

/-- Convolution preserves log-concavity! -/
private lemma logConcave_conv {N M : ℕ} {a b : ℕ → ℝ}
    (ha : IsLogConcaveSeq N a) (hb : IsLogConcaveSeq M b) :
    IsLogConcaveSeq (N + M) (seqConv a b) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Positivity on `0 ≤ k ≤ N + M`
    intro k hk
    unfold seqConv
    let i0 : ℕ := min k N
    have hi0_mem : i0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    have hpos_i0 : 0 < a i0 * b (k - i0) :=
      mul_pos (ha.1 i0 (by omega)) (hb.1 (k - i0) (by omega))
    have hnn : ∀ i ∈ Finset.range (k + 1), 0 ≤ a i * b (k - i) := fun i _ =>
      mul_nonneg (logConcave_nonneg ha _) (logConcave_nonneg hb _)
    exact lt_of_lt_of_le hpos_i0 (Finset.single_le_sum hnn hi0_mem)
  · -- Zero for `k > N + M`
    intro k hk
    unfold seqConv
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases h1 : i ≤ N
    · rw [hb.2.1 (k - i) (by omega), mul_zero]
    · rw [ha.2.1 i (by omega), zero_mul]
  · -- Log-concavity: `2 * (c k ^ 2 - c (k - 1) * c (k + 1)) = ∑_{s, p} Δa * Δb ≥ 0`
    intro k hk1 hkN
    let A := zExt a
    let B := zExt b
    have hconv_z : ∀ m : ℕ, m ≤ k + 1 →
        seqConv a b m = ∑ i ∈ Finset.Icc (0 : ℤ) (k + 1), A i * B ((m : ℤ) - i) := by
      intro m hm
      unfold seqConv
      have hsplit : ∑ i ∈ Finset.Icc (0 : ℤ) (k + 1), A i * B ((m : ℤ) - i) =
          ∑ i ∈ Finset.Icc (0 : ℤ) m, A i * B ((m : ℤ) - i) := by
        symm
        refine Finset.sum_subset (fun x hx => by
          rcases Finset.mem_Icc.mp hx with ⟨h1, h2⟩
          exact Finset.mem_Icc.mpr ⟨h1, by omega⟩) ?_
        intro x hx hnot
        rcases Finset.mem_Icc.mp hx with ⟨h1, h2⟩
        have hgt : (m : ℤ) < x := by
          by_contra hle
          exact hnot (Finset.mem_Icc.mpr ⟨h1, by omega⟩)
        rw [show B ((m : ℤ) - x) = 0 from zExt_neg b (by omega), mul_zero]
      rw [hsplit]
      refine Finset.sum_bij (fun i _ => (i : ℤ)) ?_ ?_ ?_ ?_
      · intro i hi
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro i1 _ i2 _ hEq; omega
      · intro z hz
        rcases Finset.mem_Icc.mp hz with ⟨h1, h2⟩
        exact ⟨z.toNat, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i hi
        have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hsub : ((m : ℤ) - (i : ℤ)) = ((m - i : ℕ) : ℤ) := by omega
        dsimp only [A, B]
        rw [hsub, zExt_nat, zExt_nat]
    -- Show for each `s ∈ Icc 0 (2 * k + 2)`, define `f s p = A p * A (s - p)` and `g s p = B (k - p) * B (k - s + p)`
    let K : ℤ := (k : ℤ)
    let f : ℤ → ℤ → ℝ := fun s p => A p * A (s - p)
    let g : ℤ → ℤ → ℝ := fun s p => B (K - p) * B (K - s + p)
    have hf_sym : ∀ s p : ℤ, f s (s - p) = f s p := fun s p => by
      dsimp only [f]; rw [sub_sub_cancel]; ring
    have hg_sym : ∀ s p : ℤ, g s (s - p) = g s p := fun s p => by
      dsimp only [g]
      have h1 : K - s + (s - p) = K - p := by ring
      have h2 : K - (s - p) = K - s + p := by ring
      rw [h1, h2]; ring
    -- First show `seqConv a b k ^ 2 - seqConv a b (k - 1) * seqConv a b (k + 1)` as double sum over (s, p)`
    let R : Finset ℤ := Finset.Icc (0 : ℤ) (K + 1)
    have hck : seqConv a b k = ∑ i ∈ R, A i * B (K - i) := hconv_z k (by omega)
    have hckm : seqConv a b (k - 1) = ∑ i ∈ R, A i * B (K - 1 - i) := by
      have h := hconv_z (k - 1) (by omega)
      have hK : ((k - 1 : ℕ) : ℤ) = K - 1 := by omega
      rw [hK] at h; exact h
    have hckp : seqConv a b (k + 1) = ∑ i ∈ R, A i * B (K + 1 - i) := by
      have h := hconv_z (k + 1) (by omega)
      have hK : ((k + 1 : ℕ) : ℤ) = K + 1 := by omega
      rw [hK] at h; exact h
    -- Express `c_k^2 - c_{k-1} c_{k+1}` by grouping `s = i + j ∈ Icc 0 (2*K + 2)`
    have hdiff_eq : seqConv a b k ^ 2 - seqConv a b (k - 1) * seqConv a b (k + 1) =
        ∑ s ∈ Finset.Icc (0 : ℤ) (2 * K + 2),
          ∑ p ∈ Finset.Icc (-1 : ℤ) (s + 1), f s p * (g s p - g s (p + 1)) := by
      have h1 : seqConv a b k ^ 2 - seqConv a b (k - 1) * seqConv a b (k + 1) =
          ∑ p ∈ R, ∑ q ∈ R, A p * A q * (B (K - p) * B (K - q) - B (K - 1 - p) * B (K + 1 - q)) := by
        rw [sq, hck, hckm, hckp, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [h1, ← Finset.sum_product']
      -- On the RHS, restrict (s, p)` to where `0 ≤ p ≤ K + 1` and `0 ≤ s - p ≤ K + 1` (outside, `f s p = 0` or `g` terms vanish!)
      have hrhs_trim : ∑ s ∈ Finset.Icc (0 : ℤ) (2 * K + 2),
            ∑ p ∈ Finset.Icc (-1 : ℤ) (s + 1), f s p * (g s p - g s (p + 1)) =
          ∑ s ∈ Finset.Icc (0 : ℤ) (2 * K + 2),
            ∑ p ∈ (Finset.Icc (-1 : ℤ) (s + 1)).filter (fun p => p ∈ R ∧ s - p ∈ R),
              f s p * (g s p - g s (p + 1)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro p hp hnot
        have hnot' : ¬ (p ∈ R ∧ s - p ∈ R) := fun h => hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
        dsimp only [f, g, A, B]
        by_cases hp0 : p < 0
        · rw [zExt_neg a hp0, zero_mul, zero_mul]
        · by_cases hsp0 : s - p < 0
          · rw [zExt_neg a hsp0, mul_zero, zero_mul]
          · by_cases hpK : K + 1 < p
            · rw [zExt_neg b (by omega : K - p < 0), zExt_neg b (by omega : K - (p + 1) < 0)]
              ring
            · have hspK : K + 1 < s - p := by
                by_contra hle
                exact hnot' ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
                  Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
              rw [zExt_neg b (by omega : K - s + p < 0), zExt_neg b (by omega : K - s + (p + 1) < 0)]
              ring
      rw [hrhs_trim, Finset.sum_sigma']
      refine Finset.sum_bij (fun pq _ => ⟨pq.1 + pq.2, pq.1⟩) ?_ ?_ ?_ ?_
      · intro ⟨p, q⟩ hpq
        rcases Finset.mem_product.mp hpq with ⟨hp, hq⟩
        rcases Finset.mem_Icc.mp hp with ⟨hp1, hp2⟩
        rcases Finset.mem_Icc.mp hq with ⟨hq1, hq2⟩
        refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩, hp, by simpa using hq⟩⟩
      · intro ⟨p1, q1⟩ _ ⟨p2, q2⟩ _ hEq
        have h1 : p1 + q1 = p2 + q2 := congrArg Sigma.fst hEq
        have h2 : p1 = p2 := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
        exact Prod.ext h2 (by omega)
      · intro ⟨s, p⟩ hsp
        rcases Finset.mem_sigma.mp hsp with ⟨_, hpf⟩
        rcases (Finset.mem_filter.mp hpf).2 with ⟨hp, hq⟩
        exact ⟨(p, s - p), Finset.mem_product.mpr ⟨hp, hq⟩, Sigma.ext (by ring) (by simp)⟩
      · intro ⟨p, q⟩ _
        dsimp only [f, g]
        have h1 : p + q - p = q := by ring
        have h2 : K - (p + q) + p = K - q := by ring
        have h3 : K - (p + 1) = K - 1 - p := by ring
        have h4 : K - (p + q) + (p + 1) = K + 1 - q := by ring
        rw [h1, h2, h3, h4]
    -- Now prove each `s`-sum is `≥ 0` via the symmetry pairing `p ↔ s - 1 - p`!
    have hs_nonneg : ∀ s ∈ Finset.Icc (0 : ℤ) (2 * K + 2),
        0 ≤ ∑ p ∈ Finset.Icc (-1 : ℤ) (s + 1), f s p * (g s p - g s (p + 1)) := by
      intro s hs
      have hs0 : 0 ≤ s := (Finset.mem_Icc.mp hs).1
      -- Extend the inner sum by one on the left to `Icc (-2) (s + 1)` (at `p = -2`, `f s (-2) = 0`)
      have hext : ∑ p ∈ Finset.Icc (-1 : ℤ) (s + 1), f s p * (g s p - g s (p + 1)) =
          ∑ p ∈ Finset.Icc (-2 : ℤ) (s + 1), f s p * (g s p - g s (p + 1)) := by
        refine Finset.sum_subset (fun x hx => by
          rcases Finset.mem_Icc.mp hx with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩) ?_
        intro x hx hnot
        rcases Finset.mem_Icc.mp hx with ⟨h1, h2⟩
        have hxneg : x < 0 := by
          by_contra hge; exact hnot (Finset.mem_Icc.mpr ⟨by omega, h2⟩)
        dsimp only [f, A]; rw [zExt_neg a hxneg, zero_mul, zero_mul]
      rw [hext]
      -- Reindex by `p ↦ s - 1 - p` (which bijects `Icc (-2) (s + 1)` to itself!)
      have hpair : ∑ p ∈ Finset.Icc (-2 : ℤ) (s + 1), f s p * (g s p - g s (p + 1)) =
          ∑ p ∈ Finset.Icc (-2 : ℤ) (s + 1), f s (p + 1) * (g s (p + 1) - g s p) := by
        refine Finset.sum_bij (fun p _ => s - 1 - p) ?_ ?_ ?_ ?_
        · intro p hp; rcases Finset.mem_Icc.mp hp with ⟨h1, h2⟩
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro p1 _ p2 _ hEq; omega
        · intro q hq; rcases Finset.mem_Icc.mp hq with ⟨h1, h2⟩
          exact ⟨s - 1 - q, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
        · intro p _
          have h1 : s - 1 - p = s - (p + 1) := by ring
          have h2 : s - 1 - p + 1 = s - p := by ring
          rw [h2, h1, hf_sym, hg_sym, hg_sym]
      have hdouble : 2 * ∑ p ∈ Finset.Icc (-2 : ℤ) (s + 1), f s p * (g s p - g s (p + 1)) =
          ∑ p ∈ Finset.Icc (-2 : ℤ) (s + 1), (f s (p + 1) - f s p) * (g s (p + 1) - g s p) := by
        have hadd : (∑ p ∈ Finset.Icc (-2 : ℤ) (s + 1), f s p * (g s p - g s (p + 1))) +
            (∑ p ∈ Finset.Icc (-2 : ℤ) (s + 1), f s (p + 1) * (g s (p + 1) - g s p)) =
            ∑ p ∈ Finset.Icc (-2 : ℤ) (s + 1), (f s (p + 1) - f s p) * (g s (p + 1) - g s p) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => by ring
        linarith
      have hterm_nn : ∀ p ∈ Finset.Icc (-2 : ℤ) (s + 1),
          0 ≤ (f s (p + 1) - f s p) * (g s (p + 1) - g s p) := by
        intro p _
        rcases lt_trichotomy (2 * p + 1) s with hlt | heq | hgt
        · -- `p < s - p` so `f s (p+1) ≥ f s p` and `g s (p+1) ≥ g s p`
          have hf1 : f s p ≤ f s (p + 1) := by
            dsimp only [f]; rw [show s - (p + 1) = (s - p) - 1 by ring]
            exact zExt_logConcave_step ha (by omega)
          have hg1 : g s p ≤ g s (p + 1) := by
            dsimp only [g]
            have hstep := zExt_logConcave_step hb (p := K - s + p) (q := K - p) (by omega)
            rw [show K - s + p + 1 = K - s + (p + 1) by ring,
              show K - p - 1 = K - (p + 1) by ring] at hstep
            linarith
          exact mul_nonneg (sub_nonneg.mpr hf1) (sub_nonneg.mpr hg1)
        · -- `s = 2 * p + 1`, so `p + 1 = s - p`, hence `f s (p+1) = f s p`
          have hf0 : f s (p + 1) = f s p := by
            rw [show p + 1 = s - p by omega, hf_sym]
          rw [hf0, sub_self, zero_mul]
        · -- `s < 2 * p + 1`, i.e., `s - p - 1 < p`, so both diffs are `≤ 0`
          have hf1 : f s (p + 1) ≤ f s p := by
            dsimp only [f, A]
            have hstep := zExt_logConcave_step ha (p := s - p - 1) (q := p + 1) (by omega)
            rw [show s - p - 1 + 1 = s - p by ring, show p + 1 - 1 = p by ring] at hstep
            rw [show s - (p + 1) = s - p - 1 by ring]
            linarith
          have hg1 : g s (p + 1) ≤ g s p := by
            dsimp only [g]
            have hstep := zExt_logConcave_step hb (p := K - (p + 1)) (q := K - s + (p + 1)) (by omega)
            rw [show K - (p + 1) + 1 = K - p by ring,
              show K - s + (p + 1) - 1 = K - s + p by ring] at hstep
            linarith
          exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hf1) (sub_nonpos.mpr hg1)
      have hsum_nn : 0 ≤ ∑ p ∈ Finset.Icc (-2 : ℤ) (s + 1),
          (f s (p + 1) - f s p) * (g s (p + 1) - g s p) := Finset.sum_nonneg hterm_nn
      linarith
    have htotal : 0 ≤ seqConv a b k ^ 2 - seqConv a b (k - 1) * seqConv a b (k + 1) := by
      rw [hdiff_eq]; exact Finset.sum_nonneg hs_nonneg
    linarith

private lemma logConcave_seqPow {d : ℕ} {a : ℕ → ℝ} (ha : IsLogConcaveSeq d a)
    (m : ℕ) (hm : 1 ≤ m) : IsLogConcaveSeq (d * m) (seqPow a m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have heq : seqPow a 1 = a := by
        funext k; simp only [seqPow, seqConv]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro i _ hi0; simp [hi0]
        · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos k))).elim
      simpa [heq] using ha
    | succ m' =>
      have hprev := ih (by omega)
      have hmul : d * (m' + 2) = d * (m' + 1) + d := by ring
      rw [hmul]
      exact logConcave_conv hprev ha

/-- Mode lemma: for a log-concave sequence on `{0, ..., N}` and `1 ≤ k < N`,
    setting `lam = c k / c (k + 1) > 0` makes `k` a maximizer of `j ↦ c j * lam ^ j`. -/
private lemma logConcave_mode {N : ℕ} {c : ℕ → ℝ} (hc : IsLogConcaveSeq N c)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) :
    let lam := c k / c (k + 1)
    0 < lam ∧ ∀ j ≤ N, c j * lam ^ j ≤ c k * lam ^ k := by
  intro lam
  have hck_pos : 0 < c k := hc.1 k (by omega)
  have hck1_pos : 0 < c (k + 1) := hc.1 (k + 1) (by omega)
  have hlam_pos : 0 < lam := div_pos hck_pos hck1_pos
  refine ⟨hlam_pos, fun j hjN => ?_⟩
  -- For `j < k`, `c j * lam^j ≤ c (j+1) * lam^(j+1)` because `c j * c (k+1) ≤ c (j+1) * c k`!
  have hup : ∀ i : ℕ, i < k → c i * lam ^ i ≤ c (i + 1) * lam ^ (i + 1) := by
    intro i hi
    have hstep : c i * c (k + 1) ≤ c (i + 1) * c k := logConcave_ratio_step hc (by omega)
    rw [pow_succ]
    have hlam_nn : 0 ≤ lam ^ i := pow_nonneg (le_of_lt hlam_pos) i
    suffices c i ≤ c (i + 1) * lam by nlinarith
    dsimp only [lam]
    rw [mul_div_assoc', le_div_iff₀ hck1_pos]
    exact hstep
  -- For `k ≤ i < N`, `c (i+1) * lam^(i+1) ≤ c i * lam^i` because `c k * c (i+1) ≤ c (k+1) * c i`!
  have hdown : ∀ i : ℕ, k ≤ i → i < N → c (i + 1) * lam ^ (i + 1) ≤ c i * lam ^ i := by
    intro i hik hiN
    have hstep : c k * c (i + 1) ≤ c (k + 1) * c i := by
      by_cases heq : i = k
      · subst heq; linarith
      · have := logConcave_ratio_step hc (i := k) (j := i + 1) (by omega)
        simpa [Nat.add_sub_cancel] using this
    rw [pow_succ]
    have hlam_nn : 0 ≤ lam ^ i := pow_nonneg (le_of_lt hlam_pos) i
    suffices c (i + 1) * lam ≤ c i by nlinarith
    dsimp only [lam]
    rw [mul_div_assoc', div_le_iff₀ hck1_pos]
    linarith
  rcases le_total j k with hjk | hkj
  · suffices hwalk : ∀ d : ℕ, j + d ≤ k → c j * lam ^ j ≤ c (j + d) * lam ^ (j + d) by
      have := hwalk (k - j) (by omega)
      rwa [show j + (k - j) = k by omega] at this
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      exact le_trans (ih (by omega)) (hup (j + d) (by omega))
  · suffices hwalk : ∀ d : ℕ, k + d ≤ N → c (k + d) * lam ^ (k + d) ≤ c k * lam ^ k by
      have := hwalk (j - k) (by omega)
      rwa [show k + (j - k) = j by omega] at this
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      exact le_trans (hdown (k + d) (by omega) (by omega)) (ih (by omega))

/-- Polynomial evaluation, mean, and variance of a finite sequence `c` supported on `{0, ..., N}`. -/
def polySeq (N : ℕ) (c : ℕ → ℝ) (lam : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), c j * lam ^ j

noncomputable def meanSeq (N : ℕ) (c : ℕ → ℝ) (lam : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (N + 1), (j : ℝ) * c j * lam ^ j) / polySeq N c lam

noncomputable def varSeq (N : ℕ) (c : ℕ → ℝ) (lam : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (N + 1), ((j : ℝ) - meanSeq N c lam) ^ 2 * c j * lam ^ j) / polySeq N c lam

private lemma conv_weighted_sum {N M : ℕ} {a b : ℕ → ℝ}
    (ha0 : ∀ k > N, a k = 0) (hb0 : ∀ k > M, b k = 0) (lam : ℝ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (N + M + 1), seqConv a b k * lam ^ k * f k =
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (M + 1),
        (a i * lam ^ i) * (b j * lam ^ j) * f (i + j) := by
  unfold seqConv
  have hlhs : ∑ k ∈ Finset.range (N + M + 1), (∑ i ∈ Finset.range (k + 1), a i * b (k - i)) * lam ^ k * f k =
      ∑ k ∈ Finset.range (N + M + 1), ∑ i ∈ Finset.range (k + 1), a i * b (k - i) * lam ^ k * f k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
  rw [hlhs, Finset.sum_sigma', ← Finset.sum_product']
  -- Filter the sigma finset to `i ≤ N ∧ k - i ≤ M` (all other terms are 0!)
  let S := (Finset.range (N + M + 1)).sigma (fun k => Finset.range (k + 1))
  have htrim : ∑ p ∈ S, a p.2 * b (p.1 - p.2) * lam ^ p.1 * f p.1 =
      ∑ p ∈ S.filter (fun p => p.2 ≤ N ∧ p.1 - p.2 ≤ M), a p.2 * b (p.1 - p.2) * lam ^ p.1 * f p.1 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro ⟨k, i⟩ hp hnot
    have hnot' : ¬ (i ≤ N ∧ k - i ≤ M) := fun h => hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
    by_cases hiN : i ≤ N
    · have hkM : M < k - i := by omega
      rw [hb0 (k - i) hkM, mul_zero, zero_mul, zero_mul]
    · rw [ha0 i (by omega), zero_mul, zero_mul, zero_mul]
  rw [htrim]
  symm
  refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro ⟨i, j⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hi, hj⟩
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
      Finset.mem_range.mpr (by dsimp; omega)⟩, by dsimp; omega, by dsimp; omega⟩
  · intro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ hEq
    have h1 : i1 + j1 = i2 + j2 := congrArg Sigma.fst hEq
    have h2 : i1 = i2 := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
    exact Prod.ext h2 (by omega)
  · intro ⟨k, i⟩ hki
    have h1 := Finset.mem_filter.mp hki
    have h2 := Finset.mem_sigma.mp h1.1
    have hk := Finset.mem_range.mp h2.1
    have hi := Finset.mem_range.mp h2.2
    have h1a : i ≤ N := h1.2.1
    have h1b : k - i ≤ M := h1.2.2
    dsimp only at hk hi h1a h1b
    refine ⟨(i, k - i), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩, Sigma.ext (by dsimp; omega) (by simp)⟩
  · intro ⟨i, j⟩ _
    simp only [Nat.add_sub_cancel_left, pow_add]; ring

private lemma polySeq_conv {N M : ℕ} {a b : ℕ → ℝ}
    (ha0 : ∀ k > N, a k = 0) (hb0 : ∀ k > M, b k = 0) (lam : ℝ) :
    polySeq (N + M) (seqConv a b) lam = polySeq N a lam * polySeq M b lam := by
  have h := conv_weighted_sum ha0 hb0 lam (fun _ => 1)
  unfold polySeq
  rw [Finset.sum_mul_sum]
  simpa using h

private lemma meanSeq_conv {N M : ℕ} {a b : ℕ → ℝ}
    (ha0 : ∀ k > N, a k = 0) (hb0 : ∀ k > M, b k = 0) {lam : ℝ}
    (hPa : 0 < polySeq N a lam) (hPb : 0 < polySeq M b lam) :
    meanSeq (N + M) (seqConv a b) lam = meanSeq N a lam + meanSeq M b lam := by
  have hPab : polySeq (N + M) (seqConv a b) lam = polySeq N a lam * polySeq M b lam :=
    polySeq_conv ha0 hb0 lam
  have hsum := conv_weighted_sum ha0 hb0 lam (fun k => (k : ℝ))
  have hnum : ∑ k ∈ Finset.range (N + M + 1), (k : ℝ) * seqConv a b k * lam ^ k =
      (∑ i ∈ Finset.range (N + 1), (i : ℝ) * a i * lam ^ i) * polySeq M b lam +
      polySeq N a lam * (∑ j ∈ Finset.range (M + 1), (j : ℝ) * b j * lam ^ j) := by
    have hl : ∑ k ∈ Finset.range (N + M + 1), (k : ℝ) * seqConv a b k * lam ^ k =
        ∑ k ∈ Finset.range (N + M + 1), seqConv a b k * lam ^ k * (k : ℝ) :=
      Finset.sum_congr rfl fun k _ => by ring
    rw [hl, hsum]
    have hsplit : ∀ i ∈ Finset.range (N + 1),
        ∑ j ∈ Finset.range (M + 1), (a i * lam ^ i) * (b j * lam ^ j) * ((i + j : ℕ) : ℝ) =
        ((i : ℝ) * a i * lam ^ i) * polySeq M b lam +
          (a i * lam ^ i) * ∑ j ∈ Finset.range (M + 1), (j : ℝ) * b j * lam ^ j := by
      intro i _
      unfold polySeq
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by push_cast; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    rfl
  unfold meanSeq
  rw [hnum, hPab]
  have ha_ne : polySeq N a lam ≠ 0 := ne_of_gt hPa
  have hb_ne : polySeq M b lam ≠ 0 := ne_of_gt hPb
  field_simp [ha_ne, hb_ne]

private lemma varSeq_conv {N M : ℕ} {a b : ℕ → ℝ}
    (ha0 : ∀ k > N, a k = 0) (hb0 : ∀ k > M, b k = 0) {lam : ℝ}
    (hPa : 0 < polySeq N a lam) (hPb : 0 < polySeq M b lam) :
    varSeq (N + M) (seqConv a b) lam = varSeq N a lam + varSeq M b lam := by
  have hPab : polySeq (N + M) (seqConv a b) lam = polySeq N a lam * polySeq M b lam :=
    polySeq_conv ha0 hb0 lam
  have hMab : meanSeq (N + M) (seqConv a b) lam = meanSeq N a lam + meanSeq M b lam :=
    meanSeq_conv ha0 hb0 hPa hPb
  set muA := meanSeq N a lam
  set muB := meanSeq M b lam
  have hzeroA : ∑ i ∈ Finset.range (N + 1), ((i : ℝ) - muA) * a i * lam ^ i = 0 := by
    have hrew : ∀ i ∈ Finset.range (N + 1), ((i : ℝ) - muA) * a i * lam ^ i =
        (i : ℝ) * a i * lam ^ i - muA * (a i * lam ^ i) := fun i _ => by ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (∑ i ∈ Finset.range (N + 1), (i : ℝ) * a i * lam ^ i) - muA * polySeq N a lam = 0
    have hmu : muA * polySeq N a lam = ∑ i ∈ Finset.range (N + 1), (i : ℝ) * a i * lam ^ i :=
      div_mul_cancel₀ _ (ne_of_gt hPa)
    linarith
  have hzeroB : ∑ j ∈ Finset.range (M + 1), ((j : ℝ) - muB) * b j * lam ^ j = 0 := by
    have hrew : ∀ j ∈ Finset.range (M + 1), ((j : ℝ) - muB) * b j * lam ^ j =
        (j : ℝ) * b j * lam ^ j - muB * (b j * lam ^ j) := fun j _ => by ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (∑ j ∈ Finset.range (M + 1), (j : ℝ) * b j * lam ^ j) - muB * polySeq M b lam = 0
    have hmu : muB * polySeq M b lam = ∑ j ∈ Finset.range (M + 1), (j : ℝ) * b j * lam ^ j :=
      div_mul_cancel₀ _ (ne_of_gt hPb)
    linarith
  have hsum := conv_weighted_sum ha0 hb0 lam (fun k => ((k : ℝ) - (muA + muB)) ^ 2)
  have hnum : ∑ k ∈ Finset.range (N + M + 1), ((k : ℝ) - (muA + muB)) ^ 2 * seqConv a b k * lam ^ k =
      (∑ i ∈ Finset.range (N + 1), ((i : ℝ) - muA) ^ 2 * a i * lam ^ i) * polySeq M b lam +
      polySeq N a lam * (∑ j ∈ Finset.range (M + 1), ((j : ℝ) - muB) ^ 2 * b j * lam ^ j) := by
    have hl : ∑ k ∈ Finset.range (N + M + 1), ((k : ℝ) - (muA + muB)) ^ 2 * seqConv a b k * lam ^ k =
        ∑ k ∈ Finset.range (N + M + 1), seqConv a b k * lam ^ k * ((k : ℝ) - (muA + muB)) ^ 2 :=
      Finset.sum_congr rfl fun k _ => by ring
    rw [hl, hsum]
    have hsplit : ∀ i ∈ Finset.range (N + 1),
        ∑ j ∈ Finset.range (M + 1), (a i * lam ^ i) * (b j * lam ^ j) * (((i + j : ℕ) : ℝ) - (muA + muB)) ^ 2 =
        (((i : ℝ) - muA) ^ 2 * a i * lam ^ i) * polySeq M b lam +
          2 * (((i : ℝ) - muA) * a i * lam ^ i) * (∑ j ∈ Finset.range (M + 1), ((j : ℝ) - muB) * b j * lam ^ j) +
          (a i * lam ^ i) * ∑ j ∈ Finset.range (M + 1), ((j : ℝ) - muB) ^ 2 * b j * lam ^ j := by
      intro i _
      unfold polySeq
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by push_cast; ring
    rw [Finset.sum_congr rfl hsplit]
    simp only [hzeroB, mul_zero, add_zero]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    rfl
  unfold varSeq
  rw [hMab, hnum, hPab]
  have ha_ne : polySeq N a lam ≠ 0 := ne_of_gt hPa
  have hb_ne : polySeq M b lam ≠ 0 := ne_of_gt hPb
  field_simp [ha_ne, hb_ne]
  dsimp only [muA, muB]; ring

private lemma polySeq_seqPow {d : ℕ} {a : ℕ → ℝ} (ha0 : ∀ k > d, a k = 0)
    (m : ℕ) (lam : ℝ) :
    polySeq (d * m) (seqPow a m) lam = (polySeq d a lam) ^ m := by
  induction m with
  | zero => simp [polySeq, seqPow]
  | succ m ih =>
    have hsupp : ∀ k > d * m, seqPow a m k = 0 := by
      clear ih
      induction m with
      | zero => intro k hk; simp [seqPow, show k ≠ 0 by omega]
      | succ m ih2 =>
        intro k hk
        simp only [seqPow, seqConv]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        by_cases h1 : i ≤ d * m
        · have hmul : d * (m + 1) = d * m + d := Nat.mul_add_one d m
          rw [ha0 (k - i) (by omega), mul_zero]
        · rw [ih2 i (by omega), zero_mul]
    rw [show d * (m + 1) = d * m + d by ring]
    change polySeq (d * m + d) (seqConv (seqPow a m) a) lam = _
    rw [polySeq_conv hsupp ha0 lam, ih, pow_succ]

private lemma varSeq_seqPow {d : ℕ} {a : ℕ → ℝ} (ha0 : ∀ k > d, a k = 0)
    (m : ℕ) (hm : 1 ≤ m) {lam : ℝ} (hPa : 0 < polySeq d a lam) :
    varSeq (d * m) (seqPow a m) lam = (m : ℝ) * varSeq d a lam := by
  have hsupp : ∀ m' k, k > d * m' → seqPow a m' k = 0 := by
    intro m'
    induction m' with
    | zero => intro k hk; simp [seqPow, show k ≠ 0 by omega]
    | succ m' ih =>
      intro k hk
      simp only [seqPow, seqConv]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases h1 : i ≤ d * m'
      · have hmul : d * (m' + 1) = d * m' + d := Nat.mul_add_one d m'
        rw [ha0 (k - i) (by omega), mul_zero]
      · rw [ih i (by omega), zero_mul]
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have heq : seqPow a 1 = a := by
        funext k; simp only [seqPow, seqConv]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro i _ hi0; simp [hi0]
        · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos k))).elim
      simp [heq]
    | succ m' =>
      have hPm : 0 < polySeq (d * (m' + 1)) (seqPow a (m' + 1)) lam := by
        rw [polySeq_seqPow ha0]; exact pow_pos hPa _
      rw [show d * (m' + 2) = d * (m' + 1) + d by ring]
      change varSeq (d * (m' + 1) + d) (seqConv (seqPow a (m' + 1)) a) lam = _
      rw [varSeq_conv (hsupp (m' + 1)) ha0 hPm hPa, ih (by omega)]
      push_cast; ring

/-- Universal discrete variance lower bound:
    if a probability distribution `p` on `{0, ..., N}` has `max p ≤ M` and `Var(p) ≤ n / 8`
    for some real `n ≥ 2`, then `1 / (2 * √n) < M`. -/
private lemma discrete_var_max_prob {N : ℕ} {p : ℕ → ℝ} {mu M n : ℝ}
    (hn : 2 ≤ n)
    (hp_nn : ∀ j ≤ N, 0 ≤ p j)
    (hp_sum : ∑ j ∈ Finset.range (N + 1), p j = 1)
    (hp_le : ∀ j ≤ N, p j ≤ M)
    (hvar : ∑ j ∈ Finset.range (N + 1), ((j : ℝ) - mu) ^ 2 * p j ≤ n / 8) :
    1 / (2 * Real.sqrt n) < M := by
  by_contra hnot
  have hMle : M ≤ 1 / (2 * Real.sqrt n) := not_lt.mp hnot
  set t := 2 * Real.sqrt n
  have hsq2 : (1 : ℝ) < Real.sqrt n := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have ht_gt2 : 2 < t := by
    have : 1 < Real.sqrt n := hsq2
    linarith
  have ht_pos : 0 < t := by linarith
  have ht2 : t ^ 2 = 4 * n := by
    dsimp only [t]; rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
  let L : ℕ := Nat.floor t
  have hL_ge2 : 2 ≤ L := Nat.le_floor (by push_cast; linarith)
  have hL_le : (L : ℝ) ≤ t := Nat.floor_le (le_of_lt ht_pos)
  have ht_lt_L1 : t < (L : ℝ) + 1 := Nat.lt_floor_add_one t
  -- Step 1: For every `k ≥ 1`, at most `k` integers `j ∈ range (N + 1)` satisfy `|j - mu| < k / 2`.
  have hcard_ball : ∀ k : ℕ, 1 ≤ k →
      ((Finset.range (N + 1)).filter (fun (j : ℕ) => |(j : ℝ) - mu| < (k : ℝ) / 2)).card ≤ k := by
    intro k hk
    set S := (Finset.range (N + 1)).filter (fun (j : ℕ) => |(j : ℝ) - mu| < (k : ℝ) / 2)
    by_cases hne : S.Nonempty
    · let a := S.min' hne
      let b := S.max' hne
      have ha : a ∈ S := Finset.min'_mem S hne
      have hb : b ∈ S := Finset.max'_mem S hne
      have hab : a ≤ b := Finset.min'_le S b hb
      have ha_dist : |(a : ℝ) - mu| < (k : ℝ) / 2 := (Finset.mem_filter.mp ha).2
      have hb_dist : |(b : ℝ) - mu| < (k : ℝ) / 2 := (Finset.mem_filter.mp hb).2
      have hba_lt : (b : ℝ) - (a : ℝ) < (k : ℝ) := by
        have h1 := abs_lt.mp ha_dist
        have h2 := abs_lt.mp hb_dist
        linarith
      have hba_nat : b - a < k := by
        have hcast : ((b - a : ℕ) : ℝ) < (k : ℝ) := by rw [Nat.cast_sub hab]; exact hba_lt
        exact_mod_cast hcast
      have hsub : S ⊆ Finset.Icc a b := fun j hj =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le S j hj, Finset.le_max' S j hj⟩
      calc S.card ≤ (Finset.Icc a b).card := Finset.card_le_card hsub
        _ = b + 1 - a := Nat.card_Icc a b
        _ ≤ k := by omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  -- Step 2: Therefore `Pr[|j - mu| ≥ k / 2] ≥ 1 - k * M` for all `1 ≤ k ≤ L`.
  have htail : ∀ k : ℕ, 1 ≤ k →
      1 - (k : ℝ) * M ≤ ∑ j ∈ (Finset.range (N + 1)).filter (fun (j : ℕ) => (k : ℝ) / 2 ≤ |(j : ℝ) - mu|), p j := by
    intro k hk
    set B := (Finset.range (N + 1)).filter (fun (j : ℕ) => |(j : ℝ) - mu| < (k : ℝ) / 2)
    set T := (Finset.range (N + 1)).filter (fun (j : ℕ) => (k : ℝ) / 2 ≤ |(j : ℝ) - mu|)
    have hsplit : (∑ j ∈ B, p j) + (∑ j ∈ T, p j) = 1 := by
      rw [← Finset.sum_union, ← hp_sum]
      · congr 1; ext j; simp only [B, T, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases lt_or_ge |(j : ℝ) - mu| ((k : ℝ) / 2) with hlt | hge
          · exact Or.inl ⟨h, hlt⟩
          · exact Or.inr ⟨h, hge⟩
      · rw [Finset.disjoint_left]; intro j h1 h2
        have hlt := (Finset.mem_filter.mp h1).2
        have hge := (Finset.mem_filter.mp h2).2
        linarith
    have hB_le : ∑ j ∈ B, p j ≤ (k : ℝ) * M := by
      have hMnn : 0 ≤ M := by
        have h0le : (0 : ℕ) ≤ N := Nat.zero_le N
        exact le_trans (hp_nn 0 h0le) (hp_le 0 h0le)
      calc ∑ j ∈ B, p j ≤ ∑ _j ∈ B, M :=
            Finset.sum_le_sum fun j hj => hp_le j (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))
        _ = (B.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (k : ℝ) * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_ball k hk) hMnn
    linarith
  -- Step 3: Layer-cake inequality `∑_{k=1}^L ((2k - 1)/4) * 1_{x ≥ k/2} ≤ x^2` for all `x ≥ 0`.
  have hlayer : ∀ x : ℝ, 0 ≤ x →
      ∑ k ∈ Finset.Icc 1 L, (if (k : ℝ) / 2 ≤ x then ((2 * (k : ℝ) - 1) / 4) else 0) ≤ x ^ 2 := by
    intro x hx
    let m : ℕ := min L (Nat.floor (2 * x))
    have hm_le : (m : ℝ) ≤ 2 * x := by
      calc (m : ℝ) ≤ (Nat.floor (2 * x) : ℝ) := by exact_mod_cast Nat.min_le_right L _
        _ ≤ 2 * x := Nat.floor_le (by linarith)
    have hsum_le : ∑ k ∈ Finset.Icc 1 L, (if (k : ℝ) / 2 ≤ x then ((2 * (k : ℝ) - 1) / 4) else 0) ≤
        ∑ k ∈ Finset.Icc 1 m, ((2 * (k : ℝ) - 1) / 4) := by
      have h1 : ∑ k ∈ Finset.Icc 1 L, (if (k : ℝ) / 2 ≤ x then ((2 * (k : ℝ) - 1) / 4) else 0) =
          ∑ k ∈ (Finset.Icc 1 L).filter (fun (k : ℕ) => (k : ℝ) / 2 ≤ x), ((2 * (k : ℝ) - 1) / 4) := by
        rw [Finset.sum_filter]
      rw [h1]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro k hk
        have hkf := Finset.mem_filter.mp hk
        have hkI := Finset.mem_Icc.mp hkf.1
        have hk_le_fl : k ≤ Nat.floor (2 * x) := Nat.le_floor (by linarith [hkf.2])
        exact Finset.mem_Icc.mpr ⟨hkI.1, le_min hkI.2 hk_le_fl⟩
      · intro k hk _
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        linarith
    have hodd_sum : ∀ r : ℕ, ∑ k ∈ Finset.Icc 1 r, ((2 * (k : ℝ) - 1) / 4) = (r : ℝ) ^ 2 / 4 := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih]
        push_cast; ring
    rw [hodd_sum m] at hsum_le
    nlinarith
  -- Step 4: Lower bound `Var` by `L^2 / 4 - M * L(L+1)(4L - 1) / 24`.
  have hvar_lb : ∑ k ∈ Finset.Icc 1 L, ((2 * (k : ℝ) - 1) / 4) * (1 - (k : ℝ) * M) ≤
      ∑ j ∈ Finset.range (N + 1), ((j : ℝ) - mu) ^ 2 * p j := by
    have h1 : ∑ k ∈ Finset.Icc 1 L, ((2 * (k : ℝ) - 1) / 4) * (1 - (k : ℝ) * M) ≤
        ∑ k ∈ Finset.Icc 1 L, ((2 * (k : ℝ) - 1) / 4) *
          ∑ j ∈ (Finset.range (N + 1)).filter (fun (j : ℕ) => (k : ℝ) / 2 ≤ |(j : ℝ) - mu|), p j := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hcoeff : 0 ≤ (2 * (k : ℝ) - 1) / 4 := by
        have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        linarith
      exact mul_le_mul_of_nonneg_left (htail k hk1) hcoeff
    have h2 : ∑ k ∈ Finset.Icc 1 L, ((2 * (k : ℝ) - 1) / 4) *
          ∑ j ∈ (Finset.range (N + 1)).filter (fun (j : ℕ) => (k : ℝ) / 2 ≤ |(j : ℝ) - mu|), p j =
        ∑ j ∈ Finset.range (N + 1),
          (∑ k ∈ Finset.Icc 1 L, (if (k : ℝ) / 2 ≤ |(j : ℝ) - mu| then ((2 * (k : ℝ) - 1) / 4) else 0)) * p j := by
      have hl : ∀ k ∈ Finset.Icc 1 L,
          ((2 * (k : ℝ) - 1) / 4) * ∑ j ∈ (Finset.range (N + 1)).filter (fun (j : ℕ) => (k : ℝ) / 2 ≤ |(j : ℝ) - mu|), p j =
          ∑ j ∈ Finset.range (N + 1), (if (k : ℝ) / 2 ≤ |(j : ℝ) - mu| then ((2 * (k : ℝ) - 1) / 4) else 0) * p j := by
        intro k _
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl hl, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
    have h3 : ∑ j ∈ Finset.range (N + 1),
          (∑ k ∈ Finset.Icc 1 L, (if (k : ℝ) / 2 ≤ |(j : ℝ) - mu| then ((2 * (k : ℝ) - 1) / 4) else 0)) * p j ≤
        ∑ j ∈ Finset.range (N + 1), ((j : ℝ) - mu) ^ 2 * p j := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hpj := hp_nn j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      have hl := hlayer |(j : ℝ) - mu| (abs_nonneg _)
      rw [sq_abs] at hl
      exact mul_le_mul_of_nonneg_right hl hpj
    linarith
  -- Step 5: Closed form of `∑_{k=1}^L ((2k - 1)/4) * (1 - k * M)`!
  have hclosed : ∀ r : ℕ,
      ∑ k ∈ Finset.Icc 1 r, ((2 * (k : ℝ) - 1) / 4) * (1 - (k : ℝ) * M) =
        (r : ℝ) ^ 2 / 4 - M * ((r : ℝ) * ((r : ℝ) + 1) * (4 * (r : ℝ) - 1) / 24) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      push_cast; ring
  rw [hclosed L] at hvar_lb
  -- Step 6: Substitute `M ≤ 1 / t`, `n / 8 = t^2 / 32`, `t = L + theta` with `0 ≤ theta < 1` (and `theta > 0` if `L = 2`)!
  have hcoeff_nn : 0 ≤ (L : ℝ) * ((L : ℝ) + 1) * (4 * (L : ℝ) - 1) / 24 := by
    have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge2
    nlinarith
  have hMsub : (L : ℝ) ^ 2 / 4 - (1 / t) * ((L : ℝ) * ((L : ℝ) + 1) * (4 * (L : ℝ) - 1) / 24) ≤ n / 8 := by
    have := mul_le_mul_of_nonneg_right hMle hcoeff_nn
    linarith
  -- Multiply by `24 * t > 0` and substitute `n = t^2 / 4`:
  have hmul : (24 * t) * ((L : ℝ) ^ 2 / 4 - (1 / t) * ((L : ℝ) * ((L : ℝ) + 1) * (4 * (L : ℝ) - 1) / 24)) ≤
      (24 * t) * (n / 8) := mul_le_mul_of_nonneg_left hMsub (by positivity)
  have hlhs_simp : (24 * t) * ((L : ℝ) ^ 2 / 4 - (1 / t) * ((L : ℝ) * ((L : ℝ) + 1) * (4 * (L : ℝ) - 1) / 24)) =
      6 * (L : ℝ) ^ 2 * t - (L : ℝ) * ((L : ℝ) + 1) * (4 * (L : ℝ) - 1) := by
    field_simp [ne_of_gt ht_pos]; ring
  have hrhs_simp : (24 * t) * (n / 8) = 3 / 4 * t ^ 3 := by
    have hn_eq : n = t ^ 2 / 4 := by linarith
    rw [hn_eq]; ring
  rw [hlhs_simp, hrhs_simp] at hmul
  set theta : ℝ := t - (L : ℝ)
  have htheta0 : 0 ≤ theta := by linarith
  have htheta1 : theta < 1 := by linarith
  have ht_eq : t = (L : ℝ) + theta := by ring
  rw [ht_eq] at hmul
  -- Check `4 * (LHS - RHS) > 0` for `L = 2` (with `theta > 0`) and `L ≥ 3` (all `0 ≤ theta < 1`)!
  by_cases hL2eq : L = 2
  · rw [hL2eq] at hmul ht_eq
    have htheta_pos : 0 < theta := by norm_num at ht_eq; linarith
    have hpoly : 4 * (6 * (2 : ℝ) ^ 2 * (2 + theta) - 2 * (2 + 1) * (4 * 2 - 1) - 3 / 4 * (2 + theta) ^ 3) =
        3 * theta * (20 - 6 * theta - theta ^ 2) := by ring
    have h20 : 0 < 20 - 6 * theta - theta ^ 2 := by nlinarith only [htheta0, htheta1]
    have hpos : 0 < 3 * theta * (20 - 6 * theta - theta ^ 2) := mul_pos (by linarith) h20
    norm_num at hmul hpoly
    linarith only [hmul, hpoly, hpos]
  · have hL3 : (3 : ℝ) ≤ (L : ℝ) := by
      have : 3 ≤ L := by omega
      exact_mod_cast this
    have hpoly : 4 * (6 * (L : ℝ) ^ 2 * ((L : ℝ) + theta) - (L : ℝ) * ((L : ℝ) + 1) * (4 * (L : ℝ) - 1) -
        3 / 4 * ((L : ℝ) + theta) ^ 3) =
        5 * (L : ℝ) ^ 3 + (15 * theta - 12) * (L : ℝ) ^ 2 + (4 - 9 * theta ^ 2) * (L : ℝ) - 3 * theta ^ 3 := by
      ring
    have h1 : 0 ≤ 15 * theta * (L : ℝ) ^ 2 := by positivity
    have ht2_le : theta ^ 2 ≤ 1 := by nlinarith only [htheta0, htheta1]
    have ht3_le : theta ^ 3 ≤ 1 := by nlinarith only [htheta0, htheta1, ht2_le]
    have h2 : 9 * theta ^ 2 * (L : ℝ) ≤ 9 * (L : ℝ) := by nlinarith only [ht2_le, hL3]
    have h3 : 3 * theta ^ 3 ≤ 3 := by linarith only [ht3_le]
    have h4 : 0 < 5 * (L : ℝ) ^ 3 - 12 * (L : ℝ) ^ 2 - 5 * (L : ℝ) - 3 := by
      have hfac : 5 * (L : ℝ) ^ 3 - 12 * (L : ℝ) ^ 2 - 5 * (L : ℝ) - 3 =
          ((L : ℝ) - 3) * (5 * (L : ℝ) ^ 2 + 3 * (L : ℝ) + 4) + 9 := by ring
      have hqpos : 0 < 5 * (L : ℝ) ^ 2 + 3 * (L : ℝ) + 4 := by nlinarith only [hL3]
      nlinarith only [hfac, hL3, hqpos]
    linarith only [hmul, hpoly, h1, h2, h3, h4]

/-! ### Part B2: Single-Copy K_{d,d} Variance Bounds (Independent Sets + Matchings via Sturm Interlacing) -/

/-- Exact variance formula for independent sets on `K_{d,d}`: `Var_{K_{d,d}}(|I|) ≤ d / 4`. -/
def indepKddSeq (d : ℕ) (j : ℕ) : ℝ :=
  if j = 0 then 1 else if j ≤ d then 2 * (d.choose j : ℝ) else 0

private lemma indepKddSeq_logConcave (d : ℕ) (hd : 1 ≤ d) :
    IsLogConcaveSeq d (indepKddSeq d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    unfold indepKddSeq
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp only [hk0, hk, ↓reduceIte]
      have hc : 0 < d.choose k := Nat.choose_pos hk
      positivity
  · intro k hk
    unfold indepKddSeq
    have h1 : k ≠ 0 := by omega
    have h2 : ¬ k ≤ d := by omega
    simp [h1, h2]
  · intro k hk1 hkd
    unfold indepKddSeq
    have hk0 : k ≠ 0 := by omega
    have hkle : k ≤ d := by omega
    have hk1ne : k + 1 ≠ 0 := by omega
    have hk1le : k + 1 ≤ d := by omega
    by_cases hk1eq : k = 1
    · subst hk1eq
      simp only [Nat.sub_self, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, hkle,
        show (2 : ℕ) ≠ 0 by omega, hk1le, Nat.choose_one_right, one_mul]
      have hch2 : 2 * (d.choose 2 : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
        have hnat := Nat.choose_two_right d
        have h2 : 2 * d.choose 2 = d * (d - 1) := by
          rw [hnat]
          have hd2 : 2 ∣ d * (d - 1) := Nat.even_mul_pred_self d |>.two_dvd
          exact Nat.mul_div_cancel' hd2
        have hr : (2 * d.choose 2 : ℕ) = (d * (d - 1) : ℕ) := h2
        have hcast : ((2 * d.choose 2 : ℕ) : ℝ) = ((d * (d - 1) : ℕ) : ℝ) := by exact_mod_cast hr
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at hcast
        simpa using hcast
      rw [hch2]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hsq : (2 * (d : ℝ)) ^ 2 = 4 * (d : ℝ) ^ 2 := by ring
      nlinarith
    · have hkm1ne : k - 1 ≠ 0 := by omega
      have hkm1le : k - 1 ≤ d := by omega
      simp only [hkm1ne, hkm1le, hk0, hkle, hk1ne, hk1le, ↓reduceIte]
      -- `C(d, k-1) * C(d, k+1) ≤ C(d, k)^2` from `k * C(d, k) = (d - k + 1) * C(d, k-1)` and (k+1) * C(d, k+1) = (d - k) * C(d, k)`!
      have hrec1 : (k : ℝ) * (d.choose k : ℝ) = ((d - k + 1 : ℕ) : ℝ) * (d.choose (k - 1) : ℝ) := by
        have hnat : d.choose k * k = d.choose (k - 1) * (d - (k - 1)) := by
          have := Nat.choose_succ_right_eq d (k - 1)
          rw [show k - 1 + 1 = k by omega] at this
          linarith
        have hsub : d - (k - 1) = d - k + 1 := by omega
        rw [hsub] at hnat
        have hcast : ((d.choose k * k : ℕ) : ℝ) = ((d.choose (k - 1) * (d - k + 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hcast ⊢; linarith
      have hrec2 : ((k + 1 : ℕ) : ℝ) * (d.choose (k + 1) : ℝ) = ((d - k : ℕ) : ℝ) * (d.choose k : ℝ) := by
        have hnat := Nat.choose_succ_right_eq d k
        have hcast : ((d.choose (k + 1) * (k + 1) : ℕ) : ℝ) = ((d.choose k * (d - k) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hcast ⊢; linarith
      have hpos1 : (0 : ℝ) < ((d - k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by positivity
      have hprod : ((d - k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ((d.choose (k - 1) : ℝ) * (d.choose (k + 1) : ℝ)) =
          (k : ℝ) * ((d - k : ℕ) : ℝ) * (d.choose k : ℝ) ^ 2 := by
        calc ((d - k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ((d.choose (k - 1) : ℝ) * (d.choose (k + 1) : ℝ))
            = (((d - k + 1 : ℕ) : ℝ) * (d.choose (k - 1) : ℝ)) * (((k + 1 : ℕ) : ℝ) * (d.choose (k + 1) : ℝ)) := by ring
          _ = ((k : ℝ) * (d.choose k : ℝ)) * (((d - k : ℕ) : ℝ) * (d.choose k : ℝ)) := by rw [← hrec1, hrec2]
          _ = (k : ℝ) * ((d - k : ℕ) : ℝ) * (d.choose k : ℝ) ^ 2 := by ring
      have hcmp : (k : ℝ) * ((d - k : ℕ) : ℝ) ≤ ((d - k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
        have h1 : ((d - k + 1 : ℕ) : ℝ) = ((d - k : ℕ) : ℝ) + 1 := by push_cast; ring
        have h2 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [h1, h2]
        have hdk : (0 : ℝ) ≤ ((d - k : ℕ) : ℝ) := by positivity
        have hk' : (0 : ℝ) ≤ (k : ℝ) := by positivity
        nlinarith
      have hch_le : (d.choose (k - 1) : ℝ) * (d.choose (k + 1) : ℝ) ≤ (d.choose k : ℝ) ^ 2 := by
        have hsq : 0 ≤ (d.choose k : ℝ) ^ 2 := sq_nonneg _
        have hmul := mul_le_mul_of_nonneg_right hcmp hsq
        rw [← hprod] at hmul
        exact le_of_mul_le_mul_left hmul hpos1
      nlinarith

private lemma indepKddSeq_poly (d : ℕ) (lam : ℝ) :
    polySeq d (indepKddSeq d) lam = 2 * (1 + lam) ^ d - 1 := by
  unfold polySeq indepKddSeq
  have hbinom : ∑ j ∈ Finset.range (d + 1), (d.choose j : ℝ) * lam ^ j = (1 + lam) ^ d := by
    rw [show (1 + lam) ^ d = (lam + 1) ^ d by ring, add_pow]
    refine Finset.sum_congr rfl fun j _ => by rw [one_pow, mul_one, mul_comm]
  have hrew : ∑ j ∈ Finset.range (d + 1), (if j = 0 then (1 : ℝ) else if j ≤ d then 2 * (d.choose j : ℝ) else 0) * lam ^ j =
      2 * (∑ j ∈ Finset.range (d + 1), (d.choose j : ℝ) * lam ^ j) - 1 := by
    rw [Finset.mul_sum]
    have h0 : 0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.succ_pos d)
    rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h0]
    have hrest : ∑ j ∈ (Finset.range (d + 1)).erase 0,
          (if j = 0 then (1 : ℝ) else if j ≤ d then 2 * (d.choose j : ℝ) else 0) * lam ^ j =
        ∑ j ∈ (Finset.range (d + 1)).erase 0, 2 * ((d.choose j : ℝ) * lam ^ j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j ≠ 0 := (Finset.mem_erase.mp hj).1
      have hle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hj).2)
      simp [hne, hle, mul_assoc]
    rw [hrest]; simp; ring
  rw [hrew, hbinom]

private lemma indepKddSeq_var_le (d : ℕ) (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam) :
    varSeq d (indepKddSeq d) lam ≤ (d : ℝ) / 4 := by
  have hP : polySeq d (indepKddSeq d) lam = 2 * (1 + lam) ^ d - 1 := indepKddSeq_poly d lam
  have hP_pos : 0 < 2 * (1 + lam) ^ d - 1 := by
    have : (1 : ℝ) < (1 + lam) ^ d := one_lt_pow₀ (by linarith) (by omega)
    linarith
  -- Compute `∑ j * C(d, j) * lam^j = d * lam * (1 + lam)^(d - 1)` and `∑ j*(j-1)*C(d,j)*lam^j = d*(d-1)*lam^2*(1+lam)^(d-2)`
  have hsum1 : ∑ j ∈ Finset.range (d + 1), (j : ℝ) * (d.choose j : ℝ) * lam ^ j =
      (d : ℝ) * lam * (1 + lam) ^ (d - 1) := by
    have h0 : 0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.succ_pos d)
    rw [← Finset.add_sum_erase _ _ h0]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    have hbij : ∑ j ∈ (Finset.range (d + 1)).erase 0, (j : ℝ) * (d.choose j : ℝ) * lam ^ j =
        ∑ r ∈ Finset.range d, (d : ℝ) * lam * (((d - 1).choose r : ℝ) * lam ^ r) := by
      refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj
        have h1 := (Finset.mem_erase.mp hj).1
        have h2 := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
        exact Finset.mem_range.mpr (by omega)
      · intro j1 hj1 j2 hj2 hEq
        have h1 := (Finset.mem_erase.mp hj1).1
        have h2 := (Finset.mem_erase.mp hj2).1
        omega
      · intro r hr
        have hr' := Finset.mem_range.mp hr
        exact ⟨r + 1, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩, by omega⟩
      · intro j hj
        have h1 := (Finset.mem_erase.mp hj).1
        have h2 : j = (j - 1) + 1 := by omega
        have hch : j * d.choose j = d * (d - 1).choose (j - 1) := by
          have hd' : d = (d - 1) + 1 := by omega
          have hj' : j = (j - 1) + 1 := by omega
          conv_lhs => rw [hd', hj']
          rw [mul_comm, ← Nat.add_one_mul_choose_eq, ← hd']
        have hcast : ((j * d.choose j : ℕ) : ℝ) = ((d * (d - 1).choose (j - 1) : ℕ) : ℝ) := by exact_mod_cast hch
        push_cast at hcast
        conv_lhs => rw [h2, pow_succ]
        rw [← h2]
        linear_combination lam ^ (j - 1) * lam * hcast
    rw [hbij, ← Finset.mul_sum]
    have hbin : ∑ r ∈ Finset.range d, ((d - 1).choose r : ℝ) * lam ^ r = (1 + lam) ^ (d - 1) := by
      rw [show (1 + lam) ^ (d - 1) = (lam + 1) ^ (d - 1) by ring, add_pow, show d - 1 + 1 = d by omega]
      refine Finset.sum_congr rfl fun r _ => by rw [one_pow, mul_one, mul_comm]
    rw [hbin]
  have hsum2 : ∑ j ∈ Finset.range (d + 1), (j : ℝ) * ((j : ℝ) - 1) * (d.choose j : ℝ) * lam ^ j =
      if d = 1 then 0 else (d : ℝ) * ((d : ℝ) - 1) * lam ^ 2 * (1 + lam) ^ (d - 2) := by
    by_cases hd1 : d = 1
    · subst hd1
      simp only [↓reduceIte, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    · simp only [hd1, ↓reduceIte]
      have hd2 : 2 ≤ d := by omega
      have h0 : 0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
      have h1 : 1 ∈ (Finset.range (d + 1)).erase 0 := Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1]
      simp only [Nat.cast_zero, zero_mul, Nat.cast_one, sub_self, mul_zero, zero_add]
      have hbij : ∑ j ∈ ((Finset.range (d + 1)).erase 0).erase 1,
            (j : ℝ) * ((j : ℝ) - 1) * (d.choose j : ℝ) * lam ^ j =
          ∑ r ∈ Finset.range (d - 1), (d : ℝ) * ((d : ℝ) - 1) * lam ^ 2 * (((d - 2).choose r : ℝ) * lam ^ r) := by
        refine Finset.sum_bij (fun j _ => j - 2) ?_ ?_ ?_ ?_
        · intro j hj
          have hne1 := (Finset.mem_erase.mp hj).1
          have hne0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          have hlt := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2
          exact Finset.mem_range.mpr (by omega)
        · intro j1 hj1 j2 hj2 hEq
          have ha1 := (Finset.mem_erase.mp hj1).1
          have hb1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj1).2).1
          have ha2 := (Finset.mem_erase.mp hj2).1
          have hb2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj2).2).1
          omega
        · intro r hr
          have hr' := Finset.mem_range.mp hr
          exact ⟨r + 2, Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩⟩, by omega⟩
        · intro j hj
          have hne1 := (Finset.mem_erase.mp hj).1
          have hne0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          have hjge2 : 2 ≤ j := by omega
          have hch1 : j * d.choose j = d * (d - 1).choose (j - 1) := by
            have hd' : d = (d - 1) + 1 := by omega
            have hj' : j = (j - 1) + 1 := by omega
            conv_lhs => rw [hd', hj']
            rw [mul_comm, ← Nat.add_one_mul_choose_eq, ← hd']
          have hch2 : (j - 1) * (d - 1).choose (j - 1) = (d - 1) * (d - 2).choose (j - 2) := by
            have hd' : d - 1 = (d - 2) + 1 := by omega
            have hj' : j - 1 = (j - 2) + 1 := by omega
            conv_lhs => rw [hd', hj']
            rw [mul_comm, ← Nat.add_one_mul_choose_eq, ← hd']
          have hch : j * (j - 1) * d.choose j = d * (d - 1) * (d - 2).choose (j - 2) := by
            calc j * (j - 1) * d.choose j = (j - 1) * (j * d.choose j) := by ring
              _ = (j - 1) * (d * (d - 1).choose (j - 1)) := by rw [hch1]
              _ = d * ((j - 1) * (d - 1).choose (j - 1)) := by ring
              _ = d * ((d - 1) * (d - 2).choose (j - 2)) := by rw [hch2]
              _ = d * (d - 1) * (d - 2).choose (j - 2) := by ring
          have hcast : ((j * (j - 1) * d.choose j : ℕ) : ℝ) = ((d * (d - 1) * (d - 2).choose (j - 2) : ℕ) : ℝ) := by
            exact_mod_cast hch
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
            Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_sub (by omega : 1 ≤ d)] at hcast
          simp only [Nat.cast_one] at hcast
          have hjpow : lam ^ j = lam ^ 2 * lam ^ (j - 2) := by
            rw [← pow_add, show 2 + (j - 2) = j by omega]
          rw [hjpow]
          linear_combination lam ^ 2 * lam ^ (j - 2) * hcast
      rw [hbij, ← Finset.mul_sum]
      have hbin : ∑ r ∈ Finset.range (d - 1), ((d - 2).choose r : ℝ) * lam ^ r = (1 + lam) ^ (d - 2) := by
        rw [show (1 + lam) ^ (d - 2) = (lam + 1) ^ (d - 2) by ring, add_pow, show d - 2 + 1 = d - 1 by omega]
        refine Finset.sum_congr rfl fun r _ => by rw [one_pow, mul_one, mul_comm]
      rw [hbin]
  -- Translate to `meanSeq` and `varSeq` in terms of `p = lam / (1 + lam)` and `q = 1 - p = 1 / (1 + lam)`!
  set p := lam / (1 + lam)
  set q := 1 / (1 + lam)
  have hp0 : 0 < p := div_pos hlam (by linarith)
  have hq0 : 0 < q := div_pos one_pos (by linarith)
  have hpq : p + q = 1 := by dsimp only [p, q]; field_simp [show (1 + lam : ℝ) ≠ 0 by linarith]; ring
  have h1l_pos : 0 < 1 + lam := by linarith
  have hD_pos : 0 < 2 - q ^ d := by
    have hqlt : q < 1 := by dsimp only [q]; rw [div_lt_one h1l_pos]; linarith
    have hqd : q ^ d < 1 := pow_lt_one₀ (le_of_lt hq0) hqlt (by omega)
    linarith
  have hE1 : meanSeq d (indepKddSeq d) lam = 2 * (d : ℝ) * p / (2 - q ^ d) := by
    unfold meanSeq
    rw [hP]
    have hnum : ∑ j ∈ Finset.range (d + 1), (j : ℝ) * indepKddSeq d j * lam ^ j =
        2 * (d : ℝ) * lam * (1 + lam) ^ (d - 1) := by
      have hrew : ∑ j ∈ Finset.range (d + 1), (j : ℝ) * indepKddSeq d j * lam ^ j =
          2 * ∑ j ∈ Finset.range (d + 1), (j : ℝ) * (d.choose j : ℝ) * lam ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        unfold indepKddSeq
        by_cases hj0 : j = 0
        · subst hj0; simp
        · simp only [hj0, hjle, ↓reduceIte]; ring
      rw [hrew, hsum1]; ring
    rw [hnum]
    have h1l_pow : (1 + lam) ^ d = (1 + lam) * (1 + lam) ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
    have hqpow : q ^ d = 1 / (1 + lam) ^ d := by dsimp only [q]; rw [one_div, inv_pow, one_div]
    rw [hqpow]
    dsimp only [p]
    have hne1 : (1 + lam) ^ d ≠ 0 := ne_of_gt (pow_pos h1l_pos d)
    have hne2 : (1 + lam) ≠ 0 := ne_of_gt h1l_pos
    have hne3 : 2 * (1 + lam) ^ d - 1 ≠ 0 := ne_of_gt hP_pos
    have hne4 : 2 - 1 / (1 + lam) ^ d ≠ 0 := by rw [← hqpow]; exact ne_of_gt hD_pos
    field_simp [hne1, hne2, hne3, hne4]
    rw [h1l_pow]
  have hvar_form : varSeq d (indepKddSeq d) lam =
      2 * (d : ℝ) * p * (2 * q - ((d : ℝ) * p + q) * q ^ d) / (2 - q ^ d) ^ 2 := by
    -- Compute `varSeq = E[j(j-1)] + E[j] - E[j]^2`
    have hvar_exp : varSeq d (indepKddSeq d) lam =
        (∑ j ∈ Finset.range (d + 1), (j : ℝ) * ((j : ℝ) - 1) * indepKddSeq d j * lam ^ j) /
          polySeq d (indepKddSeq d) lam +
        meanSeq d (indepKddSeq d) lam - (meanSeq d (indepKddSeq d) lam) ^ 2 := by
      unfold varSeq
      set mu := meanSeq d (indepKddSeq d) lam
      have hrew : ∀ j ∈ Finset.range (d + 1),
          ((j : ℝ) - mu) ^ 2 * indepKddSeq d j * lam ^ j =
          ((j : ℝ) * ((j : ℝ) - 1) * indepKddSeq d j * lam ^ j) +
          (1 - 2 * mu) * ((j : ℝ) * indepKddSeq d j * lam ^ j) +
          mu ^ 2 * (indepKddSeq d j * lam ^ j) := fun j _ => by ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, add_div, add_div, mul_div_assoc, mul_div_assoc]
      change _ + (1 - 2 * mu) * mu + mu ^ 2 * (polySeq d (indepKddSeq d) lam / polySeq d (indepKddSeq d) lam) = _
      rw [div_self (by rw [hP]; exact ne_of_gt hP_pos)]
      ring
    rw [hvar_exp, hE1, hP]
    have hnum2 : (∑ j ∈ Finset.range (d + 1), (j : ℝ) * ((j : ℝ) - 1) * indepKddSeq d j * lam ^ j) /
        (2 * (1 + lam) ^ d - 1) = 2 * (d : ℝ) * ((d : ℝ) - 1) * p ^ 2 / (2 - q ^ d) := by
      have hrew : ∑ j ∈ Finset.range (d + 1), (j : ℝ) * ((j : ℝ) - 1) * indepKddSeq d j * lam ^ j =
          2 * ∑ j ∈ Finset.range (d + 1), (j : ℝ) * ((j : ℝ) - 1) * (d.choose j : ℝ) * lam ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        unfold indepKddSeq
        by_cases hj0 : j = 0
        · subst hj0; simp
        · simp only [hj0, hjle, ↓reduceIte]; ring
      rw [hrew, hsum2]
      by_cases hd1 : d = 1
      · subst hd1; simp
      · simp only [hd1, ↓reduceIte]
        have h1l_pow : (1 + lam) ^ d = (1 + lam) ^ 2 * (1 + lam) ^ (d - 2) := by
          rw [← pow_add, show 2 + (d - 2) = d by omega]
        have hqpow : q ^ d = 1 / (1 + lam) ^ d := by dsimp only [q]; rw [one_div, inv_pow, one_div]
        rw [hqpow]; dsimp only [p]
        have hne1 : (1 + lam) ^ d ≠ 0 := ne_of_gt (pow_pos h1l_pos d)
        have hne2 : (1 + lam) ≠ 0 := ne_of_gt h1l_pos
        have hne3 : 2 * (1 + lam) ^ d - 1 ≠ 0 := ne_of_gt hP_pos
        have hne4 : 2 - 1 / (1 + lam) ^ d ≠ 0 := by rw [← hqpow]; exact ne_of_gt hD_pos
        field_simp [hne1, hne2, hne3, hne4]
        rw [h1l_pow]; ring
    rw [hnum2]
    have hDne : 2 - q ^ d ≠ 0 := ne_of_gt hD_pos
    have hq_sub : q = 1 - p := by linarith
    field_simp [hDne]
    rw [hq_sub]; ring
  -- Now prove `2 * d * p * (2 * q - (d * p + q) * q^d) / (2 - q^d)^2 ≤ d / 4`!
  rw [hvar_form, div_le_div_iff₀ (sq_pos_of_pos hD_pos) (by norm_num : (0 : ℝ) < 4)]
  suffices hF : 0 ≤ 4 * (1 - 2 * p) ^ 2 + q ^ (2 * d) + q ^ d * (8 * (d : ℝ) * p ^ 2 + 8 * p * q - 4) by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have halg : (d : ℝ) * (2 - q ^ d) ^ 2 - 2 * (d : ℝ) * p * (2 * q - ((d : ℝ) * p + q) * q ^ d) * 4 =
        (d : ℝ) * (4 * (1 - 2 * p) ^ 2 + q ^ (2 * d) + q ^ d * (8 * (d : ℝ) * p ^ 2 + 8 * p * q - 4)) := by
      have hq2 : q ^ (2 * d) = (q ^ d) ^ 2 := by rw [mul_comm, pow_mul]
      rw [hq2]
      linear_combination -16 * (d : ℝ) * p * hpq
    nlinarith
  -- Case split `d = 1`, `d = 2`, `d ≥ 3`!
  by_cases hd1 : d = 1
  · subst hd1
    have hq_eq : q = 1 - p := by linarith
    rw [hq_eq]
    have : 4 * (1 - 2 * p) ^ 2 + (1 - p) ^ (2 * 1) + (1 - p) ^ 1 * (8 * (1 : ℝ) * p ^ 2 + 8 * p * (1 - p) - 4) =
        (3 * p - 1) ^ 2 := by ring
    push_cast; linarith [sq_nonneg (3 * p - 1)]
  · by_cases hd2 : d = 2
    · subst hd2
      have hq_eq : q = 1 - p := by linarith
      rw [hq_eq]
      have : 4 * (1 - 2 * p) ^ 2 + (1 - p) ^ (2 * 2) + (1 - p) ^ 2 * (8 * (2 : ℝ) * p ^ 2 + 8 * p * (1 - p) - 4) =
          (1 - 2 * p + 3 * p ^ 2) ^ 2 := by ring
      push_cast; linarith [sq_nonneg (1 - 2 * p + 3 * p ^ 2)]
    · have hd3 : 3 ≤ d := by omega
      have hd3r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
      by_cases hsign : 0 ≤ 8 * (d : ℝ) * p ^ 2 + 8 * p * q - 4
      · have h1 : 0 ≤ 4 * (1 - 2 * p) ^ 2 := by positivity
        have h2 : 0 ≤ q ^ (2 * d) := pow_nonneg (le_of_lt hq0) _
        have h3 : 0 ≤ q ^ d * (8 * (d : ℝ) * p ^ 2 + 8 * p * q - 4) := mul_nonneg (pow_nonneg (le_of_lt hq0) _) hsign
        linarith
      · -- Use (1 - p)^d * (1 + d * p) ≤ 1`, i.e., `q^d ≤ 1 / (1 + d * p)`!
        have hbern : q ^ d * (1 + (d : ℝ) * p) ≤ 1 := by
          have hp1 : p < 1 := by linarith
          have hq_eq : q = 1 - p := by linarith
          rw [hq_eq]
          clear hsign hd hd3 hd3r hd2 hd1 hvar_form hE1 hD_pos hP hP_pos hsum1 hsum2 hlam hq0 h1l_pos hpq hq_eq
          induction d with
          | zero => simp
          | succ k ih =>
            have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
            have hstep : (1 - p) * (1 + ((k + 1 : ℕ) : ℝ) * p) ≤ 1 + (k : ℝ) * p := by
              push_cast
              have hsq : 0 ≤ p ^ 2 := sq_nonneg p
              have hkp : 0 ≤ (k : ℝ) * p ^ 2 := mul_nonneg hk_nn hsq
              nlinarith
            have hpow_nn : 0 ≤ (1 - p) ^ k := pow_nonneg (by linarith) k
            calc (1 - p) ^ (k + 1) * (1 + ((k + 1 : ℕ) : ℝ) * p)
                = (1 - p) ^ k * ((1 - p) * (1 + ((k + 1 : ℕ) : ℝ) * p)) := by rw [pow_succ]; ring
              _ ≤ (1 - p) ^ k * (1 + (k : ℝ) * p) := mul_le_mul_of_nonneg_left hstep hpow_nn
              _ ≤ 1 := ih
        have h1dp_pos : 0 < 1 + (d : ℝ) * p := by positivity
        have hqd_le : q ^ d ≤ 1 / (1 + (d : ℝ) * p) := by
          rw [le_div_iff₀ h1dp_pos]; exact hbern
        have hneg : 8 * (d : ℝ) * p ^ 2 + 8 * p * q - 4 ≤ 0 := le_of_lt (not_le.mp hsign)
        have hmul_ge : (1 / (1 + (d : ℝ) * p)) * (8 * (d : ℝ) * p ^ 2 + 8 * p * q - 4) ≤
            q ^ d * (8 * (d : ℝ) * p ^ 2 + 8 * p * q - 4) :=
          mul_le_mul_of_nonpos_right hqd_le hneg
        have hquad_pos : 0 ≤ 4 * (1 - 2 * p) ^ 2 + (1 / (1 + (d : ℝ) * p)) * (8 * (d : ℝ) * p ^ 2 + 8 * p * q - 4) := by
          rw [show 4 * (1 - 2 * p) ^ 2 + (1 / (1 + (d : ℝ) * p)) * (8 * (d : ℝ) * p ^ 2 + 8 * p * q - 4) =
              (4 * (1 - 2 * p) ^ 2 * (1 + (d : ℝ) * p) + (8 * (d : ℝ) * p ^ 2 + 8 * p * q - 4)) / (1 + (d : ℝ) * p) by
            field_simp [ne_of_gt h1dp_pos]]
          apply div_nonneg _ (le_of_lt h1dp_pos)
          have hq_eq : q = 1 - p := by linarith
          rw [hq_eq]
          have hident : 4 * (1 - 2 * p) ^ 2 * (1 + (d : ℝ) * p) + (8 * (d : ℝ) * p ^ 2 + 8 * p * (1 - p) - 4) =
              4 * p * (4 * (d : ℝ) * p ^ 2 - 2 * ((d : ℝ) - 1) * p + ((d : ℝ) - 2)) := by ring
          rw [hident]
          have hdisc : 0 ≤ 4 * (d : ℝ) * (4 * (d : ℝ) * p ^ 2 - 2 * ((d : ℝ) - 1) * p + ((d : ℝ) - 2)) := by
            have hsq : 4 * (d : ℝ) * (4 * (d : ℝ) * p ^ 2 - 2 * ((d : ℝ) - 1) * p + ((d : ℝ) - 2)) =
                (4 * (d : ℝ) * p - ((d : ℝ) - 1)) ^ 2 + (3 * (d : ℝ) ^ 2 - 6 * (d : ℝ) - 1) := by ring
            rw [hsq]
            have h3d : 0 ≤ 3 * (d : ℝ) ^ 2 - 6 * (d : ℝ) - 1 := by nlinarith
            nlinarith [sq_nonneg (4 * (d : ℝ) * p - ((d : ℝ) - 1))]
          have hd_pos : (0 : ℝ) < 4 * (d : ℝ) := by positivity
          have hinner : 0 ≤ 4 * (d : ℝ) * p ^ 2 - 2 * ((d : ℝ) - 1) * p + ((d : ℝ) - 2) := by nlinarith
          exact mul_nonneg (by positivity) hinner
        have hq2_nn : 0 ≤ q ^ (2 * d) := pow_nonneg (le_of_lt hq0) _
        linarith

/-- Monic Laguerre-type polynomial `Q_d(x) = x^d * M_{K_{d,d}}(-1/x)` via 3-term recurrence. -/
def lagQ : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x - 1
  | d + 2, x => (x - ((2 * d + 3 : ℕ) : ℝ)) * lagQ (d + 1) x - (((d + 1 : ℕ) : ℝ) ^ 2) * lagQ d x

noncomputable def lagPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X - 1
  | d + 2 =>
    (Polynomial.X - Polynomial.C ((2 * d + 3 : ℕ) : ℝ)) * lagPoly (d + 1) -
      Polynomial.C (((d + 1 : ℕ) : ℝ) ^ 2) * lagPoly d

private lemma lagPoly_eval (d : ℕ) (x : ℝ) : (lagPoly d).eval x = lagQ d x := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    match d with
    | 0 => simp [lagPoly, lagQ]
    | 1 => simp [lagPoly, lagQ]
    | k + 2 =>
      simp only [lagPoly, lagQ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C]
      rw [ih (k + 1) (by omega), ih k (by omega)]

private lemma lagPoly_monic_deg (d : ℕ) :
    (lagPoly d).Monic ∧ (lagPoly d).natDegree = d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    match d with
    | 0 => exact ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩
    | 1 =>
      have hX1 : Polynomial.X - (1 : Polynomial ℝ) = Polynomial.X - Polynomial.C 1 := by simp
      rw [lagPoly, hX1]
      exact ⟨Polynomial.monic_X_sub_C 1, Polynomial.natDegree_X_sub_C 1⟩
    | k + 2 =>
      obtain ⟨hm1, hd1⟩ := ih (k + 1) (by omega)
      obtain ⟨hm0, hd0⟩ := ih k (by omega)
      have hlin : (Polynomial.X - Polynomial.C ((2 * k + 3 : ℕ) : ℝ)).Monic :=
        Polynomial.monic_X_sub_C _
      have hlin_deg : (Polynomial.X - Polynomial.C ((2 * k + 3 : ℕ) : ℝ)).natDegree = 1 :=
        Polynomial.natDegree_X_sub_C _
      have hA_mon : ((Polynomial.X - Polynomial.C ((2 * k + 3 : ℕ) : ℝ)) * lagPoly (k + 1)).Monic :=
        hlin.mul hm1
      have hA_deg : ((Polynomial.X - Polynomial.C ((2 * k + 3 : ℕ) : ℝ)) * lagPoly (k + 1)).natDegree = k + 2 := by
        rw [hlin.natDegree_mul hm1, hlin_deg, hd1]; ring
      have hB_deg : (Polynomial.C (((k + 1 : ℕ) : ℝ) ^ 2) * lagPoly k).natDegree ≤ k := by
        calc (Polynomial.C (((k + 1 : ℕ) : ℝ) ^ 2) * lagPoly k).natDegree
            ≤ (Polynomial.C (((k + 1 : ℕ) : ℝ) ^ 2)).natDegree + (lagPoly k).natDegree :=
              Polynomial.natDegree_mul_le
          _ = k := by simp [hd0]
      have hlt : (Polynomial.C (((k + 1 : ℕ) : ℝ) ^ 2) * lagPoly k).degree <
          ((Polynomial.X - Polynomial.C ((2 * k + 3 : ℕ) : ℝ)) * lagPoly (k + 1)).degree := by
        rw [Polynomial.degree_eq_natDegree hA_mon.ne_zero, hA_deg]
        calc (Polynomial.C (((k + 1 : ℕ) : ℝ) ^ 2) * lagPoly k).degree
            ≤ ↑(Polynomial.C (((k + 1 : ℕ) : ℝ) ^ 2) * lagPoly k).natDegree := Polynomial.degree_le_natDegree
          _ ≤ ↑k := WithBot.coe_le_coe.mpr hB_deg
          _ < ↑(k + 2) := WithBot.coe_lt_coe.mpr (Nat.lt_add_of_pos_right (by decide : 0 < 2))
      rw [lagPoly]
      refine ⟨hA_mon.sub_of_left hlt, ?_⟩
      have hdeg_lt : (Polynomial.C (((k + 1 : ℕ) : ℝ) ^ 2) * lagPoly k).natDegree <
          ((Polynomial.X - Polynomial.C ((2 * k + 3 : ℕ) : ℝ)) * lagPoly (k + 1)).natDegree :=
        calc (Polynomial.C (((k + 1 : ℕ) : ℝ) ^ 2) * lagPoly k).natDegree
            ≤ k := hB_deg
          _ < k + 2 := by omega
          _ = ((Polynomial.X - Polynomial.C ((2 * k + 3 : ℕ) : ℝ)) * lagPoly (k + 1)).natDegree := hA_deg.symm
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg_lt, hA_deg]

private lemma lagQ_zero (d : ℕ) : lagQ d 0 = (-1 : ℝ) ^ d * (Nat.factorial d : ℝ) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    match d with
    | 0 => simp [lagQ]
    | 1 => simp [lagQ]
    | k + 2 =>
      simp only [lagQ]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      have hf2 : (Nat.factorial (k + 2) : ℝ) = ((k + 2 : ℕ) : ℝ) * (Nat.factorial (k + 1) : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hf1 : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hf2, hf1, pow_succ, pow_succ]
      push_cast; ring

private lemma lagQ_continuous (d : ℕ) : Continuous (lagQ d) := by
  have h : lagQ d = fun x => (lagPoly d).eval x := funext (fun x => (lagPoly_eval d x).symm)
  rw [h]; exact (lagPoly d).continuous

private lemma lagQ_exists_pos_gt (d : ℕ) (B : ℝ) : ∃ R : ℝ, B < R ∧ 0 < lagQ d R := by
  have hmon := (lagPoly_monic_deg d).1
  have hdeg := (lagPoly_monic_deg d).2
  by_cases hd0 : d = 0
  · subst hd0; exact ⟨B + 1, by linarith, by simp [lagQ]⟩
  · let C : ℝ := ∑ i ∈ Finset.range d, |(lagPoly d).coeff i|
    let R : ℝ := max (max B 1) (C + 1) + 1
    have hRgtB : B < R := by
      have : B ≤ max (max B 1) (C + 1) := le_trans (le_max_left B 1) (le_max_left _ _)
      linarith
    have hRgt1 : 1 ≤ R := by
      have : 1 ≤ max (max B 1) (C + 1) := le_trans (le_max_right B 1) (le_max_left _ _)
      linarith
    have hRgtC : C < R := by
      have : C + 1 ≤ max (max B 1) (C + 1) := le_max_right _ _
      linarith
    refine ⟨R, hRgtB, ?_⟩
    rw [← lagPoly_eval, Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ]
    have hlc : (lagPoly d).coeff d = 1 := by
      have h := hmon.leadingCoeff
      rw [Polynomial.leadingCoeff, hdeg] at h
      exact h
    rw [hlc, one_mul]
    have hlow : -(C * R ^ (d - 1)) ≤ ∑ i ∈ Finset.range d, (lagPoly d).coeff i * R ^ i := by
      have h1 : ∑ i ∈ Finset.range d, -(|(lagPoly d).coeff i| * R ^ (d - 1)) ≤
          ∑ i ∈ Finset.range d, (lagPoly d).coeff i * R ^ i := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hilt : i ≤ d - 1 := by have := Finset.mem_range.mp hi; omega
        have hpow : R ^ i ≤ R ^ (d - 1) := pow_le_pow_right₀ hRgt1 hilt
        have hneg : -|(lagPoly d).coeff i| ≤ (lagPoly d).coeff i := neg_abs_le _
        have h2 : |(lagPoly d).coeff i| * R ^ i ≤ |(lagPoly d).coeff i| * R ^ (d - 1) :=
          mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
        have h3 : -(|(lagPoly d).coeff i| * R ^ i) ≤ (lagPoly d).coeff i * R ^ i := by
          rw [← neg_mul]; exact mul_le_mul_of_nonneg_right hneg (pow_nonneg (by linarith) i)
        linarith
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at h1
      exact h1
    have hRd : R ^ d = R * R ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
    have hRdm1_pos : 0 < R ^ (d - 1) := pow_pos (by linarith) (d - 1)
    nlinarith

/-- If `p : Polynomial ℝ` is monic of degree `d` and vanishes on `d` strictly increasing points `r`,
    then `p = ∏ i : Fin d, (X - C (r i))`. -/
private lemma monic_eq_prod_of_roots {d : ℕ} {p : Polynomial ℝ} (hmon : p.Monic)
    (hdeg : p.natDegree = d) {r : Fin d → ℝ} (hmono : StrictMono r)
    (hroots : ∀ i : Fin d, p.eval (r i) = 0) :
    p = ∏ i : Fin d, (Polynomial.X - Polynomial.C (r i)) := by
  -- Prove by Finset induction that for any `s : Finset (Fin d)`, `∏ i ∈ s, (X - C (r i)) ∣ p`
  have hdvd : ∀ s : Finset (Fin d), (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))) ∣ p := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha]
      have ha_dvd : (Polynomial.X - Polynomial.C (r a)) ∣ p :=
        Polynomial.dvd_iff_isRoot.mpr (hroots a)
      have hcop : IsCoprime (Polynomial.X - Polynomial.C (r a))
          (∏ i ∈ t, (Polynomial.X - Polynomial.C (r i))) := by
        apply IsCoprime.prod_right
        intro i hi
        have hne : r a ≠ r i := fun h => ha (hmono.injective h ▸ hi)
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
      exact hcop.mul_dvd ha_dvd ih
  obtain ⟨q, hq⟩ := hdvd Finset.univ
  have hprod_mon : (∏ i : Fin d, (Polynomial.X - Polynomial.C (r i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (r i))
  have hprod_deg : (∏ i : Fin d, (Polynomial.X - Polynomial.C (r i))).natDegree = d := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (r i))]
    simp
  have hq_ne : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact hmon.ne_zero hq
  have hq_mon : q.Monic := by
    have hlc : (∏ i : Fin d, (Polynomial.X - Polynomial.C (r i))).leadingCoeff * q.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hq, hmon.leadingCoeff]
    rw [hprod_mon.leadingCoeff, one_mul] at hlc
    exact hlc
  have hq_deg : q.natDegree = 0 := by
    have h1 := hprod_mon.natDegree_mul hq_mon
    rw [← hq, hdeg, hprod_deg] at h1
    omega
  have hq_eq1 : q = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg]
    have : q.coeff 0 = 1 := by
      rw [← hq_deg]; exact hq_mon.leadingCoeff
    simp [this]
  rw [hq, hq_eq1, mul_one]

/-- Helper: sign-change IVT on (a, b)` for continuous `f` with `f a * f b < 0`. -/
private lemma exists_zero_Ioo_of_mul_neg {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : a < b) (hsign : f a * f b < 0) :
    ∃ c ∈ Set.Ioo a b, f c = 0 := by
  by_cases hfa : f a < 0
  · have hfb : 0 < f b := by nlinarith
    exact intermediate_value_Ioo (le_of_lt hab) hf.continuousOn ⟨hfa, hfb⟩
  · have hfa' : 0 < f a := by
      by_contra hle
      have h0 : f a = 0 := le_antisymm (not_lt.mp hle) (not_lt.mp hfa)
      rw [h0, zero_mul] at hsign; linarith
    have hfb : f b < 0 := by nlinarith
    exact intermediate_value_Ioo' (le_of_lt hab) hf.continuousOn ⟨hfb, hfa'⟩

/-- Sturm interlacing for `lagQ d`: `d` strictly increasing positive roots with alternating signs of `lagQ (d - 1)`. -/
private lemma lagQ_roots (d : ℕ) :
    ∃ r : Fin d → ℝ,
      StrictMono r ∧
      (∀ i : Fin d, 0 < r i) ∧
      (∀ x : ℝ, lagQ d x = ∏ i : Fin d, (x - r i)) ∧
      (1 ≤ d → ∀ i : Fin d, 0 < (-1 : ℝ) ^ (d - 1 - i.val) * lagQ (d - 1) (r i)) := by
  induction d with
  | zero =>
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun x => by simp [lagQ], fun hd => by omega⟩
  | succ d ih =>
    cases d with
    | zero =>
      refine ⟨fun _ => 1, fun i j hij => by fin_cases i; fin_cases j; simp at hij,
        fun _ => one_pos, fun x => by simp [lagQ], fun _ i => by fin_cases i; simp [lagQ]⟩
    | succ d' =>
      set k := d' + 1
      obtain ⟨r, hrmono, hrpos, hrprod, hrinter⟩ := ih
      have hk1 : 1 ≤ k := by omega
      -- Compute signs of `lagQ (k + 1)` at `0`, `r 0`, ..., `r (k - 1)`, and `R > r (k - 1)`!
      have hsign0 : 0 < (-1 : ℝ) ^ (k + 1) * lagQ (k + 1) 0 := by
        rw [lagQ_zero, ← mul_assoc, ← sq]
        have hsq : ((-1 : ℝ) ^ (k + 1)) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [hsq, one_mul]
        positivity
      have hsign_r : ∀ i : Fin k, 0 < (-1 : ℝ) ^ (k - i.val) * lagQ (k + 1) (r i) := by
        intro i
        have hrec : lagQ (k + 1) (r i) =
            (r i - ((2 * d' + 3 : ℕ) : ℝ)) * lagQ k (r i) - ((k : ℝ) ^ 2) * lagQ (k - 1) (r i) := by
          dsimp only [k]; rfl
        have hzero : lagQ k (r i) = 0 := by
          rw [hrprod (r i)]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
        rw [hrec, hzero, mul_zero, zero_sub]
        have hinter := hrinter hk1 i
        have hexp : k - i.val = (k - 1 - i.val) + 1 := by omega
        rw [hexp, pow_succ]
        have hkpos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
        nlinarith
      obtain ⟨R, hRgt, hRpos⟩ := lagQ_exists_pos_gt (k + 1) (r ⟨k - 1, by omega⟩)
      -- Construct each root `r' j` for `j : Fin (k + 1)` inside its open interval!
      have hroot_j : ∀ j : Fin (k + 1), ∃ c : ℝ,
          lagQ (k + 1) c = 0 ∧
          (j.val = 0 → 0 < c ∧ c < r ⟨0, by omega⟩) ∧
          (∀ hj1 : 1 ≤ j.val, ∀ hjk : j.val < k, r ⟨j.val - 1, by omega⟩ < c ∧ c < r ⟨j.val, hjk⟩) ∧
          (j.val = k → r ⟨k - 1, by omega⟩ < c ∧ c < R) := by
        intro j
        by_cases hj0 : j.val = 0
        · have hmul : lagQ (k + 1) 0 * lagQ (k + 1) (r ⟨0, by omega⟩) < 0 := by
            have h1 := hsign0
            have h2 := hsign_r ⟨0, by omega⟩
            simp only [Nat.sub_zero] at h2
            have hp := mul_pos h1 h2
            have hneg : ((-1 : ℝ) ^ (k + 1) * lagQ (k + 1) 0) * ((-1 : ℝ) ^ k * lagQ (k + 1) (r ⟨0, by omega⟩)) =
                -(lagQ (k + 1) 0 * lagQ (k + 1) (r ⟨0, by omega⟩)) := by
              rw [show ((-1 : ℝ) ^ (k + 1) * lagQ (k + 1) 0) * ((-1 : ℝ) ^ k * lagQ (k + 1) (r ⟨0, by omega⟩)) =
                ((-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ k) * (lagQ (k + 1) 0 * lagQ (k + 1) (r ⟨0, by omega⟩)) by ring]
              rw [← pow_add, show k + 1 + k = 2 * k + 1 by ring, pow_succ, mul_comm, pow_mul]
              norm_num
            linarith
          obtain ⟨c, hcI, hc0⟩ := exists_zero_Ioo_of_mul_neg (lagQ_continuous (k + 1)) (hrpos ⟨0, by omega⟩) hmul
          exact ⟨c, hc0, fun _ => hcI, fun hj1 _ => by omega, fun hjk => by omega⟩
        · by_cases hjk : j.val = k
          · have hmul : lagQ (k + 1) (r ⟨k - 1, by omega⟩) * lagQ (k + 1) R < 0 := by
              have h1 := hsign_r ⟨k - 1, by omega⟩
              have hsub : k - (k - 1) = 1 := by omega
              rw [hsub] at h1
              simp only [pow_one, neg_one_mul] at h1
              nlinarith
            obtain ⟨c, hcI, hc0⟩ := exists_zero_Ioo_of_mul_neg (lagQ_continuous (k + 1)) hRgt hmul
            exact ⟨c, hc0, fun h => by omega, fun _ h => by omega, fun _ => hcI⟩
          · have hj1 : 1 ≤ j.val := by omega
            have hjlt : j.val < k := by omega
            have hlt_r : r ⟨j.val - 1, by omega⟩ < r ⟨j.val, hjlt⟩ :=
              hrmono (Fin.mk_lt_mk.mpr (by omega))
            have hmul : lagQ (k + 1) (r ⟨j.val - 1, by omega⟩) * lagQ (k + 1) (r ⟨j.val, hjlt⟩) < 0 := by
              have h1 := hsign_r ⟨j.val - 1, by omega⟩
              have h2 := hsign_r ⟨j.val, hjlt⟩
              have hp := mul_pos h1 h2
              have hexp : k - (j.val - 1) = (k - j.val) + 1 := by omega
              rw [hexp, pow_succ] at hp
              have hsq : ((-1 : ℝ) ^ (k - j.val)) ^ 2 = 1 := by
                rw [← pow_mul, mul_comm, pow_mul]; norm_num
              have hrew : (((-1 : ℝ) ^ (k - j.val) * (-1)) * lagQ (k + 1) (r ⟨j.val - 1, by omega⟩)) *
                  ((-1 : ℝ) ^ (k - j.val) * lagQ (k + 1) (r ⟨j.val, hjlt⟩)) =
                  -((-1 : ℝ) ^ (k - j.val)) ^ 2 *
                    (lagQ (k + 1) (r ⟨j.val - 1, by omega⟩) * lagQ (k + 1) (r ⟨j.val, hjlt⟩)) := by ring
              rw [hrew, hsq] at hp
              linarith
            obtain ⟨c, hcI, hc0⟩ := exists_zero_Ioo_of_mul_neg (lagQ_continuous (k + 1)) hlt_r hmul
            exact ⟨c, hc0, fun h => by omega, fun _ _ => hcI, fun h => by omega⟩
      let r' : Fin (k + 1) → ℝ := fun j => Classical.choose (hroot_j j)
      have hr'_spec : ∀ j : Fin (k + 1), lagQ (k + 1) (r' j) = 0 ∧
          (j.val = 0 → 0 < r' j ∧ r' j < r ⟨0, by omega⟩) ∧
          (∀ hj1 : 1 ≤ j.val, ∀ hjk : j.val < k, r ⟨j.val - 1, by omega⟩ < r' j ∧ r' j < r ⟨j.val, hjk⟩) ∧
          (j.val = k → r ⟨k - 1, by omega⟩ < r' j ∧ r' j < R) := fun j => Classical.choose_spec (hroot_j j)
      have hr'_lt_r : ∀ (j : Fin (k + 1)) (i : Fin k), j.val ≤ i.val → r' j < r i := by
        intro j i hji
        by_cases hj0 : j.val = 0
        · have h1 := ((hr'_spec j).2.1 hj0).2
          by_cases hi0 : i.val = 0
          · have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this]; exact h1
          · exact lt_trans h1 (hrmono (show (⟨0, by omega⟩ : Fin k) < i from by change 0 < i.val; omega))
        · have hjlt : j.val < k := by omega
          have h1 := ((hr'_spec j).2.2.1 (by omega) hjlt).2
          by_cases hjei : j.val = i.val
          · have : i = ⟨j.val, hjlt⟩ := Fin.ext hjei.symm; rw [this]; exact h1
          · exact lt_trans h1 (hrmono (show (⟨j.val, hjlt⟩ : Fin k) < i from by change j.val < i.val; omega))
      have hr_lt_r' : ∀ (i : Fin k) (j : Fin (k + 1)), i.val < j.val → r i < r' j := by
        intro i j hij
        by_cases hjk : j.val = k
        · have h1 := ((hr'_spec j).2.2.2 hjk).1
          by_cases hik : i.val = k - 1
          · have : i = ⟨k - 1, by omega⟩ := Fin.ext hik; rw [this]; exact h1
          · exact lt_trans (hrmono (show i < ⟨k - 1, by omega⟩ from by change i.val < k - 1; omega)) h1
        · have hjlt : j.val < k := by omega
          have h1 := ((hr'_spec j).2.2.1 (by omega) hjlt).1
          by_cases hie : i.val = j.val - 1
          · have : i = ⟨j.val - 1, by omega⟩ := Fin.ext hie; rw [this]; exact h1
          · exact lt_trans (hrmono (show i < ⟨j.val - 1, by omega⟩ from by change i.val < j.val - 1; omega)) h1
      have hr'_mono : StrictMono r' := by
        intro j1 j2 hlt
        have hlt' : j1.val < j2.val := hlt
        have hj1lt : j1.val < k := by omega
        exact lt_trans (hr'_lt_r j1 ⟨j1.val, hj1lt⟩ le_rfl) (hr_lt_r' ⟨j1.val, hj1lt⟩ j2 hlt')
      have hr'_pos : ∀ j : Fin (k + 1), 0 < r' j := by
        intro j
        by_cases hj0 : j.val = 0
        · exact ((hr'_spec j).2.1 hj0).1
        · exact lt_trans (hrpos ⟨0, by omega⟩) (hr_lt_r' ⟨0, by omega⟩ j (by dsimp; omega))
      have hr'_prod : ∀ x : ℝ, lagQ (k + 1) x = ∏ j : Fin (k + 1), (x - r' j) := by
        have hpoly := monic_eq_prod_of_roots (lagPoly_monic_deg (k + 1)).1 (lagPoly_monic_deg (k + 1)).2
          hr'_mono (fun j => by rw [lagPoly_eval]; exact (hr'_spec j).1)
        intro x
        rw [← lagPoly_eval, hpoly, Polynomial.eval_prod]
        refine Finset.prod_congr rfl fun j _ => by simp
      have hr'_inter : ∀ _ : 1 ≤ k + 1, ∀ j : Fin (k + 1),
          0 < (-1 : ℝ) ^ (k + 1 - 1 - j.val) * lagQ (k + 1 - 1) (r' j) := by
        intro _ j
        rw [Nat.add_sub_cancel, hrprod (r' j)]
        -- Split `Fin k` into `L = {i | i.val < j.val}` (positive factors) and `R = {i | j.val ≤ i.val}` (negative factors, count `k - j.val`)!
        let Lp : Finset (Fin k) := Finset.univ.filter (fun i => i.val < j.val)
        let Rp : Finset (Fin k) := Finset.univ.filter (fun i => j.val ≤ i.val)
        have hdisj : Disjoint Lp Rp := by
          rw [Finset.disjoint_left]; intro i h1 h2
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        have hunion : Lp ∪ Rp = Finset.univ := by
          ext i; simp only [Lp, Rp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun _ => trivial, fun _ => lt_or_ge i.val j.val⟩
        have hRp_card : Rp.card = k - j.val := by
          have hbij : Rp.card = (Finset.Ico j.val k).card := by
            refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
            · intro i hi; exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩
            · intro i1 _ i2 _ hEq; exact Fin.ext hEq
            · intro m hm; rcases Finset.mem_Ico.mp hm with ⟨h1, h2⟩
              exact ⟨⟨m, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
          rw [hbij, Nat.card_Ico]
        rw [← hunion, Finset.prod_union hdisj]
        have hLpos : 0 < ∏ i ∈ Lp, (r' j - r i) :=
          Finset.prod_pos fun i hi => sub_pos.mpr (hr_lt_r' i j (Finset.mem_filter.mp hi).2)
        have hRpos : 0 < (-1 : ℝ) ^ (k - j.val) * ∏ i ∈ Rp, (r' j - r i) := by
          rw [← hRp_card, show (-1 : ℝ) ^ Rp.card = ∏ _i ∈ Rp, (-1 : ℝ) by rw [Finset.prod_const],
            ← Finset.prod_mul_distrib]
          refine Finset.prod_pos fun i hi => ?_
          have := hr'_lt_r j i (Finset.mem_filter.mp hi).2
          linarith
        have hrew : (-1 : ℝ) ^ (k - j.val) * ((∏ i ∈ Lp, (r' j - r i)) * ∏ i ∈ Rp, (r' j - r i)) =
            (∏ i ∈ Lp, (r' j - r i)) * ((-1 : ℝ) ^ (k - j.val) * ∏ i ∈ Rp, (r' j - r i)) := by ring
        rw [hrew]
        exact mul_pos hLpos hRpos
      exact ⟨r', hr'_mono, hr'_pos, hr'_prod, hr'_inter⟩

/-! ### Part B3: Matching single-copy variance, `disjointKdd`, Lemma 2 (`claim_9`), and Theorem 4 (`claim_4`) -/

/-- Matching count sequence of `K_{d,d}`: `C(d, j)^2 * j!` for `j ≤ d`, `0` beyond `d`. -/
def matchKddSeq (d j : ℕ) : ℝ :=
  if j ≤ d then (d.choose j : ℝ) ^ 2 * (Nat.factorial j : ℝ) else 0

private lemma matchKddSeq_poly (d : ℕ) (lam : ℝ) :
    polySeq d (matchKddSeq d) lam = matchPolyKdd d lam := by
  unfold polySeq matchKddSeq matchPolyKdd
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp [hjle]

private lemma matchKddSeq_logConcave (d : ℕ) (hd : 1 ≤ d) :
    IsLogConcaveSeq d (matchKddSeq d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    unfold matchKddSeq
    simp only [hk, ↓reduceIte]
    have hc : 0 < d.choose k := Nat.choose_pos hk
    have hf : 0 < Nat.factorial k := Nat.factorial_pos k
    positivity
  · intro k hk
    unfold matchKddSeq
    have hnot : ¬ k ≤ d := by omega
    simp [hnot]
  · intro k hk1 hkd
    unfold matchKddSeq
    have hkm1 : k - 1 ≤ d := by omega
    have hkle : k ≤ d := by omega
    have hkp1 : k + 1 ≤ d := by omega
    simp only [hkm1, hkle, hkp1, ↓reduceIte]
    -- Use `k * C(d, k) = (d - k + 1) * C(d, k - 1)` and (k + 1) * C(d, k + 1) = (d - k) * C(d, k)`
    -- plus (k + 1)! * (k - 1)! = ((k + 1) / k) * (k!)^2`!
    have hrec1 : (k : ℝ) * (d.choose k : ℝ) = ((d - k + 1 : ℕ) : ℝ) * (d.choose (k - 1) : ℝ) := by
      have hnat : d.choose k * k = d.choose (k - 1) * (d - (k - 1)) := by
        have := Nat.choose_succ_right_eq d (k - 1)
        rw [show k - 1 + 1 = k by omega] at this
        linarith
      rw [show d - (k - 1) = d - k + 1 by omega] at hnat
      have hcast : ((d.choose k * k : ℕ) : ℝ) = ((d.choose (k - 1) * (d - k + 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast ⊢; linarith
    have hrec2 : ((k + 1 : ℕ) : ℝ) * (d.choose (k + 1) : ℝ) = ((d - k : ℕ) : ℝ) * (d.choose k : ℝ) := by
      have hnat := Nat.choose_succ_right_eq d k
      have hcast : ((d.choose (k + 1) * (k + 1) : ℕ) : ℝ) = ((d.choose k * (d - k) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast ⊢; linarith
    have hfac1 : (Nat.factorial k : ℝ) = (k : ℝ) * (Nat.factorial (k - 1) : ℝ) := by
      have hnat : Nat.factorial k = k * Nat.factorial (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ]
        rw [show k - 1 + 1 = k by omega]
      exact_mod_cast hnat
    have hfac2 : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
      exact_mod_cast Nat.factorial_succ k
    have hpos : (0 : ℝ) < ((d - k + 1 : ℕ) : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) * (k : ℝ) := by positivity
    have hprod : ((d - k + 1 : ℕ) : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) * (k : ℝ) *
        (((d.choose (k - 1) : ℝ) ^ 2 * (Nat.factorial (k - 1) : ℝ)) *
          ((d.choose (k + 1) : ℝ) ^ 2 * (Nat.factorial (k + 1) : ℝ))) =
        (k : ℝ) ^ 2 * ((d - k : ℕ) : ℝ) ^ 2 *
          ((d.choose k : ℝ) ^ 2 * (Nat.factorial k : ℝ)) ^ 2 := by
      have hA : (((d - k + 1 : ℕ) : ℝ) * (d.choose (k - 1) : ℝ)) ^ 2 = ((k : ℝ) * (d.choose k : ℝ)) ^ 2 := by
        rw [← hrec1]
      have hB : (((k + 1 : ℕ) : ℝ) * (d.choose (k + 1) : ℝ)) ^ 2 = (((d - k : ℕ) : ℝ) * (d.choose k : ℝ)) ^ 2 := by
        rw [hrec2]
      have hC : (k : ℝ) * (Nat.factorial (k - 1) : ℝ) * (Nat.factorial (k + 1) : ℝ) =
          ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) ^ 2 := by
        rw [hfac2, ← hfac1]; ring
      have hkp1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      calc ((d - k + 1 : ℕ) : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) * (k : ℝ) *
            (((d.choose (k - 1) : ℝ) ^ 2 * (Nat.factorial (k - 1) : ℝ)) *
              ((d.choose (k + 1) : ℝ) ^ 2 * (Nat.factorial (k + 1) : ℝ)))
          = (((d - k + 1 : ℕ) : ℝ) * (d.choose (k - 1) : ℝ)) ^ 2 *
              (((k + 1 : ℕ) : ℝ) * (d.choose (k + 1) : ℝ)) ^ 2 *
              ((k : ℝ) * (Nat.factorial (k - 1) : ℝ) * (Nat.factorial (k + 1) : ℝ)) / ((k + 1 : ℕ) : ℝ) := by
            field_simp [hkp1_ne]
        _ = ((k : ℝ) * (d.choose k : ℝ)) ^ 2 * (((d - k : ℕ) : ℝ) * (d.choose k : ℝ)) ^ 2 *
              (((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) ^ 2) / ((k + 1 : ℕ) : ℝ) := by
            rw [hA, hB, hC]
        _ = (k : ℝ) ^ 2 * ((d - k : ℕ) : ℝ) ^ 2 *
              ((d.choose k : ℝ) ^ 2 * (Nat.factorial k : ℝ)) ^ 2 := by
            field_simp [hkp1_ne]
    have hcmp : (k : ℝ) ^ 2 * ((d - k : ℕ) : ℝ) ^ 2 ≤
        ((d - k + 1 : ℕ) : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) * (k : ℝ) := by
      have h1 : ((d - k + 1 : ℕ) : ℝ) = ((d - k : ℕ) : ℝ) + 1 := by push_cast; ring
      have h2 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [h1, h2]
      have ha : (0 : ℝ) ≤ ((d - k : ℕ) : ℝ) := by positivity
      have hb : (0 : ℝ) ≤ (k : ℝ) := by positivity
      have hstep1 : ((d - k : ℕ) : ℝ) ^ 2 ≤ (((d - k : ℕ) : ℝ) + 1) ^ 2 := by nlinarith
      have hstep2 : (k : ℝ) ^ 2 ≤ ((k : ℝ) + 1) * (k : ℝ) := by nlinarith
      have hmul := mul_le_mul hstep1 hstep2 (sq_nonneg _) (by positivity)
      linarith
    have hsq_nn : 0 ≤ ((d.choose k : ℝ) ^ 2 * (Nat.factorial k : ℝ)) ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_right hcmp hsq_nn
    rw [← hprod] at hmul
    exact le_of_mul_le_mul_left hmul hpos

private lemma matchPolyKdd_eq_lagQ (d : ℕ) {lam : ℝ} (hlam : lam ≠ 0) :
    (-lam) ^ d * lagQ d (-1 / lam) = matchPolyKdd d lam := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    match d with
    | 0 => simp [lagQ, matchPolyKdd_zero]
    | 1 =>
      simp only [lagQ, pow_one, matchPolyKdd_one]
      field_simp [hlam]; ring
    | k + 2 =>
      simp only [lagQ]
      have hih1 := ih (k + 1) (by omega)
      have hih0 := ih k (by omega)
      have hlag := matchPolyKdd_laguerre (k + 2) (by omega) lam
      unfold betaVal at hlag
      have h2d : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
      have hdm1 : k + 2 - 1 = k + 1 := by omega
      have hdm2 : k + 2 - 2 = k := by omega
      rw [h2d, hdm1, hdm2] at hlag
      have hstep : (-lam) ^ (k + 2) *
            ((-1 / lam - ((2 * k + 3 : ℕ) : ℝ)) * lagQ (k + 1) (-1 / lam) -
              ((k + 1 : ℕ) : ℝ) ^ 2 * lagQ k (-1 / lam)) =
          (1 + ((2 * k + 3 : ℕ) : ℝ) * lam) * ((-lam) ^ (k + 1) * lagQ (k + 1) (-1 / lam)) -
          ((k + 1 : ℕ) : ℝ) ^ 2 * lam ^ 2 * ((-lam) ^ k * lagQ k (-1 / lam)) := by
        rw [pow_succ (-lam) (k + 1), pow_succ (-lam) k]
        field_simp [hlam]; ring
      rw [hstep, hih1, hih0]
      push_cast at hlag ⊢
      linarith

private lemma matchPolyKdd_eq_prod (d : ℕ) :
    ∃ r : Fin d → ℝ, (∀ i : Fin d, 0 < r i) ∧
      ∀ lam : ℝ, matchPolyKdd d lam = ∏ i : Fin d, (1 + r i * lam) := by
  obtain ⟨r, _, hrpos, hrprod, _⟩ := lagQ_roots d
  refine ⟨r, hrpos, fun lam => ?_⟩
  by_cases hlam0 : lam = 0
  · subst hlam0
    unfold matchPolyKdd
    rw [Finset.sum_eq_single 0]
    · simp
    · intro m _ hm0; simp [zero_pow hm0]
    · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos d))).elim
  · rw [← matchPolyKdd_eq_lagQ d hlam0, hrprod (-1 / lam)]
    have hpow : (-lam) ^ d = ∏ _i : Fin d, (-lam) := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    field_simp [hlam0]; ring

/-- Convolution of `k` linear factors (1 + r i * lam)`. -/
def prodLinSeq : ∀ (k : ℕ), (Fin k → ℝ) → ℕ → ℝ
  | 0, _, j => if j = 0 then 1 else 0
  | k + 1, r, j =>
    seqConv (prodLinSeq k (fun i => r i.castSucc))
      (fun t => if t = 0 then 1 else if t = 1 then r (Fin.last k) else 0) j

private lemma prodLinSeq_zero_gt (k : ℕ) (r : Fin k → ℝ) :
    ∀ j > k, prodLinSeq k r j = 0 := by
  induction k with
  | zero => intro j hj; simp [prodLinSeq, show j ≠ 0 by omega]
  | succ k ih =>
    intro j hj
    simp only [prodLinSeq, seqConv]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hik : i ≤ k
    · have hgt : 2 ≤ j - i := by omega
      simp [show j - i ≠ 0 by omega, show j - i ≠ 1 by omega]
    · rw [ih (fun t => r t.castSucc) i (by omega), zero_mul]

private lemma prodLinSeq_poly (k : ℕ) (r : Fin k → ℝ) (lam : ℝ) :
    polySeq k (prodLinSeq k r) lam = ∏ i : Fin k, (1 + r i * lam) := by
  induction k with
  | zero => simp [polySeq, prodLinSeq]
  | succ k ih =>
    have h1 : ∀ j > 1, (fun t => if t = 0 then (1 : ℝ) else if t = 1 then r (Fin.last k) else 0) j = 0 := by
      intro j hj; simp [show j ≠ 0 by omega, show j ≠ 1 by omega]
    change polySeq (k + 1) (seqConv (prodLinSeq k (fun i => r i.castSucc))
      (fun t => if t = 0 then 1 else if t = 1 then r (Fin.last k) else 0)) lam = _
    rw [polySeq_conv (prodLinSeq_zero_gt k _) h1 lam, ih, Fin.prod_univ_castSucc]
    congr 1
    simp [polySeq, Finset.sum_range_succ]

private lemma prodLinSeq_var_le (k : ℕ) (r : Fin k → ℝ) (hr : ∀ i : Fin k, 0 < r i)
    {lam : ℝ} (hlam : 0 < lam) :
    varSeq k (prodLinSeq k r) lam ≤ (k : ℝ) / 4 := by
  induction k with
  | zero =>
    simp [varSeq, meanSeq, polySeq, prodLinSeq]
  | succ k ih =>
    set c := r (Fin.last k)
    have hc_pos : 0 < c := hr (Fin.last k)
    let b : ℕ → ℝ := fun t => if t = 0 then 1 else if t = 1 then c else 0
    have hb0 : ∀ j > 1, b j = 0 := fun j hj => by dsimp only [b]; simp [show j ≠ 0 by omega, show j ≠ 1 by omega]
    have hPa : 0 < polySeq k (prodLinSeq k (fun i => r i.castSucc)) lam := by
      rw [prodLinSeq_poly]
      exact Finset.prod_pos fun i _ => by have := hr i.castSucc; positivity
    have hPb_eq : polySeq 1 b lam = 1 + c * lam := by
      simp [polySeq, b, Finset.sum_range_succ]
    have hPb : 0 < polySeq 1 b lam := by rw [hPb_eq]; positivity
    have hvar_b : varSeq 1 b lam ≤ 1 / 4 := by
      have hmb : meanSeq 1 b lam = c * lam / (1 + c * lam) := by
        unfold meanSeq
        rw [hPb_eq]
        simp [b, Finset.sum_range_succ]
      unfold varSeq
      rw [hPb_eq, hmb]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
        Nat.cast_one, b, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, pow_zero, mul_one, pow_one]
      have hden_pos : 0 < 1 + c * lam := by positivity
      have hden_ne : 1 + c * lam ≠ 0 := ne_of_gt hden_pos
      rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 4)]
      have hlhs : ((0 - c * lam / (1 + c * lam)) ^ 2 * 1 + (1 - c * lam / (1 + c * lam)) ^ 2 * c * lam) * 4 =
          4 * c * lam / (1 + c * lam) := by
        field_simp [hden_ne]; ring
      have hlhs' : ((0 - c * lam / (1 + c * lam)) ^ 2 * 1 + (1 - c * lam / (1 + c * lam)) ^ 2 * c * lam) * 4 ≤
          1 * (1 + c * lam) := by
        rw [hlhs, div_le_iff₀ hden_pos]
        nlinarith [sq_nonneg (1 - c * lam)]
      simpa using hlhs'
    change varSeq (k + 1) (seqConv (prodLinSeq k (fun i => r i.castSucc)) b) lam ≤ _
    rw [varSeq_conv (prodLinSeq_zero_gt k _) hb0 hPa hPb]
    have hih := ih (fun i => r i.castSucc) (fun i => hr i.castSucc)
    push_cast; linarith

/-- Matching single-copy variance bound: `Var_{K_{d,d}}(|H|) ≤ d / 4` for all `d ≥ 1, lam > 0`. -/
private lemma matchKddSeq_var_le (d : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    varSeq d (matchKddSeq d) lam ≤ (d : ℝ) / 4 := by
  obtain ⟨r, hrpos, hrprod⟩ := matchPolyKdd_eq_prod d
  have hpoly_eq : ∀ x : ℝ, polySeq d (matchKddSeq d) x = polySeq d (prodLinSeq d r) x := fun x => by
    rw [matchKddSeq_poly, hrprod, prodLinSeq_poly]
  -- Extract equality of coefficients on `0 ≤ j ≤ d` via `Polynomial.funext`!
  have hcoeff_eq : ∀ j ≤ d, matchKddSeq d j = prodLinSeq d r j := by
    let mkPoly : (ℕ → ℝ) → Polynomial ℝ := fun f =>
      ∑ j ∈ Finset.range (d + 1), Polynomial.C (f j) * Polynomial.X ^ j
    have hmk_eval : ∀ (f : ℕ → ℝ) (x : ℝ), (mkPoly f).eval x = polySeq d f x := by
      intro f x
      dsimp only [mkPoly]; unfold polySeq
      have haux : ∀ s : Finset ℕ,
          (∑ j ∈ s, Polynomial.C (f j) * Polynomial.X ^ j).eval x = ∑ j ∈ s, f j * x ^ j := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      exact haux (Finset.range (d + 1))
    have hmk_coeff : ∀ (f : ℕ → ℝ) (j : ℕ), j ≤ d → (mkPoly f).coeff j = f j := by
      intro f j hj
      dsimp only [mkPoly]
      have haux : ∀ s : Finset ℕ,
          (∑ i ∈ s, Polynomial.C (f i) * Polynomial.X ^ i).coeff j = if j ∈ s then f j else 0 := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Polynomial.coeff_C_mul_X_pow]
          by_cases hja : j = a
          · subst hja; simp [ha]
          · simp [hja, Ne.symm hja]
      rw [haux (Finset.range (d + 1)), if_pos (Finset.mem_range.mpr (by omega))]
    have hp_eq : mkPoly (matchKddSeq d) = mkPoly (prodLinSeq d r) := by
      apply Polynomial.funext
      intro x
      rw [hmk_eval, hmk_eval]
      exact hpoly_eq x
    intro j hj
    have hc := congrArg (fun p : Polynomial ℝ => p.coeff j) hp_eq
    rw [hmk_coeff _ j hj, hmk_coeff _ j hj] at hc
    exact hc
  have hvar_eq : varSeq d (matchKddSeq d) lam = varSeq d (prodLinSeq d r) lam := by
    have hP : polySeq d (matchKddSeq d) lam = polySeq d (prodLinSeq d r) lam := hpoly_eq lam
    have hM : meanSeq d (matchKddSeq d) lam = meanSeq d (prodLinSeq d r) lam := by
      unfold meanSeq; rw [hP]; congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hcoeff_eq j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    unfold varSeq; rw [hP, hM]; congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hcoeff_eq j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  rw [hvar_eq]
  exact prodLinSeq_var_le d r hrpos hlam

/-- Generic existence of `lam > 0` achieving probability `> 1 / (2 * √(2 * d * m))`
    for any `m`-fold convolution power of a log-concave sequence with single-copy variance `≤ d / 4`. -/
private lemma exists_lam_of_logConcave_var {d m k : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {a : ℕ → ℝ} (ha : IsLogConcaveSeq d a)
    (hvar1 : ∀ lam : ℝ, 0 < lam → varSeq d a lam ≤ (d : ℝ) / 4)
    (hk1 : 1 ≤ k) (hk2 : k ≤ d * m) :
    ∃ lam : ℝ, 0 < lam ∧
      1 / (2 * Real.sqrt ((2 * d * m : ℕ) : ℝ)) <
        seqPow a m k * lam ^ k / polySeq (d * m) (seqPow a m) lam := by
  have hlc_m : IsLogConcaveSeq (d * m) (seqPow a m) := logConcave_seqPow ha m hm
  set c := seqPow a m
  set N := d * m
  have hn_ge2 : (2 : ℝ) ≤ ((2 * d * m : ℕ) : ℝ) := by
    have : 2 ≤ 2 * d * m := by nlinarith
    exact_mod_cast this
  by_cases hkeq : k = N
  · -- Top size `k = d * m`: take `lam` large enough so `c N * lam^N / P(lam) > 2/3 > 1/(2*√n)`!
    subst hkeq
    have hcN_pos : 0 < c N := hlc_m.1 N le_rfl
    set S : ℝ := ∑ j ∈ Finset.range N, c j
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ => logConcave_nonneg hlc_m j
    let lam : ℝ := max 1 (2 * S / c N + 1)
    have hlam1 : 1 ≤ lam := le_max_left _ _
    have hlam_pos : 0 < lam := by linarith
    have hlam_gt : 2 * S / c N < lam := by
      have : 2 * S / c N + 1 ≤ lam := le_max_right _ _
      linarith
    refine ⟨lam, hlam_pos, ?_⟩
    have hP_pos : 0 < polySeq N c lam := by
      unfold polySeq
      have hmem : N ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_self N)
      have hnn : ∀ j ∈ Finset.range (N + 1), 0 ≤ c j * lam ^ j := fun j _ =>
        mul_nonneg (logConcave_nonneg hlc_m j) (pow_nonneg (le_of_lt hlam_pos) j)
      calc (0 : ℝ) < c N * lam ^ N := mul_pos hcN_pos (pow_pos hlam_pos N)
        _ ≤ _ := Finset.single_le_sum hnn hmem
    have hrest_le : ∑ j ∈ Finset.range N, c j * lam ^ j ≤ S * lam ^ (N - 1) := by
      calc ∑ j ∈ Finset.range N, c j * lam ^ j
          ≤ ∑ j ∈ Finset.range N, c j * lam ^ (N - 1) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjlt : j ≤ N - 1 := by have := Finset.mem_range.mp hj; omega
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlam1 hjlt) (logConcave_nonneg hlc_m j)
        _ = S * lam ^ (N - 1) := by rw [← Finset.sum_mul]
    have hS_lt : 2 * S * lam ^ (N - 1) < c N * lam ^ N := by
      have hpow : lam ^ N = lam * lam ^ (N - 1) := by
        conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ, mul_comm]
      have h2S : 2 * S < c N * lam := by
        have := (div_lt_iff₀ hcN_pos).mp hlam_gt
        linarith
      rw [hpow]
      have hp_pos : 0 < lam ^ (N - 1) := pow_pos hlam_pos (N - 1)
      nlinarith
    have hP_lt : polySeq N c lam < (3 / 2) * (c N * lam ^ N) := by
      unfold polySeq
      rw [Finset.sum_range_succ]
      linarith
    have hratio : 2 / 3 < c N * lam ^ N / polySeq N c lam := by
      rw [lt_div_iff₀ hP_pos]; linarith
    have hsq_ge : (1 : ℝ) < Real.sqrt ((2 * d * m : ℕ) : ℝ) := by
      rw [Real.lt_sqrt (by norm_num)]; linarith
    have hinv_lt : 1 / (2 * Real.sqrt ((2 * d * m : ℕ) : ℝ)) < 2 / 3 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 3)]
      linarith
    linarith
  · -- Interior size `1 ≤ k < d * m`: pick `lam = c k / c (k + 1)` from `logConcave_mode`!
    have hklt : k < N := by omega
    obtain ⟨hlam_pos, hmode⟩ := logConcave_mode hlc_m hk1 hklt
    set lam := c k / c (k + 1)
    refine ⟨lam, hlam_pos, ?_⟩
    have hPa_pos : 0 < polySeq d a lam := by
      unfold polySeq
      have h0 : 0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.succ_pos d)
      have hnn : ∀ j ∈ Finset.range (d + 1), 0 ≤ a j * lam ^ j := fun j _ =>
        mul_nonneg (logConcave_nonneg ha j) (pow_nonneg (le_of_lt hlam_pos) j)
      calc (0 : ℝ) < a 0 * lam ^ 0 := by simpa using ha.1 0 (Nat.zero_le d)
        _ ≤ _ := Finset.single_le_sum hnn h0
    have hP_pos : 0 < polySeq N c lam := by
      dsimp only [N, c]
      rw [polySeq_seqPow ha.2.1 m lam]
      exact pow_pos hPa_pos m
    let p : ℕ → ℝ := fun j => c j * lam ^ j / polySeq N c lam
    have hp_nn : ∀ j ≤ N, 0 ≤ p j := fun j _ =>
      div_nonneg (mul_nonneg (logConcave_nonneg hlc_m j) (pow_nonneg (le_of_lt hlam_pos) j)) (le_of_lt hP_pos)
    have hp_sum : ∑ j ∈ Finset.range (N + 1), p j = 1 := by
      dsimp only [p]
      rw [← Finset.sum_div]
      exact div_self (ne_of_gt hP_pos)
    have hp_le : ∀ j ≤ N, p j ≤ p k := fun j hj =>
      div_le_div_of_nonneg_right (hmode j hj) (le_of_lt hP_pos)
    have hvar_eq : ∑ j ∈ Finset.range (N + 1), ((j : ℝ) - meanSeq N c lam) ^ 2 * p j = varSeq N c lam := by
      unfold varSeq; dsimp only [p]
      have hrew : ∑ j ∈ Finset.range (N + 1), ((j : ℝ) - meanSeq N c lam) ^ 2 * (c j * lam ^ j / polySeq N c lam) =
          ∑ j ∈ Finset.range (N + 1), (((j : ℝ) - meanSeq N c lam) ^ 2 * c j * lam ^ j) / polySeq N c lam :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [hrew, ← Finset.sum_div]
    have hvar_le : ∑ j ∈ Finset.range (N + 1), ((j : ℝ) - meanSeq N c lam) ^ 2 * p j ≤
        ((2 * d * m : ℕ) : ℝ) / 8 := by
      rw [hvar_eq]
      dsimp only [N, c]
      rw [varSeq_seqPow ha.2.1 m hm hPa_pos]
      have hv1 := hvar1 lam hlam_pos
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hv1 hm_nn
      push_cast; linarith
    exact discrete_var_max_prob hn_ge2 hp_nn hp_sum hp_le hvar_le

/-- Number of matchings of size `k` in `G`. -/
def matchCount {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  ((matchings G).filter (fun M => M.card = k)).card

/-- Disjoint union of `m` copies of `K_{d,d}`, representing `H_{d, 2*d*m}`. -/
def disjointKdd (d m : ℕ) : SimpleGraph (Fin m × (Fin d ⊕ Fin d)) where
  Adj x y := x.1 = y.1 ∧ (completeBipartiteGraph (Fin d) (Fin d)).Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => (completeBipartiteGraph (Fin d) (Fin d)).irrefl h.2⟩

instance instDecidableRelDisjointKdd (d m : ℕ) : DecidableRel (disjointKdd d m).Adj :=
  fun x y => inferInstanceAs (Decidable (x.1 = y.1 ∧ (completeBipartiteGraph (Fin d) (Fin d)).Adj x.2 y.2))

private lemma indepCount_Kdd (d j : ℕ) :
    (indepCount (completeBipartiteGraph (Fin d) (Fin d)) j : ℝ) = indepKddSeq d j := by
  unfold indepCount
  have hsum : ((((indepSets (completeBipartiteGraph (Fin d) (Fin d))).filter (fun I => I.card = j)).card : ℕ) : ℝ) =
      ∑ I ∈ indepSets (completeBipartiteGraph (Fin d) (Fin d)), if I.card = j then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum, indepSets_Kdd_decompose]
  simp only [Finset.card_map, Finset.card_empty]
  have hpow : ∑ A ∈ (Finset.univ : Finset (Fin d)).powerset, (if A.card = j then (1 : ℝ) else 0) =
      (d.choose j : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : ((Finset.univ : Finset (Fin d)).powerset.filter (fun A => A.card = j)).card =
        (Finset.powersetCard j (Finset.univ : Finset (Fin d))).card := by
      congr 1; ext A; simp [Finset.mem_powersetCard]
    rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hpow]
  unfold indepKddSeq
  by_cases hj0 : j = 0
  · subst hj0; simp
  · by_cases hjd : j ≤ d
    · simp only [hj0, hjd, ↓reduceIte, sub_zero, show (0 : ℕ) ≠ j by omega]; ring
    · have hch0 : d.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hj0, hjd, hch0, show (0 : ℕ) ≠ j by omega]

private lemma matchCount_Kdd (d j : ℕ) :
    (matchCount (completeBipartiteGraph (Fin d) (Fin d)) j : ℝ) = matchKddSeq d j := by
  unfold matchCount matchKddSeq
  rw [matchings_K_ab_card d d j]
  by_cases hjd : j ≤ d
  · simp only [hjd, ↓reduceIte]; push_cast; ring
  · have hch0 : d.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hjd, hch0]

private lemma indepCount_disjointKdd (d m k : ℕ) :
    (indepCount (disjointKdd d m) k : ℝ) = seqPow (indepKddSeq d) m k := by
  induction m generalizing k with
  | zero =>
    change (indepCount (disjointKdd d 0) k : ℝ) = if k = 0 then 1 else 0
    unfold indepCount
    have hemp : indepSets (disjointKdd d 0) = {∅} := by
      ext I; simp only [indepSets, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ => Finset.eq_empty_of_isEmpty I, fun h => by subst h; simp [IsIndep]⟩
    rw [hemp]
    by_cases hk0 : k = 0
    · subst hk0
      have hf : ({∅} : Finset (Finset (Fin 0 × (Fin d ⊕ Fin d)))).filter (fun I => I.card = 0) = {∅} := by
        ext I; simp
      rw [hf, Finset.card_singleton]; simp
    · have hf : ({∅} : Finset (Finset (Fin 0 × (Fin d ⊕ Fin d)))).filter (fun I => I.card = k) = ∅ := by
        ext I
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hc⟩
        simp at hc
        omega
      rw [hf, Finset.card_empty]; simp [hk0]
  | succ m ih =>
    change (indepCount (disjointKdd d (m + 1)) k : ℝ) =
      ∑ i ∈ Finset.range (k + 1), seqPow (indepKddSeq d) m i * indepKddSeq d (k - i)
    have hrhs : ∑ i ∈ Finset.range (k + 1), seqPow (indepKddSeq d) m i * indepKddSeq d (k - i) =
        ∑ i ∈ Finset.range (k + 1),
          (indepCount (disjointKdd d m) i : ℝ) * (indepCount (completeBipartiteGraph (Fin d) (Fin d)) (k - i) : ℝ) :=
      Finset.sum_congr rfl fun i _ => by rw [ih i, indepCount_Kdd]
    rw [hrhs]
    norm_cast
    -- Biject (indepSets (disjointKdd d (m + 1))).filter (|I| = k)` with
    -- `Σ i ∈ range (k+1), (indepSets (disjointKdd d m) | i) ×ˢ (indepSets K_{d,d} | k - i)`!
    unfold indepCount
    let embL : Fin m × (Fin d ⊕ Fin d) → Fin (m + 1) × (Fin d ⊕ Fin d) := fun p => (p.1.castSucc, p.2)
    let embR : (Fin d ⊕ Fin d) → Fin (m + 1) × (Fin d ⊕ Fin d) := fun v => (Fin.last m, v)
    have hembL_inj : Function.Injective embL := by
      intro p q h
      have h1 : p.1.castSucc = q.1.castSucc := congrArg (fun x : Fin (m + 1) × (Fin d ⊕ Fin d) => x.1) h
      have h2 : p.2 = q.2 := congrArg (fun x : Fin (m + 1) × (Fin d ⊕ Fin d) => x.2) h
      exact Prod.ext (Fin.castSucc_injective m h1) h2
    have hembR_inj : Function.Injective embR := fun u v h => congrArg Prod.snd h
    have hdisj_emb : ∀ (A : Finset (Fin m × (Fin d ⊕ Fin d))) (B : Finset (Fin d ⊕ Fin d)),
        Disjoint (A.image embL) (B.image embR) := by
      intro A B
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨p, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨v, _, hv⟩
      have h1 : p.1.castSucc = Fin.last m := (congrArg Prod.fst hv).symm
      exact Fin.castSucc_ne_last p.1 h1
    have hcard_eq : ((indepSets (disjointKdd d (m + 1))).filter (fun I => I.card = k)).card =
        ((Finset.range (k + 1)).sigma fun i =>
          ((indepSets (disjointKdd d m)).filter (fun A => A.card = i)) ×ˢ
          ((indepSets (completeBipartiteGraph (Fin d) (Fin d))).filter (fun B => B.card = k - i))).card := by
      refine Finset.card_bij (fun (p : Σ _ : ℕ, Finset (Fin m × (Fin d ⊕ Fin d)) × Finset (Fin d ⊕ Fin d)) _ =>
          p.2.1.image embL ∪ p.2.2.image embR) ?_ ?_ ?_ |>.symm
      · intro ⟨i, A, B⟩ hp
        rcases Finset.mem_sigma.mp hp with ⟨hi, hAB⟩
        have hile : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rcases Finset.mem_product.mp hAB with ⟨hA, hB⟩
        have hAI := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2
        have hAc := (Finset.mem_filter.mp hA).2
        have hBI := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2
        have hBc := (Finset.mem_filter.mp hB).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · intro x hx y hy hxy
          rcases Finset.mem_union.mp hx with hxL | hxR <;> rcases Finset.mem_union.mp hy with hyL | hyR
          · rcases Finset.mem_image.mp hxL with ⟨a, ha, rfl⟩
            rcases Finset.mem_image.mp hyL with ⟨b, hb, rfl⟩
            exact hAI a ha b hb ⟨Fin.castSucc_injective m hxy.1, hxy.2⟩
          · rcases Finset.mem_image.mp hxL with ⟨a, _, rfl⟩
            rcases Finset.mem_image.mp hyR with ⟨b, _, rfl⟩
            exact Fin.castSucc_ne_last a.1 hxy.1
          · rcases Finset.mem_image.mp hxR with ⟨a, _, rfl⟩
            rcases Finset.mem_image.mp hyL with ⟨b, _, rfl⟩
            exact Fin.castSucc_ne_last b.1 hxy.1.symm
          · rcases Finset.mem_image.mp hxR with ⟨a, ha, rfl⟩
            rcases Finset.mem_image.mp hyR with ⟨b, hb, rfl⟩
            exact hBI a ha b hb hxy.2
        · rw [Finset.card_union_of_disjoint (hdisj_emb A B), Finset.card_image_of_injective _ hembL_inj,
            Finset.card_image_of_injective _ hembR_inj, hAc, hBc]
          dsimp only; omega
      · intro ⟨i1, A1, B1⟩ hp1 ⟨i2, A2, B2⟩ hp2 hEq
        have hA1c : A1.card = i1 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hp1).2).1).2
        have hA2c : A2.card = i2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hp2).2).1).2
        have hAeq : A1 = A2 := by
          ext a
          have hmem := Finset.ext_iff.mp hEq (embL a)
          have hnot1 : embL a ∉ B1.image embR := fun hm =>
            Finset.disjoint_left.mp (hdisj_emb {a} B1) (Finset.mem_image_of_mem _ (Finset.mem_singleton_self a)) hm
          have hnot2 : embL a ∉ B2.image embR := fun hm =>
            Finset.disjoint_left.mp (hdisj_emb {a} B2) (Finset.mem_image_of_mem _ (Finset.mem_singleton_self a)) hm
          simp only [Finset.mem_union, hnot1, hnot2, or_false, Finset.mem_image] at hmem
          exact ⟨fun ha => by obtain ⟨y, hy, hyx⟩ := hmem.mp ⟨a, ha, rfl⟩; exact (hembL_inj hyx) ▸ hy,
            fun ha => by obtain ⟨y, hy, hyx⟩ := hmem.mpr ⟨a, ha, rfl⟩; exact (hembL_inj hyx) ▸ hy⟩
        have hBeq : B1 = B2 := by
          ext b
          have hmem := Finset.ext_iff.mp hEq (embR b)
          have hnot1 : embR b ∉ A1.image embL := fun hm =>
            Finset.disjoint_right.mp (hdisj_emb A1 {b}) (Finset.mem_image_of_mem _ (Finset.mem_singleton_self b)) hm
          have hnot2 : embR b ∉ A2.image embL := fun hm =>
            Finset.disjoint_right.mp (hdisj_emb A2 {b}) (Finset.mem_image_of_mem _ (Finset.mem_singleton_self b)) hm
          simp only [Finset.mem_union, hnot1, hnot2, false_or, Finset.mem_image] at hmem
          exact ⟨fun hb => by obtain ⟨y, hy, hyx⟩ := hmem.mp ⟨b, hb, rfl⟩; exact (hembR_inj hyx) ▸ hy,
            fun hb => by obtain ⟨y, hy, hyx⟩ := hmem.mpr ⟨b, hb, rfl⟩; exact (hembR_inj hyx) ▸ hy⟩
        have hieq : i1 = i2 := by rw [← hA1c, ← hA2c, hAeq]
        subst hieq; subst hAeq; subst hBeq; rfl
      · intro I hI
        have hII := (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).2
        have hIc := (Finset.mem_filter.mp hI).2
        let A : Finset (Fin m × (Fin d ⊕ Fin d)) := Finset.univ.filter (fun p => embL p ∈ I)
        let B : Finset (Fin d ⊕ Fin d) := Finset.univ.filter (fun v => embR v ∈ I)
        have hIeq : A.image embL ∪ B.image embR = I := by
          ext ⟨c, v⟩
          simp only [A, B, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨p, hp, hpe⟩ | ⟨w, hw, hwe⟩)
            · exact hpe ▸ hp
            · exact hwe ▸ hw
          · intro hcv
            by_cases hc : c = Fin.last m
            · subst hc; exact Or.inr ⟨v, hcv, rfl⟩
            · have hlt : c.val < m := by
                have := c.isLt
                have hne : c.val ≠ m := fun h => hc (Fin.ext h)
                omega
              refine Or.inl ⟨(⟨c.val, hlt⟩, v), ?_, ?_⟩
              · have he : embL (⟨c.val, hlt⟩, v) = (c, v) := Prod.ext (Fin.ext rfl) rfl
                rw [he]; exact hcv
              · exact Prod.ext (Fin.ext rfl) rfl
        have hcard_sum : A.card + B.card = k := by
          rw [← hIc, ← hIeq, Finset.card_union_of_disjoint (hdisj_emb A B),
            Finset.card_image_of_injective _ hembL_inj, Finset.card_image_of_injective _ hembR_inj]
        refine ⟨⟨A.card, A, B⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by dsimp; omega⟩⟩⟩, hIeq⟩
        · intro a ha b hb hab
          exact hII (embL a) (Finset.mem_filter.mp ha).2 (embL b) (Finset.mem_filter.mp hb).2
            ⟨congrArg Fin.castSucc hab.1, hab.2⟩
        · intro a ha b hb hab
          exact hII (embR a) (Finset.mem_filter.mp ha).2 (embR b) (Finset.mem_filter.mp hb).2 ⟨rfl, hab⟩
    rw [hcard_eq, Finset.card_sigma]
    refine Finset.sum_congr rfl fun i _ => Finset.card_product _ _

private lemma matchCount_disjointKdd (d m k : ℕ) :
    (matchCount (disjointKdd d m) k : ℝ) = seqPow (matchKddSeq d) m k := by
  induction m generalizing k with
  | zero =>
    change (matchCount (disjointKdd d 0) k : ℝ) = if k = 0 then 1 else 0
    unfold matchCount
    have hemp : matchings (disjointKdd d 0) = {∅} := by
      ext M; simp only [matchings, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      constructor
      · intro hM
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        have hadj := SimpleGraph.mem_edgeFinset.mp (hM.1 he)
        induction e using Sym2.ind with
        | _ x y => exact Fin.elim0 x.1
      · rintro rfl
        exact ⟨Finset.empty_subset _, Finset.empty_subset _, fun _ h => by simp at h⟩
    rw [hemp]
    by_cases hk0 : k = 0
    · subst hk0
      have hf : ({∅} : Finset (Finset (Sym2 (Fin 0 × (Fin d ⊕ Fin d))))).filter (fun M => M.card = 0) = {∅} := by
        ext M; simp
      rw [hf, Finset.card_singleton]; simp
    · have hf : ({∅} : Finset (Finset (Sym2 (Fin 0 × (Fin d ⊕ Fin d))))).filter (fun M => M.card = k) = ∅ := by
        ext M
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hc⟩
        simp at hc
        omega
      rw [hf, Finset.card_empty]; simp [hk0]
  | succ m ih =>
    change (matchCount (disjointKdd d (m + 1)) k : ℝ) =
      ∑ i ∈ Finset.range (k + 1), seqPow (matchKddSeq d) m i * matchKddSeq d (k - i)
    have hrhs : ∑ i ∈ Finset.range (k + 1), seqPow (matchKddSeq d) m i * matchKddSeq d (k - i) =
        ∑ i ∈ Finset.range (k + 1),
          (matchCount (disjointKdd d m) i : ℝ) * (matchCount (completeBipartiteGraph (Fin d) (Fin d)) (k - i) : ℝ) :=
      Finset.sum_congr rfl fun i _ => by rw [ih i, matchCount_Kdd]
    rw [hrhs]
    norm_cast
    unfold matchCount
    let embL : Fin m × (Fin d ⊕ Fin d) → Fin (m + 1) × (Fin d ⊕ Fin d) := fun p => (p.1.castSucc, p.2)
    let embR : (Fin d ⊕ Fin d) → Fin (m + 1) × (Fin d ⊕ Fin d) := fun v => (Fin.last m, v)
    have hembL_inj : Function.Injective embL := by
      intro p q h
      have h1 : p.1.castSucc = q.1.castSucc := congrArg (fun x : Fin (m + 1) × (Fin d ⊕ Fin d) => x.1) h
      have h2 : p.2 = q.2 := congrArg (fun x : Fin (m + 1) × (Fin d ⊕ Fin d) => x.2) h
      exact Prod.ext (Fin.castSucc_injective m h1) h2
    have hembR_inj : Function.Injective embR := fun u v h => congrArg Prod.snd h
    let eL : Sym2 (Fin m × (Fin d ⊕ Fin d)) → Sym2 (Fin (m + 1) × (Fin d ⊕ Fin d)) := Sym2.map embL
    let eR : Sym2 (Fin d ⊕ Fin d) → Sym2 (Fin (m + 1) × (Fin d ⊕ Fin d)) := Sym2.map embR
    have heL_inj : Function.Injective eL := Sym2.map.injective hembL_inj
    have heR_inj : Function.Injective eR := Sym2.map.injective hembR_inj
    have hdisj_vert : ∀ (e1 : Sym2 (Fin m × (Fin d ⊕ Fin d))) (e2 : Sym2 (Fin d ⊕ Fin d))
        (v : Fin (m + 1) × (Fin d ⊕ Fin d)), v ∈ eL e1 → v ∈ eR e2 → False := by
      intro e1 e2 v hv1 hv2
      rcases Sym2.mem_map.mp hv1 with ⟨a, _, rfl⟩
      rcases Sym2.mem_map.mp hv2 with ⟨b, _, hEq⟩
      exact Fin.castSucc_ne_last a.1 (congrArg Prod.fst hEq).symm
    have hdisj_emb : ∀ (A : Finset (Sym2 (Fin m × (Fin d ⊕ Fin d)))) (B : Finset (Sym2 (Fin d ⊕ Fin d))),
        Disjoint (A.image eL) (B.image eR) := by
      intro A B
      rw [Finset.disjoint_left]; intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨b, _, hEq⟩
      induction a using Sym2.ind with
      | _ x y => exact hdisj_vert s(x, y) b (embL x) (by simp [eL]) (hEq ▸ by simp [eL])
    have hcard_eq : ((matchings (disjointKdd d (m + 1))).filter (fun M => M.card = k)).card =
        ((Finset.range (k + 1)).sigma fun i =>
          ((matchings (disjointKdd d m)).filter (fun A => A.card = i)) ×ˢ
          ((matchings (completeBipartiteGraph (Fin d) (Fin d))).filter (fun B => B.card = k - i))).card := by
      refine Finset.card_bij (fun (p : Σ _ : ℕ, Finset (Sym2 (Fin m × (Fin d ⊕ Fin d))) × Finset (Sym2 (Fin d ⊕ Fin d))) _ =>
          p.2.1.image eL ∪ p.2.2.image eR) ?_ ?_ ?_ |>.symm
      · intro ⟨i, A, B⟩ hp
        rcases Finset.mem_sigma.mp hp with ⟨hi, hAB⟩
        have hile : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rcases Finset.mem_product.mp hAB with ⟨hA, hB⟩
        have hAM := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2
        have hAc := (Finset.mem_filter.mp hA).2
        have hBM := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2
        have hBc := (Finset.mem_filter.mp hB).2
        have hsubE : A.image eL ∪ B.image eR ⊆ (disjointKdd d (m + 1)).edgeFinset := by
          intro e he
          rcases Finset.mem_union.mp he with heL | heR
          · rcases Finset.mem_image.mp heL with ⟨a, ha, rfl⟩
            have hadj := SimpleGraph.mem_edgeFinset.mp (hAM.1 ha)
            induction a using Sym2.ind with
            | _ x y =>
              rw [SimpleGraph.mem_edgeFinset]
              exact ⟨congrArg Fin.castSucc hadj.1, hadj.2⟩
          · rcases Finset.mem_image.mp heR with ⟨b, hb, rfl⟩
            have hadj := SimpleGraph.mem_edgeFinset.mp (hBM.1 hb)
            induction b using Sym2.ind with
            | _ x y =>
              rw [SimpleGraph.mem_edgeFinset]
              exact ⟨rfl, hadj⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsubE, hsubE, ?_⟩, ?_⟩
        · intro e1 he1 e2 he2 v hv1 hv2
          rcases Finset.mem_union.mp he1 with h1L | h1R <;> rcases Finset.mem_union.mp he2 with h2L | h2R
          · rcases Finset.mem_image.mp h1L with ⟨a1, ha1, rfl⟩
            rcases Finset.mem_image.mp h2L with ⟨a2, ha2, rfl⟩
            rcases Sym2.mem_map.mp hv1 with ⟨u1, hu1, rfl⟩
            rcases Sym2.mem_map.mp hv2 with ⟨u2, hu2, hEq⟩
            have hu12 : u1 = u2 := hembL_inj hEq.symm
            exact congrArg eL (hAM.2 a1 ha1 a2 ha2 u1 hu1 (hu12 ▸ hu2))
          · rcases Finset.mem_image.mp h1L with ⟨a1, _, rfl⟩
            rcases Finset.mem_image.mp h2R with ⟨b2, _, rfl⟩
            exact (hdisj_vert a1 b2 v hv1 hv2).elim
          · rcases Finset.mem_image.mp h1R with ⟨b1, _, rfl⟩
            rcases Finset.mem_image.mp h2L with ⟨a2, _, rfl⟩
            exact (hdisj_vert a2 b1 v hv2 hv1).elim
          · rcases Finset.mem_image.mp h1R with ⟨b1, hb1, rfl⟩
            rcases Finset.mem_image.mp h2R with ⟨b2, hb2, rfl⟩
            rcases Sym2.mem_map.mp hv1 with ⟨u1, hu1, rfl⟩
            rcases Sym2.mem_map.mp hv2 with ⟨u2, hu2, hEq⟩
            have hu12 : u1 = u2 := hembR_inj hEq.symm
            exact congrArg eR (hBM.2 b1 hb1 b2 hb2 u1 hu1 (hu12 ▸ hu2))
        · rw [Finset.card_union_of_disjoint (hdisj_emb A B), Finset.card_image_of_injective _ heL_inj,
            Finset.card_image_of_injective _ heR_inj, hAc, hBc]
          dsimp only; omega
      · intro ⟨i1, A1, B1⟩ hp1 ⟨i2, A2, B2⟩ hp2 hEq
        have hA1c : A1.card = i1 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hp1).2).1).2
        have hA2c : A2.card = i2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hp2).2).1).2
        have hAeq : A1 = A2 := by
          ext a
          have hmem := Finset.ext_iff.mp hEq (eL a)
          have hnot1 : eL a ∉ B1.image eR := fun hm =>
            Finset.disjoint_left.mp (hdisj_emb {a} B1) (Finset.mem_image_of_mem _ (Finset.mem_singleton_self a)) hm
          have hnot2 : eL a ∉ B2.image eR := fun hm =>
            Finset.disjoint_left.mp (hdisj_emb {a} B2) (Finset.mem_image_of_mem _ (Finset.mem_singleton_self a)) hm
          simp only [Finset.mem_union, hnot1, hnot2, or_false, Finset.mem_image] at hmem
          exact ⟨fun ha => by obtain ⟨y, hy, hyx⟩ := hmem.mp ⟨a, ha, rfl⟩; exact (heL_inj hyx) ▸ hy,
            fun ha => by obtain ⟨y, hy, hyx⟩ := hmem.mpr ⟨a, ha, rfl⟩; exact (heL_inj hyx) ▸ hy⟩
        have hBeq : B1 = B2 := by
          ext b
          have hmem := Finset.ext_iff.mp hEq (eR b)
          have hnot1 : eR b ∉ A1.image eL := fun hm =>
            Finset.disjoint_right.mp (hdisj_emb A1 {b}) (Finset.mem_image_of_mem _ (Finset.mem_singleton_self b)) hm
          have hnot2 : eR b ∉ A2.image eL := fun hm =>
            Finset.disjoint_right.mp (hdisj_emb A2 {b}) (Finset.mem_image_of_mem _ (Finset.mem_singleton_self b)) hm
          simp only [Finset.mem_union, hnot1, hnot2, false_or, Finset.mem_image] at hmem
          exact ⟨fun hb => by obtain ⟨y, hy, hyx⟩ := hmem.mp ⟨b, hb, rfl⟩; exact (heR_inj hyx) ▸ hy,
            fun hb => by obtain ⟨y, hy, hyx⟩ := hmem.mpr ⟨b, hb, rfl⟩; exact (heR_inj hyx) ▸ hy⟩
        have hieq : i1 = i2 := by rw [← hA1c, ← hA2c, hAeq]
        subst hieq; subst hAeq; subst hBeq; rfl
      · intro M hM
        have hMM := (Finset.mem_filter.mp (Finset.mem_filter.mp hM).1).2
        have hMc := (Finset.mem_filter.mp hM).2
        let A : Finset (Sym2 (Fin m × (Fin d ⊕ Fin d))) :=
          (disjointKdd d m).edgeFinset.filter (fun a => eL a ∈ M)
        let B : Finset (Sym2 (Fin d ⊕ Fin d)) :=
          (completeBipartiteGraph (Fin d) (Fin d)).edgeFinset.filter (fun b => eR b ∈ M)
        have hMeq : A.image eL ∪ B.image eR = M := by
          ext e
          simp only [A, B, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro (⟨a, ⟨_, haM⟩, rfl⟩ | ⟨b, ⟨_, hbM⟩, rfl⟩)
            · exact haM
            · exact hbM
          · intro heM
            have hadj := SimpleGraph.mem_edgeFinset.mp (hMM.1 heM)
            induction e using Sym2.ind with
            | _ x y =>
              have hxy : (disjointKdd d (m + 1)).Adj x y := hadj
              have hc_eq : x.1 = y.1 := hxy.1
              by_cases hlast : x.1 = Fin.last m
              · have he_eq : eR s(x.2, y.2) = s(x, y) := by
                  have hx : (Fin.last m, x.2) = x := Prod.ext hlast.symm rfl
                  have hy : (Fin.last m, y.2) = y := Prod.ext (hc_eq.symm.trans hlast).symm rfl
                  change s((Fin.last m, x.2), (Fin.last m, y.2)) = s(x, y)
                  rw [hx, hy]
                refine Or.inr ⟨s(x.2, y.2), ⟨SimpleGraph.mem_edgeFinset.mpr hxy.2, by rw [he_eq]; exact heM⟩, he_eq⟩
              · have hlt : x.1.val < m := by
                  have := x.1.isLt
                  have hne : x.1.val ≠ m := fun h => hlast (Fin.ext h)
                  omega
                let c' : Fin m := ⟨x.1.val, hlt⟩
                have he_eq : eL s((c', x.2), (c', y.2)) = s(x, y) := by
                  have hx : (c'.castSucc, x.2) = x := Prod.ext (Fin.ext rfl) rfl
                  have hy : (c'.castSucc, y.2) = y := Prod.ext (by rw [← hc_eq]; exact Fin.ext rfl) rfl
                  change s((c'.castSucc, x.2), (c'.castSucc, y.2)) = s(x, y)
                  rw [hx, hy]
                refine Or.inl ⟨s((c', x.2), (c', y.2)), ⟨SimpleGraph.mem_edgeFinset.mpr ⟨rfl, hxy.2⟩,
                  by rw [he_eq]; exact heM⟩, he_eq⟩
        have hcard_sum : A.card + B.card = k := by
          rw [← hMc, ← hMeq, Finset.card_union_of_disjoint (hdisj_emb A B),
            Finset.card_image_of_injective _ heL_inj, Finset.card_image_of_injective _ heR_inj]
        refine ⟨⟨A.card, A, B⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
              Finset.filter_subset _ _, ?_⟩, rfl⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
              Finset.filter_subset _ _, ?_⟩, by dsimp; omega⟩⟩⟩, hMeq⟩
        · intro a1 ha1 a2 ha2 u hu1 hu2
          exact heL_inj (hMM.2 (eL a1) (Finset.mem_filter.mp ha1).2 (eL a2) (Finset.mem_filter.mp ha2).2
            (embL u) (Sym2.mem_map.mpr ⟨u, hu1, rfl⟩) (Sym2.mem_map.mpr ⟨u, hu2, rfl⟩))
        · intro b1 hb1 b2 hb2 u hu1 hu2
          exact heR_inj (hMM.2 (eR b1) (Finset.mem_filter.mp hb1).2 (eR b2) (Finset.mem_filter.mp hb2).2
            (embR u) (Sym2.mem_map.mpr ⟨u, hu1, rfl⟩) (Sym2.mem_map.mpr ⟨u, hu2, rfl⟩))
    rw [hcard_eq, Finset.card_sigma]
    refine Finset.sum_congr rfl fun i _ => Finset.card_product _ _

private lemma indepPoly_eq_sum_count {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : ℕ)
    (hmax : ∀ I ∈ indepSets G, I.card ≤ N) (lam : ℝ) :
    indepPoly G lam = ∑ k ∈ Finset.range (N + 1), (indepCount G k : ℝ) * lam ^ k := by
  unfold indepPoly indepCount
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (N + 1))
    (fun I hI => Finset.mem_range.mpr (Nat.lt_succ_of_le (hmax I hI)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : ∀ I ∈ (indepSets G).filter (fun I => I.card = k), lam ^ I.card = lam ^ k := fun I hI => by
    rw [(Finset.mem_filter.mp hI).2]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]

private lemma matchPoly_eq_sum_count {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : ℕ)
    (hmax : ∀ M ∈ matchings G, M.card ≤ N) (lam : ℝ) :
    matchPoly G lam = ∑ k ∈ Finset.range (N + 1), (matchCount G k : ℝ) * lam ^ k := by
  unfold matchPoly matchCount
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (N + 1))
    (fun M hM => Finset.mem_range.mpr (Nat.lt_succ_of_le (hmax M hM)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : ∀ M ∈ (matchings G).filter (fun M => M.card = k), lam ^ M.card = lam ^ k := fun M hM => by
    rw [(Finset.mem_filter.mp hM).2]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]

private lemma indep_card_le_half_regular {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hreg : G.IsRegularOfDegree d) {I : Finset V} (hI : IsIndep G I) :
    2 * I.card ≤ Fintype.card V := by
  -- Double count oriented edges (u, v)` with `u ∈ I, v ∈ Iᶜ, G.Adj u v`!
  let Ic : Finset V := Finset.univ \ I
  have hsum_L : ∑ u ∈ I, (Ic.filter (fun v => G.Adj u v)).card = d * I.card := by
    have h1 : ∀ u ∈ I, (Ic.filter (fun v => G.Adj u v)).card = d := by
      intro u hu
      have heq : Ic.filter (fun v => G.Adj u v) = G.neighborFinset u := by
        ext v; simp only [Ic, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
          SimpleGraph.mem_neighborFinset]
        exact ⟨fun h => h.2, fun h => ⟨fun hv => hI u hu v hv h, h⟩⟩
      rw [heq, SimpleGraph.card_neighborFinset_eq_degree, hreg u]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_R : ∑ u ∈ I, (Ic.filter (fun v => G.Adj u v)).card ≤ ∑ v ∈ Ic, d := by
    have hswap : ∑ u ∈ I, (Ic.filter (fun v => G.Adj u v)).card =
        ∑ v ∈ Ic, (I.filter (fun u => G.Adj u v)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_le_sum fun v _ => ?_
    have hsub : I.filter (fun u => G.Adj u v) ⊆ G.neighborFinset v := fun u hu =>
      (SimpleGraph.mem_neighborFinset G v u).mpr (Finset.mem_filter.mp hu).2.symm
    calc (I.filter (fun u => G.Adj u v)).card ≤ (G.neighborFinset v).card := Finset.card_le_card hsub
      _ = d := by rw [SimpleGraph.card_neighborFinset_eq_degree, hreg v]
  rw [hsum_L, Finset.sum_const, smul_eq_mul] at hsum_R
  have hle : I.card ≤ Ic.card := by nlinarith
  have hIc_card : Ic.card + I.card = Fintype.card V := by
    have hdisj : Disjoint Ic I :=
      Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx1).2 hx2
    have hunion : Ic ∪ I = Finset.univ := by
      ext x; by_cases hx : x ∈ I <;> simp [Ic, hx]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  omega

private lemma matching_card_le_half {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {M : Finset (Sym2 V)} (hM : IsMatching G M) :
    2 * M.card ≤ Fintype.card V := by
  have hdisj : (M : Set (Sym2 V)).PairwiseDisjoint (fun e => Finset.univ.filter (fun v : V => v ∈ e)) := by
    intro e1 he1 e2 he2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv1 hv2
    exact hne (hM.2 e1 he1 e2 he2 v (Finset.mem_filter.mp hv1).2 (Finset.mem_filter.mp hv2).2)
  have hcard2 : ∀ e ∈ M, (Finset.univ.filter (fun v : V => v ∈ e)).card = 2 := by
    intro e he
    have hadj := SimpleGraph.mem_edgeFinset.mp (hM.1 he)
    induction e using Sym2.ind with
    | _ a b =>
      have hne : a ≠ b := hadj.ne
      have heq : Finset.univ.filter (fun v : V => v ∈ s(a, b)) = {a, b} := by
        ext v; simp [Sym2.mem_iff]
      rw [heq, Finset.card_pair hne]
  have hbiU : (M.biUnion (fun e => Finset.univ.filter (fun v : V => v ∈ e))).card = 2 * M.card := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul, mul_comm]
  calc 2 * M.card = (M.biUnion (fun e => Finset.univ.filter (fun v : V => v ∈ e))).card := hbiU.symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

private lemma disjointKdd_isRegular (d m : ℕ) :
    (disjointKdd d m).IsRegularOfDegree d := by
  intro ⟨c, v⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  cases v with
  | inl i =>
    have heq : (disjointKdd d m).neighborFinset (c, Sum.inl i) =
        (Finset.univ : Finset (Fin d)).image (fun j => (c, Sum.inr j)) := by
      ext ⟨c', w⟩
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hadj
        have hc : c = c' := hadj.1
        cases w with
        | inl i' => exact False.elim (by simpa [completeBipartite_adj_iff] using hadj.2)
        | inr j => exact ⟨j, Prod.ext hc rfl⟩
      · rintro ⟨j, hEq⟩
        have hc : c = c' := congrArg Prod.fst hEq
        have hw : Sum.inr j = w := congrArg Prod.snd hEq
        rw [← hc, ← hw]
        exact ⟨rfl, by simp [completeBipartite_adj_iff]⟩
    rw [heq, Finset.card_image_of_injective _ (fun j1 j2 h => Sum.inr.inj (congrArg Prod.snd h)),
      Finset.card_univ, Fintype.card_fin]
  | inr j =>
    have heq : (disjointKdd d m).neighborFinset (c, Sum.inr j) =
        (Finset.univ : Finset (Fin d)).image (fun i => (c, Sum.inl i)) := by
      ext ⟨c', w⟩
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hadj
        have hc : c = c' := hadj.1
        cases w with
        | inl i => exact ⟨i, Prod.ext hc rfl⟩
        | inr j' => exact False.elim (by simpa [completeBipartite_adj_iff] using hadj.2)
      · rintro ⟨i, hEq⟩
        have hc : c = c' := congrArg Prod.fst hEq
        have hw : Sum.inl i = w := congrArg Prod.snd hEq
        rw [← hc, ← hw]
        exact ⟨rfl, by simp [completeBipartite_adj_iff]⟩
    rw [heq, Finset.card_image_of_injective _ (fun i1 i2 h => Sum.inl.inj (congrArg Prod.snd h)),
      Finset.card_univ, Fintype.card_fin]

private lemma indepPoly_disjointKdd (d m : ℕ) (hd : 1 ≤ d) (lam : ℝ) :
    indepPoly (disjointKdd d m) lam = polySeq (d * m) (seqPow (indepKddSeq d) m) lam := by
  have hmax : ∀ I ∈ indepSets (disjointKdd d m), I.card ≤ d * m := by
    intro I hI
    have hle := indep_card_le_half_regular (disjointKdd d m) hd (disjointKdd_isRegular d m)
      (Finset.mem_filter.mp hI).2
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at hle
    have hmul : m * (d + d) = 2 * (d * m) := by ring
    omega
  rw [indepPoly_eq_sum_count _ (d * m) hmax lam]
  unfold polySeq
  exact Finset.sum_congr rfl fun k _ => by rw [indepCount_disjointKdd]

private lemma matchPoly_disjointKdd (d m : ℕ) (lam : ℝ) :
    matchPoly (disjointKdd d m) lam = polySeq (d * m) (seqPow (matchKddSeq d) m) lam := by
  have hmax : ∀ M ∈ matchings (disjointKdd d m), M.card ≤ d * m := by
    intro M hM
    have hle := matching_card_le_half (disjointKdd d m) (Finset.mem_filter.mp hM).2
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at hle
    have hmul : m * (d + d) = 2 * (d * m) := by ring
    omega
  rw [matchPoly_eq_sum_count _ (d * m) hmax lam]
  unfold polySeq
  exact Finset.sum_congr rfl fun k _ => by rw [matchCount_disjointKdd]

/-- Lemma 2: For `d ≥ 1`, `n > 0` divisible by `2d`, and all `1 ≤ k ≤ n / 2`,
    there exists `lam > 0` with `i_k(H_{d,n}) * lam^k / P_{H_{d,n}}(lam) > 1 / (2 * √n)`
    and `lam > 0` with `m_k(H_{d,n}) * lam^k / M_{H_{d,n}}(lam) > 1 / (2 * √n)`. -/
def claim_9 : Prop :=
  ∀ (d n : ℕ), 1 ≤ d → 0 < n → (2 * d) ∣ n →
    ∀ (k : ℕ), 1 ≤ k → k ≤ n / 2 →
      (∃ lam : ℝ, 0 < lam ∧
        (indepCount (disjointKdd d (n / (2 * d))) k : ℝ) * lam ^ k /
          indepPoly (disjointKdd d (n / (2 * d))) lam > 1 / (2 * Real.sqrt (n : ℝ))) ∧
      (∃ lam : ℝ, 0 < lam ∧
        (matchCount (disjointKdd d (n / (2 * d))) k : ℝ) * lam ^ k /
          matchPoly (disjointKdd d (n / (2 * d))) lam > 1 / (2 * Real.sqrt (n : ℝ)))

theorem prove_claim_9 : claim_9 := by
  intro d n hd hn hdvd k hk1 hk2
  set m := n / (2 * d)
  have hnm : 2 * d * m = n := Nat.mul_div_cancel' hdvd
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · rw [hm0, mul_zero] at hnm; omega
    · exact hmpos
  have hk_dm : k ≤ d * m := by
    have h2 : 2 * (d * m) = n := by linarith
    omega
  constructor
  · obtain ⟨lam, hlam, hgt⟩ := exists_lam_of_logConcave_var hd hm1
      (indepKddSeq_logConcave d hd) (fun l hl => indepKddSeq_var_le d hd hl) hk1 hk_dm
    refine ⟨lam, hlam, ?_⟩
    rw [indepCount_disjointKdd, indepPoly_disjointKdd d m hd, ← hnm]
    exact hgt
  · obtain ⟨lam, hlam, hgt⟩ := exists_lam_of_logConcave_var hd hm1
      (matchKddSeq_logConcave d hd) (fun l hl => matchKddSeq_var_le d hl) hk1 hk_dm
    refine ⟨lam, hlam, ?_⟩
    rw [matchCount_disjointKdd, matchPoly_disjointKdd d m, ← hnm]
    exact hgt

/-! ### MVT integration of Theorems 1 and 3 and Proof of Theorem 4 (`claim_4`) -/

private lemma hasDerivAt_indepPoly {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : ℝ) :
    HasDerivAt (fun t => indepPoly G t)
      (∑ I ∈ indepSets G, (I.card : ℝ) * x ^ (I.card - 1)) x := by
  unfold indepPoly
  have hterm : ∀ I ∈ indepSets G,
      HasDerivAt (fun t : ℝ => t ^ I.card) ((I.card : ℝ) * x ^ (I.card - 1)) x := fun I _ =>
    hasDerivAt_pow I.card x
  simpa using HasDerivAt.fun_sum hterm

private lemma hasDerivAt_matchPoly {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : ℝ) :
    HasDerivAt (fun t => matchPoly G t)
      (∑ M ∈ matchings G, (M.card : ℝ) * x ^ (M.card - 1)) x := by
  unfold matchPoly
  have hterm : ∀ M ∈ matchings G,
      HasDerivAt (fun t : ℝ => t ^ M.card) ((M.card : ℝ) * x ^ (M.card - 1)) x := fun M _ =>
    hasDerivAt_pow M.card x
  simpa using HasDerivAt.fun_sum hterm

private lemma indepPoly_zero {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    indepPoly G 0 = 1 := by
  unfold indepPoly
  have h0 : (∅ : Finset V) ∈ indepSets G := by simp [indepSets, IsIndep]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro I _ hIne
    have hne : I.card ≠ 0 := fun h => hIne (Finset.card_eq_zero.mp h)
    exact zero_pow hne
  · intro h; exact (h h0).elim

private lemma matchPoly_zero {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    matchPoly G 0 = 1 := by
  unfold matchPoly
  have h0 : (∅ : Finset (Sym2 V)) ∈ matchings G :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      Finset.empty_subset _, fun _ h => by simp at h⟩
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro M _ hMne
    have hne : M.card ≠ 0 := fun h => hMne (Finset.card_eq_zero.mp h)
    exact zero_pow hne
  · intro h; exact (h h0).elim

private lemma indepPoly_le_disjointKdd {d : ℕ} (hd : 1 ≤ d)
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree d) (hdvd : (2 * d) ∣ Fintype.card V)
    {lam : ℝ} (hlam : 0 < lam) :
    indepPoly G lam ≤ indepPoly (disjointKdd d (Fintype.card V / (2 * d))) lam := by
  let Kdd := completeBipartiteGraph (Fin d) (Fin d)
  let f : ℝ → ℝ := fun x =>
    (1 / ((2 * d : ℕ) : ℝ)) * Real.log (indepPoly Kdd x) -
    (1 / (Fintype.card V : ℝ)) * Real.log (indepPoly G x)
  have hderiv : ∀ x ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivAt f ((occFrac Kdd x - occFrac G x) / x) x := by
    intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := hx
    have hPG_pos : 0 < indepPoly G x := indepPoly_pos G (le_of_lt hx_pos)
    have hPK_pos : 0 < indepPoly Kdd x := indepPoly_pos Kdd (le_of_lt hx_pos)
    have hDG : HasDerivAt (fun t => Real.log (indepPoly G t))
        ((∑ I ∈ indepSets G, (I.card : ℝ) * x ^ (I.card - 1)) / indepPoly G x) x :=
      (hasDerivAt_indepPoly G x).log (ne_of_gt hPG_pos)
    have hDK : HasDerivAt (fun t => Real.log (indepPoly Kdd t))
        ((∑ I ∈ indepSets Kdd, (I.card : ℝ) * x ^ (I.card - 1)) / indepPoly Kdd x) x :=
      (hasDerivAt_indepPoly Kdd x).log (ne_of_gt hPK_pos)
    have h1 := (hDK.const_mul (1 / ((2 * d : ℕ) : ℝ))).sub (hDG.const_mul (1 / (Fintype.card V : ℝ)))
    convert h1 using 1
    have hmul_sum : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
        x * (∑ I ∈ indepSets H, (I.card : ℝ) * x ^ (I.card - 1)) =
          ∑ I ∈ indepSets H, (I.card : ℝ) * x ^ I.card := by
      intro W _ _ H _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      cases hc : I.card with
      | zero => simp
      | succ k => rw [Nat.add_sub_cancel, pow_succ]; ring
    unfold occFrac
    have hKcard : Fintype.card (Fin d ⊕ Fin d) = 2 * d := by simp; omega
    rw [hKcard]
    have hx_ne : x ≠ 0 := ne_of_gt hx_pos
    have hPG_ne : indepPoly G x ≠ 0 := ne_of_gt hPG_pos
    have hPK_ne : indepPoly Kdd x ≠ 0 := ne_of_gt hPK_pos
    have hV_ne : (Fintype.card V : ℝ) ≠ 0 := by positivity
    have h2d_ne : ((2 * d : ℕ) : ℝ) ≠ 0 := by positivity
    have hG_s := hmul_sum G
    have hK_s := hmul_sum Kdd
    rw [← hG_s, ← hK_s]
    field_simp [hx_ne, hPG_ne, hPK_ne, hV_ne, h2d_ne]
  have hcont : ContinuousOn f (Set.Ici 0) := by
    refine ContinuousOn.sub ?_ ?_
    · exact continuousOn_const.mul ((Continuous.continuousOn (by
        have : ∀ t, HasDerivAt (fun s => indepPoly Kdd s) _ t := hasDerivAt_indepPoly Kdd
        exact continuous_iff_continuousAt.mpr fun t => (this t).continuousAt)).log
          (fun x hx => ne_of_gt (indepPoly_pos Kdd hx)))
    · exact continuousOn_const.mul ((Continuous.continuousOn (by
        have : ∀ t, HasDerivAt (fun s => indepPoly G s) _ t := hasDerivAt_indepPoly G
        exact continuous_iff_continuousAt.mpr fun t => (this t).continuousAt)).log
          (fun x hx => ne_of_gt (indepPoly_pos G hx)))
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
    · intro x hx; exact (hderiv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hderiv x hx).deriv]
      rw [interior_Ici] at hx
      have hthm1 := (prove_claim_1 d hd V G hreg x hx).1
      exact div_nonneg (sub_nonneg.mpr hthm1) (le_of_lt hx)
  have hf0 : f 0 = 0 := by
    dsimp only [f]; rw [indepPoly_zero, indepPoly_zero, Real.log_one]; ring
  have hflam : 0 ≤ f lam := by
    rw [← hf0]; exact hmono (Set.mem_Ici.mpr le_rfl) (le_of_lt hlam) (le_of_lt hlam)
  set m := Fintype.card V / (2 * d)
  have hnm : 2 * d * m = Fintype.card V := Nat.mul_div_cancel' hdvd
  have hm1 : 1 ≤ m := by
    have hVpos : 0 < Fintype.card V := Fintype.card_pos
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · rw [hm0, mul_zero] at hnm; omega
    · exact hmpos
  have hPK_pow : indepPoly (disjointKdd d m) lam = (indepPoly Kdd lam) ^ m := by
    rw [indepPoly_disjointKdd d m hd lam, polySeq_seqPow (indepKddSeq_logConcave d hd).2.1 m lam,
      indepKddSeq_poly, indepPoly_Kdd]
  have hlog_le : Real.log (indepPoly G lam) ≤ Real.log (indepPoly (disjointKdd d m) lam) := by
    rw [hPK_pow, Real.log_pow]
    have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
    have h2d_pos : (0 : ℝ) < ((2 * d : ℕ) : ℝ) := by positivity
    have hnm_r : ((2 * d : ℕ) : ℝ) * (m : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast hnm
    dsimp only [f] at hflam
    have hmul := mul_le_mul_of_nonneg_left hflam (le_of_lt hV_pos)
    have hrew : (Fintype.card V : ℝ) * ((1 / ((2 * d : ℕ) : ℝ)) * Real.log (indepPoly Kdd lam) -
        (1 / (Fintype.card V : ℝ)) * Real.log (indepPoly G lam)) =
        (m : ℝ) * Real.log (indepPoly Kdd lam) - Real.log (indepPoly G lam) := by
      rw [← hnm_r]; field_simp [ne_of_gt h2d_pos, show (m : ℝ) ≠ 0 by positivity]
    linarith
  exact (Real.log_le_log_iff (indepPoly_pos G (le_of_lt hlam))
    (indepPoly_pos (disjointKdd d m) (le_of_lt hlam))).mp hlog_le

private lemma matchPoly_le_disjointKdd {d : ℕ} (hd : 1 ≤ d)
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree d) (hdvd : (2 * d) ∣ Fintype.card V)
    {lam : ℝ} (hlam : 0 < lam) :
    matchPoly G lam ≤ matchPoly (disjointKdd d (Fintype.card V / (2 * d))) lam := by
  let Kdd := completeBipartiteGraph (Fin d) (Fin d)
  set m := Fintype.card V / (2 * d)
  have hnm : 2 * d * m = Fintype.card V := Nat.mul_div_cancel' hdvd
  have hE_G : 2 * G.edgeFinset.card = d * Fintype.card V := by
    rw [← thm3_ordEdges_card G]
    have hord : (ordEdges G).card = ∑ u : V, (G.neighborFinset u).card := by
      have hbij : (ordEdges G).card = ((Finset.univ : Finset V).sigma fun u => G.neighborFinset u).card := by
        refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
        · intro ⟨u, v⟩ hp
          exact Finset.mem_sigma.mpr ⟨Finset.mem_univ u, (SimpleGraph.mem_neighborFinset G u v).mpr (Finset.mem_filter.mp hp).2⟩
        · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ hEq
          exact Prod.ext (congrArg Sigma.fst hEq) (eq_of_heq (Sigma.mk.inj_iff.mp hEq).2)
        · intro ⟨u, v⟩ hp
          refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (SimpleGraph.mem_neighborFinset G u v).mp (Finset.mem_sigma.mp hp).2⟩, rfl⟩
      rw [hbij, Finset.card_sigma]
    rw [hord]
    have hdeg : ∀ u ∈ (Finset.univ : Finset V), (G.neighborFinset u).card = d := fun u _ => by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg u]
    rw [Finset.sum_congr rfl hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hEG_eq : G.edgeFinset.card = m * (d * d) := by
    have : 2 * G.edgeFinset.card = 2 * (m * (d * d)) := by
      calc 2 * G.edgeFinset.card = d * Fintype.card V := hE_G
        _ = d * (2 * d * m) := by rw [← hnm]
        _ = 2 * (m * (d * d)) := by ring
    omega
  have hEK_eq : Kdd.edgeFinset.card = d * d := edgeFinset_card_Kdd d
  have hm1 : 1 ≤ m := by
    have hVpos : 0 < Fintype.card V := Fintype.card_pos
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · rw [hm0, mul_zero] at hnm; omega
    · exact hmpos
  have hEG_pos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := by
    have : 0 < G.edgeFinset.card := by rw [hEG_eq]; positivity
    exact_mod_cast this
  have hEK_pos : (0 : ℝ) < (Kdd.edgeFinset.card : ℝ) := by
    rw [hEK_eq]; positivity
  let f : ℝ → ℝ := fun x =>
    (1 / (Kdd.edgeFinset.card : ℝ)) * Real.log (matchPoly Kdd x) -
    (1 / (G.edgeFinset.card : ℝ)) * Real.log (matchPoly G x)
  have hderiv : ∀ x ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivAt f ((edgeOccFrac Kdd x - edgeOccFrac G x) / x) x := by
    intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := hx
    have hMG_pos : 0 < matchPoly G x := matchPoly_pos G (le_of_lt hx_pos)
    have hMK_pos : 0 < matchPoly Kdd x := matchPoly_pos Kdd (le_of_lt hx_pos)
    have hDG : HasDerivAt (fun t => Real.log (matchPoly G t))
        ((∑ M ∈ matchings G, (M.card : ℝ) * x ^ (M.card - 1)) / matchPoly G x) x :=
      (hasDerivAt_matchPoly G x).log (ne_of_gt hMG_pos)
    have hDK : HasDerivAt (fun t => Real.log (matchPoly Kdd t))
        ((∑ M ∈ matchings Kdd, (M.card : ℝ) * x ^ (M.card - 1)) / matchPoly Kdd x) x :=
      (hasDerivAt_matchPoly Kdd x).log (ne_of_gt hMK_pos)
    have h1 := (hDK.const_mul (1 / (Kdd.edgeFinset.card : ℝ))).sub (hDG.const_mul (1 / (G.edgeFinset.card : ℝ)))
    convert h1 using 1
    have hmul_sum : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
        x * (∑ M ∈ matchings H, (M.card : ℝ) * x ^ (M.card - 1)) =
          ∑ M ∈ matchings H, (M.card : ℝ) * x ^ M.card := by
      intro W _ _ H _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun M _ => ?_
      cases hc : M.card with
      | zero => simp
      | succ k => rw [Nat.add_sub_cancel, pow_succ]; ring
    unfold edgeOccFrac
    have hx_ne : x ≠ 0 := ne_of_gt hx_pos
    have hMG_ne : matchPoly G x ≠ 0 := ne_of_gt hMG_pos
    have hMK_ne : matchPoly Kdd x ≠ 0 := ne_of_gt hMK_pos
    have hEG_ne : (G.edgeFinset.card : ℝ) ≠ 0 := ne_of_gt hEG_pos
    have hEK_ne : (Kdd.edgeFinset.card : ℝ) ≠ 0 := ne_of_gt hEK_pos
    have hG_s := hmul_sum G
    have hK_s := hmul_sum Kdd
    rw [← hG_s, ← hK_s]
    field_simp [hx_ne, hMG_ne, hMK_ne, hEG_ne, hEK_ne]
  have hcont : ContinuousOn f (Set.Ici 0) := by
    refine ContinuousOn.sub ?_ ?_
    · exact continuousOn_const.mul ((Continuous.continuousOn (by
        have : ∀ t, HasDerivAt (fun s => matchPoly Kdd s) _ t := hasDerivAt_matchPoly Kdd
        exact continuous_iff_continuousAt.mpr fun t => (this t).continuousAt)).log
          (fun x hx => ne_of_gt (matchPoly_pos Kdd hx)))
    · exact continuousOn_const.mul ((Continuous.continuousOn (by
        have : ∀ t, HasDerivAt (fun s => matchPoly G s) _ t := hasDerivAt_matchPoly G
        exact continuous_iff_continuousAt.mpr fun t => (this t).continuousAt)).log
          (fun x hx => ne_of_gt (matchPoly_pos G hx)))
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
    · intro x hx; exact (hderiv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hderiv x hx).deriv]
      rw [interior_Ici] at hx
      have hthm3 := (prove_claim_3 d hd V G hreg x hx).1
      exact div_nonneg (sub_nonneg.mpr hthm3) (le_of_lt hx)
  have hf0 : f 0 = 0 := by
    dsimp only [f]; rw [matchPoly_zero, matchPoly_zero, Real.log_one]; ring
  have hflam : 0 ≤ f lam := by
    rw [← hf0]; exact hmono (Set.mem_Ici.mpr le_rfl) (le_of_lt hlam) (le_of_lt hlam)
  have hMK_pow : matchPoly (disjointKdd d m) lam = (matchPoly Kdd lam) ^ m := by
    rw [matchPoly_disjointKdd d m lam, polySeq_seqPow (matchKddSeq_logConcave d hd).2.1 m lam,
      matchKddSeq_poly, matchPoly_Kdd]
  have hlog_le : Real.log (matchPoly G lam) ≤ Real.log (matchPoly (disjointKdd d m) lam) := by
    rw [hMK_pow, Real.log_pow]
    have hE_ratio : (G.edgeFinset.card : ℝ) = (m : ℝ) * (Kdd.edgeFinset.card : ℝ) := by
      rw [hEG_eq, hEK_eq]; push_cast; ring
    dsimp only [f] at hflam
    have hmul := mul_le_mul_of_nonneg_left hflam (le_of_lt hEG_pos)
    have hrew : (G.edgeFinset.card : ℝ) * ((1 / (Kdd.edgeFinset.card : ℝ)) * Real.log (matchPoly Kdd lam) -
        (1 / (G.edgeFinset.card : ℝ)) * Real.log (matchPoly G lam)) =
        (m : ℝ) * Real.log (matchPoly Kdd lam) - Real.log (matchPoly G lam) := by
      rw [hE_ratio]; field_simp [ne_of_gt hEK_pos, show (m : ℝ) ≠ 0 by positivity]
    linarith
  exact (Real.log_le_log_iff (matchPoly_pos G (le_of_lt hlam))
    (matchPoly_pos (disjointKdd d m) (le_of_lt hlam))).mp hlog_le

/-- Theorem 4: For all `d`-regular graphs `G` on `n` vertices where `2d` divides `n`,
    `i_k(G) ≤ 2 √n * i_k(H_{d,n})` and `m_k(G) ≤ 2 √n * m_k(H_{d,n})` for all `k`. -/
def claim_4 : Prop :=
  ∀ (d : ℕ), 1 ≤ d →
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree d →
    (2 * d) ∣ Fintype.card V →
    ∀ (k : ℕ),
      (indepCount G k : ℝ) ≤
        2 * Real.sqrt (Fintype.card V : ℝ) *
          (indepCount (disjointKdd d (Fintype.card V / (2 * d))) k : ℝ) ∧
      (matchCount G k : ℝ) ≤
        2 * Real.sqrt (Fintype.card V : ℝ) *
          (matchCount (disjointKdd d (Fintype.card V / (2 * d))) k : ℝ)

theorem prove_claim_4 : claim_4 := by
  intro d hd V _ _ _ G _ hreg hdvd k
  set n := Fintype.card V
  set m := n / (2 * d)
  have hn_pos : 0 < n := Fintype.card_pos
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  by_cases hk0 : k = 0
  · subst hk0
    have hI0 : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
        indepCount H 0 = 1 := by
      intro W _ _ H _
      unfold indepCount
      have hsing : (indepSets H).filter (fun I => I.card = 0) = {∅} := by
        ext I; simp only [indepSets, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.card_eq_zero, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => by subst h; simp [IsIndep]⟩
      rw [hsing, Finset.card_singleton]
    have hM0 : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
        matchCount H 0 = 1 := by
      intro W _ _ H _
      unfold matchCount
      have hsing : (matchings H).filter (fun M => M.card = 0) = {∅} := by
        ext M; simp only [matchings, Finset.mem_filter, Finset.mem_powerset,
          Finset.card_eq_zero, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => by
          subst h; exact ⟨⟨Finset.empty_subset _, Finset.empty_subset _, fun _ hx => by simp at hx⟩, rfl⟩⟩
      rw [hsing, Finset.card_singleton]
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have : 1 ≤ n := hn_pos
      exact_mod_cast this
    rw [hI0 G, hI0 (disjointKdd d m), hM0 G, hM0 (disjointKdd d m)]
    push_cast
    exact ⟨by linarith, by linarith⟩
  · by_cases hk_le : k ≤ n / 2
    · have hk1 : 1 ≤ k := by omega
      obtain ⟨⟨lamI, hlamI, hIgt⟩, ⟨lamM, hlamM, hMgt⟩⟩ :=
        prove_claim_9 d n hd hn_pos hdvd k hk1 hk_le
      constructor
      · have hP_le := indepPoly_le_disjointKdd hd G hreg hdvd hlamI
        have hterm_le : (indepCount G k : ℝ) * lamI ^ k ≤ indepPoly G lamI := by
          have hmax : ∀ I ∈ indepSets G, I.card ≤ n := fun I _ => Finset.card_le_univ I
          rw [indepPoly_eq_sum_count G n hmax lamI]
          have hkmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
          have hnn : ∀ j ∈ Finset.range (n + 1), 0 ≤ (indepCount G j : ℝ) * lamI ^ j := fun j _ =>
            mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hlamI) j)
          exact Finset.single_le_sum hnn hkmem
        have hPH_pos : 0 < indepPoly (disjointKdd d m) lamI := indepPoly_pos _ (le_of_lt hlamI)
        have hH_gt : indepPoly (disjointKdd d m) lamI <
            2 * Real.sqrt (n : ℝ) * (indepCount (disjointKdd d m) k : ℝ) * lamI ^ k := by
          have h1 : indepPoly (disjointKdd d m) lamI / (2 * Real.sqrt (n : ℝ)) <
              (indepCount (disjointKdd d m) k : ℝ) * lamI ^ k := by
            have := (div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt (n : ℝ)) hPH_pos).mp hIgt
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt (n : ℝ))]
            linarith
          have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt (n : ℝ))).mp h1
          linarith
        have hmul_lt : (indepCount G k : ℝ) * lamI ^ k <
            (2 * Real.sqrt (n : ℝ) * (indepCount (disjointKdd d m) k : ℝ)) * lamI ^ k := by
          linarith
        exact le_of_lt (lt_of_mul_lt_mul_right hmul_lt (pow_nonneg (le_of_lt hlamI) k))
      · have hM_le := matchPoly_le_disjointKdd hd G hreg hdvd hlamM
        have hterm_le : (matchCount G k : ℝ) * lamM ^ k ≤ matchPoly G lamM := by
          have hmax : ∀ M ∈ matchings G, M.card ≤ n := fun M hM => by
            have := matching_card_le_half G (Finset.mem_filter.mp hM).2; omega
          rw [matchPoly_eq_sum_count G n hmax lamM]
          have hkmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
          have hnn : ∀ j ∈ Finset.range (n + 1), 0 ≤ (matchCount G j : ℝ) * lamM ^ j := fun j _ =>
            mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hlamM) j)
          exact Finset.single_le_sum hnn hkmem
        have hMH_pos : 0 < matchPoly (disjointKdd d m) lamM := matchPoly_pos _ (le_of_lt hlamM)
        have hH_gt : matchPoly (disjointKdd d m) lamM <
            2 * Real.sqrt (n : ℝ) * (matchCount (disjointKdd d m) k : ℝ) * lamM ^ k := by
          have h1 : matchPoly (disjointKdd d m) lamM / (2 * Real.sqrt (n : ℝ)) <
              (matchCount (disjointKdd d m) k : ℝ) * lamM ^ k := by
            have := (div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt (n : ℝ)) hMH_pos).mp hMgt
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt (n : ℝ))]
            linarith
          have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt (n : ℝ))).mp h1
          linarith
        have hmul_lt : (matchCount G k : ℝ) * lamM ^ k <
            (2 * Real.sqrt (n : ℝ) * (matchCount (disjointKdd d m) k : ℝ)) * lamM ^ k := by
          linarith
        exact le_of_lt (lt_of_mul_lt_mul_right hmul_lt (pow_nonneg (le_of_lt hlamM) k))
    · -- `k > n / 2`: both `indepCount G k` and `matchCount G k` are `0`!
      have hI0 : indepCount G k = 0 := by
        unfold indepCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro I hI hcard
        have hle := indep_card_le_half_regular G hd hreg (Finset.mem_filter.mp hI).2
        omega
      have hM0 : matchCount G k = 0 := by
        unfold matchCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro M hM hcard
        have hle := matching_card_le_half G (Finset.mem_filter.mp hM).2
        omega
      rw [hI0, hM0]
      simp only [Nat.cast_zero]
      exact ⟨by positivity, by positivity⟩

end Audit.A3234
