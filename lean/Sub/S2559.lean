import Audit.A2540
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.GCD.Prime
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.WienerIkehara
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

set_option autoImplicit false

namespace Sub.S2559

/- Möbius Wiener–Ikehara component adapted from Terence Tao and contributors, Apache-2.0, https://github.com/leanprover-community/mathlib4/pull/45844 . -/

open Audit.A2540
open Filter
open scoped BigOperators Topology

open Audit.A2540
open Filter
open scoped BigOperators Topology


theorem gt97Epsilon_pos (k : ℕ) : 0 < gtEpsilon k := by
  unfold gtEpsilon
  positivity

theorem gt97Epsilon_small (k : ℕ) (hk : 3 ≤ k) : 2 * gtEpsilon k < 1 := by
  unfold gtEpsilon
  have hp : (8 : ℝ) ≤ 2 ^ k := by
    calc
      _ = (2 : ℝ)^3 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hk
  have hf : (1 : ℝ) ≤ ((k + 4).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (k + 4)
  have hh := mul_le_mul_of_nonneg_left hf (show 0 ≤ (2 : ℝ)^k by positivity)
  rw [mul_one] at hh
  rw [mul_one_div]
  apply (div_lt_iff₀ (by positivity)).2
  linarith only [hh, hp]

theorem gt97Exponent_pos (k : ℕ) (hk : 3 ≤ k) : 0 < gtRExponent k := by
  have : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  unfold gtRExponent
  positivity

theorem gt97Exponent_small (k : ℕ) (hk : 3 ≤ k) : gtRExponent k * 10 < 1 := by
  unfold gtRExponent
  have h₃ : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hp : (4 : ℝ) ≤ 2 ^ (k + 4) := by
    calc
      _ = (2 : ℝ)^2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hh := mul_le_mul h₃ hp (by norm_num : (0 : ℝ) ≤ 4) (by positivity : 0 ≤ (k : ℝ))
  rw [div_mul_eq_mul_div, one_mul]
  apply (div_lt_iff₀ (by positivity)).2
  linarith only [hh]

theorem gt97Window_long (k : ℕ) (hk : 3 ≤ k) :
    ∀ᶠ N in gtPrimeLimit, gtR k N.val ^ (10 : ℕ) ≤ gtEpsilon k * (N.val : ℝ) := by
  have hNcast : Tendsto (fun N : gtPrimeMod => (N.val : ℝ)) gtPrimeLimit atTop :=
    tendsto_natCast_atTop_atTop.comp Filter.tendsto_comap
  have hExp : 0 < 1 - gtRExponent k * 10 := sub_pos.mpr (gt97Exponent_small k hk)
  have hgrow : ∀ᶠ N in gtPrimeLimit, 1 / gtEpsilon k ≤
      (N.val : ℝ) ^ (1 - gtRExponent k * 10) :=
    (tendsto_atTop.1 ((tendsto_rpow_atTop hExp).comp hNcast)) _
  filter_upwards [hgrow] with N hN
  have hn : 0 < (N.val : ℝ) := by exact_mod_cast N.property.pos
  have hpow :
      gtR k N.val ^ (10 : ℕ) * (N.val : ℝ) ^ (1 - gtRExponent k * 10) = N.val := by
    unfold gtR
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le, ← Real.rpow_add hn]
    push_cast
    rw [add_sub_cancel]
    exact Real.rpow_one _
  have hε := gt97Epsilon_pos k
  have hx := (div_le_iff₀ hε).1 hN
  have hy := mul_le_mul_of_nonneg_left hx (show 0 ≤ gtR k N.val ^ (10 : ℕ) by
    unfold gtR
    positivity)
  calc
    _ = gtR k N.val ^ (10 : ℕ) * (1 : ℝ) := (mul_one _).symm
    _ ≤ gtR k N.val ^ (10 : ℕ) * ((N.val : ℝ) ^ (1 - gtRExponent k * 10) * gtEpsilon k) := hy
    _ = _ := by rw [← mul_assoc, hpow, mul_comm]

theorem gt97MemIntegerPoints (a b : ℝ) (hab : a ≤ b) (z : ℤ) :
    z ∈ gtIntegerPoints (Set.Icc a b) ↔ (z : ℝ) ∈ Set.Icc a b := by
  classical
  unfold gtIntegerPoints
  rw [@Finset.mem_filter _ (fun z : ℤ => (z : ℝ) ∈ Set.Icc a b)
    (fun _ => Classical.propDecidable _), csInf_Icc hab, csSup_Icc hab]
  constructor
  · exact And.right
  · intro hz
    refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hz⟩
    · exact_mod_cast ((Int.floor_le a).trans hz.1)
    · exact_mod_cast (hz.2.trans (Int.le_ceil b))

def gt97ValEmbedding (N : gtPrimeMod) : gtMod N ↪ ℤ :=
  ⟨fun z => (z.val : ℤ), by
    intro x y h
    change (x.val : ℤ) = (y.val : ℤ) at h
    have hv : x.val = y.val := by exact_mod_cast h
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun n : ℕ => (n : gtMod N)) hv⟩

noncomputable def gt97Window (k : ℕ) (N : gtPrimeMod) : Finset (gtMod N) := by
  classical
  exact Finset.univ.filter fun x => gtInBox k N.val x.val

theorem gt97Window_map (k : ℕ) (hk : 3 ≤ k) (N : gtPrimeMod) :
    (gt97Window k N).map (gt97ValEmbedding N) =
      gtIntegerPoints (Set.Icc (gtEpsilon k * (N.val : ℝ)) (2 * gtEpsilon k * N.val)) := by
  classical
  have hN : 0 < (N.val : ℝ) := by exact_mod_cast N.property.pos
  have hε := gt97Epsilon_pos k
  have hεN : 0 < gtEpsilon k * (N.val : ℝ) := mul_pos hε hN
  have hab : gtEpsilon k * (N.val : ℝ) ≤ 2 * gtEpsilon k * N.val := by linarith
  ext z
  rw [Finset.mem_map, gt97MemIntegerPoints _ _ hab]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [gt97Window, gt97ValEmbedding, gtInBox] using hx
  · intro hz
    have hz₀ : (0 : ℤ) ≤ z := by exact_mod_cast (hεN.le.trans hz.1)
    have hz₁ : z < (N.val : ℤ) := by
      have ht : (z : ℝ) < (N.val : ℝ) := hz.2.trans_lt (by
        have h := mul_lt_mul_of_pos_right (gt97Epsilon_small k hk) hN
        simpa using h)
      exact_mod_cast ht
    let x : gtMod N := (z : gtMod N)
    have hval : (x.val : ℤ) = z := by
      change ((z : gtMod N).val : ℤ) = z
      rw [ZMod.val_intCast, Int.emod_eq_of_lt hz₀ hz₁]
    refine ⟨x, ?_, hval⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa only [gtInBox, Set.mem_Icc, ← hval, Int.cast_natCast] using hz⟩

theorem gt97PiOne (S : Finset ℤ) (F : ℤ → ℝ) :
    gtAvgFinset (Fintype.piFinset (fun _ : Fin 1 => S)) (fun x => F (x 0)) =
      gtAvgFinset S F := by
  classical
  let E : ℤ ↪ (Fin 1 → ℤ) :=
    ⟨fun z _ => z, fun _ _ he => congrFun he 0⟩
  have hS : Fintype.piFinset (fun _ : Fin 1 => S) = S.map E := by
    ext x
    rw [Fintype.mem_piFinset, Finset.mem_map]
    constructor
    · intro hx
      exact ⟨x 0, hx 0, funext (fun i => congrArg x (Subsingleton.elim 0 i))⟩
    · rintro ⟨z, hz, rfl⟩ i
      exact hz
  rw [hS, gtAvgFinset, gtAvgFinset, Finset.sum_map, Finset.card_map]
  rfl

theorem gt97AvgFinset_div (S : Finset ℤ) (F : ℤ → ℝ) (c : ℝ) :
    gtAvgFinset S F / c = gtAvgFinset S (fun x => F x / c) := by
  unfold gtAvgFinset
  rw [div_right_comm (∑ x ∈ S, F x) (S.card : ℝ) c, ← Finset.sum_div]

theorem gt97Normalize (k : ℕ) (hk : 3 ≤ k) (N : gtPrimeMod) (w : gtPrimeMod → ℕ)
    (x : gtMod N) (hx : gtInBox k N.val x.val) :
    gtMajorant k w N x =
      gtTruncated (gtR k N.val) ((gtW (w N) : ℤ) * (x.val : ℤ) + 1)^2 /
        gtMainTerm k N.val (w N) := by
  have hW : (gtW (w N) : ℝ) ≠ 0 := by exact_mod_cast (gtW_pos (w N)).ne'
  have hφ : ((gtW (w N)).totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (gtW_pos (w N))).ne'
  have hN : (1 : ℝ) < N.val := by exact_mod_cast N.property.one_lt
  have hR : 1 < gtR k N.val := by
    unfold gtR
    simpa using Real.rpow_lt_rpow_of_exponent_lt hN (gt97Exponent_pos k hk)
  have hLog := (Real.log_pos hR).ne'
  simp only [gtMajorant, hx, ite_true, Nat.cast_add, Nat.cast_mul, Nat.cast_one, gtMainTerm]
  field_simp

theorem gt97Window_error (N : gtPrimeMod) (S : Finset (gtMod N)) (f : gtMod N → ℝ)
    (hf : ∀ x ∉ S, f x = 1) :
    gtAvg (gtMod N) f - 1 =
      ((S.card : ℝ) / N.val) * (gtAvgFinset S f - 1) := by
  classical
  have hN : (N.val : ℝ) ≠ 0 := by exact_mod_cast N.property.ne_zero
  have hsum : (∑ x : gtMod N, (f x - 1)) = ∑ x ∈ S, (f x - 1) := by
    symm
    exact Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => by rw [hf x hx, sub_self])
  have hsum' : (∑ x : gtMod N, f x) - (N.val : ℝ) = (∑ x ∈ S, f x) - S.card := by
    simpa [Finset.sum_sub_distrib, ZMod.card] using hsum
  unfold gtAvg gtAvgFinset
  rw [ZMod.card]
  by_cases hS : S = ∅
  · simp [hS] at hsum' ⊢
    rw [sub_eq_zero.mp hsum', div_self hN]
    ring
  · have hcard : (S.card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS))
    field_simp
    linarith only [hsum']

theorem gt97_of_goldston_yildirim (h16 : claim_16) : claim_13 := by
  classical
  intro k hk
  obtain ⟨u, hu, h⟩ := h16 k 1 1 hk (by decide) (by decide)
  refine ⟨u, hu, fun w hw hbound => ?_⟩
  change Tendsto (fun N => gtAvg (gtMod N) (gtMajorant k w N)) gtPrimeLimit (nhds 1)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h4 := tendsto_atTop.1 hw 4
  filter_upwards [h w hw hbound ε hε, gt97Window_long k hk, h4] with N hEst hlength hw4
  let a : ℝ := gtEpsilon k * N.val
  let b : ℝ := 2 * gtEpsilon k * N.val
  let I : Set ℝ := Set.Icc a b
  let S := gt97Window k N
  have hN : 0 < (N.val : ℝ) := by exact_mod_cast N.property.pos
  have ha : 0 < a := mul_pos (gt97Epsilon_pos k) hN
  have hb : a ≤ b := by dsimp [a, b] at *; linarith only [ha]
  have hI : gtInterval I (gtR k N.val ^ (10 * 1 : ℕ)) := by
    refine ⟨Set.ordConnected_Icc, Set.nonempty_Icc.mpr hb, bddAbove_Icc, bddBelow_Icc, ?_⟩
    dsimp [I]
    rw [csInf_Icc hb, csSup_Icc hb]
    convert hlength using 1
    dsimp [a, b]
    ring
  have hcoef : (1 : ℝ) ≤ Real.sqrt (w N) / 2 := by
    have hs := Real.sqrt_le_sqrt (show (4 : ℝ) ≤ (w N : ℝ) by exact_mod_cast hw4)
    have hh : Real.sqrt (4 : ℝ) = 2 := by norm_num
    linarith only [hs, hh]
  have hsmall := hEst (fun _ _ => 1) (fun _ => 0) (fun _ => I)
    (fun _ _ => by simpa using hcoef) (fun _ => ⟨0, one_ne_zero⟩)
    (fun i i' hi => (hi (Subsingleton.elim i i')).elim) (fun _ => hI)
  simp only [Fin.prod_univ_one, Fin.sum_univ_one, one_mul, add_zero, pow_one] at hsmall
  rw [gt97PiOne (gtIntegerPoints I) (fun z =>
    gtTruncated (gtR k N.val) ((gtW (w N) : ℤ) * z + 1)^2), gt97AvgFinset_div] at hsmall
  change |gtAvgFinset (gtIntegerPoints (Set.Icc (gtEpsilon k * (N.val : ℝ))
    (2 * gtEpsilon k * (N.val : ℝ)))) (fun z =>
      gtTruncated (gtR k N.val) ((gtW (w N) : ℤ) * z + 1)^2 /
        gtMainTerm k N.val (w N)) - 1| < ε at hsmall
  rw [← gt97Window_map k hk N] at hsmall
  have hWin : gtAvgFinset ((gt97Window k N).map (gt97ValEmbedding N)) (fun z =>
      gtTruncated (gtR k N.val) ((gtW (w N) : ℤ) * z + 1)^2 / gtMainTerm k N.val (w N)) =
      gtAvgFinset S (gtMajorant k w N) := by
    unfold gtAvgFinset
    rw [Finset.sum_map, Finset.card_map]
    apply congrArg (fun y : ℝ => y / (S.card : ℝ))
    apply Finset.sum_congr rfl
    intro x hx
    exact (gt97Normalize k hk N w x (Finset.mem_filter.mp hx).2).symm
  rw [hWin] at hsmall
  have hcomp (x : gtMod N) (hx : x ∉ S) : gtMajorant k w N x = 1 := by
    have hbox : ¬ gtInBox k N.val x.val := by simpa [S, gt97Window] using hx
    simp only [gtMajorant, hbox, ite_false]
  have hfrac : (S.card : ℝ) / N.val ≤ 1 := by
    have hcard : S.card ≤ N.val := (Finset.card_le_univ S).trans_eq (ZMod.card _)
    exact (div_le_one hN).2 (by exact_mod_cast hcard)
  rw [Real.dist_eq, gt97Window_error N S (gtMajorant k w N) hcomp, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (S.card : ℝ) / N.val)]
  exact (mul_le_mul_of_nonneg_right hfrac (abs_nonneg _)).trans_lt (by simpa using hsmall)


noncomputable def gt97Coeff (R : ℝ) (d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d : ℝ) * Real.log (R / (d : ℝ))

noncomputable def gt97Indices (R : ℝ) : Finset ℕ := Finset.Icc 1 ⌊R⌋₊

noncomputable def gt97Density (W q : ℕ) : ℝ :=
  if W.Coprime q then 1 / (q : ℝ) else 0

noncomputable def gt97Quadratic (W : ℕ) (R : ℝ) : ℝ :=
  ∑ d ∈ gt97Indices R, ∑ e ∈ gt97Indices R,
    (gt97Coeff R d * gt97Coeff R e) * gt97Density W (d.lcm e)

theorem gt97_ico_card_error (a b v : ℤ) (hab : a ≤ b) {q : ℤ} (hq : 0 < q) :
    |(((Finset.Ico a b).filter fun x => x ≡ v [ZMOD q]).card : ℝ) -
      ((Finset.Ico a b).card : ℝ) / (q : ℝ)| ≤ 1 := by
  classical
  let U : ℚ := ((b : ℚ) - (v : ℚ)) / (q : ℚ)
  let L : ℚ := ((a : ℚ) - (v : ℚ)) / (q : ℚ)
  have hLU : L ≤ U := div_le_div_of_nonneg_right
    (sub_le_sub_right (by exact_mod_cast hab) (v : ℚ))
    (by exact_mod_cast hq.le)
  have hcard : (((Finset.Ico a b).filter fun x => x ≡ v [ZMOD q]).card : ℤ) =
      ⌈U⌉ - ⌈L⌉ := by
    rw [Int.Ico_filter_modEq_card a b hq v]
    change max (⌈U⌉ - ⌈L⌉) 0 = _
    exact max_eq_left (sub_nonneg.mpr (Int.ceil_mono hLU))
  have hN : ((Finset.Ico a b).card : ℤ) = b - a := by
    rw [Int.card_Ico, Int.toNat_of_nonneg (sub_nonneg.mpr hab)]
  have hDelta : ((U : ℚ) : ℝ) - (L : ℝ) = ((b - a : ℤ) : ℝ) / (q : ℝ) := by
    push_cast [U, L]
    rw [← sub_div]
    congr 1
    ring
  have hu₀ : (U : ℝ) ≤ (⌈U⌉ : ℤ) := by exact_mod_cast Int.le_ceil U
  have hu₁ : ((⌈U⌉ : ℤ) : ℝ) < (U : ℝ) + 1 := by exact_mod_cast Int.ceil_lt_add_one U
  have hl₀ : (L : ℝ) ≤ (⌈L⌉ : ℤ) := by exact_mod_cast Int.le_ceil L
  have hl₁ : ((⌈L⌉ : ℤ) : ℝ) < (L : ℝ) + 1 := by exact_mod_cast Int.ceil_lt_add_one L
  have hcardR : (((Finset.Ico a b).filter fun x => x ≡ v [ZMOD q]).card : ℝ) =
      ((⌈U⌉ : ℤ) : ℝ) - ((⌈L⌉ : ℤ) : ℝ) := by exact_mod_cast hcard
  have hNR : ((Finset.Ico a b).card : ℝ) = ((b - a : ℤ) : ℝ) := by exact_mod_cast hN
  rw [hcardR, hNR, ← hDelta]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem gt97_affine_residue (W q : ℕ) (hq : 0 < q) (hC : W.Coprime q) :
    ∃ v : ℤ, ∀ x : ℤ, (q : ℤ) ∣ (W : ℤ)*x+1 ↔ x ≡ v [ZMOD (q : ℤ)] := by
  obtain ⟨y, hy⟩ := Int.mod_coprime hC
  let v := -y
  have hv : (W : ℤ)*v + 1 ≡ 0 [ZMOD (q : ℤ)] := by
    have H := hy.neg.add_right 1
    simpa [v] using H
  refine ⟨v, fun x => ?_⟩
  rw [← Int.modEq_zero_iff_dvd]
  constructor
  · intro hx
    have H := Int.ModEq.add_right_cancel' 1 (hx.trans hv.symm)
    have H' := H.cancel_left_div_gcd (by exact_mod_cast hq)
    have hg : Int.gcd (q : ℤ) (W : ℤ) = 1 := by
      simpa [Int.gcd] using hC.symm.gcd_eq_one
    simpa [hg] using H'
  · intro hx
    exact ((hx.mul_left (W : ℤ)).add_right 1).trans hv

theorem gt97_affine_none (W q : ℕ) (hC : ¬ W.Coprime q) (x : ℤ) :
    ¬ (q : ℤ) ∣ (W : ℤ)*x+1 := by
  intro hx
  have hW : ((W.gcd q : ℕ) : ℤ) ∣ (W : ℤ)*x :=
    dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) x
  have hq : ((W.gcd q : ℕ) : ℤ) ∣ (W : ℤ)*x+1 :=
    (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)).trans hx
  have h1 : ((W.gcd q : ℕ) : ℤ) ∣ (1 : ℤ) := by simpa using dvd_sub hq hW
  exact hC (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp h1))

theorem gt97_affine_count_error (a b : ℤ) (hab : a ≤ b) (W q : ℕ) (hq : 0 < q) :
    |(((Finset.Ico a b).filter fun x => (q : ℤ) ∣ (W : ℤ)*x+1).card : ℝ) -
      ((Finset.Ico a b).card : ℝ) * gt97Density W q| ≤ 1 := by
  classical
  by_cases hC : W.Coprime q
  · obtain ⟨v, hv⟩ := gt97_affine_residue W q hq hC
    rw [gt97Density, ite_eq_left hC]
    simpa [hv, div_eq_mul_inv] using
      gt97_ico_card_error a b v hab (q := (q : ℤ)) (by exact_mod_cast hq)
  · have hEmpty : (Finset.Ico a b).filter (fun x => (q : ℤ) ∣ (W : ℤ)*x+1) = ∅ := by
      ext x
      simp [gt97_affine_none _ _ hC x]
    simp [hEmpty, gt97Density, hC]

theorem gt97_expand (R : ℝ) (z : ℤ) :
    gtTruncated R z ^ 2 = ∑ d ∈ gt97Indices R, ∑ e ∈ gt97Indices R,
      if ((d.lcm e : ℕ) : ℤ) ∣ z then gt97Coeff R d * gt97Coeff R e else 0 := by
  classical
  unfold gtTruncated gt97Indices gt97Coeff
  rw [pow_two]
  simp only [Finset.sum_filter]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  have he : ((d.lcm e : ℕ) : ℤ) ∣ z ↔ (d : ℤ) ∣ z ∧ (e : ℤ) ∣ z := by
    have hlcm : Int.lcm (d : ℤ) (e : ℤ) = d.lcm e := by simp [Int.lcm_def]
    rw [← hlcm]
    exact Int.coe_lcm_dvd_iff
  simp only [he]
  split_ifs <;> simp_all

theorem gt97_sum_expand (R : ℝ) (W : ℕ) (S : Finset ℤ) :
    (∑ x ∈ S, gtTruncated R ((W : ℤ)*x + 1) ^ 2) =
      ∑ d ∈ gt97Indices R, ∑ e ∈ gt97Indices R,
        (gt97Coeff R d * gt97Coeff R e) *
          ((S.filter fun x => ((d.lcm e : ℕ) : ℤ) ∣ (W : ℤ)*x+1).card : ℝ) := by
  classical
  simp only [gt97_expand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem gt97_finite_sum_error (R : ℝ) (W : ℕ) (a b : ℤ) (hab : a ≤ b) :
    |(∑ x ∈ Finset.Ico a b, gtTruncated R ((W : ℤ)*x+1)^2) -
      ((Finset.Ico a b).card : ℝ) * gt97Quadratic W R| ≤
      (∑ d ∈ gt97Indices R, |gt97Coeff R d|)^2 := by
  classical
  rw [gt97_sum_expand, gt97Quadratic, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro d hd
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e he
  have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
  have hepos : 0 < e := (Finset.mem_Icc.mp he).1
  have hq : 0 < d.lcm e := Nat.lcm_pos hdpos hepos
  have heq (u v t B : ℝ) : u * v * t - B * (u * v * gt97Density W (d.lcm e)) =
      u * v * (t - B * gt97Density W (d.lcm e)) := by ring
  rw [heq, abs_mul, abs_mul]
  exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (gt97_affine_count_error a b hab W _ hq)

theorem gt97_integerPoints_Ico (a b : ℝ) (hab : a ≤ b) :
    gtIntegerPoints (Set.Icc a b) = Finset.Ico ⌈a⌉ (⌊b⌋ + 1) := by
  ext z
  rw [gt97MemIntegerPoints _ _ hab, Set.mem_Icc, Finset.mem_Ico, Int.ceil_le]
  constructor
  · rintro ⟨h₁,h₂⟩
    have h := Int.le_floor.mpr h₂
    exact ⟨h₁, by omega⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨h₁, Int.le_floor.mp (by omega)⟩

theorem gt97_coeff_sum_le (R : ℝ) (hR : 1 ≤ R) :
    (∑ d ∈ gt97Indices R, |gt97Coeff R d|) ≤ R^2 := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hsize : ((gt97Indices R).card : ℝ) ≤ R := by
    have he : (gt97Indices R).card = ⌊R⌋₊ := by simp [gt97Indices, Nat.card_Icc]
    rw [he]
    exact Nat.floor_le hR0.le
  calc
    _ ≤ ∑ _d ∈ gt97Indices R, R := by
      apply Finset.sum_le_sum
      intro d hd
      have hd' := Finset.mem_Icc.mp hd
      have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd'.1
      have hd0 : 0 < (d : ℝ) := by linarith
      have hdR : (d : ℝ) ≤ R := (Nat.le_floor_iff hR0.le).mp hd'.2
      have hql : 1 ≤ R / (d : ℝ) := (one_le_div hd0).2 hdR
      have hqu : R / (d : ℝ) ≤ R := div_le_self hR0.le hd1
      have hlog0 := Real.log_nonneg hql
      unfold gt97Coeff
      rw [abs_mul, abs_of_nonneg hlog0]
      have hm : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      exact (mul_le_of_le_one_left hlog0 hm).trans
        ((Real.log_le_log (by positivity) hqu).trans (by linarith [Real.log_le_sub_one_of_pos hR0]))
    _ = ((gt97Indices R).card : ℝ) * R := by simp [nsmul_eq_mul]
    _ ≤ R^2 := by simpa [pow_two] using mul_le_mul_of_nonneg_right hsize hR0.le

theorem gt97_avg_error (R T : ℝ) (hR : 2 ≤ R) (hT : 1 ≤ T) (W : ℕ)
    (a b : ℝ) (hLen : R^10 ≤ b-a) :
    |gtAvgFinset (gtIntegerPoints (Set.Icc a b)) (fun x =>
        gtTruncated R ((W : ℤ)*x+1)^2 / T) - gt97Quadratic W R / T|
      ≤ 2 / R^6 := by
  have hR0 : 0 < R := by linarith
  have hT0 : 0 < T := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hB : a ≤ b := by linarith [pow_nonneg hR0.le 10]
  let p : ℤ := ⌈a⌉
  let q : ℤ := ⌊b⌋ + 1
  have h10 : (2 : ℝ) ≤ R^10 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hR (10 : ℕ)
    norm_num at h
    linarith
  have hq : b < (q : ℝ) := by simp [q, Int.lt_floor_add_one]
  have hp : (p : ℝ) < a+1 := Int.ceil_lt_add_one a
  have hpq : p ≤ q := by
    exact_mod_cast (by linarith only [h10, hLen, hq, hp] : (p : ℝ) ≤ q)
  rw [gt97_integerPoints_Ico a b hB]
  change |_ - _| ≤ _
  let S := Finset.Ico p q
  let n : ℝ := S.card
  have hnq : n = (q : ℝ) - (p : ℝ) := by
    have H : ((S.card : ℕ) : ℤ) = q-p := by
      dsimp [S]
      rw [Int.card_Ico, Int.toNat_of_nonneg (sub_nonneg.mpr hpq)]
    dsimp [n]
    rw [← Int.cast_sub]
    exact_mod_cast H
  have hn : R^10 / 2 ≤ n := by linarith only [hnq, hp, hq, hLen, h10]
  have hn0 : 0 < n := (by positivity : 0 < R^10 / 2).trans_le hn
  have hcoeff0 : 0 ≤ ∑ d ∈ gt97Indices R, |gt97Coeff R d| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hFin := (gt97_finite_sum_error R W p q hpq).trans
    (pow_le_pow_left₀ hcoeff0 (gt97_coeff_sum_le R hR1) 2)
  have hSplit : gtAvgFinset S (fun x => gtTruncated R ((W : ℤ)*x+1)^2 / T) =
      (∑ x ∈ S, gtTruncated R ((W : ℤ)*x+1)^2) / (n*T) := by
    unfold gtAvgFinset
    rw [← Finset.sum_div]
    change _ / T / n = _ / (n*T)
    simp only [div_eq_mul_inv, mul_inv_rev, ← mul_assoc]
  change |gtAvgFinset S _ - _| ≤ _
  rw [hSplit]
  have hEq : (∑ x ∈ S, gtTruncated R ((W : ℤ)*x+1)^2) / (n*T) -
      gt97Quadratic W R / T =
      ((∑ x ∈ S, gtTruncated R ((W : ℤ)*x+1)^2) - n*gt97Quadratic W R) / (n*T) := by
    field_simp
  rw [hEq, abs_div, abs_of_pos (mul_pos hn0 hT0)]
  have hnT : R^10 / 2 ≤ n * T := hn.trans (le_mul_of_one_le_right hn0.le hT)
  calc
    _ ≤ (R^2)^2 / (n*T) := div_le_div_of_nonneg_right hFin (by positivity)
    _ ≤ (R^2)^2 / (R^10 / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hnT
    _ = 2 / R^6 := by field_simp

theorem gt97_tendsto_fixed_to_slow (F : ℕ → gtPrimeMod → ℝ)
    (hF : ∀ w, Tendsto (F w) gtPrimeLimit (nhds 1)) :
    gtSlow (fun w => Tendsto (fun N => F (w N) N) gtPrimeLimit (nhds 1)) := by
  classical
  let good (N : gtPrimeMod) (j : ℕ) : Prop :=
    ∀ b ≤ j, dist (F b N) 1 < 1 / ((j : ℝ) + 1)
  let S (N : gtPrimeMod) := insert 0 ((Finset.range (N.val+1)).filter (good N))
  have hs (N : gtPrimeMod) : (S N).Nonempty := ⟨0, Finset.mem_insert_self ..⟩
  let cap (N : gtPrimeMod) : ℕ := (S N).max' (hs N)
  have hc : Tendsto cap gtPrimeLimit atTop := by
    refine tendsto_atTop.2 fun j => ?_
    have hN : ∀ᶠ N in gtPrimeLimit, j ≤ N.val := (gtEventuallyPrime _).2 ⟨j, fun _ h => h⟩
    have hG : ∀ᶠ N in gtPrimeLimit, good N j := by
      have H : ∀ᶠ N in gtPrimeLimit, ∀ b ∈ Finset.range (j+1),
          dist (F b N) 1 < 1/((j : ℝ)+1) :=
        (Filter.eventually_all_finset _).2 fun b _ =>
          Metric.tendsto_nhds.mp (hF b) _ (by positivity)
      exact H.mono fun N h b hb => h b (Finset.mem_range.mpr (Nat.lt_succ_of_le hb))
    filter_upwards [hN,hG] with N hN hG
    exact Finset.le_max' _ _ (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hN),hG⟩)))
  refine ⟨cap, hc, ?_⟩
  intro w _ hw
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨j,hj⟩ := exists_nat_gt (1/ε)
  have hj0 : 0 < j := by
    have h := (by positivity : 0 < (1:ℝ)/ε).trans hj
    exact_mod_cast h
  filter_upwards [hw, tendsto_atTop.1 hc j] with N hb hN
  have hm := Finset.max'_mem (S N) (hs N)
  have hg : good N (cap N) := by
    change cap N ∈ insert 0 ((Finset.range (N.val+1)).filter (good N)) at hm
    exact (Finset.mem_filter.mp ((Finset.mem_insert.mp hm).resolve_left (by omega))).2
  have hjN : 1/ε < (cap N : ℝ) + 1 := by
    have hcast : (j : ℝ) ≤ cap N := by exact_mod_cast hN
    linarith
  exact (hg (w N) hb).trans ((div_lt_iff₀ (by positivity)).2 (by
    have he := (div_lt_iff₀ hε).1 hjN
    linarith))


def gt97FixedQuadraticAsymptotic : Prop :=
  ∀ w : ℕ, Tendsto (fun R : ℝ =>
    gt97Quadratic (gtW w) R / ((gtW w : ℝ) * Real.log R / (gtW w).totient))
    atTop (nhds 1)

theorem gt97_of_fixed_quadratic (HQ : gt97FixedQuadraticAsymptotic) : claim_13 := by
  classical
  intro k hk
  let F (w : ℕ) (N : gtPrimeMod) :=
    gtAvg (gtMod N) (gtMajorant k (fun _ => w) N)
  apply gt97_tendsto_fixed_to_slow F
  intro w
  have hN : Tendsto (fun N : gtPrimeMod => (N.val : ℝ)) gtPrimeLimit atTop :=
    tendsto_natCast_atTop_atTop.comp Filter.tendsto_comap
  have hRt : Tendsto (fun N : gtPrimeMod => gtR k N.val) gtPrimeLimit atTop :=
    (tendsto_rpow_atTop (gt97Exponent_pos k hk)).comp hN
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hQ := Metric.tendsto_nhds.mp ((HQ w).comp hRt) (ε/2) (by positivity)
  have h2 := tendsto_atTop.1 hRt 2
  have he := tendsto_atTop.1 hRt (Real.exp 1)
  have hcut := tendsto_atTop.1 hRt (4/ε+1)
  filter_upwards [hQ, h2, he, hcut, gt97Window_long k hk] with N hQ h2 he hcut hLong
  let R := gtR k N.val
  let W := gtW w
  let T := gtMainTerm k N.val w
  let a : ℝ := gtEpsilon k * N.val
  let b : ℝ := 2 * gtEpsilon k * N.val
  let S := gt97Window k N
  have hW0 : 0 < (W : ℝ) := by exact_mod_cast gtW_pos w
  have hφ0 : 0 < (W.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (gtW_pos w)
  have hφ : (W.totient : ℝ) ≤ W := by exact_mod_cast Nat.totient_le W
  have hlog : 1 ≤ Real.log R := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) he
  have hT : 1 ≤ T := by
    change 1 ≤ (W : ℝ) * Real.log R / (W.totient : ℝ)
    apply (le_div_iff₀ hφ0).2
    rw [one_mul]
    exact hφ.trans (le_mul_of_one_le_right hW0.le hlog)
  have hb : R^10 ≤ b - a := by
    change gtR k N.val ^ (10 : ℕ) ≤ _
    convert hLong using 1
    dsimp [a,b]
    ring
  have hErr := gt97_avg_error R T h2 hT W a b hb
  change dist (gt97Quadratic W R / T) 1 < ε/2 at hQ
  rw [Real.dist_eq] at hQ
  have hR1 : 1 ≤ R := by linarith
  have hcut' : 4/ε < R^6 := by
    have hx : R ≤ R^6 := by
      simpa only [pow_one] using (pow_le_pow_right₀ hR1 (by decide : 1 ≤ (6:ℕ)))
    exact (by linarith only [hcut] : 4/ε < R).trans_le hx
  have hsmall : 2/R^6 < ε/2 := by
    have hx := (div_lt_iff₀ hε).1 hcut'
    apply (div_lt_iff₀ (by positivity)).2
    linarith
  have hWin : gtAvgFinset (gtIntegerPoints (Set.Icc a b)) (fun x =>
        gtTruncated R ((W : ℤ)*x+1)^2/T) = gtAvgFinset S (gtMajorant k (fun _ => w) N) := by
    change gtAvgFinset (gtIntegerPoints (Set.Icc (gtEpsilon k * (N.val : ℝ))
      (2 * gtEpsilon k * (N.val : ℝ)))) _ = _
    rw [← gt97Window_map k hk N]
    unfold gtAvgFinset
    rw [Finset.sum_map, Finset.card_map]
    apply congrArg (fun y : ℝ => y / (S.card : ℝ))
    apply Finset.sum_congr rfl
    intro x hx
    exact (gt97Normalize k hk N (fun _ => w) x (Finset.mem_filter.mp hx).2).symm
  rw [hWin] at hErr
  have hNear : |gtAvgFinset S (gtMajorant k (fun _ => w) N) - 1| < ε :=
    (abs_sub_le _ (gt97Quadratic W R/T) _).trans_lt (by linarith only [hErr,hQ,hsmall])
  have hcomp (x : gtMod N) (hx : x ∉ S) : gtMajorant k (fun _ => w) N x = 1 := by
    have hbox : ¬ gtInBox k N.val x.val := by simpa [S, gt97Window] using hx
    simp only [gtMajorant, hbox, ite_false]
  have hN0 : 0 < (N.val : ℝ) := by exact_mod_cast N.property.pos
  have hfrac : (S.card : ℝ) / N.val ≤ 1 := by
    have hcard : S.card ≤ N.val := (Finset.card_le_univ S).trans_eq (ZMod.card _)
    exact (div_le_one hN0).2 (by exact_mod_cast hcard)
  change dist (gtAvg (gtMod N) (gtMajorant k (fun _ => w) N)) 1 < ε
  rw [Real.dist_eq, gt97Window_error N S _ hcomp, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (S.card : ℝ) / N.val)]
  exact (mul_le_mul_of_nonneg_right hfrac (abs_nonneg _)).trans_lt (by simpa using hNear)

noncomputable def gt97DiagAtom (W : ℕ) (R : ℝ) (r d : ℕ) : ℝ :=
  if r ∣ d ∧ W.Coprime d then gt97Coeff R d / (d : ℝ) else 0

theorem gt97_totient_pair (R : ℝ) {d e : ℕ} (hd : d ∈ gt97Indices R) (he : e ∈ gt97Indices R) :
    (∑ r ∈ gt97Indices R, if r ∣ d ∧ r ∣ e then (r.totient : ℝ) else 0) = d.gcd e := by
  classical
  have hd' := Finset.mem_Icc.mp hd
  have hd0 : 0 < d := hd'.1
  have he0 : 0 < e := (Finset.mem_Icc.mp he).1
  have hg0 : 0 < d.gcd e := Nat.gcd_pos_of_pos_left _ hd0
  have hS : (gt97Indices R).filter (fun r => r ∣ d ∧ r ∣ e) = (d.gcd e).divisors := by
    ext r
    rw [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    refine ⟨fun h => ⟨h.2, hg0.ne'⟩, fun h => ⟨?_, h.1⟩⟩
    have hr0 : 0 < r := Nat.pos_of_dvd_of_pos h.1.1 hd0
    have hrD : r ≤ d := Nat.le_of_dvd hd0 h.1.1
    exact Finset.mem_Icc.mpr ⟨hr0, hrD.trans hd'.2⟩
  rw [← Finset.sum_filter, hS]
  exact_mod_cast Nat.sum_totient (d.gcd e)

theorem gt97_diag_pair (W : ℕ) (R : ℝ) {d e : ℕ} (hd : d ∈ gt97Indices R) (he : e ∈ gt97Indices R) :
    (gt97Coeff R d * gt97Coeff R e) * gt97Density W (d.lcm e) =
      ∑ r ∈ gt97Indices R, (r.totient : ℝ) * (gt97DiagAtom W R r d * gt97DiagAtom W R r e) := by
  classical
  have hd0 : 0 < d := (Finset.mem_Icc.mp hd).1
  have he0 : 0 < e := (Finset.mem_Icc.mp he).1
  have hc : W.Coprime (d.lcm e) ↔ W.Coprime d ∧ W.Coprime e :=
    ⟨fun h => ⟨h.coprime_dvd_right (Nat.dvd_lcm_left _ _),
      h.coprime_dvd_right (Nat.dvd_lcm_right _ _)⟩,
     fun h => (h.1.mul_right h.2).coprime_dvd_right (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))⟩
  unfold gt97Density
  by_cases hdW : W.Coprime d
  · by_cases heW : W.Coprime e
    · rw [ite_eq_left (hc.mpr ⟨hdW, heW⟩)]
      have hterm (r : ℕ) : (r.totient : ℝ) * (gt97DiagAtom W R r d * gt97DiagAtom W R r e) =
          (if r ∣ d ∧ r ∣ e then (r.totient : ℝ) else 0) *
            (gt97Coeff R d / (d : ℝ) * (gt97Coeff R e / (e : ℝ))) := by
        by_cases hr : r ∣ d ∧ r ∣ e
        · rw [gt97DiagAtom, ite_eq_left ⟨hr.1, hdW⟩, gt97DiagAtom,
            ite_eq_left ⟨hr.2, heW⟩, ite_eq_left hr]
        · rw [ite_eq_right hr]
          by_cases hrd : r ∣ d
          · have hre : ¬ r ∣ e := fun H => hr ⟨hrd,H⟩
            have hne : ¬ (r ∣ e ∧ W.Coprime e) := fun H => hre H.1
            rw [gt97DiagAtom, gt97DiagAtom, ite_eq_right hne]
            simp
          · have hnd : ¬ (r ∣ d ∧ W.Coprime d) := fun H => hrd H.1
            rw [gt97DiagAtom, ite_eq_right hnd]
            simp
      simp only [hterm]
      rw [← Finset.sum_mul, gt97_totient_pair R hd he]
      have hq : (d.lcm e : ℝ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos hd0 he0).ne'
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
      have heR : (e : ℝ) ≠ 0 := by exact_mod_cast he0.ne'
      have hh : (d.gcd e : ℝ) * (d.lcm e : ℝ) = (d : ℝ)*(e : ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm d e
      field_simp
      linear_combination -gt97Coeff R d * gt97Coeff R e * hh
    · have hnc : ¬ W.Coprime (d.lcm e) := fun h => heW (hc.mp h).2
      rw [ite_eq_right hnc]
      simp [gt97DiagAtom, heW]
  · have hnc : ¬ W.Coprime (d.lcm e) := fun h => hdW (hc.mp h).1
    rw [ite_eq_right hnc]
    simp [gt97DiagAtom, hdW]

theorem gt97_quadratic_diagonal (W : ℕ) (R : ℝ) :
    gt97Quadratic W R = ∑ r ∈ gt97Indices R, (r.totient : ℝ) *
      (∑ d ∈ gt97Indices R, gt97DiagAtom W R r d)^2 := by
  let S := gt97Indices R
  let f (r d e : ℕ) := (r.totient : ℝ) * (gt97DiagAtom W R r d * gt97DiagAtom W R r e)
  calc
    gt97Quadratic W R = ∑ d ∈ S, ∑ e ∈ S, ∑ r ∈ S, f r d e := by
      unfold gt97Quadratic
      exact Finset.sum_congr rfl fun _ hd => Finset.sum_congr rfl fun _ he => gt97_diag_pair W R hd he
    _ = ∑ d ∈ S, ∑ r ∈ S, ∑ e ∈ S, f r d e :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ r ∈ S, ∑ d ∈ S, ∑ e ∈ S, f r d e := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      rw [pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum, Finset.mul_sum]

noncomputable def gt97MobiusLog (W : ℕ) (R : ℝ) : ℝ :=
  ∑ d ∈ gt97Indices R, if W.Coprime d then gt97Coeff R d / (d : ℝ) else 0

def gt97MulEmbedding (r : ℕ) (hr : 0 < r) : ℕ ↪ ℕ :=
  ⟨fun m => r*m, by intro i j h; exact Nat.mul_left_cancel hr h⟩

theorem gt97MulEmbedding_apply (r : ℕ) (hr : 0 < r) (m : ℕ) :
    gt97MulEmbedding r hr m = r*m := rfl

theorem gt97_indices_mul (R : ℝ) (hR : 0 ≤ R) {r : ℕ} (hr : 0 < r) :
    (gt97Indices R).filter (fun d => r ∣ d) =
      (gt97Indices (R / (r : ℝ))).map (gt97MulEmbedding r hr) := by
  classical
  have hrR : (0:ℝ) < r := by exact_mod_cast hr
  have hdiv : 0 ≤ R / (r:ℝ) := div_nonneg hR hrR.le
  ext d
  simp only [gt97Indices, Finset.mem_filter, Finset.mem_map, Finset.mem_Icc,
    gt97MulEmbedding_apply]
  constructor
  · rintro ⟨⟨hd1,hdR⟩,⟨m,rfl⟩⟩
    refine ⟨m,⟨?_,?_⟩,rfl⟩
    · by_contra hm
      have : m = 0 := by omega
      simp [this] at hd1
    · apply (Nat.le_floor_iff hdiv).2
      apply (le_div_iff₀ hrR).2
      have H := (Nat.le_floor_iff hR).1 hdR
      simpa [Nat.cast_mul, mul_comm] using H
  · rintro ⟨m,⟨hm1,hmR⟩,rfl⟩
    refine ⟨⟨Nat.mul_pos hr hm1,?_⟩,dvd_mul_right _ _⟩
    apply (Nat.le_floor_iff hR).2
    have H := (le_div_iff₀ hrR).1 ((Nat.le_floor_iff hdiv).1 hmR)
    simpa [Nat.cast_mul, mul_comm] using H

theorem gt97_diag_inner (W : ℕ) (R : ℝ) (hR : 0 ≤ R) {r : ℕ} (hr : 0 < r)
    (hWr : W.Coprime r) :
    (∑ d ∈ gt97Indices R, gt97DiagAtom W R r d) =
      (ArithmeticFunction.moebius r : ℝ) / (r : ℝ) * gt97MobiusLog (W*r) (R/(r:ℝ)) := by
  classical
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr
  have hF : (∑ d ∈ gt97Indices R, gt97DiagAtom W R r d) =
      ∑ d ∈ (gt97Indices R).filter (fun d => r ∣ d),
        if W.Coprime d then gt97Coeff R d / (d : ℝ) else 0 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hrd : r ∣ d <;> by_cases hwd : W.Coprime d <;> simp [gt97DiagAtom, hrd, hwd]
  rw [hF, gt97_indices_mul R hR hr, Finset.sum_map, gt97MobiusLog, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hm0 : (0:ℝ) < m := by exact_mod_cast ((Finset.mem_Icc.mp hm).1 : 0 < m)
  have hmod : (W*r).Coprime m ↔ W.Coprime m ∧ r.Coprime m := by
    rw [Nat.coprime_mul_iff_left]
  have hWrm : W.Coprime (r*m) ↔ W.Coprime m := by
    rw [Nat.coprime_mul_iff_right]
    exact ⟨And.right, fun h => ⟨hWr,h⟩⟩
  simp only [gt97MulEmbedding_apply, hmod, hWrm]
  by_cases hWM : W.Coprime m
  · by_cases hRM : r.Coprime m
    · rw [ite_eq_left hWM, ite_eq_left ⟨hWM,hRM⟩]
      have hμ : ArithmeticFunction.moebius (r*m) = ArithmeticFunction.moebius r * ArithmeticFunction.moebius m :=
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hRM
      have hx : R / ((r : ℝ) * (m : ℝ)) = (R / (r : ℝ)) / (m : ℝ) := by ring
      simp only [gt97Coeff, hμ, Int.cast_mul, Nat.cast_mul, hx]
      ring
    · rw [ite_eq_left hWM, ite_eq_right (fun H : W.Coprime m ∧ r.Coprime m => hRM H.2)]
      have hμ := ArithmeticFunction.moebius_eq_zero_of_not_squarefree
        (fun hs : Squarefree (r*m) => hRM (Nat.coprime_of_squarefree_mul hs))
      simp [gt97Coeff, hμ]
  · rw [ite_eq_right hWM, ite_eq_right (fun H : W.Coprime m ∧ r.Coprime m => hWM H.1), mul_zero]

theorem gt97_quadratic_radial (W : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    gt97Quadratic W R = ∑ r ∈ (gt97Indices R).filter (fun r => W.Coprime r),
      (r.totient : ℝ) * ((ArithmeticFunction.moebius r : ℝ) / (r:ℝ))^2 *
        (gt97MobiusLog (W*r) (R/(r:ℝ)))^2 := by
  classical
  rw [gt97_quadratic_diagonal, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hW : W.Coprime r
  · rw [ite_eq_left hW, gt97_diag_inner W R hR ((Finset.mem_Icc.mp hr).1) hW, mul_pow]
    ring
  · rw [ite_eq_right hW]
    have H (d : ℕ) : gt97DiagAtom W R r d = 0 := by
      unfold gt97DiagAtom
      exact ite_eq_right fun h => hW (h.2.coprime_dvd_right h.1)
    simp [H]

noncomputable def gt97HarmonicRatio (R : ℝ) (n : ℕ) : ℝ :=
  (harmonic ⌊R / ((n : ℝ)+1)⌋₊ : ℝ) / Real.log R

theorem gt97_harmonic_ratio_limit (n : ℕ) :
    Tendsto (fun R => gt97HarmonicRatio R n) atTop (nhds 1) := by
  let d : ℝ := (n : ℝ)+1
  have hd : 0 < d := by dsimp [d]; positivity
  let D (R : ℝ) : ℝ := (harmonic ⌊R/d⌋₊ : ℝ) - Real.log R
  have hbounds : ∀ᶠ R : ℝ in atTop, -Real.log d ≤ D R ∧ D R ≤ 1-Real.log d := by
    filter_upwards [eventually_ge_atTop d] with R hR
    have hR0 := hd.trans_le hR
    have hL := log_le_harmonic_floor (R/d) (div_nonneg hR0.le hd.le)
    have hU := harmonic_floor_le_one_add_log (R/d) ((one_le_div hd).2 hR)
    rw [Real.log_div hR0.ne' hd.ne'] at hL hU
    change -Real.log d ≤ (harmonic ⌊R/d⌋₊ : ℝ) - Real.log R ∧
      (harmonic ⌊R/d⌋₊ : ℝ) - Real.log R ≤ 1 - Real.log d
    exact ⟨by linarith only [hL],by linarith only [hU]⟩
  have h₀ : Tendsto (fun R => D R / Real.log R) atTop (nhds 0) :=
    tendsto_bdd_div_atTop_nhds_zero (hbounds.mono fun _ => And.left)
      (hbounds.mono fun _ => And.right) Real.tendsto_log_atTop
  have h₁ : Tendsto (fun R => D R / Real.log R + 1) atTop (nhds 1) := by
    simpa using h₀.add (tendsto_const_nhds (x := (1:ℝ)))
  apply h₁.congr'
  filter_upwards [tendsto_atTop.1 Real.tendsto_log_atTop 1] with R hR
  have hn : Real.log R ≠ 0 := (zero_lt_one.trans_le hR).ne'
  unfold D gt97HarmonicRatio
  change ((harmonic ⌊R/d⌋₊ : ℝ) - Real.log R) / Real.log R + 1 =
    (harmonic ⌊R/d⌋₊ : ℝ) / Real.log R
  field_simp
  ring

theorem gt97_harmonic_ratio_bound (R : ℝ) (hR : 1 ≤ Real.log R) (hR0 : 0 ≤ R) (n : ℕ) :
    |gt97HarmonicRatio R n| ≤ 2 := by
  let d : ℝ := (n : ℝ)+1
  have hd : 1 ≤ d := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hd0 : 0 < d := zero_lt_one.trans_le hd
  have hlog : 0 < Real.log R := zero_lt_one.trans_le hR
  change |(harmonic ⌊R/d⌋₊ : ℝ) / Real.log R| ≤ _
  have h₀ : (0 : ℝ) ≤ harmonic ⌊R/d⌋₊ := by
    exact_mod_cast (show (0 : ℚ) ≤ harmonic ⌊R/d⌋₊ by unfold harmonic; positivity)
  rw [abs_of_nonneg (div_nonneg h₀ hlog.le)]
  by_cases hu : 1 ≤ R/d
  · apply (div_le_iff₀ hlog).2
    have hUpper := harmonic_floor_le_one_add_log (R/d) hu
    have hLe : R/d ≤ R := div_le_self hR0 hd
    have hLog := Real.log_le_log (zero_lt_one.trans_le hu) hLe
    linarith
  · rw [Nat.floor_eq_zero.mpr (lt_of_not_ge hu)]
    simp


theorem gt97_harmonic_convolution_limit (g : ℕ → ℝ) (hg : Summable (fun n => |g n|)) :
    Tendsto (fun R : ℝ =>
      (∑ n ∈ Finset.range ⌊R⌋₊, g n * (harmonic ⌊R / ((n : ℝ)+1)⌋₊ : ℝ)) / Real.log R)
      atTop (nhds (∑' n, g n)) := by
  have ht : Tendsto (fun R : ℝ => ∑' n : ℕ, g n * gt97HarmonicRatio R n)
      atTop (nhds (∑' n, g n)) := by
    apply tendsto_tsum_of_dominated_convergence (hg.mul_left (2:ℝ))
    · intro n
      simpa using (tendsto_const_nhds (x := g n)).mul (gt97_harmonic_ratio_limit n)
    · filter_upwards [tendsto_atTop.1 Real.tendsto_log_atTop 1,
        eventually_ge_atTop (0:ℝ)] with R hR hR0 n
      rw [Real.norm_eq_abs, abs_mul, mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left (gt97_harmonic_ratio_bound R hR hR0 n) (abs_nonneg _)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  rw [tsum_eq_sum (s := Finset.range ⌊R⌋₊)]
  · rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun n _ => by rw [gt97HarmonicRatio, mul_div_assoc]
  · intro n hn
    have hnR : ⌊R⌋₊ < n+1 := by
      have H : ¬ n < ⌊R⌋₊ := by simpa using hn
      omega
    have hl : R < (n:ℝ)+1 := by
      simpa using (Nat.floor_lt hR).mp hnR
    have hd : (0:ℝ) < (n:ℝ)+1 := by positivity
    rw [gt97HarmonicRatio, Nat.floor_eq_zero.mpr ((div_lt_one hd).2 hl)]
    simp

noncomputable def gt97Weight (W r : ℕ) : ℝ :=
  if W.Coprime r then (ArithmeticFunction.moebius r : ℝ)^2/(r.totient : ℝ) else 0

noncomputable def gt97Coord (W : ℕ) (R : ℝ) (r : ℕ) : ℝ :=
  gt97MobiusLog (W*r) (R/(r:ℝ)) / ((W*r : ℕ) / ((W*r).totient : ℝ))

theorem gt97_rescale_radial (W : ℕ) (hW : 0 < W) (R : ℝ) (hR : 0 ≤ R) :
    gt97Quadratic W R =
      ((W : ℝ)/(W.totient : ℝ))^2 *
      (∑ r ∈ gt97Indices R, gt97Weight W r * (gt97Coord W R r)^2) := by
  classical
  rw [gt97_quadratic_radial W R hR, Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hc : W.Coprime r
  · have hr0 : 0 < r := (Finset.mem_Icc.mp hr).1
    have hφW : 0 < W.totient := Nat.totient_pos.mpr hW
    have hφr : 0 < r.totient := Nat.totient_pos.mpr hr0
    have h0W : (W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
    have h0r : (r : ℝ) ≠ 0 := by exact_mod_cast hr0.ne'
    have h0φW : (W.totient : ℝ) ≠ 0 := by exact_mod_cast hφW.ne'
    have h0φr : (r.totient : ℝ) ≠ 0 := by exact_mod_cast hφr.ne'
    rw [ite_eq_left hc, gt97Weight, ite_eq_left hc, gt97Coord, Nat.totient_mul hc, Nat.cast_mul, Nat.cast_mul]
    field_simp
  · rw [ite_eq_right hc, gt97Weight, ite_eq_right hc, zero_mul, mul_zero]

theorem gt97_scaled_mass (a s : ℝ) (hs : 0 < s) (f : ℕ → ℝ)
    (h : Tendsto (fun R : ℝ => (∑ n ∈ gt97Indices R, f n)/Real.log R) atTop (nhds a)) :
    Tendsto (fun R : ℝ => (∑ n ∈ gt97Indices (R^s), f n)/Real.log R) atTop (nhds (s*a)) := by
  apply ((h.comp (tendsto_rpow_atTop hs)).const_mul s).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with R hR
  have hlog : Real.log R ≠ 0 := (Real.log_pos hR).ne'
  have hR0 : 0 < R := zero_lt_one.trans hR
  change s*((∑ n ∈ gt97Indices (R^s), f n)/Real.log (R^s)) = _
  rw [Real.log_rpow hR0]
  field_simp

theorem gt97_mass_tail (a s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (f : ℕ → ℝ)
    (h : Tendsto (fun R : ℝ => (∑ n ∈ gt97Indices R, f n)/Real.log R) atTop (nhds a)) :
    Tendsto (fun R : ℝ => (∑ n ∈ (gt97Indices R) \ (gt97Indices (R^s)), f n)/Real.log R)
      atTop (nhds (a-s*a)) := by
  classical
  apply (h.sub (gt97_scaled_mass a s hs f h)).congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
  have hRS : gt97Indices (R^s) ⊆ gt97Indices R := by
    intro n hn
    have hSS : R^s ≤ R := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR hs1
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,
      (Finset.mem_Icc.mp hn).2.trans (Nat.floor_mono hSS)⟩
  rw [← sub_div, Finset.sum_sdiff_eq_sub hRS]

theorem gt97_mass_squeeze (a : ℝ) (ha : 0 ≤ a) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (g : ℝ → ℕ → ℝ)
    (h : Tendsto (fun R : ℝ => (∑ n ∈ gt97Indices R, f n)/Real.log R) atTop (nhds a))
    (hG : ∃ C : ℝ, 0 < C ∧ ∀ᶠ R in atTop, ∀ n ∈ gt97Indices R, |g R n - 1| ≤ C)
    (hU : ∀ s : ℝ, 0 < s → s < 1 → ∀ η : ℝ, 0 < η →
      ∀ᶠ R in atTop, ∀ n ∈ gt97Indices (R^s), |g R n - 1| ≤ η) :
    Tendsto (fun R : ℝ => (∑ n ∈ gt97Indices R, f n * g R n)/Real.log R) atTop (nhds a) := by
  classical
  let F (R : ℝ) := (∑ n ∈ gt97Indices R, f n * g R n)/Real.log R
  let B (R : ℝ) := (∑ n ∈ gt97Indices R, f n)/Real.log R
  suffices hD : Tendsto (fun R => F R-B R) atTop (nhds 0) by
    simpa [F, B] using hD.add h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨C,hC,hGb⟩ := hG
  let δ : ℝ := min (1/2) (ε/(8*(C+1)*(a+1)))
  let s : ℝ := 1-δ
  let η : ℝ := ε/(4*(a+1))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ₂ : δ ≤ 1/2 := min_le_left _ _
  have hs : 0 < s := by dsimp [s]; linarith
  have hs1 : s < 1 := by dsimp [s]; linarith
  have hη : 0 < η := by dsimp [η]; positivity
  have htailLim : a-s*a < ε/(4*(C+1)) := by
    have h₀ : δ ≤ ε/(8*(C+1)*(a+1)) := min_le_right _ _
    have h₁ := (le_div_iff₀ (by positivity : (0:ℝ) < 8*(C+1)*(a+1))).1 h₀
    have h₂ : δ*(8*(C+1)*a) ≤ ε := by nlinarith [mul_nonneg hδ.le (show 0 ≤ 8*(C+1) by positivity)]
    have h₃ : (a-s*a) * (4*(C+1)) ≤ ε/2 := by dsimp [s]; nlinarith
    apply (lt_div_iff₀ (by positivity)).2
    linarith
  have htail := (gt97_mass_tail a s hs hs1.le f h).eventually (gt_mem_nhds htailLim)
  have hB := h.eventually (gt_mem_nhds (show a < a+1 by linarith))
  filter_upwards [eventually_gt_atTop (1:ℝ), hU s hs hs1 η hη, hGb, htail, hB]
    with R hR hU hGb htail hB
  let S := gt97Indices R
  let T := gt97Indices (R^s)
  have hRT : T ⊆ S := by
    intro n hn
    have hSS : R^s ≤ R := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR.le hs1.le
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,
      (Finset.mem_Icc.mp hn).2.trans (Nat.floor_mono hSS)⟩
  have hlog : 0 < Real.log R := Real.log_pos hR
  have hsmall : ∑ n ∈ T, f n * |g R n-1| ≤ (∑ n ∈ S, f n)*η := calc
    _ ≤ ∑ n ∈ T, f n * η := Finset.sum_le_sum fun n hn =>
      mul_le_mul_of_nonneg_left (hU n hn) (hf n)
    _ ≤ ∑ n ∈ S, f n * η := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hRT
      intro i _ _
      exact mul_nonneg (hf i) hη.le
    _ = _ := by rw [Finset.sum_mul]
  have hlarge : ∑ n ∈ S \ T, f n * |g R n-1| ≤ (∑ n ∈ S \ T, f n)*C := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun n hn =>
      mul_le_mul_of_nonneg_left (hGb n (Finset.mem_sdiff.mp hn).1) (hf n)
  have hdiff : F R - B R = (∑ n ∈ S, f n * (g R n-1))/Real.log R := by
    dsimp [F,B,S]
    rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [Real.dist_eq, sub_zero, hdiff, abs_div, abs_of_pos hlog]
  have hbound : |∑ n ∈ S, f n * (g R n-1)| ≤
      (∑ n ∈ S, f n)*η + (∑ n ∈ S \ T, f n)*C := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simp only [abs_mul, abs_of_nonneg (hf _)]
    rw [← Finset.sum_sdiff hRT]
    exact (add_le_add hlarge hsmall).trans_eq (add_comm _ _)
  have hdetail : ((∑ n ∈ S, f n)*η + (∑ n ∈ S \ T, f n)*C)/Real.log R < ε := by
    rw [add_div, mul_div_right_comm, mul_div_right_comm]
    have hs' : ((∑ n ∈ S, f n)/Real.log R)*η ≤ (a+1)*η :=
      mul_le_mul_of_nonneg_right hB.le hη.le
    have ht' : ((∑ n ∈ S \ T, f n)/Real.log R)*C ≤ (ε/(4*(C+1)))*C :=
      mul_le_mul_of_nonneg_right htail.le hC.le
    have hηeq : (a+1)*η=ε/4 := by dsimp [η]; field_simp
    have hCbd : (ε/(4*(C+1)))*C ≤ ε/4 := by
      have hz := mul_le_mul_of_nonneg_left (show C ≤ C+1 by linarith) (by positivity : 0 ≤ ε/(4*(C+1)))
      convert hz using 1
      field_simp
    linarith
  exact (div_le_div_of_nonneg_right hbound hlog.le).trans_lt hdetail

theorem gt97_fixed_quadratic_of_mobius
    (hMass : ∀ W : ℕ, 0 < W →
      Tendsto (fun R : ℝ => (∑ r ∈ gt97Indices R, gt97Weight W r) / Real.log R)
        atTop (nhds ((W.totient : ℝ) / W)))
    (hGlobal : ∀ W : ℕ, 0 < W → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ R in atTop, ∀ r ∈ gt97Indices R, |gt97Coord W R r| ≤ C)
    (hClose : ∀ W : ℕ, 0 < W → ∀ s : ℝ, 0 < s → s < 1 → ∀ η : ℝ, 0 < η →
      ∀ᶠ R in atTop, ∀ r ∈ gt97Indices (R^s), |gt97Coord W R r - 1| ≤ η) :
    gt97FixedQuadraticAsymptotic := by
  intro w
  let W := gtW w
  let A : ℝ := (W.totient : ℝ)/W
  let B : ℝ := (W : ℝ)/W.totient
  have hW : 0 < W := gtW_pos w
  have hW0 : 0 < (W : ℝ) := by exact_mod_cast hW
  have hφ0 : 0 < (W.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW
  have hMass' := gt97_mass_squeeze A (by dsimp [A]; positivity) (gt97Weight W)
    (fun n => by unfold gt97Weight; split <;> positivity)
    (fun R r => (gt97Coord W R r)^2) (hMass W hW) ?_ ?_
  · have hprod : B*A=1 := by dsimp [A,B]; field_simp
    rw [← hprod]
    apply (hMass'.const_mul B).congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with R hR
    have hr0 : 0 ≤ R := by linarith
    have hlog : Real.log R ≠ 0 := (Real.log_pos hR).ne'
    change B*((∑ r ∈ gt97Indices R, gt97Weight W r * (gt97Coord W R r)^2)/Real.log R) =
      gt97Quadratic W R/((W : ℝ)*Real.log R/(W.totient : ℝ))
    rw [gt97_rescale_radial W hW R hr0]
    dsimp [B]
    field_simp
    <;> ring
  · obtain ⟨C,hC,h⟩ := hGlobal W hW
    refine ⟨C^2+1,by positivity,?_⟩
    filter_upwards [h] with R h r hr
    have habs := pow_le_pow_left₀ (abs_nonneg _) (h r hr) 2
    rw [sq_abs] at habs
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg (sq_nonneg _), abs_one]
      linarith)
  · intro s hs hs' η hη
    let ρ := min 1 (η/3)
    have hρ : 0 < ρ := lt_min zero_lt_one (by positivity)
    filter_upwards [hClose W hW s hs hs' ρ hρ] with R h r hr
    let z := gt97Coord W R r
    have h₀ : |z-1| ≤ ρ := h r hr
    have h₂ : |z+1| ≤ 3 := by
      have hh := abs_add_le (z-1) (2:ℝ)
      have heq : z+1 = z-1+2 := by ring
      rw [heq]
      exact hh.trans (by
        have hρ₁ : ρ ≤ 1 := min_le_left _ _
        norm_num
        linarith only [h₀,hρ₁])
    change |z^2-1| ≤ η
    rw [show z^2-1=(z-1)*(z+1) by ring, abs_mul]
    have hρ₃ : ρ ≤ η/3 := min_le_right _ _
    calc
      _ ≤ ρ*3 := mul_le_mul h₀ h₂ (abs_nonneg _) hρ.le
      _ ≤ η := by linarith only [hρ₃]

noncomputable def gt97MassInv : ArithmeticFunction ℝ :=
  ⟨fun n => 1/(n:ℝ), by simp⟩

noncomputable def gt97MassMu : ArithmeticFunction ℝ :=
  ⟨fun n => (ArithmeticFunction.moebius n : ℝ)/(n:ℝ), by simp⟩

noncomputable def gt97MassAF (W : ℕ) : ArithmeticFunction ℝ :=
  ⟨gt97Weight W, by simp [gt97Weight]⟩

noncomputable def gt97MassDefect (W : ℕ) : ArithmeticFunction ℝ :=
  gt97MassAF W * gt97MassMu

theorem gt97Mass_mul_inv : gt97MassMu * gt97MassInv = 1 := by
  ext n
  have hconv := congrArg (fun f : ArithmeticFunction ℝ => f n)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  simp only [ArithmeticFunction.mul_apply] at hconv ⊢
  calc
    _ = (∑ ab ∈ n.divisorsAntidiagonal,
      (ArithmeticFunction.moebius ab.1 : ℝ) * (ArithmeticFunction.zeta ab.2 : ℝ))/(n:ℝ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro ab hab
      have hmul := (Nat.mem_divisorsAntidiagonal.mp hab).1
      have hna := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hab
      have hnb := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hab
      change (ArithmeticFunction.moebius ab.1 : ℝ)/(ab.1:ℝ) * (1/(ab.2:ℝ)) = _
      rw [ArithmeticFunction.zeta_apply_ne hnb, Nat.cast_one, mul_one, ← hmul, Nat.cast_mul]
      ring
    _ = (1 : ArithmeticFunction ℝ) n := by
      have hS : (∑ ab ∈ n.divisorsAntidiagonal,
          (ArithmeticFunction.moebius ab.1 : ℝ) * (ArithmeticFunction.zeta ab.2 : ℝ)) =
          (1 : ArithmeticFunction ℝ) n := by
        simpa only [ArithmeticFunction.intCoe_apply, ArithmeticFunction.natCoe_apply] using hconv
      rw [hS, ArithmeticFunction.one_apply]
      split_ifs with h
      · simp [h]
      · simp

theorem gt97Mass_recover (W : ℕ) : gt97MassDefect W * gt97MassInv = gt97MassAF W := by
  rw [gt97MassDefect, mul_assoc, gt97Mass_mul_inv, mul_one]

theorem gt97Mass_mu_mult : gt97MassMu.IsMultiplicative := by
  refine ⟨by simp [gt97MassMu],?_⟩
  intro x y hxy
  change (ArithmeticFunction.moebius (x*y) : ℝ)/(↑(x*y) : ℝ) =
    ((ArithmeticFunction.moebius x : ℝ)/(x:ℝ))*((ArithmeticFunction.moebius y : ℝ)/(y:ℝ))
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hxy, Int.cast_mul, Nat.cast_mul]
  ring

theorem gt97Mass_weight_mult (W : ℕ) : (gt97MassAF W).IsMultiplicative := by
  refine ⟨by simp [gt97MassAF,gt97Weight],?_⟩
  intro x y hxy
  change gt97Weight W (x*y) = gt97Weight W x*gt97Weight W y
  by_cases hx : W.Coprime x
  · by_cases hy : W.Coprime y
    · have h : W.Coprime (x*y) := Nat.coprime_mul_iff_right.mpr ⟨hx,hy⟩
      simp only [gt97Weight, ite_eq_left h, ite_eq_left hx, ite_eq_left hy,
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hxy,Int.cast_mul,
        Nat.totient_mul hxy,Nat.cast_mul,mul_pow,mul_div_mul_comm]
    · have h : ¬ W.Coprime (x*y) := fun h => hy (Nat.coprime_mul_iff_right.mp h).2
      simp only [gt97Weight, ite_eq_right h, ite_eq_left hx, ite_eq_right hy, mul_zero]
  · have h : ¬ W.Coprime (x*y) := fun h => hx (Nat.coprime_mul_iff_right.mp h).1
    simp only [gt97Weight, ite_eq_right h, ite_eq_right hx, zero_mul]

theorem gt97Mass_defect_mult (W : ℕ) : (gt97MassDefect W).IsMultiplicative :=
  (gt97Mass_weight_mult W).mul gt97Mass_mu_mult

theorem gt97Mass_mu_pow_gt_one (p j : ℕ) (hp : p.Prime) (hj : 1 < j) :
    gt97MassMu (p^j) = 0 := by
  simp [gt97MassMu, ArithmeticFunction.moebius_apply_prime_pow hp (by omega : j ≠ 0),
    (show j ≠ 1 from by omega)]

theorem gt97Mass_weight_pow_gt_one (W p j : ℕ) (hp : p.Prime) (hj : 1 < j) :
    gt97MassAF W (p^j) = 0 := by
  simp [gt97MassAF, gt97Weight, ArithmeticFunction.moebius_apply_prime_pow hp (by omega : j ≠ 0),
    (show j ≠ 1 from by omega)]

theorem gt97Mass_weight_prime (W p : ℕ) (hp : p.Prime) :
    gt97MassAF W p = if p ∣ W then 0 else 1/((p:ℝ)-1) := by
  change gt97Weight W p = _
  have hiff : W.Coprime p ↔ ¬p ∣ W :=
    Nat.coprime_comm.trans hp.coprime_iff_not_dvd
  unfold gt97Weight
  simp only [hiff, ArithmeticFunction.moebius_apply_prime hp, Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le]
  push_cast
  split_ifs <;> norm_num at *

theorem gt97Mass_defect_pow_rec (W p j : ℕ) (hp : p.Prime) :
    gt97MassDefect W (p^(j+1)) = gt97MassAF W (p^(j+1)) - gt97MassAF W (p^j)/(p:ℝ) := by
  classical
  unfold gt97MassDefect
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal'
    (fun a b => gt97MassAF W a * gt97MassMu b), Nat.sum_divisors_prime_pow hp]
  have hsmall : ({0,1} : Finset ℕ) ⊆ Finset.range (j+1+1) := by
    intro a ha
    simp at ha
    rcases ha with rfl|rfl <;> exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_subset hsmall (f := fun i => gt97MassAF W (p^(j+1)/(p^i)) * gt97MassMu (p^i))]
  · have hdiv : p^(j+1)/p = p^j := by rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
    have hm0 : gt97MassMu 1 = 1 := gt97Mass_mu_mult.1
    have hm1 : gt97MassMu p = -(1/(p:ℝ)) := by simp [gt97MassMu, ArithmeticFunction.moebius_apply_prime hp, neg_div]
    rw [Finset.sum_pair (by decide)]
    simp [pow_zero, Nat.div_one, pow_one, hm0, hm1, hdiv, sub_eq_add_neg, div_eq_mul_inv]
  · intro i hi hin
    have hi' : 1 < i := by simp at hin; omega
    rw [gt97Mass_mu_pow_gt_one p i hp hi', mul_zero]

theorem gt97Mass_defect_one (W : ℕ) : gt97MassDefect W 1 = 1 :=
  (gt97Mass_defect_mult W).1

theorem gt97Mass_defect_prime (W p : ℕ) (hp : p.Prime) :
    gt97MassDefect W p = if p ∣ W then -(1/(p:ℝ)) else 1/((p:ℝ)*((p:ℝ)-1)) := by
  have h := gt97Mass_defect_pow_rec W p 0 hp
  simp only [zero_add,pow_zero,pow_one,(gt97Mass_weight_mult W).1,gt97Mass_weight_prime W p hp] at h
  rw [h]
  by_cases hpW : p ∣ W
  · simp [hpW]
  · have hpR : (1:ℝ) < (p:ℝ) := by exact_mod_cast hp.one_lt
    have hz : (p:ℝ) ≠ 0 := by linarith
    have hz' : (p:ℝ)-1 ≠ 0 := by linarith
    rw [ite_eq_right hpW, ite_eq_right hpW]
    field_simp
    ring

theorem gt97Mass_defect_square (W p : ℕ) (hp : p.Prime) :
    gt97MassDefect W (p^2) = if p ∣ W then 0 else -(1/((p:ℝ)*((p:ℝ)-1))) := by
  have h := gt97Mass_defect_pow_rec W p 1 hp
  simp only [show 1+1= (2:ℕ) by decide, pow_one,
    gt97Mass_weight_pow_gt_one W p 2 hp (by decide), gt97Mass_weight_prime W p hp] at h
  rw [h]
  split_ifs <;> simp [div_eq_mul_inv, mul_comm (p:ℝ), mul_comm ((p:ℝ)⁻¹)]

theorem gt97Mass_defect_pow_large (W p j : ℕ) (hp : p.Prime) (hj : 2 < j) :
    gt97MassDefect W (p^j) = 0 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [gt97Mass_defect_pow_rec W p i hp, gt97Mass_weight_pow_gt_one W p (i+1) hp (by omega),
    gt97Mass_weight_pow_gt_one W p i hp (by omega)]
  simp


theorem gt97Mass_local_eval (W p : ℕ) (hp : p.Prime) (F : ℝ → ℝ) (hF : F 0 = 0) :
    HasSum (fun j : ℕ => F (gt97MassDefect W (p^j)))
      (F 1 + F (gt97MassDefect W p) + F (gt97MassDefect W (p^2))) := by
  have h : HasSum (fun j : ℕ => F (gt97MassDefect W (p^j)))
      (∑ j ∈ Finset.range 3, F (gt97MassDefect W (p^j))) :=
    hasSum_sum_of_ne_finset_zero (s := Finset.range 3)
    (f := fun j : ℕ => F (gt97MassDefect W (p^j))) (by
      intro j hj
      have hj' : 2 < j := by simp only [Finset.mem_range] at hj; omega
      rw [gt97Mass_defect_pow_large W p j hp hj',hF])
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    gt97Mass_defect_one] using h

theorem gt97Mass_local_tsum (W p : ℕ) (hp : p.Prime) :
    (∑' j : ℕ, gt97MassDefect W (p^j)) = if p ∣ W then 1-1/(p:ℝ) else 1 := by
  have h := (gt97Mass_local_eval W p hp id rfl).tsum_eq
  simp only [id_eq] at h
  rw [h]
  change 1 + gt97MassDefect W p + gt97MassDefect W (p^2) = _
  rw [gt97Mass_defect_prime W p hp, gt97Mass_defect_square W p hp]
  split_ifs <;> ring

noncomputable def gt97MassMajor (W p : ℕ) : ℝ :=
  (if p ∈ W.primeFactors then 1 else 0) + 4*(1/(p:ℝ)^2)

theorem gt97Mass_major_nonneg (W p : ℕ) : 0 ≤ gt97MassMajor W p := by
  unfold gt97MassMajor
  positivity

theorem gt97Mass_major_summable (W : ℕ) : Summable (gt97MassMajor W) := by
  have hfin : Summable (fun p : ℕ => (if p ∈ W.primeFactors then 1 else 0) : ℕ → ℝ) :=
    summable_of_ne_finset_zero (s := W.primeFactors) (by intro p hp; simp [hp])
  have hinf : Summable (fun p : ℕ => (1:ℝ)/(p:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
  exact hfin.add (hinf.mul_left 4)

theorem gt97Mass_local_abs_bound (W p : ℕ) (hW : W ≠ 0) (hp : p.Prime) :
    (∑' j : ℕ, ‖gt97MassDefect W (p^j)‖) ≤ 1 + gt97MassMajor W p := by
  rw [(gt97Mass_local_eval W p hp (fun x : ℝ => ‖x‖) norm_zero).tsum_eq,
    gt97Mass_defect_prime W p hp, gt97Mass_defect_square W p hp]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1 : (0 : ℝ) < (p : ℝ)-1 := by linarith
  unfold gt97MassMajor
  by_cases hpd : p ∣ W
  · have hmem : p ∈ W.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpd,hW⟩
    simp only [ite_eq_left hpd, ite_eq_left hmem, norm_one, norm_zero, add_zero, norm_neg,
      Real.norm_of_nonneg (one_div_nonneg.mpr hp0.le)]
    have hle : 1/(p:ℝ) ≤ 1 := (div_le_one hp0).2 (by linarith)
    linarith [(by positivity : 0 ≤ 4*(1/(p:ℝ)^2))]
  · have hmem : p ∉ W.primeFactors := fun h => hpd (Nat.mem_primeFactors.mp h).2.1
    have hd := mul_pos hp0 hp1
    simp only [ite_eq_right hpd, ite_eq_right hmem, norm_one, norm_neg, zero_add,
      Real.norm_of_nonneg (one_div_nonneg.mpr hd.le)]
    have hle : 2/((p:ℝ)*((p:ℝ)-1)) ≤ 4*(1/(p:ℝ)^2) := by
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ hd (sq_pos_of_pos hp0)).2
      nlinarith [mul_nonneg (show 0 ≤ (p:ℝ)-2 by linarith) hp0.le]
    have hh : 2 / ((p:ℝ)*((p:ℝ)-1)) = (1/((p:ℝ)*((p:ℝ)-1))) + (1/((p:ℝ)*((p:ℝ)-1))) := by ring
    rw [hh] at hle
    linarith

theorem gt97Mass_defect_summable (W : ℕ) (hW : W ≠ 0) :
    Summable (fun n => ‖gt97MassDefect W n‖) := by
  classical
  let f : ℕ → ℝ := gt97MassDefect W
  have hf0 : f 0 = 0 := ArithmeticFunction.map_zero
  have hf₁ : f 1 = 1 := gt97Mass_defect_one W
  have hm {m n : ℕ} (h : m.Coprime n) : f (m*n) = f m*f n :=
    (gt97Mass_defect_mult W).2 h
  have hg (p : ℕ) (hp : p.Prime) : Summable (fun j : ℕ => ‖‖f (p^j)‖‖) := by
    simpa only [norm_norm] using (gt97Mass_local_eval W p hp (fun x : ℝ => ‖x‖) norm_zero).summable
  have hnon (n : ℕ) : 0 ≤ gt97MassMajor W n := gt97Mass_major_nonneg W n
  apply summable_of_sum_range_le (c := Real.exp (∑' p : ℕ, gt97MassMajor W p)) (fun _ => norm_nonneg _)
  intro N
  have hE := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := fun n => ‖f n‖) (by rw [hf₁,norm_one])
    (fun h => by rw [hm h,norm_mul]) (fun {p} hp => hg p hp) N
  have hN : ∀ n ∈ (Finset.range N).erase 0, n ∈ N.smoothNumbers := by
    intro n hn
    have h := Finset.mem_erase.mp hn
    exact Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero h.1) (Finset.mem_range.mp h.2)
  calc
    _ = ∑ n ∈ (Finset.range N).erase 0, ‖f n‖ := by
      symm
      by_cases h0 : 0 ∈ Finset.range N
      · have hh := Finset.sum_erase_add (Finset.range N) (fun n => ‖f n‖) h0
        simpa only [hf0,norm_zero,add_zero] using hh
      · rw [Finset.erase_eq_of_notMem h0]
    _ = ∑ n ∈ ((Finset.range N).erase 0).subtype (fun n => n ∈ N.smoothNumbers), ‖f n‖ :=
      (Finset.sum_subtype_of_mem (fun n => ‖f n‖) hN).symm
    _ ≤ ∑' n : N.smoothNumbers, ‖f n‖ :=
      hE.1.of_norm.sum_le_tsum _ (fun _ _ => norm_nonneg _)
    _ = ∏ p ∈ N.primesBelow, ∑' j : ℕ, ‖f (p^j)‖ := hE.2.tsum_eq
    _ ≤ ∏ p ∈ N.primesBelow, (1+gt97MassMajor W p) :=
      Finset.prod_le_prod₀ (fun _ _ => tsum_nonneg (fun _ => norm_nonneg _))
        (fun _ hp => gt97Mass_local_abs_bound W _ hW (Nat.prime_of_mem_primesBelow hp))
    _ ≤ Real.exp (∑ p ∈ N.primesBelow, gt97MassMajor W p) :=
      Real.prod_one_add_le_exp_sum _ hnon
    _ ≤ _ := Real.exp_le_exp.mpr ((gt97Mass_major_summable W).sum_le_tsum _ (fun p _ => hnon p))

theorem gt97Mass_prime_ratio_prod (W : ℕ) (hW : W ≠ 0) :
    (∏ p ∈ W.primeFactors, (1-1/(p:ℝ))) = (W.totient : ℝ)/(W:ℝ) := by
  have hf (p : ℕ) (hp : p ∈ W.primeFactors) :
      1-1/(p:ℝ) = ((p-1 : ℕ) : ℝ)/(p:ℝ) := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hz : (p:ℝ) ≠ 0 := by exact_mod_cast hpr.ne_zero
    rw [Nat.cast_sub hpr.one_lt.le]
    push_cast
    field_simp
  rw [Finset.prod_congr rfl hf, Finset.prod_div_distrib]
  have hP : 0 < ∏ p ∈ W.primeFactors, (p:ℝ) :=
    Finset.prod_pos (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
  have hW' : 0 < (W:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hW
  apply (div_eq_div_iff hP.ne' hW'.ne').2
  have hh := Nat.totient_mul_prod_primeFactors W
  have ht : (∏ p ∈ W.primeFactors, (p-1))*W = W.totient*(∏ p ∈ W.primeFactors, p) := by rw [mul_comm _ W,hh]
  have htr := congrArg (fun n : ℕ => (n:ℝ)) ht
  push_cast only [Nat.cast_mul,Nat.cast_prod] at htr
  exact htr

theorem gt97Mass_defect_tsum (W : ℕ) (hW : W ≠ 0) :
    (∑' n, gt97MassDefect W n) = (W.totient : ℝ)/(W:ℝ) := by
  classical
  have ht := (gt97Mass_defect_mult W).eulerProduct (gt97Mass_defect_summable W hW)
  have he : ∀ᶠ N : ℕ in atTop, (∏ p ∈ N.primesBelow, ∑' j : ℕ, gt97MassDefect W (p^j)) =
      (W.totient : ℝ)/(W:ℝ) := by
    filter_upwards [eventually_gt_atTop W] with N hN
    have hsub : W.primeFactors ⊆ N.primesBelow := by
      intro p hp
      have hh := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primesBelow.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hW) hh.2.1).trans_lt hN,hh.1⟩
    rw [← Finset.prod_subset hsub (f := fun p => ∑' j : ℕ, gt97MassDefect W (p^j))]
    · rw [← gt97Mass_prime_ratio_prod W hW]
      apply Finset.prod_congr rfl
      intro p hp
      have hh := Nat.mem_primeFactors.mp hp
      rw [gt97Mass_local_tsum W p hh.1, ite_eq_left hh.2.1]
    · intro p hp hpn
      have hh := Nat.prime_of_mem_primesBelow hp
      have hn : ¬p ∣ W := fun h => hpn (Nat.mem_primeFactors.mpr ⟨hh,h,hW⟩)
      rw [gt97Mass_local_tsum W p hh, ite_eq_right hn]
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (he.mono fun _ h => h.symm))

theorem gt97Mass_range_succ_sum (f : ℕ → ℝ) (N : ℕ) :
    (∑ x ∈ Finset.range N, f (x+1)) = ∑ n ∈ Finset.Ioc 0 N, f n := by
  classical
  apply Finset.sum_bij (fun x _ => x+1)
  · intro x hx
    simp only [Finset.mem_range] at hx
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  · intro a _ b _ hab
    omega
  · intro n hn
    have hn' := Finset.mem_Ioc.mp hn
    exact ⟨n-1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro a _
    rfl

theorem gt97Mass_harmonic_eq (N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N, gt97MassInv n) = (harmonic N : ℝ) := by
  rw [← gt97Mass_range_succ_sum]
  unfold harmonic
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  exact Finset.sum_congr rfl (fun n _ => by simp [gt97MassInv,one_div])

theorem gt97Mass_finite (W : ℕ) (R : ℝ) :
    (∑ n ∈ gt97Indices R, gt97Weight W n) =
      ∑ n ∈ Finset.range ⌊R⌋₊, gt97MassDefect W (n+1) *
        (harmonic ⌊R/((n:ℝ)+1)⌋₊ : ℝ) := by
  classical
  have hI : gt97Indices R = Finset.Ioc 0 ⌊R⌋₊ := by
    ext n
    simp only [gt97Indices, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hI]
  change (∑ n ∈ Finset.Ioc 0 ⌊R⌋₊, gt97MassAF W n) = _
  rw [← gt97Mass_recover W, ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  rw [← gt97Mass_range_succ_sum (fun n => gt97MassDefect W n *
      (∑ m ∈ Finset.Ioc 0 (⌊R⌋₊/n), gt97MassInv m))]
  apply Finset.sum_congr rfl
  intro n hn
  rw [gt97Mass_harmonic_eq, ← Nat.floor_div_natCast]
  push_cast
  rfl

theorem gt97_mass_limit (W : ℕ) (hW : 0 < W) :
    Tendsto (fun R : ℝ => (∑ n ∈ gt97Indices R, gt97Weight W n)/Real.log R)
      atTop (nhds ((W.totient : ℝ)/(W:ℝ))) := by
  have hnorm := gt97Mass_defect_summable W hW.ne'
  have habs : Summable (fun n : ℕ => |gt97MassDefect W (n+1)|) := by
    have hs := (summable_nat_add_iff 1).2 hnorm
    simpa only [Real.norm_eq_abs] using hs
  have hlimit := gt97_harmonic_convolution_limit (fun n => gt97MassDefect W (n+1)) habs
  have ht : (∑' n : ℕ, gt97MassDefect W (n+1)) = ∑' n, gt97MassDefect W n := by
    have hs := hnorm.of_norm
    simpa only [ArithmeticFunction.map_zero, zero_add, Finset.sum_range_one] using (hs.sum_add_tsum_nat_add 1)
  rw [ht,gt97Mass_defect_tsum W hW.ne'] at hlimit
  exact hlimit.congr (fun R => by rw [gt97Mass_finite])



open scoped ArithmeticFunction.Moebius

noncomputable def gt97Mertens (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, (μ n : ℝ)

theorem gt97_zeta_inv_LSeries {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (μ n : ℂ)) s = (riemannZeta s)⁻¹ := by
  exact eq_inv_of_mul_eq_one_right <|
    LSeries_one_eq_riemannZeta hs ▸ LSeries_one_mul_Lseries_moebius hs

theorem gt97_zeta_regularized_nonzero {s : ℂ} (hs : 1 ≤ s.re) :
    riemannZeta₁ s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | h
  · simp
  · have hz := riemannZeta_ne_zero_of_one_le_re hs
    rw [riemannZeta_eq_inv_sub_mul h] at hz
    exact right_ne_zero_of_mul hz

theorem gt97_tendsto_one_add_mobius_div :
    Tendsto (fun x : ℝ => (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, ((1 : ℝ) + μ n)) / x) atTop (nhds 1) := by
  refine WienerIkehara.tendsto_sum_div (C := 2)
      (G := fun s => riemannZeta₀ s + (s - 1) * (riemannZeta₁ s)⁻¹)
      (fun n => ?_) ?_ (fun s hs => ?_) (fun n => ?_)
  · calc
      _ ≤ ∑ _ ∈ Finset.range n, (2 : ℝ) := Finset.sum_le_sum fun i _ => by
        have h : |(μ i : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := i)
        linarith only [(abs_le.mp h).2]
      _ = _ := by simp [mul_comm]
  · exact .add differentiable_riemannZeta₀.continuous.continuousOn <|
      .mul (by fun_prop) (differentiable_riemannZeta₁.continuous.continuousOn.inv₀
      fun _ hs => gt97_zeta_regularized_nonzero hs)
  · have H : (fun n : ℕ => Complex.ofReal (1 + μ n)) = 1 + fun n => (μ n : ℂ) := by
      push_cast
      funext
      simp
    rw [H]
    have hsR : 1 < s.re := hs
    change riemannZeta₀ s + (s - 1) * (riemannZeta₁ s)⁻¹ =
      LSeries (1 + fun n : ℕ => (μ n : ℂ)) s - 1 / (s - 1)
    rw [LSeries_add, LSeries_one_eq_riemannZeta hsR, gt97_zeta_inv_LSeries hsR]
    · have hs' : s ≠ 1 := by rintro rfl; simp at hs
      rw [inv_riemannZeta_eq_sub_mul_of_ne_one hs', riemannZeta_eq_inv_sub_add hs', one_div]
      ring
    · exact LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (by simp) hs
    · exact ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
  · have h : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
    change (0 : ℝ) ≤ 1 + (μ n : ℝ)
    linarith only [(abs_le.mp h).1]

theorem gt97_mertens_div_atTop : Tendsto (fun x : ℝ => gt97Mertens x / x) atTop (nhds 0) := by
  have H : Tendsto (fun x : ℝ => ((⌊x⌋₊ : ℝ) + 1) / x) atTop (nhds 1) := by
    convert ((tendsto_nat_floor_div_atTop (R := ℝ)).add tendsto_inv_atTop_zero).congr' ?_
    · simp
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      simp [add_div, one_div]
  have K := gt97_tendsto_one_add_mobius_div.sub H
  rw [sub_self] at K
  refine K.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp [← sub_div, Finset.sum_add_distrib, gt97Mertens]

theorem gt97_sum_range_diff (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (f (i+1)-f i)) = f n-f 0 := by
  induction n with
  | zero => simp
  | succ n hn =>
    rw [Finset.sum_range_succ, hn]
    ring

theorem gt97_sum_Ioc_diff (f : ℕ → ℝ) {m n : ℕ} (hmn : m < n) :
    (∑ i ∈ Finset.Ioc m (n-1), (f (i+1)-f i)) = f n-f (m+1) := by
  have he : Finset.Ioc m (n-1) = Finset.Ico (m+1) n := by
    ext i
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [he, Finset.sum_Ico_eq_sum_range]
  let F := fun i => f ((m+1)+i)
  have h := gt97_sum_range_diff F (n-(m+1))
  have hn : m+1+(n-(m+1))=n := by omega
  dsimp [F] at h
  rw [hn] at h
  simpa only [Nat.add_assoc] using h

theorem gt97_mono_abel_bound (f g : ℕ → ℝ) (m n : ℕ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : ∀ i ∈ Finset.Ioc m n, |f i| ≤ B)
    (hG : ∀ i ∈ Finset.Icc m n, |∑ k ∈ Finset.range (i+1), g k| ≤ A)
    (hMono : ∀ i ∈ Finset.Ioc m (n-1), f i ≤ f (i+1)) :
    |∑ i ∈ Finset.Ioc m n, f i * g i| ≤ 4*A*B := by
  by_cases h : m < n
  · rw [show (∑ i ∈ Finset.Ioc m n, f i * g i) = (∑ i ∈ Finset.Ioc m n, f i • g i) from rfl,
      Finset.sum_Ioc_by_parts f g h]
    simp only [smul_eq_mul]
    have hmemN : n ∈ Finset.Ioc m n := Finset.mem_Ioc.mpr ⟨h,le_rfl⟩
    have hmemM : m+1 ∈ Finset.Ioc m n := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    have hfirst : |f n * ∑ k ∈ Finset.range (n+1), g k| ≤ B*A := by
      rw [abs_mul]
      exact mul_le_mul (hF n hmemN) (hG n (Finset.mem_Icc.mpr ⟨h.le,le_rfl⟩)) (abs_nonneg _) hB
    have hsecond : |f (m+1) * ∑ k ∈ Finset.range (m+1), g k| ≤ B*A := by
      rw [abs_mul]
      exact mul_le_mul (hF (m+1) hmemM) (hG m (Finset.mem_Icc.mpr ⟨le_rfl,h.le⟩)) (abs_nonneg _) hB
    have htail : |∑ i ∈ Finset.Ioc m (n-1), (f (i+1)-f i) *
        ∑ k ∈ Finset.range (i+1), g k| ≤ (2*B)*A := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ i ∈ Finset.Ioc m (n-1), (f (i+1)-f i)*A := by
          apply Finset.sum_le_sum
          intro i hi
          have his := Finset.mem_Ioc.mp hi
          have hi' : i ∈ Finset.Icc m n := Finset.mem_Icc.mpr ⟨his.1.le,by omega⟩
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hMono i hi))]
          exact mul_le_mul_of_nonneg_left (hG i hi') (sub_nonneg.mpr (hMono i hi))
        _ = (f n - f (m+1))*A := by rw [← Finset.sum_mul, gt97_sum_Ioc_diff f h]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by
          linarith only [(abs_le.mp (hF n hmemN)).2,(abs_le.mp (hF (m+1) hmemM)).1]) hA
    refine (abs_sub _ _).trans ?_
    have hh := (abs_sub _ _).trans (add_le_add hfirst hsecond)
    nlinarith only [hh,htail]
  · rw [Finset.Ioc_eq_empty_of_le (le_of_not_gt h), Finset.sum_empty, abs_zero]
    positivity

theorem gt97_weighted_mertens_band (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (F : ℝ → ℝ) (hMono : MonotoneOn F (Set.Icc a b))
    (B : ℝ) (hB : 0 ≤ B) (hF : ∀ u ∈ Set.Icc a b, |F u| ≤ B) :
    Tendsto (fun x : ℝ =>
      (∑ n ∈ Finset.Ioc ⌊a*x⌋₊ ⌊b*x⌋₊, F ((n:ℝ)/x) * (μ n : ℝ))/x) atTop (nhds 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let t : ℝ := ε/(4*(B+1))
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨M, hM⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 gt97_mertens_div_atTop t ht)
  have htend : Tendsto (fun x : ℝ => (⌊a*x⌋₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp
      (tendsto_id.const_mul_atTop ha))
  filter_upwards [eventually_gt_atTop (0:ℝ), tendsto_atTop.1 htend M] with x hx hxM
  let m := ⌊a*x⌋₊
  let n := ⌊b*x⌋₊
  let f (i : ℕ) := F ((i:ℝ)/x)
  have hb0 : 0 < b := ha.trans_le hab
  have hm0 : 0 ≤ a*x := by positivity
  have hn0 : 0 ≤ b*x := by positivity
  have hmem {i : ℕ} (hi : i ∈ Finset.Ioc m n) : (i:ℝ)/x ∈ Set.Icc a b := by
    obtain ⟨hm, hn⟩ := Finset.mem_Ioc.mp hi
    exact ⟨(le_div_iff₀ hx).2 ((Nat.floor_lt hm0).1 hm).le,
      (div_le_iff₀ hx).2 ((Nat.le_floor_iff hn0).1 hn)⟩
  have hG (i : ℕ) (hi : i ∈ Finset.Icc m n) : |∑ k ∈ Finset.range (i+1), (μ k:ℝ)| ≤ t*x := by
    obtain ⟨hmi,hin⟩ := Finset.mem_Icc.mp hi
    have hiM : M ≤ (i:ℝ) := hxM.trans (by exact_mod_cast hmi)
    have hiX : (i:ℝ) ≤ x := ((Nat.le_floor_iff hn0).1 hin).trans (mul_le_of_le_one_left hx.le hb)
    have heq : ∑ j ∈ Finset.range (i+1), (μ j : ℝ) = gt97Mertens (i:ℝ) := by
      rw [gt97Mertens, Nat.floor_natCast, Nat.range_eq_Icc_zero_sub_one _ (by omega)]
      simp
    rw [heq]
    have H := hM (i:ℝ) hiM
    have hiabs : |(i:ℝ)| = (i:ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    rw [Real.dist_eq,sub_zero,abs_div,hiabs] at H
    by_cases h : i = 0
    · simp [h,gt97Mertens]
      positivity
    · exact ((div_lt_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero h)).1 H).le.trans
        (mul_le_mul_of_nonneg_left hiX ht.le)
  have hMono' (i : ℕ) (hi : i ∈ Finset.Ioc m (n-1)) : f i ≤ f (i+1) := by
    obtain ⟨hmi,hin⟩ := Finset.mem_Ioc.mp hi
    have hi' : i ∈ Finset.Ioc m n := Finset.mem_Ioc.mpr ⟨hmi,by omega⟩
    have hi'' : i+1 ∈ Finset.Ioc m n := Finset.mem_Ioc.mpr ⟨by omega,by omega⟩
    exact hMono (hmem hi') (hmem hi'')
      (div_le_div_of_nonneg_right (by exact_mod_cast (Nat.le_succ i)) hx.le)
  have hS := gt97_mono_abel_bound f (fun i => (μ i:ℝ)) m n (t*x) B (by positivity) hB
    (fun _ hi => hF _ (hmem hi)) hG hMono'
  change dist ((∑ i ∈ Finset.Ioc m n, f i * (μ i : ℝ))/x) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hx]
  apply (div_lt_iff₀ hx).2
  have heq : 4*(t*x)*(B+1)=ε*x := by dsimp [t]; field_simp
  nlinarith only [hS,heq,mul_pos ht hx]

noncomputable def gt97InvAF : ArithmeticFunction ℝ :=
  ⟨fun n => (n:ℝ)⁻¹, by simp⟩

noncomputable def gt97InvMuAF : ArithmeticFunction ℝ :=
  ⟨fun n => (μ n:ℝ)*(n:ℝ)⁻¹, by simp⟩

theorem gt97_invAF_conv_mu : gt97InvMuAF * gt97InvAF = 1 := by
  ext n
  rw [ArithmeticFunction.mul_apply]
  have hterm (p : ℕ × ℕ) (hp : p ∈ n.divisorsAntidiagonal) :
      gt97InvMuAF p.1 * gt97InvAF p.2 = (μ p.1 : ℝ) * (n:ℝ)⁻¹ := by
    have h := Nat.mem_divisorsAntidiagonal.mp hp
    change (μ p.1 : ℝ) * (p.1:ℝ)⁻¹ * (p.2:ℝ)⁻¹ = _
    have hc : (p.1:ℝ)*(p.2:ℝ) = n := by exact_mod_cast h.1
    rw [mul_assoc, ← mul_inv, hc]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hs : ∑ p ∈ n.divisorsAntidiagonal, (μ p.1 : ℝ) = (1 : ArithmeticFunction ℝ) n := by
    calc
      _ = ∑ p ∈ n.divisorsAntidiagonal,
        ((↑ArithmeticFunction.moebius : ArithmeticFunction ℝ) p.1) *
        ((↑ArithmeticFunction.zeta : ArithmeticFunction ℝ) p.2) := by
          apply Finset.sum_congr rfl
          intro p hp
          have h := (Nat.mem_divisorsAntidiagonal.mp hp).2
          have hp2 : p.2 ≠ 0 := by intro he; exact h (by simpa [he] using (Nat.mem_divisorsAntidiagonal.mp hp).1.symm)
          simp only [ArithmeticFunction.intCoe_apply,ArithmeticFunction.natCoe_apply,
            ArithmeticFunction.zeta_apply_ne hp2,Nat.cast_one,mul_one]
      _ = _ := by
        rw [← ArithmeticFunction.mul_apply,ArithmeticFunction.coe_moebius_mul_coe_zeta]
  rw [hs]
  by_cases hn : n = 1 <;> simp [hn]

theorem gt97_harmonic_sum_inv (n : ℕ) :
    (harmonic n : ℝ) = ∑ m ∈ Finset.Ioc 0 n, gt97InvAF m := by
  unfold harmonic
  push_cast
  rw [← Finset.Icc_add_one_left_eq_Ioc, ← Finset.Ico_add_one_right_eq_Icc]
  simpa [gt97InvAF, Nat.Ico_zero_eq_range] using
    (Finset.sum_Ico_add' (fun m : ℕ => (m:ℝ)⁻¹) 0 n 1)

theorem gt97_harmonic_mobius_exact (x : ℝ) (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ((μ n:ℝ)/(n:ℝ)) * (harmonic ⌊x/(n:ℝ)⌋₊ : ℝ) = 1 := by
  have h := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum gt97InvMuAF gt97InvAF ⌊x⌋₊
  rw [gt97_invAF_conv_mu] at h
  have hL : ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (1 : ArithmeticFunction ℝ) n = 1 := by
    have hx1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor hx
    simp [ArithmeticFunction.one_apply, show 1 ∈ Finset.Ioc 0 ⌊x⌋₊ from Finset.mem_Ioc.2
      ⟨by norm_num,hx1⟩]
  rw [hL] at h
  refine (Finset.sum_congr rfl fun n _ => ?_).trans h.symm
  rw [gt97_harmonic_sum_inv, Nat.floor_div_natCast]
  rfl

noncomputable def gt97DilationSum (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, F ((n:ℝ)/x) * (μ n:ℝ)) / x

theorem gt97_dilation_split (F : ℝ → ℝ) (x : ℝ) (hx : 0 < x) (K : ℕ) (hK : 0 < K) :
    gt97DilationSum F x =
      (∑ n ∈ Finset.Ioc 0 ⌊x/(K:ℝ)⌋₊, F ((n:ℝ)/x) * (μ n:ℝ))/x +
      ∑ j ∈ Finset.Ico 1 K,
        (∑ n ∈ Finset.Ioc ⌊x/((j:ℝ)+1)⌋₊ ⌊x/(j:ℝ)⌋₊, F ((n:ℝ)/x)*(μ n:ℝ))/x := by
  let f (n : ℕ) := F ((n:ℝ)/x)*(μ n:ℝ)
  induction K with
  | zero => omega
  | succ K ih =>
    by_cases h : K = 0
    · subst K
      simp [gt97DilationSum]
    · have hp : 0 < K := Nat.pos_of_ne_zero h
      have hord : ⌊x/((K:ℝ)+1)⌋₊ ≤ ⌊x/(K:ℝ)⌋₊ :=
        Nat.floor_mono (div_le_div_of_nonneg_left hx.le (by exact_mod_cast hp) (by linarith))
      have hsum := Finset.sum_Ioc_consecutive f (Nat.zero_le ⌊x/((K:ℝ)+1)⌋₊) hord
      rw [ih hp, Finset.sum_Ico_succ_top hp]
      simp only [Nat.cast_add, Nat.cast_one]
      change (∑ n ∈ Finset.Ioc 0 ⌊x/(K:ℝ)⌋₊, f n)/x + _ =
        (∑ n ∈ Finset.Ioc 0 ⌊x/((K:ℝ)+1)⌋₊, f n)/x + (_+_)
      rw [← hsum, add_div]
      ring

theorem gt97_dilation_vanish (F : ℝ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ u ∈ Set.Ioc (0:ℝ) 1, |F u| ≤ B)
    (hBand : ∀ j : ℕ, 0 < j →
      Tendsto (fun x : ℝ =>
        (∑ n ∈ Finset.Ioc ⌊x/((j:ℝ)+1)⌋₊ ⌊x/(j:ℝ)⌋₊, F ((n:ℝ)/x) * (μ n:ℝ)) / x)
        atTop (nhds 0)) :
    Tendsto (gt97DilationSum F) atTop (nhds 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt (2*(B+1)/ε)
  have hp : 0 < K := by
    have h : 0 < (K:ℝ) := (by positivity : 0 < 2*(B+1)/ε).trans hK
    exact_mod_cast h
  have hpR : 0 < (K:ℝ) := by exact_mod_cast hp
  have hsum : Tendsto (fun x : ℝ => ∑ j ∈ Finset.Ico 1 K,
      (∑ n ∈ Finset.Ioc ⌊x/((j:ℝ)+1)⌋₊ ⌊x/(j:ℝ)⌋₊, F ((n:ℝ)/x)*(μ n:ℝ))/x)
      atTop (nhds 0) := by
    simpa using tendsto_finsetSum (Finset.Ico 1 K) fun j hj => hBand j (Finset.mem_Ico.mp hj).1
  filter_upwards [eventually_gt_atTop (0:ℝ), Metric.tendsto_nhds.1 hsum (ε/2) (by positivity)]
    with x hx ht
  rw [Real.dist_eq, sub_zero] at ht ⊢
  rw [gt97_dilation_split F x hx K hp]
  refine (abs_add_le _ _).trans_lt ?_
  have hSmall : |(∑ n ∈ Finset.Ioc 0 ⌊x/(K:ℝ)⌋₊, F ((n:ℝ)/x)*(μ n:ℝ))/x| ≤ B/K := by
    rw [abs_div,abs_of_pos hx,div_le_iff₀ hx]
    have hq0 : 0 ≤ x/(K:ℝ) := div_nonneg hx.le hpR.le
    have hq : x/(K:ℝ) ≤ x := div_le_self hx.le (by exact_mod_cast hp)
    calc
      _ ≤ ∑ n ∈ Finset.Ioc 0 ⌊x/(K:ℝ)⌋₊, |F ((n:ℝ)/x)*(μ n:ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.Ioc 0 ⌊x/(K:ℝ)⌋₊, B := by
        apply Finset.sum_le_sum
        intro n hn
        obtain ⟨hn0,hnk⟩ := Finset.mem_Ioc.mp hn
        have hnr : 0 < (n:ℝ) := by exact_mod_cast hn0
        have hnx := ((Nat.le_floor_iff hq0).1 hnk).trans hq
        have hμ : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) hμ).trans
          (hf _ ⟨div_pos hnr hx,(div_le_one hx).2 hnx⟩)
      _ = (⌊x/(K:ℝ)⌋₊ : ℝ)*B := by simp [nsmul_eq_mul]
      _ ≤ (x/(K:ℝ))*B := mul_le_mul_of_nonneg_right (Nat.floor_le hq0) hB
      _ = _ := by ring
  have hlt : B/(K:ℝ) < ε/2 := by
    have H := (div_lt_iff₀ hε).1 hK
    exact (div_lt_iff₀ hpR).2 (by linarith only [H])
  linarith only [hSmall,hlt,ht]

theorem gt97_band_arg {x : ℝ} (hx : 0 < x) {j n : ℕ} (hj : 0 < j)
    (hn : n ∈ Finset.Ioc ⌊x/((j:ℝ)+1)⌋₊ ⌊x/(j:ℝ)⌋₊) :
    ⌊x/(n:ℝ)⌋₊ = j ∧ 1/((j:ℝ)+1) < (n:ℝ)/x ∧
      (n:ℝ)/x ≤ 1/(j:ℝ) := by
  obtain ⟨hnL,hnU⟩ := Finset.mem_Ioc.mp hn
  have hjR : (0:ℝ) < j := by exact_mod_cast hj
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL := (Nat.floor_lt (div_nonneg hx.le (by positivity))).1 hnL
  have hU := (Nat.le_floor_iff (div_nonneg hx.le hjR.le)).1 hnU
  have hl := (div_lt_iff₀ (by positivity : (0:ℝ) < (j:ℝ)+1)).1 hL
  have hu := (le_div_iff₀ hjR).1 hU
  refine ⟨?_,?_,?_⟩
  · apply Nat.le_antisymm
    · apply Nat.lt_succ_iff.1
      exact (Nat.floor_lt (div_nonneg hx.le hnR.le)).2
        ((div_lt_iff₀ hnR).2 (by simpa [Nat.cast_add, mul_comm] using hl))
    · exact (Nat.le_floor_iff (div_nonneg hx.le hnR.le)).2
        ((le_div_iff₀ hnR).2 (by simpa [mul_comm] using hu))
  · rw [div_lt_div_iff₀ (by positivity : (0:ℝ)<(j:ℝ)+1) hx]
    simpa using hl
  · rw [div_le_div_iff₀ hx hjR]
    simpa using hu

theorem gt97_abel_recip_band (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    Tendsto (fun x : ℝ =>
      (∑ n ∈ Finset.Ioc ⌊a*x⌋₊ ⌊b*x⌋₊, (1/((n:ℝ)/x))*(μ n:ℝ))/x)
      atTop (nhds 0) := by
  have hmono : MonotoneOn (fun u : ℝ => -(1/u)) (Set.Icc a b) :=
    fun _ hu _ _ huv => neg_le_neg (one_div_le_one_div_of_le (ha.trans_le hu.1) huv)
  have habs (u : ℝ) (hu : u ∈ Set.Icc a b) : |-(1/u)| ≤ 1/a := by
    rw [abs_neg,abs_of_nonneg (div_nonneg zero_le_one (ha.trans_le hu.1).le)]
    exact one_div_le_one_div_of_le ha hu.1
  have H := (gt97_weighted_mertens_band a b ha hab hb _ hmono (1/a) (by positivity) habs).neg
  simpa only [neg_mul, Finset.sum_neg_distrib, neg_div, neg_neg, neg_zero] using H

theorem gt97_abel_log_recip_band (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    Tendsto (fun x : ℝ =>
      (∑ n ∈ Finset.Ioc ⌊a*x⌋₊ ⌊b*x⌋₊, (Real.log ((n:ℝ)/x) / ((n:ℝ)/x))*(μ n:ℝ))/x)
      atTop (nhds 0) := by
  have hmono : MonotoneOn (fun u : ℝ => Real.log u/u) (Set.Icc a b) := by
    intro u hu v hv huv
    have hu0 := ha.trans_le hu.1
    have hv0 := ha.trans_le hv.1
    apply (div_le_div_of_nonneg_right (Real.log_le_log hu0 huv) hu0.le).trans
    change Real.log v/u ≤ Real.log v/v
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_left (inv_anti₀ hu0 huv)
      (Real.log_nonpos hv0.le (hv.2.trans hb))
  apply gt97_weighted_mertens_band a b ha hab hb _ hmono (|Real.log a/a|) (abs_nonneg _)
  intro u hu
  have hu0 := ha.trans_le hu.1
  have hlogu : Real.log u/u ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (Real.log_nonpos hu0.le (hu.2.trans hb)) hu0.le
  have hloga : Real.log a/a ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (Real.log_nonpos ha.le (hab.trans hb)) ha.le
  simp only [abs_of_nonpos hlogu, abs_of_nonpos hloga, neg_le_neg_iff]
  exact hmono ⟨le_rfl,hab⟩ hu hu.1

theorem gt97_mobius_floor_exact (x : ℝ) (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (μ n:ℝ)*(⌊x/(n:ℝ)⌋₊:ℝ) = 1 := by
  have h := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum
    (↑(ArithmeticFunction.moebius) : ArithmeticFunction ℝ) ⌊x⌋₊
  rw [ArithmeticFunction.coe_moebius_mul_coe_zeta] at h
  have hl : ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (1 : ArithmeticFunction ℝ) n = 1 := by
    simp [ArithmeticFunction.one_apply, show 1 ∈ Finset.Ioc 0 ⌊x⌋₊ from
      Finset.mem_Ioc.2 ⟨by norm_num,Nat.le_floor hx⟩]
  rw [hl] at h
  simpa only [Nat.floor_div_natCast, ArithmeticFunction.intCoe_apply] using h.symm

theorem gt97_mobius_recip_limit :
    Tendsto (fun x : ℝ => ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (μ n:ℝ)/(n:ℝ)) atTop (nhds 0) := by
  let F (u : ℝ) := 1/u - (⌊1/u⌋₊ : ℝ)
  have hF : Tendsto (gt97DilationSum F) atTop (nhds 0) := by
    apply gt97_dilation_vanish F 1 (by norm_num)
    · intro u hu
      have Hu : 0 ≤ 1/u := div_nonneg zero_le_one hu.1.le
      change |1/u-(⌊1/u⌋₊:ℝ)| ≤ 1
      rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le Hu))]
      linarith only [Nat.lt_floor_add_one (1/u)]
    · intro j hj
      have hjR : 0 < (j:ℝ) := by exact_mod_cast hj
      let a := 1/((j:ℝ)+1)
      let b := 1/(j:ℝ)
      have ha : 0 < a := by dsimp [a]; positivity
      have hab : a ≤ b := one_div_le_one_div_of_le hjR (by linarith)
      have hb : b ≤ 1 := (div_le_one hjR).2 (by exact_mod_cast hj)
      have H₁ := gt97_abel_recip_band a b ha hab hb
      have H₂ := gt97_weighted_mertens_band a b ha hab hb (fun _ => (j:ℝ))
        (fun _ _ _ _ _ => le_rfl) (j:ℝ) hjR.le
        (fun _ _ => by rw [abs_of_nonneg hjR.le])
      have H := H₁.sub H₂
      rw [sub_self] at H
      apply H.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      rw [← sub_div, ← Finset.sum_sub_distrib]
      have hxA : a*x = x/((j:ℝ)+1) := by dsimp [a]; ring
      have hxB : b*x = x/(j:ℝ) := by dsimp [b]; ring
      rw [hxA,hxB]
      congr 1
      apply Finset.sum_congr rfl
      intro n hn
      have Hn := (gt97_band_arg hx hj hn).1
      change (1/((n:ℝ)/x))*(μ n:ℝ) - (j:ℝ)*(μ n:ℝ) = F ((n:ℝ)/x)*(μ n:ℝ)
      dsimp [F]
      rw [one_div_div]
      rw [Hn]
      ring
  have H := hF.add (tendsto_inv_atTop_zero (𝕜 := ℝ))
  rw [zero_add] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have heq : (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, F ((n:ℝ)/x)*(μ n:ℝ)) =
      x*(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (μ n:ℝ)/(n:ℝ))-1 := by
    rw [← gt97_mobius_floor_exact x hx, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    dsimp [F]
    rw [one_div_div]
    ring
  rw [gt97DilationSum, heq]
  field_simp
  ring

noncomputable def gt97HarmonicKernel (u : ℝ) : ℝ :=
  ((harmonic ⌊1/u⌋₊ : ℝ) - Real.log (1/u) - Real.eulerMascheroniConstant)/u

theorem gt97_harmonic_kernel_bound (u : ℝ) (hu : u ∈ Set.Ioc (0:ℝ) 1) :
    |gt97HarmonicKernel u| ≤ 2 := by
  have hu0 : 0 < u := hu.1
  have hq : 0 < 1/u := one_div_pos.mpr hu0
  let j := ⌊1/u⌋₊
  have hj : 1 ≤ j := Nat.le_floor ((le_div_iff₀ hu0).2 (by simpa using hu.2))
  have hj0 : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hjL : (j:ℝ) ≤ 1/u := Nat.floor_le hq.le
  have hjU : 1/u < (j:ℝ)+1 := Nat.lt_floor_add_one (1/u)
  have hlo := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant j
  have hhi := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' j
  rw [Real.eulerMascheroniSeq] at hlo
  rw [Real.eulerMascheroniSeq', ite_eq_right (by omega : j ≠ 0)] at hhi
  have hlog₁ := Real.log_le_log hj0 hjL
  have hlog₂ := Real.log_le_log hq hjU.le
  have hosc : Real.log ((j:ℝ)+1) - Real.log j ≤ 2*u := by
    rw [← Real.log_div (by positivity : (j:ℝ)+1 ≠ 0) hj0.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos (by positivity) hj0)).trans
    have hju : 1 < ((j:ℝ)+1)*u := (div_lt_iff₀ hu0).1 hjU
    have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
    have hprod := mul_le_mul_of_nonneg_right (show (j:ℝ)+1 ≤ 2*j by linarith) hu0.le
    rw [sub_le_iff_le_add, div_le_iff₀ hj0]
    nlinarith only [hju,hprod]
  unfold gt97HarmonicKernel
  rw [abs_div, abs_of_pos hu0, div_le_iff₀ hu0, abs_le]
  change -(2*u) ≤ (harmonic j:ℝ) - Real.log (1/u) - Real.eulerMascheroniConstant ∧ _
  exact ⟨by linarith only [hhi,hlog₂,hosc], by linarith only [hlo,hlog₁,hosc]⟩

theorem gt97_harmonic_kernel_vanish :
    Tendsto (gt97DilationSum gt97HarmonicKernel) atTop (nhds 0) := by
  apply gt97_dilation_vanish _ 2 (by norm_num) gt97_harmonic_kernel_bound
  intro j hj
  have hjR : 0 < (j:ℝ) := by exact_mod_cast hj
  let a := 1/((j:ℝ)+1)
  let b := 1/(j:ℝ)
  let c : ℝ := (harmonic j:ℝ) - Real.eulerMascheroniConstant
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a ≤ b := one_div_le_one_div_of_le hjR (by linarith)
  have hb : b ≤ 1 := (div_le_one hjR).2 (by exact_mod_cast hj)
  have H₁ := (gt97_abel_recip_band a b ha hab hb).const_mul c
  have H₂ := gt97_abel_log_recip_band a b ha hab hb
  have H := H₁.add H₂
  simp only [mul_zero, add_zero] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hxA : a*x = x/((j:ℝ)+1) := by dsimp [a]; ring
  have hxB : b*x = x/(j:ℝ) := by dsimp [b]; ring
  rw [hxA,hxB]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  have Hn := (gt97_band_arg hx hj hn).1
  unfold gt97HarmonicKernel
  rw [Real.log_div (one_ne_zero : (1:ℝ) ≠ 0) (by
        apply div_ne_zero _ hx.ne'
        exact_mod_cast (show n ≠ 0 from ne_of_gt ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.1 hn).1))),
    Real.log_one, zero_sub, one_div_div, Hn]
  dsimp [c]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

theorem gt97_unrestricted_mobius_log :
    Tendsto (fun x : ℝ => ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (μ n:ℝ)/(n:ℝ)*Real.log (x/(n:ℝ)))
      atTop (nhds 1) := by
  have H := ((tendsto_const_nhds (x := (1:ℝ))).sub
    (gt97_mobius_recip_limit.const_mul Real.eulerMascheroniConstant)).sub gt97_harmonic_kernel_vanish
  simp only [mul_zero, sub_zero] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hK : gt97DilationSum gt97HarmonicKernel x =
      ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (μ n:ℝ)/(n:ℝ) *
        ((harmonic ⌊x/(n:ℝ)⌋₊ : ℝ) - Real.log (x/(n:ℝ)) - Real.eulerMascheroniConstant) := by
    rw [gt97DilationSum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n hn
    have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (Finset.mem_Ioc.1 hn).1.ne'
    unfold gt97HarmonicKernel
    rw [one_div_div]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    field_simp
  change 1 - Real.eulerMascheroniConstant *
    (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (μ n:ℝ)/(n:ℝ)) -
    gt97DilationSum gt97HarmonicKernel x = _
  rw [hK, ← gt97_harmonic_mobius_exact x hx, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  ring

noncomputable def gt97InvMonoid : ℕ →* ℝ where
  toFun n := (n:ℝ)⁻¹
  map_one' := by simp
  map_mul' n m := by simp [Nat.cast_mul, mul_comm]

noncomputable def gt97SmoothFactor (S : Finset ℕ) : ℝ :=
  ∏ p ∈ S, (1 - (p:ℝ)⁻¹)⁻¹

noncomputable def gt97Slope (S : Finset ℕ) : ℝ :=
  ∑ p ∈ S, Real.log p / ((p:ℝ)-1)

theorem gt97_inv_prime_norm_lt_one {p : ℕ} (hp : p.Prime) :
    ‖gt97InvMonoid p‖ < 1 := by
  change ‖(p:ℝ)⁻¹‖ < 1
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)⁻¹)]
  exact inv_lt_one_of_one_lt₀ h

theorem gt97_smooth_mass (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    HasSum (fun m : Nat.factoredNumbers S => ((m.val:ℕ):ℝ)⁻¹) (gt97SmoothFactor S) := by
  have H := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := gt97InvMonoid) gt97_inv_prime_norm_lt_one S).2
  rwa [Finset.filter_true_of_mem (fun p hp => hS p hp)] at H

theorem gt97_smooth_factor_totient (Y : ℕ) (hY : Y ≠ 0) :
    gt97SmoothFactor Y.primeFactors = (Y:ℝ)/(Y.totient:ℝ) := by
  have H := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors Y)
  push_cast at H
  have h0 : (Y:ℝ) ≠ 0 := by exact_mod_cast hY
  unfold gt97SmoothFactor
  rw [Finset.prod_inv_distrib, H, mul_comm, div_mul_cancel_right₀ h0]

theorem gt97_norm_of_nonneg_summable {ι : Type*} {f : ι → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hs : Summable f) : Summable (fun n => ‖f n‖) := by
  simpa only [Real.norm_eq_abs,abs_of_nonneg (hf _)] using hs

theorem gt97_product_hasSum {ι κ : Type*} {f : ι → ℝ} {g : κ → ℝ}
    {a b : ℝ} (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (hfa : HasSum f a) (hgb : HasSum g b) :
    HasSum (fun q : ι × κ => f q.1 * g q.2) (a*b) :=
  hfa.mul hgb (summable_mul_of_summable_norm
    (gt97_norm_of_nonneg_summable hf hfa.summable)
    (gt97_norm_of_nonneg_summable hg hgb.summable))

theorem gt97_prime_log_moment {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => (p:ℝ)⁻¹^k * ((k:ℝ)*Real.log p))
      ((1-(p:ℝ)⁻¹)⁻¹ * (Real.log p/((p:ℝ)-1))) := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one (gt97_inv_prime_norm_lt_one hp)).mul_right (Real.log p)
  have h0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h1 : (p:ℝ) ≠ 1 := by exact_mod_cast hp.ne_one
  change HasSum (fun n : ℕ => (n:ℝ) * ((p:ℝ)⁻¹)^n * Real.log p)
    ((p:ℝ)⁻¹ / (1-(p:ℝ)⁻¹)^2 * Real.log p) at h
  have heq : (p:ℝ)⁻¹ / (1-(p:ℝ)⁻¹)^2 * Real.log p =
      (1-(p:ℝ)⁻¹)⁻¹ * (Real.log p/((p:ℝ)-1)) := by
    have hh : (p:ℝ)-1 ≠ 0 := sub_ne_zero.mpr h1
    field_simp
  rw [heq] at h
  refine h.congr_fun (fun _ => ?_)
  ring

theorem gt97_smooth_log_moment (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    HasSum (fun m : Nat.factoredNumbers S => ((m.val:ℕ):ℝ)⁻¹ * Real.log m.val)
      (gt97SmoothFactor S * gt97Slope S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [gt97SmoothFactor,gt97Slope,Finset.prod_empty,Finset.sum_empty,mul_zero]
    convert hasSum_zero using 1
    ext m
    have hm : m.val = 1 := by
      simpa [Nat.factoredNumbers_empty] using m.property
    simp [hm]
  | insert p S hp ih =>
    have hpP := hS p (Finset.mem_insert_self p S)
    have hSub : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hs := ih hSub
    let A := (1-(p:ℝ)⁻¹)⁻¹
    let B := gt97SmoothFactor S
    let D := Real.log p/((p:ℝ)-1)
    let E := gt97Slope S
    change HasSum _ (B*E) at hs
    have hpi (k : ℕ) : 0 ≤ (p:ℝ)⁻¹^k := by positivity
    have hmi (m : Nat.factoredNumbers S) : 0 ≤ ((m.val:ℕ):ℝ)⁻¹ := by positivity
    have hpl (k : ℕ) : 0 ≤ (p:ℝ)⁻¹^k * ((k:ℝ)*Real.log p) :=
      mul_nonneg (hpi _) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hpP.one_lt.le)))
    have hml (m : Nat.factoredNumbers S) : 0 ≤ ((m.val:ℕ):ℝ)⁻¹ * Real.log m.val :=
      mul_nonneg (hmi _) (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr m.property.1))
    have hpiSum : HasSum (fun k : ℕ => (p:ℝ)⁻¹^k) A :=
      hasSum_geometric_of_norm_lt_one (gt97_inv_prime_norm_lt_one hpP)
    have hL := (gt97_product_hasSum hpl hmi (gt97_prime_log_moment hpP) (gt97_smooth_mass S hSub)).add
      (gt97_product_hasSum hpi hml hpiSum hs)
    change HasSum _ (A*D*B+A*(B*E)) at hL
    rw [show A*D*B+A*(B*E) = (A*B)*(D+E) by ring] at hL
    rw [gt97SmoothFactor,gt97Slope,Finset.prod_insert hp,Finset.sum_insert hp]
    apply (Nat.equivProdNatFactoredNumbers hpP hp).hasSum_iff.mp
    apply hL.congr_fun
    rintro ⟨k,m⟩
    rw [Function.comp_apply]
    symm
    change (p:ℝ)⁻¹^k * ((k:ℝ)*Real.log p) * ((m.val:ℕ):ℝ)⁻¹ +
      (p:ℝ)⁻¹^k * (((m.val:ℕ):ℝ)⁻¹ * Real.log m.val) =
      ((↑(p^k*m.val):ℝ))⁻¹ * Real.log (↑(p^k*m.val):ℝ)
    push_cast
    rw [Real.log_mul (by exact_mod_cast pow_ne_zero k hpP.ne_zero)
      (by exact_mod_cast m.property.1), Real.log_pow, mul_inv, inv_pow]
    ring

def gt97SmoothInd (S : Finset ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ∈ Nat.factoredNumbers S then 1 else 0, by
    classical
    simp [Nat.mem_factoredNumbers]⟩

noncomputable def gt97RestrictedMu (Y : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if Y.Coprime n then (μ n:ℝ) else 0, by simp⟩

theorem gt97_smooth_ind_mult (S : Finset ℕ) : (gt97SmoothInd S).IsMultiplicative := by
  classical
  constructor
  · simp [gt97SmoothInd, Nat.mem_factoredNumbers, Nat.not_prime_one]
  · intro a b _
    change (if a*b ∈ Nat.factoredNumbers S then (1:ℝ) else 0) =
      (if a ∈ Nat.factoredNumbers S then 1 else 0) *
      (if b ∈ Nat.factoredNumbers S then 1 else 0)
    have h : a*b ∈ Nat.factoredNumbers S ↔
        a ∈ Nat.factoredNumbers S ∧ b ∈ Nat.factoredNumbers S :=
      ⟨fun h => ⟨Nat.mem_factoredNumbers_of_dvd h (dvd_mul_right a b),
        Nat.mem_factoredNumbers_of_dvd h (dvd_mul_left b a)⟩,
      fun h => Nat.mul_mem_factoredNumbers h.1 h.2⟩
    by_cases ha : a ∈ Nat.factoredNumbers S <;> by_cases hb : b ∈ Nat.factoredNumbers S <;> simp [h,ha,hb]

theorem gt97_restricted_mu_mult (Y : ℕ) : (gt97RestrictedMu Y).IsMultiplicative := by
  constructor
  · simp [gt97RestrictedMu]
  · intro a b hab
    change (if Y.Coprime (a*b) then (μ (a*b):ℝ) else 0) =
      (if Y.Coprime a then (μ a:ℝ) else 0) * (if Y.Coprime b then (μ b:ℝ) else 0)
    by_cases ha : Y.Coprime a <;> by_cases hb : Y.Coprime b
    · rw [ite_eq_left (Nat.coprime_mul_iff_right.mpr ⟨ha,hb⟩),ite_eq_left ha,ite_eq_left hb,
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab,Int.cast_mul]
    · rw [ite_eq_right (fun h => hb (Nat.coprime_mul_iff_right.mp h).2),ite_eq_right hb,mul_zero]
    · rw [ite_eq_right (fun h => ha (Nat.coprime_mul_iff_right.mp h).1),ite_eq_right ha,zero_mul]
    · rw [ite_eq_right (fun h => ha (Nat.coprime_mul_iff_right.mp h).1),ite_eq_right ha,zero_mul]

theorem gt97_smooth_prime_pow (S : Finset ℕ) {p i : ℕ} (hp : p.Prime) :
    p^i ∈ Nat.factoredNumbers S ↔ i = 0 ∨ p ∈ S := by
  by_cases hi : i = 0
  · simp [hi,Nat.mem_factoredNumbers]
  · rw [Nat.mem_factoredNumbers_iff_primeFactors_subset, Nat.primeFactors_prime_pow hi hp]
    simp [hi,hp.ne_zero]

theorem gt97_smooth_conv (Y : ℕ) (hY : Y ≠ 0) :
    (↑ArithmeticFunction.moebius : ArithmeticFunction ℝ) * (gt97SmoothInd Y.primeFactors) =
      gt97RestrictedMu Y := by
  classical
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    (ArithmeticFunction.isMultiplicative_moebius.intCast.mul (gt97_smooth_ind_mult _))
    _ (gt97_restricted_mu_mult Y)).2
  intro p i hp
  by_cases hi : i = 0
  · simp [hi, (ArithmeticFunction.isMultiplicative_moebius.intCast.mul
      (gt97_smooth_ind_mult (Y.primeFactors))).map_one, (gt97_restricted_mu_mult Y).map_one]
  have hYp : p ∈ Y.primeFactors ↔ p ∣ Y := (Nat.mem_primeFactors).trans
    (by simp [hp,hY])
  have hC : Y.Coprime (p^i) ↔ p ∉ Y.primeFactors := by
    rw [Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero hi),Nat.coprime_comm,
      hp.coprime_iff_not_dvd,hYp]
  by_cases hs : p ∈ Y.primeFactors
  · have H : ((↑ArithmeticFunction.moebius : ArithmeticFunction ℝ) * (gt97SmoothInd Y.primeFactors))
        (p^i) = ((↑ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
        (↑ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (p^i) := by
      rw [ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
      apply Finset.sum_congr rfl
      intro q hq
      obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).1
        (Dvd.intro_left _ (Nat.mem_divisorsAntidiagonal.mp hq).1)
      have hsm : q.2 ∈ Nat.factoredNumbers Y.primeFactors := by
        rw [hj,gt97_smooth_prime_pow _ hp]
        exact Or.inr hs
      have hq0 : q.2 ≠ 0 := by rw [hj]; exact pow_ne_zero j hp.ne_zero
      simp [gt97SmoothInd,hsm,ArithmeticFunction.zeta_apply_ne hq0]
    change ((↑ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
      (gt97SmoothInd Y.primeFactors)) (p^i) = _
    rw [H, ArithmeticFunction.coe_moebius_mul_coe_zeta]
    have hp1 : p^i ≠ 1 := (one_lt_pow' hp.one_lt hi).ne'
    rw [ArithmeticFunction.one_apply_ne hp1]
    change 0 = ite (Y.Coprime (p^i)) (μ (p^i):ℝ) 0
    rw [ite_eq_right (fun h => hC.mp h hs)]
  · rw [ArithmeticFunction.mul_apply]
    rw [Finset.sum_eq_single (p^i,1)]
    · have h : (1:ℕ) ∈ Nat.factoredNumbers Y.primeFactors := by
        simp [Nat.mem_factoredNumbers]
      change (μ (p^i):ℝ) * ite ((1:ℕ) ∈ Nat.factoredNumbers Y.primeFactors) 1 0 =
        ite (Y.Coprime (p^i)) (μ (p^i):ℝ) 0
      rw [ite_eq_left h,ite_eq_left (hC.mpr hs),mul_one]
    · intro q hq hne
      obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).1
        (Dvd.intro_left _ (Nat.mem_divisorsAntidiagonal.mp hq).1)
      have hj0 : j ≠ 0 := by
        intro hj0
        have h1 : q.2 = 1 := by simpa [hj0] using hj
        have hq1 : q.1 = p^i := by simpa [h1] using (Nat.mem_divisorsAntidiagonal.mp hq).1
        exact hne (Prod.ext hq1 h1)
      have hsm : q.2 ∉ Nat.factoredNumbers Y.primeFactors := by
        rw [hj,gt97_smooth_prime_pow _ hp]
        exact not_or_intro hj0 hs
      simp [gt97SmoothInd,hsm]
    · exact fun h => (h (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _,pow_ne_zero i hp.ne_zero⟩)).elim

noncomputable def gt97M (x : ℝ) : ℝ :=
  ∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, (μ d:ℝ)/(d:ℝ)*Real.log (x/(d:ℝ))

noncomputable def gt97MY (Y : ℕ) (x : ℝ) : ℝ :=
  ∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, if Y.Coprime d then
    (μ d:ℝ)/(d:ℝ)*Real.log (x/(d:ℝ)) else 0

theorem gt97_smooth_mobius_identity (Y : ℕ) (hY : Y ≠ 0) (x : ℝ) :
    gt97MY Y x =
      ∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, if d ∈ Nat.factoredNumbers Y.primeFactors then
        (d:ℝ)⁻¹*gt97M (x/(d:ℝ)) else 0 := by
  classical
  let N := ⌊x⌋₊
  let K (a : ℕ) := (a:ℝ)⁻¹ * Real.log (x/(a:ℝ))
  let f : ArithmeticFunction ℝ := gt97SmoothInd Y.primeFactors
  let g : ArithmeticFunction ℝ := ↑ArithmeticFunction.moebius
  have H : f*g = gt97RestrictedMu Y := (mul_comm _ _).trans (gt97_smooth_conv Y hY)
  let J (z : ℕ × ℕ) := f z.1 * g z.2 * K (z.1*z.2)
  calc
    gt97MY Y x = ∑ d ∈ Finset.Ioc 0 N, (f*g) d * K d := by
      rw [H]
      apply Finset.sum_congr rfl
      intro d hd
      change (if Y.Coprime d then (μ d:ℝ)/(d:ℝ)*Real.log (x/(d:ℝ)) else 0) =
        (if Y.Coprime d then (μ d:ℝ) else 0) * _
      by_cases h : Y.Coprime d <;> simp [h,K,div_eq_mul_inv,mul_assoc]
    _ = ∑ z ∈ Finset.Ioc 0 N ×ˢ Finset.Ioc 0 N with z.1*z.2 ≤ N, J z := by
      calc
        _ = ∑ d ∈ Finset.Ioc 0 N, ∑ z ∈ Finset.Ioc 0 N ×ˢ Finset.Ioc 0 N with z.1*z.2 = d, J z := by
          apply Finset.sum_congr rfl
          intro d hd
          obtain ⟨h0,hN⟩ := Finset.mem_Ioc.mp hd
          rw [ArithmeticFunction.mul_apply,Finset.sum_mul,
            Nat.divisorsAntidiagonal_eq_prod_filter_of_le h0.ne' hN]
          apply Finset.sum_congr rfl
          intro z hz
          simp [J,(Finset.mem_filter.mp hz).2]
        _ = _ := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro z hz
          obtain ⟨ha,hb⟩ := Finset.mem_product.mp hz
          have hpos := Nat.mul_pos (Finset.mem_Ioc.mp ha).1 (Finset.mem_Ioc.mp hb).1
          simp [hpos]
    _ = _ := by
      rw [Finset.sum_filter,Finset.sum_product]
      apply Finset.sum_congr rfl
      intro d hd
      have hd0 := (Finset.mem_Ioc.mp hd).1
      simp only [← Finset.sum_filter]
      have hs : (Finset.Ioc 0 N).filter (fun m => d*m ≤ N) =
          Finset.Ioc 0 (N/d) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_Ioc, ← Nat.le_div_iff_mul_le hd0,
          Nat.mul_comm d]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,
          fun h => ⟨⟨h.1,h.2.trans (Nat.div_le_self _ _)⟩,h.2⟩⟩
      rw [hs,gt97M,Nat.floor_div_natCast]
      by_cases h : d ∈ Nat.factoredNumbers Y.primeFactors
      · rw [ite_eq_left h,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        change (if d ∈ Nat.factoredNumbers Y.primeFactors then 1 else 0) *
          (μ m:ℝ)*K (d*m) = _
        rw [ite_eq_left h,one_mul]
        simp only [K,Nat.cast_mul,mul_inv,div_eq_mul_inv]
        ring
      · simp [J,f,gt97SmoothInd,h]

theorem gt97_M_zero_lt_one {x : ℝ} (hx : x < 1) : gt97M x = 0 := by
  have hN : ⌊x⌋₊ = 0 := by
    by_cases h0 : 0 ≤ x
    · have h := (Nat.floor_lt h0).2 (show x < ((1:ℕ):ℝ) by simpa using hx)
      omega
    · exact Nat.floor_of_nonpos (le_of_not_ge h0)
  simp [gt97M,hN]

theorem gt97_M_limit : Tendsto gt97M atTop (nhds 1) :=
  gt97_unrestricted_mobius_log

theorem gt97_M_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, |gt97M x| ≤ C := by
  have h := Metric.tendsto_nhds.1 gt97_M_limit 1 zero_lt_one
  obtain ⟨X,hX⟩ := eventually_atTop.1 h
  let L := max 2 X
  have hL : 2 ≤ L := le_max_left _ _
  have hLX : X ≤ L := le_max_right _ _
  have hlg : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  refine ⟨2+L*Real.log L, by nlinarith [mul_nonneg (show 0 ≤ L by linarith) hlg], ?_⟩
  intro x
  by_cases hx : L ≤ x
  · have H := hX x (hLX.trans hx)
    rw [Real.dist_eq] at H
    have h := (abs_sub_abs_le_abs_sub (gt97M x) 1).trans H.le
    rw [abs_one] at h
    linarith [mul_nonneg (show 0 ≤ L by linarith) hlg]
  by_cases hx1 : 1 ≤ x
  · have hx0 : 0 ≤ x := by linarith
    have hsum := Finset.abs_sum_le_sum_abs
      (fun n : ℕ => (μ n:ℝ)/(n:ℝ)*Real.log (x/(n:ℝ))) (Finset.Ioc 0 ⌊x⌋₊)
    apply hsum.trans
    calc
      _ ≤ ∑ _ ∈ Finset.Ioc 0 ⌊x⌋₊, Real.log L := by
        apply Finset.sum_le_sum
        intro d hd
        have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hd).1
        have hd0 : 0 < (d:ℝ) := by linarith
        have hdx : (d:ℝ) ≤ x := (Nat.le_floor_iff hx0).1 (Finset.mem_Ioc.mp hd).2
        have hU : x/(d:ℝ) ≤ L := (div_le_self hx0 hd1).trans (le_of_not_ge hx)
        have hV : 1 ≤ x/(d:ℝ) := (one_le_div hd0).2 hdx
        have hμ : |(μ d:ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
        rw [abs_mul,abs_div,abs_of_pos hd0,abs_of_nonneg (Real.log_nonneg hV)]
        exact (mul_le_of_le_one_left (Real.log_nonneg hV)
          ((div_le_one hd0).2 (hμ.trans hd1))).trans
            (Real.log_le_log (by linarith) hU)
      _ = (⌊x⌋₊:ℝ)*Real.log L := by simp [nsmul_eq_mul]
      _ ≤ L*Real.log L := mul_le_mul_of_nonneg_right
        ((Nat.floor_le hx0).trans (le_of_not_ge hx)) hlg
      _ ≤ _ := by linarith
  · rw [gt97_M_zero_lt_one (lt_of_not_ge hx1),abs_zero]
    linarith [mul_nonneg (show 0 ≤ L by linarith) hlg]

theorem gt97_smooth_identity_tsum (Y : ℕ) (hY : Y ≠ 0) (x : ℝ) (hx : 0 ≤ x) :
    gt97MY Y x = ∑' d : Nat.factoredNumbers Y.primeFactors,
      ((d.val:ℕ):ℝ)⁻¹ * gt97M (x/((d.val:ℕ):ℝ)) := by
  classical
  rw [gt97_smooth_mobius_identity Y hY]
  let a (d : ℕ) := (d:ℝ)⁻¹*gt97M (x/(d:ℝ))
  change _ = ∑' d : Nat.factoredNumbers Y.primeFactors, a d.val
  rw [tsum_subtype]
  let f (d : ℕ) := (Nat.factoredNumbers Y.primeFactors).indicator a d
  trans (∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, f d)
  · apply Finset.sum_congr rfl
    intro d _
    by_cases h : d ∈ Nat.factoredNumbers Y.primeFactors <;>
      simp [f,a,Set.indicator_apply,h]
  change _ = ∑' d, f d
  symm
  apply tsum_eq_sum
  intro d hd
  by_cases h : d ∈ Nat.factoredNumbers Y.primeFactors
  · dsimp only [f]
    rw [Set.indicator_of_mem h]
    have hdN : ⌊x⌋₊ < d := by
      by_contra! H
      exact hd (Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero h.1,H⟩)
    have hdx := (Nat.floor_lt hx).1 hdN
    have hd0 : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h.1
    dsimp only [a]
    rw [gt97_M_zero_lt_one ((div_lt_one hd0).2 hdx),mul_zero]
  · dsimp only [f]
    rw [Set.indicator_of_notMem h]

theorem gt97_smooth_averaging {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (x : ℝ)
    (C : ℝ) (_hC : 0 ≤ C) (hMb : ∀ x : ℝ, |gt97M x| ≤ C) :
    Summable (fun d : Nat.factoredNumbers S => ((d.val:ℕ):ℝ)⁻¹*gt97M (x/((d.val:ℕ):ℝ))) ∧
    |∑' d : Nat.factoredNumbers S, ((d.val:ℕ):ℝ)⁻¹*gt97M (x/((d.val:ℕ):ℝ))| ≤
      C * gt97SmoothFactor S := by
  let f (d : Nat.factoredNumbers S) := ((d.val:ℕ):ℝ)⁻¹*gt97M (x/((d.val:ℕ):ℝ))
  have hmass := (gt97_smooth_mass S hS).mul_left C
  have hterm (d : Nat.factoredNumbers S) : |f d| ≤ C*((d.val:ℕ):ℝ)⁻¹ := by
    dsimp only [f]
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((d.val:ℕ):ℝ)⁻¹),mul_comm C]
    exact mul_le_mul_of_nonneg_left (hMb _) (by positivity)
  have hs : Summable (fun d => |f d|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm hmass.summable
  have hf : Summable f := Summable.of_norm (by simpa only [Real.norm_eq_abs] using hs)
  have hn := norm_tsum_le_tsum_norm (f := f) (by simpa only [Real.norm_eq_abs] using hs)
  simp only [Real.norm_eq_abs] at hn
  exact ⟨hf,hn.trans
    ((hs.tsum_le_tsum hterm hmass.summable).trans_eq hmass.tsum_eq)⟩

theorem gt97_smooth_M_uniform_bound (Y : ℕ) (hY : Y ≠ 0) (x : ℝ) (hx : 0 ≤ x)
    (C : ℝ) (hC : 0 ≤ C) (hMb : ∀ x : ℝ, |gt97M x| ≤ C) :
    |gt97MY Y x / ((Y:ℝ)/(Y.totient:ℝ))| ≤ C := by
  rw [gt97_smooth_identity_tsum Y hY x hx, ← gt97_smooth_factor_totient Y hY]
  have hp : 0 < gt97SmoothFactor Y.primeFactors := by
    rw [gt97_smooth_factor_totient Y hY]
    exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero hY)
      (by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hY))
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact (gt97_smooth_averaging (fun _ => Nat.prime_of_mem_primeFactors) x C hC hMb).2

theorem gt97_smooth_M_close (Y : ℕ) (hY : Y ≠ 0) (x B C η : ℝ)
    (hB : 0 < B) (hx : B < x) (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hMb : ∀ z : ℝ, |gt97M z| ≤ C)
    (hMa : ∀ z : ℝ, B ≤ z → |gt97M z-1| ≤ η) :
    |gt97MY Y x/((Y:ℝ)/(Y.totient:ℝ))-1| ≤
      η + (C+1)/Real.log (x/B) * gt97Slope Y.primeFactors := by
  let S := Y.primeFactors
  have hS : ∀ p ∈ S, p.Prime := fun _ => Nat.prime_of_mem_primeFactors
  have hx0 := hB.trans hx
  let L := Real.log (x/B)
  have hL : 0 < L := Real.log_pos ((lt_div_iff₀ hB).2 (by simpa using hx))
  let A := gt97SmoothFactor S
  have hA : 0 < A := by
    dsimp [A,S]; rw [gt97_smooth_factor_totient Y hY]
    exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero hY)
      (by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hY))
  have hm := gt97_smooth_mass S hS
  have hlog := gt97_smooth_log_moment S hS
  let g (d : Nat.factoredNumbers S) := ((d.val:ℕ):ℝ)⁻¹ * (gt97M (x/((d.val:ℕ):ℝ))-1)
  have hg : HasSum g (gt97MY Y x - A) := by
    have hf := (gt97_smooth_averaging hS x C hC hMb).1.hasSum
    rw [← gt97_smooth_identity_tsum Y hY x hx0.le] at hf
    exact (hf.sub hm).congr_fun (fun _ => by dsimp [g]; ring)
  have hmajor := (hm.mul_left η).add (hlog.mul_left ((C+1)/L))
  have hgt (d : Nat.factoredNumbers S) : |g d| ≤ η*((d.val:ℕ):ℝ)⁻¹ +
      (C+1)/L * (((d.val:ℕ):ℝ)⁻¹ * Real.log d.val) := by
    have hd : 0 < ((d.val:ℕ):ℝ) := by exact_mod_cast Nat.pos_of_ne_zero d.property.1
    have hd1 : 1 ≤ ((d.val:ℕ):ℝ) := by exact_mod_cast Nat.pos_of_ne_zero d.property.1
    have hlogd := Real.log_nonneg hd1
    dsimp only [g]
    rw [abs_mul,abs_of_pos (inv_pos.mpr hd)]
    rw [show η*((d.val:ℕ):ℝ)⁻¹ + (C+1)/L * (((d.val:ℕ):ℝ)⁻¹ * Real.log d.val) =
      ((d.val:ℕ):ℝ)⁻¹ * (η+(C+1)/L * Real.log d.val) by ring]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hd.le)
    by_cases hbd : B ≤ x/((d.val:ℕ):ℝ)
    · exact (hMa _ hbd).trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hlogd))
    · have h' : x/B ≤ ((d.val:ℕ):ℝ) := by
        have H := (div_lt_iff₀ hd).1 (lt_of_not_ge hbd)
        exact (div_le_iff₀ hB).2 (by linarith only [H])
      have hz : L ≤ Real.log d.val := Real.log_le_log (div_pos hx0 hB) h'
      have hcr : C+1 ≤ (C+1)/L * Real.log d.val := by
        calc
          _ = (C+1)/L * L := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hz (by positivity)
      exact ((abs_sub _ _).trans (by simpa using add_le_add_right (hMb _) 1)).trans
        (hcr.trans (le_add_of_nonneg_left hη))
  have hsq : Summable (fun d => |g d|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hgt hmajor.summable
  have hab : |gt97MY Y x - A| ≤ η*A + (C+1)/L*(A*gt97Slope S) := by
    rw [← hg.tsum_eq]
    have hn := norm_tsum_le_tsum_norm (f := g) (by simpa only [Real.norm_eq_abs] using hsq)
    simp only [Real.norm_eq_abs] at hn
    exact hn.trans ((hsq.tsum_le_tsum hgt hmajor.summable).trans_eq hmajor.tsum_eq)
  rw [← gt97_smooth_factor_totient Y hY, show gt97SmoothFactor Y.primeFactors = A from rfl]
  rw [show gt97MY Y x/A-1 = (gt97MY Y x-A)/A by rw [sub_div,div_self hA.ne'],
    abs_div,abs_of_pos hA]
  apply (div_le_iff₀ hA).2
  change _ ≤ (η+(C+1)/L*gt97Slope S)*A
  convert hab using 1
  ring

theorem gt97_slope_log (e : ℝ) (he : 0 < e) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ Y : ℕ, 0 < Y →
      gt97Slope Y.primeFactors ≤ D + e * Real.log Y := by
  classical
  obtain ⟨K,hK⟩ := exists_nat_gt (1+1/e)
  let f (p : ℕ) := Real.log p/((p:ℝ)-1)
  have hn (p : ℕ) : 0 ≤ f p := by
    by_cases h : p = 0
    · simp [f,h]
    · exact div_nonneg
        (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h))
        (sub_nonneg.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h))
  refine ⟨∑ p ∈ Finset.range K, f p, Finset.sum_nonneg (fun p _ => hn p), ?_⟩
  intro Y hY
  let S := Y.primeFactors
  have hcut : ∀ p : ℕ, K ≤ p → 1/((p:ℝ)-1) ≤ e := by
    intro p hp
    have h := hK.trans_le (show (K:ℝ) ≤ p by exact_mod_cast hp)
    have hp' : 0 < (p:ℝ)-1 := by linarith [one_div_pos.mpr he]
    apply (div_le_iff₀ hp').2
    have h' : 1/e ≤ (p:ℝ)-1 := by linarith
    linarith only [(div_le_iff₀ he).1 h']
  have hlog (p : ℕ) (hp : p ∈ S) : 0 ≤ Real.log p := by
    exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)
  have hlogs : ∑ p ∈ S, Real.log p ≤ Real.log Y := by
    have hN : 0 < ∏ p ∈ S, p := Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos
    have hdiv := Nat.le_of_dvd hY (Nat.prod_primeFactors_dvd Y)
    have hcast : (∏ p ∈ S, (p:ℝ)) = ((∏ p ∈ S, p : ℕ):ℝ) := by simp
    rw [← Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero),hcast]
    exact Real.log_le_log (by exact_mod_cast hN) (by exact_mod_cast hdiv)
  unfold gt97Slope
  change (∑ p ∈ S, f p) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p<K) f]
  apply add_le_add
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    · intro p _ _
      exact hn p
  · calc
      _ ≤ ∑ p ∈ S.filter (fun p => ¬p < K), e * Real.log p := by
        apply Finset.sum_le_sum
        intro p hp
        dsimp only [f]
        rw [← mul_one_div]
        exact (mul_le_mul_of_nonneg_left (hcut p (le_of_not_gt (Finset.mem_filter.mp hp).2))
          (hlog p (Finset.mem_filter.mp hp).1)).trans_eq (mul_comm _ _)
      _ = e*(∑ p ∈ S.filter (fun p => ¬p < K), Real.log p) := (Finset.mul_sum ..).symm
      _ ≤ e*Real.log Y := mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun p hp _ => hlog p hp)).trans hlogs) he.le

theorem gt97_smooth_power_close (W : ℕ) (hW : 0 < W) (s : ℝ) (_hs : 0 < s) (hs1 : s < 1)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∀ r : ℕ, 0 < r → (r:ℝ) ≤ R^s →
      |gt97MY (W*r) (R/(r:ℝ))/((W*r:ℕ)/((W*r).totient:ℝ))-1| ≤ η := by
  obtain ⟨C,hC,hMb⟩ := gt97_M_bound
  let c := (η/2)*(1-s)/2
  have hc : 0 < c := by dsimp [c]; positivity
  let e := c/(4*(C+1))
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨D,_,hSlope⟩ := gt97_slope_log e he
  obtain ⟨B₀,hB₀⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 gt97_M_limit (η/2) (by positivity))
  let B := max 1 B₀
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hMa (z : ℝ) (hz : B ≤ z) : |gt97M z-1| ≤ η/2 := by
    have H := hB₀ z ((le_max_right _ _).trans hz)
    simpa only [Real.dist_eq] using H.le
  have hW0 : 0 < (W:ℝ) := by exact_mod_cast hW
  filter_upwards [eventually_gt_atTop (1:ℝ), eventually_ge_atTop (W:ℝ),
      (tendsto_atTop.1 Real.tendsto_log_atTop) (2*Real.log B/(1-s)),
      (tendsto_atTop.1 Real.tendsto_log_atTop) (2*(C+1)*D/c)]
    with R hR hRW hlogB hlogD r hr hrR
  have hR0 := zero_lt_one.trans hR
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast hr
  have hlogR : 0 < Real.log R := Real.log_pos hR
  have hlogr : Real.log r ≤ s*Real.log R := (Real.le_rpow_iff_log_le hr0 hR0).1 hrR
  let x := R/(r:ℝ)
  have hx0 : 0 < x := div_pos hR0 hr0
  let L := Real.log (x/B)
  have hLalg : L = Real.log R - Real.log r - Real.log B := by
    dsimp [L,x]
    rw [Real.log_div (div_ne_zero hR0.ne' hr0.ne') hB.ne',Real.log_div hR0.ne' hr0.ne']
  have hLB : (1-s)/2 * Real.log R ≤ L := by
    have H := (div_le_iff₀ (sub_pos.mpr hs1)).1 hlogB
    nlinarith only [hLalg,hlogr,H]
  have hL := (mul_pos (by positivity : 0 < (1-s)/2) hlogR).trans_le hLB
  have hxab : 1 < x/B := by
    by_contra! h
    exact (not_le_of_gt hL) (Real.log_nonpos (div_nonneg hx0.le hB.le) h)
  have hxB : B < x := by simpa only [one_mul] using (lt_div_iff₀ hB).1 hxab
  have hWr : 0 < W*r := Nat.mul_pos hW hr
  have hlogWr : Real.log ((W*r:ℕ):ℝ) ≤ 2*Real.log R := by
    rw [Nat.cast_mul,Real.log_mul hW0.ne' hr0.ne']
    have hlogW := Real.log_le_log hW0 hRW
    nlinarith only [hlogW,hlogr,mul_nonneg (sub_nonneg.mpr hs1.le) hlogR.le]
  have hcoef : (C+1)*e = c/4 := by dsimp [e]; field_simp
  have h1 : (C+1)*D ≤ c/2*Real.log R := by
    have H := (div_le_iff₀ hc).1 hlogD
    linarith only [H]
  have h2 : (C+1)*gt97Slope (W*r).primeFactors ≤ (η/2)*L := by
    calc
      _ ≤ (C+1)*(D+e*Real.log ((W*r:ℕ):ℝ)) :=
        mul_le_mul_of_nonneg_left (hSlope _ hWr) (by positivity)
      _ = (C+1)*D + c/4*Real.log ((W*r:ℕ):ℝ) := by rw [mul_add,← mul_assoc,hcoef]
      _ ≤ c*Real.log R := by
        have H := mul_le_mul_of_nonneg_left hlogWr (by positivity : 0 ≤ c/4)
        linarith only [h1,H]
      _ = (η/2)*((1-s)/2*Real.log R) := by dsimp [c]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLB (by positivity)
  have H := gt97_smooth_M_close (W*r) hWr.ne' x B C (η/2) hB hxB (by positivity)
    (by positivity) hMb hMa
  apply H.trans
  have H' : (C+1)/L*gt97Slope (W*r).primeFactors ≤ η/2 := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hL).2 h2
  change η/2 + (C+1)/L*gt97Slope (W*r).primeFactors ≤ η
  linarith only [H']

theorem gt97_M_log_agree (W : ℕ) (x : ℝ) : gt97MY W x = gt97MobiusLog W x := by
  have h : Finset.Ioc 0 ⌊x⌋₊ = gt97Indices x := by
    ext n
    simp only [gt97Indices,Finset.mem_Ioc,Finset.mem_Icc]
    omega
  unfold gt97MY gt97MobiusLog
  rw [h]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : W.Coprime d <;> simp [hd, gt97Coeff, div_eq_mul_inv, mul_right_comm]

theorem gt97_uniform_global (W : ℕ) (hW : 0 < W) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R in atTop, ∀ r ∈ gt97Indices R, |gt97Coord W R r| ≤ C := by
  obtain ⟨C,hC,hMb⟩ := gt97_M_bound
  refine ⟨C,zero_lt_one.trans_le hC,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR r hr
  have h0 : 0 < r := (Finset.mem_Icc.mp hr).1
  rw [gt97Coord, ← gt97_M_log_agree]
  exact gt97_smooth_M_uniform_bound (W*r) (Nat.mul_pos hW h0).ne' _
    (div_nonneg hR (Nat.cast_nonneg _)) C (zero_le_one.trans hC) hMb

theorem gt97_uniform_close (W : ℕ) (hW : 0 < W) (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ R in atTop, ∀ r ∈ gt97Indices (R^s), |gt97Coord W R r - 1| ≤ η := by
  filter_upwards [gt97_smooth_power_close W hW s hs hs1 η hη,
    eventually_ge_atTop (0:ℝ)] with R h hR r hr
  obtain ⟨hr1,hrR⟩ := Finset.mem_Icc.mp hr
  rw [gt97Coord, ← gt97_M_log_agree]
  exact h r hr1 ((Nat.le_floor_iff (Real.rpow_nonneg hR _)).1 hrR)

theorem gtSB_integerPoints_iff {I : Set ℝ} (hA : BddAbove I) (hB : BddBelow I) (z : ℤ) :
    z ∈ gtIntegerPoints I ↔ (z:ℝ) ∈ I := by
  unfold gtIntegerPoints
  simp only [Finset.mem_filter,Finset.mem_Icc]
  refine ⟨And.right, fun hz => ⟨⟨?_,?_⟩,hz⟩⟩
  · exact_mod_cast ((Int.floor_le (sInf I)).trans (csInf_le hB hz))
  · exact_mod_cast ((le_csSup hA hz).trans (Int.le_ceil (sSup I)))

theorem gtSB_long_interval {I : Set ℝ} {L : ℝ} (hI : gtInterval I L) (hL : 2 < L) :
    ∃ a b : ℤ, a ≤ b ∧ gtIntegerPoints I = Finset.Ico a b ∧
      L-2 ≤ ((gtIntegerPoints I).card:ℝ) := by
  obtain ⟨hc,hn,hA,hB,hLen⟩ := hI
  have hmid (z : ℤ) (h₁ : sInf I < (z:ℝ)) (h₂ : (z:ℝ) < sSup I) :
      z ∈ gtIntegerPoints I := by
    obtain ⟨u,hu,hu'⟩ := exists_lt_of_csInf_lt hn h₁
    obtain ⟨v,hv,hv'⟩ := exists_lt_of_lt_csSup hn h₂
    exact (gtSB_integerPoints_iff hA hB _).2 (hc.out hu hv ⟨hu'.le,hv'.le⟩)
  let a₀ := ⌊sInf I⌋ + 1
  let b₀ := ⌈sSup I⌉
  have hm₁ : sInf I < (a₀:ℝ) := by
    simp [a₀,Int.cast_add,Int.cast_one]
  have ha₀ : (a₀:ℝ) ≤ sInf I+1 := by
    simpa [a₀] using add_le_add_right (Int.floor_le (sInf I)) (1:ℝ)
  have hb₀ : sSup I ≤ (b₀:ℝ) := Int.le_ceil _
  have hSub : Finset.Ico a₀ b₀ ⊆ gtIntegerPoints I := by
    intro z hz
    obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hz
    exact hmid z (hm₁.trans_le (by exact_mod_cast ha)) ((Int.lt_ceil).1 hb)
  have hl : a₀ < b₀ := by
    exact_mod_cast (show (a₀:ℝ) < (b₀:ℝ) by linarith only [ha₀,hb₀,hLen,hL])
  have hnp : (gtIntegerPoints I).Nonempty := ⟨a₀,hSub (Finset.mem_Ico.mpr ⟨le_rfl,hl⟩)⟩
  let a := (gtIntegerPoints I).min' hnp
  let zmax := (gtIntegerPoints I).max' hnp
  have ha : a ∈ gtIntegerPoints I := Finset.min'_mem _ _
  have hb : zmax ∈ gtIntegerPoints I := Finset.max'_mem _ _
  have hz : a ≤ zmax := Finset.min'_le _ _ hb
  refine ⟨a,zmax+1,by omega,?_ ,?_⟩
  · ext x
    rw [Finset.mem_Ico]
    refine ⟨fun hx => ⟨Finset.min'_le _ _ hx, by
      have := Finset.le_max' _ _ hx; omega⟩, fun ⟨hx₁,hx₂⟩ => ?_⟩
    have hx₂' : x ≤ zmax := by omega
    apply (gtSB_integerPoints_iff hA hB _).2
    exact hc.out ((gtSB_integerPoints_iff hA hB _).1 ha)
      ((gtSB_integerPoints_iff hA hB _).1 hb)
      ⟨by exact_mod_cast hx₁,by exact_mod_cast hx₂'⟩
  · have HI : ((Finset.Ico a₀ b₀).card:ℤ) = (b₀-a₀:ℤ) := by
      rw [Int.card_Ico,Int.toNat_of_nonneg (sub_nonneg.mpr hl.le)]
    have H : ((Finset.Ico a₀ b₀).card:ℝ) = ((b₀-a₀:ℤ):ℝ) := by exact_mod_cast HI
    have ht : ((Finset.Ico a₀ b₀).card:ℝ) ≤ ((gtIntegerPoints I).card:ℝ) := by
      exact_mod_cast Finset.card_le_card hSub
    push_cast at H
    linarith only [H,ht,ha₀,hb₀,hLen]

theorem gtSB_int_residue_card (q : ℕ) [NeZero q] (z : ZMod q) (a b : ℤ) (hab : a ≤ b) :
    |(((Finset.Ico a b).filter (fun x : ℤ => (x : ZMod q) = z)).card:ℝ) -
      ((Finset.Ico a b).card:ℝ)/(q:ℝ)| ≤ 1 := by
  have hq : 0 < (q:ℤ) := by exact_mod_cast NeZero.pos q
  have h : ∀ x : ℤ, (x : ZMod q) = z ↔ x ≡ (z.val:ℤ) [ZMOD (q:ℤ)] := fun x => by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
  simpa [h] using gt97_ico_card_error a b (z.val:ℤ) hab hq

theorem gtSB_prod_near_one {ι : Type*} (s : Finset ι) (f : ι → ℝ) (η : ℝ)
    (hη : η ≤ 1) (hf : ∀ j ∈ s, |f j - 1| ≤ η) :
    |(∏ j ∈ s, f j) - 1| ≤ ((2:ℝ)^s.card-1)*η := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hsmall := hf i (Finset.mem_insert_self _ _)
    have hη0 : 0 ≤ η := (abs_nonneg _).trans hsmall
    have hi' : |f i| ≤ 2 := by
      have H := abs_add_le (f i-1) 1
      rw [sub_add_cancel,abs_one] at H
      linarith only [H,hsmall,hη]
    have H := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    calc
      _ = |f i*((∏ j ∈ s, f j)-1)+(f i-1)| := by congr 1; ring
      _ ≤ |f i| * |(∏ j ∈ s, f j)-1| + |f i-1| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ 2*(((2:ℝ)^s.card-1)*η)+η := add_le_add
        ((mul_le_mul_of_nonneg_right hi' (abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_left H zero_le_two)) hsmall
      _ = _ := by rw [pow_succ]; ring

noncomputable def gtSBBox {t : ℕ} (a b : Fin t → ℤ) : Finset (Fin t → ℤ) :=
  Fintype.piFinset (fun j => Finset.Ico (a j) (b j))

noncomputable def gtSBEnvelope {t q : ℕ} [NeZero q] (a b : Fin t → ℤ)
    (z : Fin t → ZMod q) : Finset (Fin t → ℤ) := by
  classical
  exact (gtSBBox a b).filter (fun x => ∀ j, (x j : ZMod q) = z j)

theorem gtSB_envelope_count {t q : ℕ} [NeZero q] (a b : Fin t → ℤ) (z : Fin t → ZMod q) :
    ((gtSBEnvelope a b z).card:ℝ) =
      ∏ j, ((((Finset.Ico (a j) (b j)).filter (fun x : ℤ => (x:ZMod q) = z j)).card:ℕ):ℝ) := by
  classical
  have h : gtSBEnvelope a b z =
      Fintype.piFinset (fun j => Finset.filter (fun x : ℤ => (x:ZMod q) = z j) (Finset.Ico (a j) (b j))) := by
    ext x
    simp only [gtSBEnvelope,gtSBBox,Finset.mem_filter,Fintype.mem_piFinset]
    exact ⟨fun h j => ⟨h.1 j,h.2 j⟩,fun h => ⟨fun j => (h j).1,fun j => (h j).2⟩⟩
  simp [h, Nat.cast_prod]

theorem gtSB_residue_partition {t q : ℕ} [NeZero q] (a b : Fin t → ℤ)
    (T : Finset (Fin t → ZMod q)) :
    ((gtSBBox a b).filter (fun x => (fun j => (x j:ZMod q)) ∈ T)).card =
      ∑ z ∈ T, (gtSBEnvelope a b z).card := by
  classical
  rw [← Finset.sum_card_fiberwise_eq_card_filter (gtSBBox a b) T
    (fun x j => (x j:ZMod q))]
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  simp only [gtSBEnvelope,funext_iff]

theorem gtSB_periodic_box {t q : ℕ} [NeZero q] (a b : Fin t → ℤ)
    (T : Finset (Fin t → ZMod q)) (L : ℝ) (hL : 0 < L) (hqL : (q:ℝ) ≤ L)
    (hab : ∀ j, a j ≤ b j) (hN : ∀ j, L ≤ ((Finset.Ico (a j) (b j)).card:ℝ)) :
    |(((gtSBBox a b).filter (fun x => (fun j => (x j:ZMod q)) ∈ T)).card:ℝ) /
      ((gtSBBox a b).card:ℝ) - (T.card:ℝ)/(q:ℝ)^t| ≤
      ((2:ℝ)^t-1)*((q:ℝ)/L) := by
  classical
  let A (j : Fin t) : ℝ := ((Finset.Ico (a j) (b j)).card:ℝ)
  let B (z : Fin t → ZMod q) (j : Fin t) : ℝ :=
    (((Finset.Ico (a j) (b j)).filter (fun u : ℤ => (u:ZMod q) = z j)).card:ℝ)
  let η := (q:ℝ)/L
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hη : η ≤ 1 := (div_le_one hL).2 hqL
  have hA (j : Fin t) : 0 < A j := hL.trans_le (hN j)
  have hbox : ((gtSBBox a b).card:ℝ) = ∏ j, A j := by simp [gtSBBox,A,Nat.cast_prod]
  have hbox0 : 0 < ((gtSBBox a b).card:ℝ) := by rw [hbox]; exact Finset.prod_pos (fun j _ => hA j)
  have hp (z : Fin t → ZMod q) :
      |((gtSBEnvelope a b z).card:ℝ)/((gtSBBox a b).card:ℝ) - 1/(q:ℝ)^t| ≤
        (((2:ℝ)^t-1)*η)/(q:ℝ)^t := by
    let f (j : Fin t) := (q:ℝ)*B z j/A j
    have hf (j : Fin t) : |f j-1| ≤ η := by
      have heq : f j - 1 = ((q:ℝ)/A j)*(B z j-A j/(q:ℝ)) := by
        change (q:ℝ)*B z j/A j - 1 = _
        field_simp [(hA j).ne',hq.ne']
      rw [heq,abs_mul,abs_of_nonneg (div_nonneg hq.le (hA j).le)]
      exact (mul_le_of_le_one_right (div_nonneg hq.le (hA j).le)
        (gtSB_int_residue_card q (z j) (a j) (b j) (hab j))).trans
        (div_le_div_of_nonneg_left hq.le hL (hN j))
    have H := gtSB_prod_near_one Finset.univ f η hη (fun j _ => hf j)
    simp only [Finset.card_univ,Fintype.card_fin] at H
    have hprod : ∏ j, f j = (q:ℝ)^t*((gtSBEnvelope a b z).card:ℝ)/((gtSBBox a b).card:ℝ) := by
      dsimp [f]
      rw [Finset.prod_div_distrib,Finset.prod_mul_distrib,
        Finset.prod_const,Finset.card_univ,Fintype.card_fin,hbox,gtSB_envelope_count]
    rw [hprod] at H
    have hqpos : 0 < (q:ℝ)^t := pow_pos hq _
    have H' := div_le_div_of_nonneg_right H hqpos.le
    calc
      _ = |((q:ℝ)^t*((gtSBEnvelope a b z).card:ℝ)/((gtSBBox a b).card:ℝ)-1)/(q:ℝ)^t| := by
        apply congrArg abs
        field_simp
      _ = |(q:ℝ)^t*((gtSBEnvelope a b z).card:ℝ)/((gtSBBox a b).card:ℝ)-1|/(q:ℝ)^t := by
        rw [abs_div,abs_of_pos hqpos]
      _ ≤ _ := H'
  rw [gtSB_residue_partition, Nat.cast_sum,Finset.sum_div,
    show (T.card:ℝ)/(q:ℝ)^t = ∑ _ ∈ T, 1/(q:ℝ)^t by simp [div_eq_mul_inv,nsmul_eq_mul],
    ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ T, (((2:ℝ)^t-1)*η)/(q:ℝ)^t := Finset.sum_le_sum fun z _ => hp z
    _ = (((2:ℝ)^t-1)*η)*((T.card:ℝ)/(q:ℝ)^t) := by simp [div_eq_mul_inv,nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg
      (sub_nonneg.mpr (one_le_pow₀ one_le_two)) (div_nonneg hq.le hL.le))
      ((div_le_one (pow_pos hq _)).2 (by
        have hc := Finset.card_le_univ T
        simpa [Fintype.card_fun,ZMod.card] using (show (T.card:ℝ) ≤
          (Fintype.card (Fin t → ZMod q):ℝ) by exact_mod_cast hc)))

noncomputable def gtSBChoices (R : ℝ) (m : ℕ) : Finset (Fin m → ℕ × ℕ) :=
  Fintype.piFinset (fun _ => gt97Indices R ×ˢ gt97Indices R)

def gtSBRowMod {m : ℕ} (u : Fin m → ℕ × ℕ) (i : Fin m) : ℕ :=
  (u i).1.lcm (u i).2

def gtSBPeriod {m : ℕ} (u : Fin m → ℕ × ℕ) : ℕ :=
  Finset.univ.lcm (gtSBRowMod u)

noncomputable def gtSBCoeff {m : ℕ} (R : ℝ) (u : Fin m → ℕ × ℕ) : ℝ :=
  ∏ i, gt97Coeff R (u i).1 * gt97Coeff R (u i).2

noncomputable def gtSBCount {m t : ℕ} (u : Fin m → ℕ × ℕ)
    (a b : Fin t → ℤ) (F : (Fin t → ℤ) → Fin m → ℤ) : ℝ := by
  classical
  exact (((gtSBBox a b).filter (fun x => ∀ i, (gtSBRowMod u i : ℤ) ∣ F x i)).card:ℝ) /
    ((gtSBBox a b).card:ℝ)

theorem gtSB_expand {m t : ℕ} (R : ℝ) (a b : Fin t → ℤ) (F : (Fin t → ℤ) → Fin m → ℤ) :
    gtAvgFinset (gtSBBox a b) (fun x => ∏ i, gtTruncated R (F x i)^2) =
      ∑ u ∈ gtSBChoices R m, gtSBCoeff R u * gtSBCount u a b F := by
  classical
  have heq (x : Fin t → ℤ) :
      (∏ i, gtTruncated R (F x i)^2) = ∑ u ∈ gtSBChoices R m,
        if ∀ i, (gtSBRowMod u i:ℤ) ∣ F x i then gtSBCoeff R u else (0:ℝ) := by
    have he (i : Fin m) : gtTruncated R (F x i)^2 =
        ∑ p ∈ gt97Indices R ×ˢ gt97Indices R,
          if ((p.1.lcm p.2:ℕ):ℤ) ∣ F x i then gt97Coeff R p.1*gt97Coeff R p.2 else 0 := by
      rw [Finset.sum_product]
      exact gt97_expand R (F x i)
    simp only [he]
    rw [Finset.prod_univ_sum]
    apply Finset.sum_congr rfl
    intro u _
    by_cases h : ∀ i, (gtSBRowMod u i:ℤ) ∣ F x i
    · rw [ite_eq_left h]
      apply Finset.prod_congr rfl
      intro i _
      exact ite_eq_left (h i)
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨i,hi⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  unfold gtAvgFinset
  simp only [heq]
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  unfold gtSBCount
  ring

theorem gtSB_coeff_total {m : ℕ} (R : ℝ) (hR : 1 ≤ R) :
    ∑ u ∈ gtSBChoices R m, |gtSBCoeff R u| ≤ R^(4*m) := by
  classical
  have H : (∑ d ∈ gt97Indices R, |gt97Coeff R d|) ≤ R^2 :=
    gt97_coeff_sum_le R hR
  have HP : 0 ≤ (∑ d ∈ gt97Indices R, |gt97Coeff R d|) :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hc : ∑ u ∈ gtSBChoices R m, |gtSBCoeff R u| =
      (∑ d ∈ gt97Indices R, |gt97Coeff R d|)^(2*m) := by
    let f (_ : Fin m) (x : ℕ × ℕ) := |gt97Coeff R x.1| * |gt97Coeff R x.2|
    simp only [gtSBChoices,gtSBCoeff, Finset.abs_prod, abs_mul]
    change (∑ u ∈ Fintype.piFinset (fun _ => gt97Indices R ×ˢ gt97Indices R),
      ∏ i, f i (u i)) = _
    rw [Finset.sum_prod_piFinset]
    simp only [f,Finset.sum_product,← Finset.mul_sum,← Finset.sum_mul]
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin, pow_mul, pow_two]
  exact hc.trans_le ((pow_le_pow_left₀ HP H _).trans_eq (by rw [← pow_mul]; ring_nf))

theorem gtSB_period_bound {R : ℝ} (hR : 1 ≤ R) {m : ℕ} {u : Fin m → ℕ × ℕ}
    (hu : u ∈ gtSBChoices R m) :
    0 < gtSBPeriod u ∧ (gtSBPeriod u : ℝ) ≤ R^(2*m) := by
  have hi (i : Fin m) : (u i).1 ∈ gt97Indices R ∧ (u i).2 ∈ gt97Indices R :=
    Finset.mem_product.mp (Fintype.mem_piFinset.mp hu i)
  have h₁ (i : Fin m) : 0 < (u i).1 := (Finset.mem_Icc.mp (hi i).1).1
  have h₂ (i : Fin m) : 0 < (u i).2 := (Finset.mem_Icc.mp (hi i).2).1
  have hdvd : gtSBPeriod u ∣ ∏ i, gtSBRowMod u i :=
    Finset.lcm_dvd fun i hi => Finset.dvd_prod_of_mem _ hi
  have hProd : 0 < ∏ i, gtSBRowMod u i := Finset.prod_pos (fun i _ => Nat.lcm_pos (h₁ i) (h₂ i))
  refine ⟨Nat.pos_of_dvd_of_pos hdvd hProd,?_⟩
  apply (show (gtSBPeriod u:ℝ) ≤ ((∏ i, gtSBRowMod u i : ℕ):ℝ) by
    exact_mod_cast Nat.le_of_dvd hProd hdvd).trans
  push_cast
  rw [show R^(2*m) = ∏ _ : Fin m, R^2 by simp [Finset.prod_const, pow_mul]]
  apply Finset.prod_le_prod₀ (fun i _ => show 0 ≤ (gtSBRowMod u i:ℝ) from Nat.cast_nonneg _)
  intro i _
  have hd : ((u i).1:ℝ) ≤ R := (Nat.le_floor_iff (zero_le_one.trans hR)).1
    (Finset.mem_Icc.mp (hi i).1).2
  have he : ((u i).2:ℝ) ≤ R := (Nat.le_floor_iff (zero_le_one.trans hR)).1
    (Finset.mem_Icc.mp (hi i).2).2
  have hl : gtSBRowMod u i ≤ (u i).1*(u i).2 :=
    Nat.le_of_dvd (Nat.mul_pos (h₁ i) (h₂ i)) (Nat.lcm_dvd
      (dvd_mul_right _ _) (dvd_mul_left _ _))
  rw [pow_two]
  exact (show (gtSBRowMod u i : ℝ) ≤ ((u i).1:ℝ)*((u i).2:ℝ) by exact_mod_cast hl).trans
    (mul_le_mul hd he (Nat.cast_nonneg _) (zero_le_one.trans hR))

theorem gtSB_cast_periodic {m t : ℕ} (u : Fin m → ℕ × ℕ) (W : ℤ)
    (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ) [NeZero (gtSBPeriod u)]
    (x : Fin t → ℤ) (i : Fin m) :
    (gtSBRowMod u i:ℤ) ∣ W*((∑ j, L i j*x j)+b i)+1 ↔
      (gtSBRowMod u i:ℤ) ∣
        W*((∑ j, L i j*((x j : ZMod (gtSBPeriod u)).val:ℤ))+b i)+1 := by
  have hmod (j : Fin t) :
      x j ≡ ((x j : ZMod (gtSBPeriod u)).val:ℤ) [ZMOD (gtSBRowMod u i:ℤ)] := by
    apply Int.ModEq.of_dvd (n := (gtSBPeriod u:ℤ))
    · exact_mod_cast Finset.dvd_lcm (f := gtSBRowMod u) (Finset.mem_univ i)
    · rw [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast,ZMod.natCast_zmod_val]
  have h := (Int.ModEq.sum (s := (Finset.univ : Finset (Fin t)))
    (fun j _ => (hmod j).mul_left (L i j))).add_right (b i)
  have H := (h.mul_left W).add_right 1
  rw [← Int.modEq_zero_iff_dvd, ← Int.modEq_zero_iff_dvd]
  exact ⟨fun h0 => H.symm.trans h0, fun h0 => H.trans h0⟩

noncomputable def gtSBDensity {m t : ℕ} (u : Fin m → ℕ × ℕ)
    (W : ℤ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ) : ℝ := by
  classical
  exact if hq : gtSBPeriod u = 0 then 0 else
    letI : NeZero (gtSBPeriod u) := ⟨hq⟩
    (((Finset.univ : Finset (Fin t → ZMod (gtSBPeriod u))).filter (fun z =>
        ∀ i, (gtSBRowMod u i:ℤ) ∣ W*((∑ j, L i j*(z j).val)+b i)+1)).card:ℝ) /
      (gtSBPeriod u:ℝ)^t

noncomputable def gtSBF (W : ℤ) {m t : ℕ} (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ)
    (x : Fin t → ℤ) (i : Fin m) : ℤ :=
  W*((∑ j, L i j*x j)+b i)+1

noncomputable def gtSBMoment (R : ℝ) (W : ℤ) {m t : ℕ}
    (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ) : ℝ :=
  ∑ u ∈ gtSBChoices R m, gtSBCoeff R u * gtSBDensity u W L b

theorem gtSB_density_error {m t : ℕ} (a c : Fin t → ℤ) (u : Fin m → ℕ × ℕ)
    (hq : 0 < gtSBPeriod u) (W : ℤ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ)
    (H : ℝ) (hH : 0 < H) (hqH : (gtSBPeriod u:ℝ) ≤ H)
    (hac : ∀ j, a j ≤ c j) (hN : ∀ j, H ≤ ((Finset.Ico (a j) (c j)).card:ℝ)) :
    |gtSBCount u a c (gtSBF W L b)-gtSBDensity u W L b| ≤
      ((2:ℝ)^t-1)*((gtSBPeriod u:ℝ)/H) := by
  classical
  let inst : NeZero (gtSBPeriod u) := ⟨hq.ne'⟩
  let T := (Finset.univ : Finset (Fin t → ZMod (gtSBPeriod u))).filter (fun z =>
      ∀ i, (gtSBRowMod u i:ℤ) ∣ W*((∑ j, L i j*(z j).val)+b i)+1)
  have heq : (gtSBBox a c).filter (fun x => ∀ i, (gtSBRowMod u i:ℤ) ∣ gtSBF W L b x i) =
      (gtSBBox a c).filter (fun x => (fun j => (x j : ZMod (gtSBPeriod u))) ∈ T) := by
    ext x
    rw [Finset.mem_filter,Finset.mem_filter]
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, gtSBF]
    exact and_congr_right (fun _ => forall_congr' (fun i => gtSB_cast_periodic u W L b x i))
  rw [gtSBCount,heq]
  simp only [gtSBDensity, dite_eq_right (NeZero.ne (gtSBPeriod u))]
  exact gtSB_periodic_box a c T H hH hqH hac hN

theorem gtSB_moment_box_error {m t : ℕ} (a c : Fin t → ℤ) (W : ℤ)
    (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ)
    (R H : ℝ) (hR : 1 ≤ R) (hH : 0 < H) (hRH : R^(2*m) ≤ H)
    (hac : ∀ j, a j ≤ c j) (hN : ∀ j, H ≤ ((Finset.Ico (a j) (c j)).card:ℝ)) :
    |gtAvgFinset (gtSBBox a c) (fun x => ∏ i, gtTruncated R (gtSBF W L b x i)^2) -
      gtSBMoment R W L b| ≤
      (((2:ℝ)^t-1)*(R^(2*m)/H))*R^(4*m) := by
  rw [gtSB_expand,gtSBMoment,← Finset.sum_sub_distrib]
  let E := ((2:ℝ)^t-1)*(R^(2*m)/H)
  have h₁ : 0 ≤ (2:ℝ)^t-1 := sub_nonneg.mpr (one_le_pow₀ one_le_two)
  have hE : 0 ≤ E := mul_nonneg h₁ (div_nonneg (pow_nonneg (zero_le_one.trans hR) _) hH.le)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ u ∈ gtSBChoices R m, E*|gtSBCoeff R u| := by
      apply Finset.sum_le_sum
      intro u hu
      obtain ⟨hq,hqu⟩ := gtSB_period_bound hR hu
      have hu := (gtSB_density_error a c u hq W L b H hH (hqu.trans hRH) hac hN).trans
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hqu hH.le) h₁)
      rw [← mul_sub,abs_mul,mul_comm E]
      exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
    _ = E*(∑ u ∈ gtSBChoices R m, |gtSBCoeff R u|) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (gtSB_coeff_total R hR) hE

theorem gtSB_interval_box_error {m t : ℕ} (B : Fin t → Set ℝ) (W : ℤ)
    (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ)
    (R T : ℝ) (hR : 1 ≤ R) (hT : 2 < T) (hRT : R^(2*m) ≤ T-2)
    (hB : ∀ j, gtInterval (B j) T) :
    |gtAvgFinset (Fintype.piFinset fun j => gtIntegerPoints (B j))
      (fun x => ∏ i, gtTruncated R (gtSBF W L b x i)^2) - gtSBMoment R W L b| ≤
      (((2:ℝ)^t-1)*(R^(2*m)/(T-2)))*R^(4*m) := by
  classical
  have hInt j := gtSB_long_interval (hB j) hT
  choose a c hac heq hN using hInt
  have hb : (Fintype.piFinset fun j => gtIntegerPoints (B j)) = gtSBBox a c := by
    unfold gtSBBox
    simp only [heq]
  rw [hb]
  exact gtSB_moment_box_error a c W L b R (T-2) hR (by linarith) hRT hac (by simpa only [← heq] using hN)

theorem gtSB_R_tendsto (k : ℕ) (hk : 3 ≤ k) :
    Tendsto (fun N : gtPrimeMod => gtR k N.val) gtPrimeLimit atTop := by
  have hN : Tendsto (fun N : gtPrimeMod => (N.val : ℝ)) gtPrimeLimit atTop :=
    tendsto_natCast_atTop_atTop.comp Filter.tendsto_comap
  exact (tendsto_rpow_atTop (gt97Exponent_pos k hk)).comp hN

theorem gtSB_main_ge_one (k : ℕ) (hk : 3 ≤ k) :
    ∀ᶠ N in gtPrimeLimit, ∀ w : ℕ, 1 ≤ gtMainTerm k N.val w := by
  filter_upwards [(tendsto_atTop.1 (gtSB_R_tendsto k hk)) (Real.exp 1)] with N hN w
  have hlog := Real.log_le_log (Real.exp_pos _) hN
  rw [Real.log_exp] at hlog
  have hW : (0:ℝ) < gtW w := by exact_mod_cast gtW_pos w
  have hφ : (0:ℝ) < (gtW w).totient := by exact_mod_cast Nat.totient_pos.mpr (gtW_pos w)
  unfold gtMainTerm
  rw [le_div_iff₀ hφ, one_mul]
  exact (show ((gtW w).totient:ℝ) ≤ gtW w by exact_mod_cast Nat.totient_le _).trans
    (le_mul_of_one_le_right hW.le hlog)

theorem gtSB_interval_small_error (k m t : ℕ) (hk : 3 ≤ k) (hm : 0 < m) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in gtPrimeLimit, ∀ (W : ℤ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ)
      (B : Fin t → Set ℝ), (∀ j, gtInterval (B j) (gtR k N.val^(10*m))) →
      |gtAvgFinset (Fintype.piFinset fun j => gtIntegerPoints (B j))
        (fun x => ∏ i, gtTruncated (gtR k N.val) (gtSBF W L b x i)^2) -
          gtSBMoment (gtR k N.val) W L b| < ε := by
  let C := (2:ℝ)^t - 1
  have hC : 0 ≤ C := sub_nonneg.mpr (one_le_pow₀ one_le_two)
  have hRt := gtSB_R_tendsto k hk
  filter_upwards [tendsto_atTop.1 hRt 2,
    tendsto_atTop.1 hRt (2*C/ε+1)] with N hN hCut W L b B hB
  let R := gtR k N.val
  have hR : 1 ≤ R := (by norm_num : (1:ℝ) ≤ 2).trans hN
  have hp : 0 < R := zero_lt_one.trans_le hR
  have hT : 4 ≤ R^(10*m) := by
    calc
      _ = (2:ℝ)^2 := by norm_num
      _ ≤ R^2 := pow_le_pow_left₀ (by norm_num) hN _
      _ ≤ _ := pow_le_pow_right₀ hR (by omega)
  have hc : R^(6*m+1) ≤ R^(10*m) := pow_le_pow_right₀ hR (by omega)
  have hq : R^(2*m) ≤ R^(10*m)-2 := by
    have hd : R^(2*m)*2 ≤ R^(2*m)*R := mul_le_mul_of_nonneg_left hN (by positivity)
    rw [← pow_succ] at hd
    have he : R^(2*m+1) ≤ R^(10*m) := pow_le_pow_right₀ hR (by omega)
    linarith only [hT,hd,he]
  have H := gtSB_interval_box_error B W L b R (R^(10*m)) hR (by linarith only [hT]) hq hB
  apply H.trans_lt
  calc
    _ = C*(R^(6*m)/(R^(10*m)-2)) := by
      rw [← show 2*m+4*m=6*m by omega, pow_add]
      ring
    _ ≤ C*(2/R) := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply (div_le_div_iff₀ (by linarith only [hT] : (0:ℝ) < R^(10*m)-2) hp).2
      rw [← pow_succ]
      linarith only [hc,hT]
    _ = (2*C)/R := by ring
    _ < ε := by
      apply (div_lt_iff₀ hp).2
      have hh : 2*C/ε < R := by linarith only [hCut]
      linarith only [(div_lt_iff₀ hε).1 hh]

def gtSBArithmeticLF : Prop :=
  ∀ (k m t : ℕ), 3 ≤ k → 0 < m → 0 < t → gtSlow fun w =>
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in gtPrimeLimit,
      ∀ (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ),
        (∀ i j, |(L i j : ℝ)| ≤ Real.sqrt (w N) / 2) →
        (∀ i, ∃ j, L i j ≠ 0) →
        (∀ i i', i ≠ i' → ∀ q : ℚ, ∃ j, (L i j : ℚ) ≠ q * (L i' j : ℚ)) →
        |gtSBMoment (gtR k N.val) (gtW (w N)) L b / gtMainTerm k N.val (w N)^m - 1| < ε

theorem gtSB_lf_of_arithmetic (h : gtSBArithmeticLF) : Audit.A2540.claim_16 := by
  intro k m t hk hm ht
  obtain ⟨w₀, hw₀, hs⟩ := h k m t hk hm ht
  refine ⟨w₀,hw₀,?_⟩
  intro w hw h₀ ε hε
  have hε₂ : 0 < ε/2 := by positivity
  filter_upwards [hs w hw h₀ (ε/2) hε₂, gtSB_main_ge_one k hk,
    gtSB_interval_small_error k m t hk hm (ε/2) hε₂] with N ha hM hE L b B hL hNZ hNP hB
  let M := gtMainTerm k N.val (w N)^m
  let Q := gtSBMoment (gtR k N.val) (gtW (w N)) L b
  let A := gtAvgFinset (Fintype.piFinset fun j => gtIntegerPoints (B j))
    (fun x => ∏ i, gtTruncated (gtR k N.val) (gtSBF (gtW (w N)) L b x i)^2)
  have hM1 : 1 ≤ M := one_le_pow₀ (hM (w N))
  have hM0 := zero_lt_one.trans_le hM1
  have hh₁ : |Q/M-1| < ε/2 := ha L b hL hNZ hNP
  have hh₂ : |A-Q| < ε/2 := hE _ _ _ _ hB
  change |A/M-1| < ε
  rw [show A/M - 1 = (A-Q)/M+(Q/M-1) by ring]
  apply (abs_add_le _ _).trans_lt
  rw [abs_div,abs_of_pos hM0]
  have hh₂' := (div_le_self (abs_nonneg (A-Q)) hM1).trans_lt hh₂
  linarith only [hh₂',hh₁]

def gtSBArithmeticCorr : Prop :=
  ∀ (k m : ℕ), 3 ≤ k → 1 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ gtSlow fun w =>
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in gtPrimeLimit, ∀ h : Fin m → ℤ,
      Function.Injective h → (∀ i, (h i).natAbs ≤ N.val ^ 2) →
      gtSBMoment (gtR k N.val) (gtW (w N) : ℤ) (fun _ (_ : Fin 1) => 1) h ≤
        (1 + ε) * gtMainTerm k N.val (w N) ^ m *
          ∏ p ∈ (gtDelta h).primeFactors, (1 + C * (p : ℝ) ^ (-(1 / 2 : ℝ)))

theorem gtSB_corr_of_arithmetic (hA : gtSBArithmeticCorr) : claim_17 := by
  classical
  intro k m hk hm
  obtain ⟨C, hC, v, hv, hV⟩ := hA k m hk hm
  refine ⟨C, hC, v, hv, fun w hw hcap ε hε => ?_⟩
  have hε₂ : 0 < ε / 2 := by positivity
  have he := gtSB_interval_small_error k m 1 hk (by omega) (ε/2) hε₂
  filter_upwards [hV w hw hcap (ε/2) hε₂, he, gtSB_main_ge_one k hk] with N hN hE hM
  intro I h hI hInject hSmall
  let L : Fin m → Fin 1 → ℤ := fun _ _ => 1
  let W : ℤ := gtW (w N)
  let P : ℝ := gtMainTerm k N.val (w N) ^ m
  let S : ℝ := ∏ p ∈ (gtDelta h).primeFactors, (1 + C * (p : ℝ) ^ (-(1 / 2 : ℝ)))
  let Q := gtSBMoment (gtR k N.val) W L h
  let F (z : ℤ) := ∏ i, gtTruncated (gtR k N.val) (W * (z + h i) + 1)^2
  have hbound : Q ≤ (1 + ε/2) * P * S := hN h hInject hSmall
  have hf := hE W L h (fun _ => I) (fun _ => hI)
  simp only [gtSBF, Fin.sum_univ_one, L, one_mul] at hf
  change |gtAvgFinset (Fintype.piFinset (fun _ : Fin 1 => gtIntegerPoints I)) (fun x => F (x 0)) -
    Q| < ε / 2 at hf
  rw [gt97PiOne (gtIntegerPoints I) F] at hf
  have hP : 1 ≤ P := one_le_pow₀ (hM (w N))
  have hS : 1 ≤ S := Finset.one_le_prod₀ fun p _ => le_add_of_nonneg_right (by positivity)
  have hPS : 1 ≤ P * S := one_le_mul_of_one_le_of_one_le hP hS
  have hεPS : ε/2 ≤ (ε/2) * P * S := by
    calc
      _ = (ε/2) * 1 := (mul_one _).symm
      _ ≤ (ε/2) * (P*S) := mul_le_mul_of_nonneg_left hPS hε₂.le
      _ = _ := (mul_assoc _ _ _).symm
  change gtAvgFinset (gtIntegerPoints I) F ≤ (1 + ε) * P * S
  calc
    _ ≤ Q + ε/2 := by linarith only [(abs_lt.mp hf).2]
    _ ≤ (1 + ε/2) * P * S + (ε/2) * P * S := add_le_add hbound hεPS
    _ = _ := by ring

theorem gtSFA_diagonal_nat (P : ℕ → ℕ → gtPrimeMod → Prop)
    (hP : ∀ j : ℕ, ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → ∀ᶠ N in gtPrimeLimit, P j b N) :
    gtSlow (fun w => ∀ j : ℕ, ∀ᶠ N in gtPrimeLimit, P j (w N) N) := by
  classical
  choose lower h using hP
  let G (N : gtPrimeMod) (a : ℕ) : Prop :=
    ∀ j ≤ a, ∀ b ≤ a, lower j ≤ b → P j b N
  let S (N : gtPrimeMod) := insert 0 ((Finset.range (N.val+1)).filter (G N))
  have hs (N : gtPrimeMod) : (S N).Nonempty := ⟨0,Finset.mem_insert_self ..⟩
  let cap (N : gtPrimeMod) : ℕ := (S N).max' (hs N)
  have hG (a : ℕ) : ∀ᶠ N in gtPrimeLimit, G N a := by
    have H : ∀ᶠ N in gtPrimeLimit, ∀ j ∈ Finset.range (a+1), ∀ b ∈ Finset.range (a+1),
        lower j ≤ b → P j b N := by
      apply (Filter.eventually_all_finset _).2
      intro j _
      apply (Filter.eventually_all_finset _).2
      intro b _
      by_cases hb : lower j ≤ b
      · exact (h j b hb).mono (fun _ hn _ => hn)
      · exact Eventually.of_forall (fun _ hbad => (hb hbad).elim)
    exact H.mono fun _ hn j hj b hb =>
      hn j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) b (Finset.mem_range.mpr (Nat.lt_succ_of_le hb))
  have hc : Tendsto cap gtPrimeLimit atTop := by
    refine tendsto_atTop.2 fun a => ?_
    have hN : ∀ᶠ N in gtPrimeLimit, a ≤ N.val := (gtEventuallyPrime _).2 ⟨a,fun _ h => h⟩
    filter_upwards [hN,hG a] with N hNa hGa
    exact Finset.le_max' _ _ (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hNa),hGa⟩)))
  refine ⟨cap,hc,?_⟩
  intro w hw hcap j
  filter_upwards [hcap,(tendsto_atTop.1 hw) (lower j),(tendsto_atTop.1 hc) (max 1 j)] with N hN hL hC
  have hmember := Finset.max'_mem (S N) (hs N)
  change cap N ∈ insert 0 ((Finset.range (N.val+1)).filter (G N)) at hmember
  have hcap0 : cap N ≠ 0 := (zero_lt_one.trans_le ((le_max_left 1 j).trans hC)).ne'
  have hgood := (Finset.mem_filter.mp ((Finset.mem_insert.mp hmember).resolve_left hcap0)).2
  exact hgood j ((le_max_right 1 j).trans hC) (w N) hN hL

theorem gtSFA_diagonal (P : ℝ → ℕ → gtPrimeMod → Prop)
    (hP : ∀ ε : ℝ, 0 < ε → ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b →
      ∀ᶠ N in gtPrimeLimit, P ε b N)
    (hmono : ∀ᶠ N in gtPrimeLimit, ∀ b : ℕ, ∀ ε η : ℝ, ε ≤ η → P ε b N → P η b N) :
    gtSlow (fun w => ∀ ε : ℝ, 0 < ε → ∀ᶠ N in gtPrimeLimit, P ε (w N) N) := by
  let δ (j : ℕ) : ℝ := 1/((j:ℝ)+1)
  have hδ (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
  obtain ⟨u,hu,hU⟩ := gtSFA_diagonal_nat (fun j b N => P (δ j) b N)
    (fun j => hP (δ j) (hδ j))
  refine ⟨u,hu,?_⟩
  intro w hw hcap ε hε
  obtain ⟨j,hj⟩ := exists_nat_gt (1/ε)
  have hj' : (1:ℝ)/ε < (j:ℝ)+1 := by linarith
  have hδj : δ j ≤ ε := by
    apply (div_le_iff₀ (by positivity : 0 < (j:ℝ)+1)).2
    have hj'' := (div_lt_iff₀ hε).1 hj'
    linarith
  filter_upwards [hU w hw hcap j,hmono] with N hNj hNm
  exact hNm (w N) (δ j) ε hδj hNj

def gtSFAFixedLF : Prop :=
  ∀ (k m t : ℕ), 3 ≤ k → 0 < m → 0 < t →
    ∀ ε : ℝ, 0 < ε → ∃ wmin : ℕ, ∀ w : ℕ, wmin ≤ w → ∀ᶠ N in gtPrimeLimit,
      ∀ (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ),
        (∀ i j, |(L i j : ℝ)| ≤ Real.sqrt w / 2) →
        (∀ i, ∃ j, L i j ≠ 0) →
        (∀ i i', i ≠ i' → ∀ q : ℚ, ∃ j, (L i j : ℚ) ≠ q * (L i' j : ℚ)) →
        |gtSBMoment (gtR k N.val) (gtW w) L b / gtMainTerm k N.val w^m - 1| < ε

def gtSFAFixedCorr : Prop :=
  ∀ (k m : ℕ), 3 ≤ k → 1 ≤ m → ∃ C : ℝ, 0 ≤ C ∧
    ∀ ε : ℝ, 0 < ε → ∃ wmin : ℕ, ∀ w : ℕ, wmin ≤ w → ∀ᶠ N in gtPrimeLimit,
      ∀ h : Fin m → ℤ, Function.Injective h → (∀ i, (h i).natAbs ≤ N.val ^ 2) →
      gtSBMoment (gtR k N.val) (gtW w : ℤ) (fun _ (_ : Fin 1) => 1) h ≤
        (1+ε)*gtMainTerm k N.val w^m *
          ∏ p ∈ (gtDelta h).primeFactors, (1+C*(p:ℝ)^(-(1/2:ℝ)))

theorem gtSFA_lf_of_fixed (h : gtSFAFixedLF) : gtSBArithmeticLF := by
  intro k m t hk hm ht
  let P (ε : ℝ) (w : ℕ) (N : gtPrimeMod) : Prop :=
    ∀ (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ),
      (∀ i j, |(L i j : ℝ)| ≤ Real.sqrt w/2) →
      (∀ i, ∃ j, L i j ≠ 0) →
      (∀ i i', i ≠ i' → ∀ q : ℚ, ∃ j, (L i j : ℚ) ≠ q*(L i' j : ℚ)) →
      |gtSBMoment (gtR k N.val) (gtW w) L b / gtMainTerm k N.val w^m - 1| < ε
  apply gtSFA_diagonal P (h k m t hk hm ht)
  exact Eventually.of_forall (fun _ _ _ _ hle hP L b h₁ h₂ h₃ => (hP L b h₁ h₂ h₃).trans_le hle)

theorem gtSFA_corr_of_fixed (h : gtSFAFixedCorr) : gtSBArithmeticCorr := by
  intro k m hk hm
  obtain ⟨C,hC,hfixed⟩ := h k m hk hm
  refine ⟨C,hC,?_⟩
  let P (ε : ℝ) (w : ℕ) (N : gtPrimeMod) : Prop :=
    ∀ h : Fin m → ℤ, Function.Injective h → (∀ i, (h i).natAbs ≤ N.val ^ 2) →
      gtSBMoment (gtR k N.val) (gtW w : ℤ) (fun _ (_ : Fin 1) => 1) h ≤
        (1+ε)*gtMainTerm k N.val w^m *
          ∏ p ∈ (gtDelta h).primeFactors, (1+C*(p:ℝ)^(-(1/2:ℝ)))
  apply gtSFA_diagonal P hfixed
  filter_upwards [gtSB_main_ge_one k hk] with N hN
  intro w ε η he hP s hs hs'
  have hM : 0 ≤ gtMainTerm k N.val w^m := pow_nonneg ((zero_le_one : (0:ℝ) ≤ 1).trans (hN w)) _
  have hS : 0 ≤ ∏ p ∈ (gtDelta s).primeFactors, (1+C*(p:ℝ)^(-(1/2:ℝ))) :=
    Finset.prod_nonneg (fun _ _ => by positivity)
  exact (hP s hs hs').trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl he) hM) hS)

theorem gtSB_row_dvd_period {m : ℕ} (u : Fin m → ℕ × ℕ) (i : Fin m) :
    gtSBRowMod u i ∣ gtSBPeriod u :=
  Finset.dvd_lcm (Finset.mem_univ i)

theorem gtSB_period_squarefree {m : ℕ} (u : Fin m → ℕ × ℕ)
    (h₁ : ∀ i, Squarefree (u i).1) (h₂ : ∀ i, Squarefree (u i).2) :
    Squarefree (gtSBPeriod u) := by
  let P := ∏ i, gtSBRowMod u i
  have hp : P ≠ 0 := (Finset.prod_pos (fun i _ => Nat.lcm_pos
    (Nat.pos_of_ne_zero (h₁ i).ne_zero) (Nat.pos_of_ne_zero (h₂ i).ne_zero))).ne'
  have hd (d : ℕ) (hS : Squarefree d) (hdP : d ∣ P) : d ∣ ∏ p ∈ P.primeFactors, p := by
    rw [← Nat.prod_primeFactors_of_squarefree hS]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hdP hp)
  refine (Nat.squarefree_prod_primeFactors P).squarefree_of_dvd (Finset.lcm_dvd (fun i hi => ?_))
  exact Nat.lcm_dvd
    (hd _ (h₁ i) ((Nat.dvd_lcm_left _ _).trans (Finset.dvd_prod_of_mem _ hi)))
    (hd _ (h₂ i) ((Nat.dvd_lcm_right _ _).trans (Finset.dvd_prod_of_mem _ hi)))

theorem gtSB_period_squarefree_of_coeff {m : ℕ} {R : ℝ} {u : Fin m → ℕ × ℕ}
    (h : gtSBCoeff R u ≠ 0) : Squarefree (gtSBPeriod u) := by
  apply gtSB_period_squarefree u
  · intro i
    apply ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp
    intro h0
    apply h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [gt97Coeff,h0])
  · intro i
    apply ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp
    intro h0
    apply h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [gt97Coeff,h0])

theorem gtSB_int_dvd_iff_primes {r : ℕ} (h : Squarefree r) (n : ℤ) :
    (r:ℤ) ∣ n ↔ ∀ p ∈ r.primeFactors, (p:ℤ) ∣ n := by
  refine ⟨fun hd p hp => (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp)).trans hd, ?_⟩
  intro hd
  by_cases hn : n = 0
  · simp [hn]
  rw [Int.natCast_dvd, ← Nat.prod_primeFactors_of_squarefree h]
  rw [Nat.prod_primeFactors_dvd_iff (by simp [hn])]
  intro p hp
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
    Int.natCast_dvd.mp (hd p hp), by simp [hn]⟩

noncomputable def gtSBCrt {q : ℕ} (hq : Squarefree q) :
    ZMod q ≃+* Π p : q.primeFactors, ZMod (p:ℕ) := by
  classical
  let S := q.primeFactors
  have hprod : q = ∏ p : S, (p:ℕ) := by
    exact (Nat.prod_primeFactors_of_squarefree hq).symm.trans
      (Finset.prod_coe_sort S (fun p : ℕ => p)).symm
  exact (ZMod.ringEquivCongr hprod).trans (ZMod.prodEquivPi (fun (p : S) => (p:ℕ))
    (fun a b hab => (Nat.coprime_primes
      (Nat.prime_of_mem_primeFactors a.property)
      (Nat.prime_of_mem_primeFactors b.property)).2 (fun he => hab (Subtype.ext he))))

noncomputable def gtSBLocalSet {m t : ℕ} (u : Fin m → ℕ × ℕ)
    (W : ℤ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ)
    (p : ℕ) [NeZero p] : Finset (Fin t → ZMod p) := by
  classical
  exact Finset.univ.filter fun z => ∀ i : Fin m, p ∣ gtSBRowMod u i →
    (W : ZMod p)*((∑ j, (L i j : ZMod p)*z j)+(b i : ZMod p))+1 = 0

theorem gtSB_crt_density {m t : ℕ} (u : Fin m → ℕ × ℕ) (W : ℤ)
    (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ) (hq : Squarefree (gtSBPeriod u)) :
    gtSBDensity u W L b =
      ∏ p : (gtSBPeriod u).primeFactors,
        letI : NeZero (p:ℕ) := ⟨(Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
        ((gtSBLocalSet u W L b p).card:ℝ)/((p:ℕ):ℝ)^t := by
  classical
  let q := gtSBPeriod u
  let iq : NeZero q := ⟨hq.ne_zero⟩
  let S := q.primeFactors
  let ip (p : S) : NeZero (p:ℕ) := ⟨(Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
  let E₀ := gtSBCrt hq
  let E : (Fin t → ZMod q) ≃ (∀ p : S, Fin t → ZMod (p:ℕ)) :=
    { toFun := fun z p j => E₀ (z j) p
      invFun := fun z j => E₀.symm (fun p => z p j)
      left_inv := by intro z; funext j; exact E₀.symm_apply_apply (z j)
      right_inv := by intro z; funext p j; exact congrFun (E₀.apply_symm_apply (fun p => z p j)) p }
  let V := (Finset.univ : Finset (Fin t → ZMod q)).filter (fun z =>
    ∀ i, (gtSBRowMod u i:ℤ) ∣ gtSBF W L b (fun j => (z j).val) i)
  have hE (z : Fin t → ZMod q) (p : S) (j : Fin t) :
      E z p j = ((z j).val : ZMod (p:ℕ)) := by
    change E₀ (z j) p = _
    conv_lhs => rw [← ZMod.natCast_zmod_val (z j)]
    simp only [map_natCast,Pi.natCast_apply]
  have hPre (z : Fin t → ZMod q) : z ∈ V ↔
      E z ∈ Fintype.piFinset (fun (p : S) => gtSBLocalSet u W L b p) := by
    simp only [V,Finset.mem_filter,Finset.mem_univ,true_and,Fintype.mem_piFinset]
    have hre (p : S) (i : Fin m) :
        ((p:ℕ):ℤ) ∣ gtSBF W L b (fun j => (z j).val) i ↔
        (W : ZMod (p:ℕ))*((∑ j, (L i j : ZMod (p:ℕ))*(E z p j))+(b i : ZMod (p:ℕ)))+1 = 0 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      unfold gtSBF
      push_cast
      simp only [hE]
    constructor
    · intro hz p
      unfold gtSBLocalSet
      apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      intro i hi
      exact (hre p i).1 ((Int.natCast_dvd_natCast.mpr hi).trans (hz i))
    · intro hz i
      have hrow := hq.squarefree_of_dvd (gtSB_row_dvd_period u i)
      apply (gtSB_int_dvd_iff_primes hrow _).2
      intro p hp
      have hqP : p ∈ S := Nat.primeFactors_mono (gtSB_row_dvd_period u i) hq.ne_zero hp
      let p' : S := ⟨p,hqP⟩
      have H := Finset.mem_filter.mp (hz p')
      exact (hre p' i).2 (H.2 i (Nat.dvd_of_mem_primeFactors hp))
  have hMap : V.map E.toEmbedding = Fintype.piFinset (fun (p : S) => gtSBLocalSet u W L b p) := by
    ext y
    rw [Finset.mem_map]
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (hPre z).1 hz
    · intro hy
      refine ⟨E.symm y,(hPre _).2 (by simpa only [Equiv.apply_symm_apply] using hy),E.apply_symm_apply _⟩
  have hCount : (V.card:ℝ) = ∏ p : S, ((gtSBLocalSet u W L b p).card:ℝ) := by
    rw [← Finset.card_map E.toEmbedding,hMap,Fintype.card_piFinset,Nat.cast_prod]
  have hProd : (q:ℝ)^t = ∏ p : S, ((p:ℕ):ℝ)^t := by
    have H : q = ∏ p : S, (p:ℕ) := by
      exact (Nat.prod_primeFactors_of_squarefree hq).symm.trans
        (Finset.prod_coe_sort S (fun p : ℕ => p)).symm
    conv_lhs => rw [H, Nat.cast_prod]
    exact (Finset.prod_pow Finset.univ t (fun p : S => ((p:ℕ):ℝ))).symm
  unfold gtSBDensity
  rw [dite_eq_right hq.ne_zero]
  change (V.card:ℝ)/(q:ℝ)^t = ∏ p : S, ((gtSBLocalSet u W L b p).card:ℝ)/((p:ℕ):ℝ)^t
  rw [hCount,hProd,Finset.prod_div_distrib]

noncomputable def gtSC_primeDigits (n : ℕ) : Finset gtPrimeMod :=
  n.primeFactors.attach.map
    ⟨fun (q : ↥n.primeFactors) => ⟨q.val, Nat.prime_of_mem_primeFactors q.property⟩,
      fun _ _ h => Subtype.ext (congrArg (fun p : gtPrimeMod => p.val) h)⟩

@[simp] theorem gtSC_mem_primeDigits (n : ℕ) (p : gtPrimeMod) :
    p ∈ gtSC_primeDigits n ↔ p.val ∈ n.primeFactors := by
  classical
  unfold gtSC_primeDigits
  rw [Finset.mem_map]
  constructor
  · rintro ⟨q,_,rfl⟩
    exact q.property
  · intro h
    exact ⟨⟨p.val,h⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩

noncomputable def gtSC_Active {m : ℕ} (d : Fin m → ℕ) (p : gtPrimeMod) :
    Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i => p ∈ gtSC_primeDigits (d i))

@[simp] theorem gtSC_mem_active {m : ℕ} (d : Fin m → ℕ) (p : gtPrimeMod) (i : Fin m) :
    i ∈ gtSC_Active d p ↔ p ∈ gtSC_primeDigits (d i) := by
  simp [gtSC_Active]

theorem gtSB_active_iff {m : ℕ} (u : Fin m → ℕ × ℕ) (p : gtPrimeMod) (i : Fin m)
    (hd : (u i).1 ≠ 0) (he : (u i).2 ≠ 0) :
    p.val ∣ gtSBRowMod u i ↔
      i ∈ gtSC_Active (fun j => (u j).1) p ∪ gtSC_Active (fun j => (u j).2) p := by
  rw [Finset.mem_union,gtSC_mem_active,gtSC_mem_active,gtSC_mem_primeDigits,gtSC_mem_primeDigits,
    Nat.mem_primeFactors_of_ne_zero hd,Nat.mem_primeFactors_of_ne_zero he]
  simpa [gtSBRowMod,p.property] using
    (p.property.dvd_lcm (a := (u i).1) (b := (u i).2))

theorem gtSB_forms_local_density {m t : ℕ} (u : Fin m → ℕ × ℕ)
    (w : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ) (p : gtPrimeMod)
    (hd : ∀ i, (u i).1 ≠ 0) (he : ∀ i, (u i).2 ≠ 0) :
    letI : NeZero p.val := ⟨p.property.ne_zero⟩
    ((gtSBLocalSet u (gtW w) L b p.val).card:ℝ)/(p.val:ℝ)^t =
      gtOmega p (gtLocalForms p w L b)
        (gtSC_Active (fun j => (u j).1) p ∪ gtSC_Active (fun j => (u j).2) p) := by
  classical
  let ip : NeZero p.val := ⟨p.property.ne_zero⟩
  have hs : gtSBLocalSet u (gtW w) L b p.val =
      gtCommonZeros p (gtLocalForms p w L b)
        (gtSC_Active (fun j => (u j).1) p ∪ gtSC_Active (fun j => (u j).2) p) := by
    ext z
    simp only [gtSBLocalSet,gtCommonZeros,Finset.mem_filter,Finset.mem_univ,true_and]
    apply forall_congr'
    intro i
    rw [gtSB_active_iff u p i (hd i) (he i)]
    simp [gtLocalForms,gtMod]
  rw [hs]
  simp [gtOmega,gtMod,ZMod.card]

theorem gtSB_shift_omega_eq {m : ℕ} (p : gtPrimeMod) (w : ℕ)
    (h : Fin m → ℤ) (X : Finset (Fin m)) :
    gtOmega p (gtLocalForms p w (fun _ (_ : Fin 1) => 1) h) X =
      gtOmega p (gtLocalShifts p w h) X := by
  classical
  let E : (Fin 1 → gtMod p) ≃ gtMod p :=
    { toFun := fun z => z 0
      invFun := fun z _ => z
      left_inv := fun z => funext (fun i => congrArg z (Subsingleton.elim 0 i))
      right_inv := fun _ => rfl }
  have hθ (i : Fin m) (x : Fin 1 → gtMod p) :
      gtLocalForms p w (fun _ (_ : Fin 1) => 1) h i x =
        gtLocalShifts p w h i (E x) := by
    simp [gtLocalForms, gtLocalShifts, E]
  have hSet : (gtCommonZeros p (gtLocalForms p w (fun _ (_ : Fin 1) => 1) h) X).map
      E.toEmbedding = gtCommonZeros p (gtLocalShifts p w h) X := by
    ext z
    rw [Finset.mem_map]
    simp only [gtCommonZeros,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact fun i hi => (hθ i x).symm.trans (hx i hi)
    · intro hz
      have he : E (E.symm z) = z := E.apply_symm_apply z
      exact ⟨E.symm z, fun i hi => (hθ _ _).trans (he ▸ hz i hi), he⟩
  have hNum := congrArg Finset.card hSet
  rw [Finset.card_map] at hNum
  unfold gtOmega
  rw [hNum,Fintype.card_congr E]

noncomputable def gt97Bilinear (W : ℕ) (U V : ℝ) : ℝ :=
  ∑ d ∈ gt97Indices U, ∑ e ∈ gt97Indices V,
    (gt97Coeff U d * gt97Coeff V e) * gt97Density W (d.lcm e)

theorem gt97Bilinear_diag (W : ℕ) (R : ℝ) : gt97Bilinear W R R = gt97Quadratic W R := rfl

theorem gt97Bilinear_indices_mono : Monotone gt97Indices := by
  intro U R h d hd
  exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd).1,(Finset.mem_Icc.mp hd).2.trans (Nat.floor_mono h)⟩

theorem gt97Bilinear_pair (W : ℕ) (U V R : ℝ) {d e : ℕ} (hd : d ∈ gt97Indices R) (he : e ∈ gt97Indices R) :
    (gt97Coeff U d * gt97Coeff V e) * gt97Density W (d.lcm e) =
      ∑ r ∈ gt97Indices R, (r.totient : ℝ) * (gt97DiagAtom W U r d * gt97DiagAtom W V r e) := by
  classical
  have hd0 : 0 < d := (Finset.mem_Icc.mp hd).1
  have he0 : 0 < e := (Finset.mem_Icc.mp he).1
  have hc : W.Coprime (d.lcm e) ↔ W.Coprime d ∧ W.Coprime e :=
    ⟨fun h => ⟨h.coprime_dvd_right (Nat.dvd_lcm_left _ _),
      h.coprime_dvd_right (Nat.dvd_lcm_right _ _)⟩,
     fun h => (h.1.mul_right h.2).coprime_dvd_right (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))⟩
  unfold gt97Density
  by_cases hdW : W.Coprime d
  · by_cases heW : W.Coprime e
    · rw [ite_eq_left (hc.mpr ⟨hdW, heW⟩)]
      have hterm (r : ℕ) : (r.totient : ℝ) * (gt97DiagAtom W U r d * gt97DiagAtom W V r e) =
          (if r ∣ d ∧ r ∣ e then (r.totient : ℝ) else 0) *
            (gt97Coeff U d / (d : ℝ) * (gt97Coeff V e / (e : ℝ))) := by
        by_cases hd' : r ∣ d
        · by_cases he' : r ∣ e
          · simp only [gt97DiagAtom, ite_eq_left (And.intro hd' hdW),
              ite_eq_left (And.intro he' heW), ite_eq_left (And.intro hd' he')]
          · have hh : ¬(r ∣ d ∧ r ∣ e) := fun h => he' h.2
            have hh' : ¬(r ∣ e ∧ W.Coprime e) := fun h => he' h.1
            simp only [gt97DiagAtom, ite_eq_right hh, ite_eq_right hh', mul_zero, zero_mul]
        · have hh : ¬(r ∣ d ∧ r ∣ e) := fun h => hd' h.1
          have hh' : ¬(r ∣ d ∧ W.Coprime d) := fun h => hd' h.1
          simp only [gt97DiagAtom, ite_eq_right hh, ite_eq_right hh', mul_zero, zero_mul]
      simp only [hterm]
      rw [← Finset.sum_mul, gt97_totient_pair R hd he]
      have hq : (d.lcm e : ℝ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos hd0 he0).ne'
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
      have heR : (e : ℝ) ≠ 0 := by exact_mod_cast he0.ne'
      have hh : (d.gcd e : ℝ) * (d.lcm e : ℝ) = (d : ℝ)*(e : ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm d e
      field_simp
      linear_combination -gt97Coeff U d * gt97Coeff V e * hh
    · have hnc : ¬ W.Coprime (d.lcm e) := fun h => heW (hc.mp h).2
      rw [ite_eq_right hnc]
      simp [gt97DiagAtom, heW]
  · have hnc : ¬ W.Coprime (d.lcm e) := fun h => hdW (hc.mp h).1
    rw [ite_eq_right hnc]
    simp [gt97DiagAtom, hdW]

noncomputable def gt97BilinearCoord (W : ℕ) (U : ℝ) (r : ℕ) : ℝ :=
  ∑ d ∈ gt97Indices U, gt97DiagAtom W U r d

theorem gt97Bilinear_factor (W : ℕ) (U V R : ℝ) (hUR : U ≤ R) (hVR : V ≤ R) :
    gt97Bilinear W U V = ∑ r ∈ gt97Indices R, (r.totient : ℝ) *
      (gt97BilinearCoord W U r * gt97BilinearCoord W V r) := by
  let S := gt97Indices R
  let A := gt97Indices U
  let B := gt97Indices V
  let f (r d e : ℕ) := (r.totient : ℝ) * (gt97DiagAtom W U r d * gt97DiagAtom W V r e)
  calc
    gt97Bilinear W U V = ∑ d ∈ A, ∑ e ∈ B, ∑ r ∈ S, f r d e := by
      unfold gt97Bilinear
      refine Finset.sum_congr rfl fun _ hd => Finset.sum_congr rfl fun _ he => ?_
      exact gt97Bilinear_pair W U V R (gt97Bilinear_indices_mono hUR hd) (gt97Bilinear_indices_mono hVR he)
    _ = ∑ d ∈ A, ∑ r ∈ S, ∑ e ∈ B, f r d e :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ r ∈ S, ∑ d ∈ A, ∑ e ∈ B, f r d e := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      unfold gt97BilinearCoord
      rw [Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum,Finset.mul_sum]

theorem gt97Bilinear_abs_le_average (W : ℕ) (U V R : ℝ) (hUR : U ≤ R) (hVR : V ≤ R) :
    |gt97Bilinear W U V| ≤ (gt97Quadratic W U + gt97Quadratic W V)/2 := by
  rw [gt97Bilinear_factor W U V R hUR hVR, ← gt97Bilinear_diag, ← gt97Bilinear_diag W V,
    gt97Bilinear_factor W U U R hUR hUR, gt97Bilinear_factor W V V R hVR hVR]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [← Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_le_sum
  intro r _
  let x := gt97BilinearCoord W U r
  let y := gt97BilinearCoord W V r
  let c : ℝ := r.totient
  have hc : 0 ≤ c := by dsimp [c]; positivity
  change |c * (x*y)| ≤ (c*(x*x)+c*(y*y))/2
  have h : |x*y| ≤ (x*x+y*y)/2 := by
    rw [abs_le]
    exact ⟨by nlinarith [sq_nonneg (x+y)],by nlinarith [sq_nonneg (x-y)]⟩
  rw [abs_mul,abs_of_nonneg hc]
  calc
    _ ≤ c*((x*x+y*y)/2) := mul_le_mul_of_nonneg_left h hc
    _ = _ := by ring

theorem gt97Bilinear_density_abs (W q : ℕ) (hq : 0 < q) : |gt97Density W q| ≤ 1 := by
  unfold gt97Density
  split_ifs
  · have hq' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hq₀ : (0 : ℝ) < q := zero_lt_one.trans_le hq'
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one hq₀).2 hq'
  · norm_num

theorem gt97Bilinear_small_quadratic (W : ℕ) (U A : ℝ) (hA : 1 ≤ A) (hUA : U ≤ A) :
    gt97Quadratic W U ≤ A^4 := by
  by_cases hU : 1 ≤ U
  · unfold gt97Quadratic
    let S := gt97Indices U
    let C := gt97Coeff U
    have hC : 0 ≤ ∑ d ∈ S, |C d| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hC' : ∑ d ∈ S, |C d| ≤ A^2 :=
      (gt97_coeff_sum_le U hU).trans (pow_le_pow_left₀ (by linarith) hUA _)
    calc
      _ ≤ ∑ d ∈ S, ∑ e ∈ S, |C d| * |C e| := by
        apply Finset.sum_le_sum
        intro d hd
        apply Finset.sum_le_sum
        intro e he
        have hd' : 0 < d := (Finset.mem_Icc.mp hd).1
        have he' : 0 < e := (Finset.mem_Icc.mp he).1
        apply (le_abs_self _).trans
        rw [abs_mul,abs_mul]
        simpa only [mul_one] using
          (mul_le_mul_of_nonneg_left (gt97Bilinear_density_abs W _ (Nat.lcm_pos hd' he'))
            (mul_nonneg (abs_nonneg (C d)) (abs_nonneg (C e))))
      _ = (∑ d ∈ S, |C d|)^2 := by
        simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ (A^2)^2 := pow_le_pow_left₀ hC hC' _
      _ = A^4 := by ring
  · have h0 : gt97Indices U = ∅ := by
      simp [gt97Indices, Nat.floor_eq_zero.mpr (lt_of_not_ge hU)]
    rw [gt97Quadratic,h0,Finset.sum_empty]
    positivity

theorem gt97Bilinear_fixed_uniform (hQ : gt97FixedQuadraticAsymptotic) (w : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ U V : ℝ, 0 ≤ U → U ≤ R → 0 ≤ V → V ≤ R →
      |gt97Bilinear (gtW w) U V| ≤ (1+ε)*((gtW w : ℝ)/(gtW w).totient)*Real.log R := by
  let W := gtW w
  let C : ℝ := (1+ε)*((W:ℝ)/(W.totient:ℝ))
  have hW : 0 < (W:ℝ) := by exact_mod_cast gtW_pos w
  have hφ : 0 < (W.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (gtW_pos w)
  have hC : 0 < C := mul_pos (by linarith) (div_pos hW hφ)
  have hb := (hQ w).eventually_lt_const (show (1:ℝ) < 1+ε by linarith)
  obtain ⟨D,hD⟩ := eventually_atTop.1 hb
  let A : ℝ := max 2 D
  have hA : 2 ≤ A := le_max_left _ _
  have hInf : Tendsto (fun R : ℝ => C*Real.log R) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hC).2 Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop A, hInf.eventually_ge_atTop (A^4)] with R hRA hR
  have H (T : ℝ) (hT : T ≤ R) : gt97Quadratic W T ≤ C*Real.log R := by
    by_cases hTA : A ≤ T
    · have hT1 : 1 < T := by linarith
      have hT0 : 0 < T := by linarith
      have hp : 0 < (W:ℝ)*Real.log T/(W.totient:ℝ) := div_pos (mul_pos hW (Real.log_pos hT1)) hφ
      have hQ' := hD T ((le_max_right 2 D).trans hTA)
      have hQ'' := (div_lt_iff₀ hp).1 hQ'
      have heq : (1+ε)*((W:ℝ)*Real.log T/(W.totient:ℝ)) = C*Real.log T := by
        dsimp [C]; ring
      rw [heq] at hQ''
      exact hQ''.le.trans (mul_le_mul_of_nonneg_left (Real.log_le_log hT0 hT) hC.le)
    · exact (gt97Bilinear_small_quadratic W T A (by linarith) (le_of_not_ge hTA)).trans hR
  intro U V _ hU _ hV
  change |gt97Bilinear W U V| ≤ C*Real.log R
  exact (gt97Bilinear_abs_le_average W U V R hU hV).trans (by linarith [H U hU,H V hV])

noncomputable def gtDCBox {I : Type} [Fintype I] [DecidableEq I]
    (R : I → ℝ) : Finset (I → ℕ) :=
  Fintype.piFinset (fun i => Finset.Icc 1 ⌊R i⌋₊)

theorem gtDC_memBox {I : Type} [Fintype I] [DecidableEq I]
    (R : I → ℝ) (hR : ∀ i, 0 ≤ R i) (d : I → ℕ) :
    d ∈ gtDCBox R ↔ ∀ i, 0 < d i ∧ (d i : ℝ) ≤ R i := by
  simp only [gtDCBox, Fintype.mem_piFinset, Finset.mem_Icc, Nat.le_floor_iff (hR _)]
  rfl

noncomputable def gtDCKernel {I : Type} [Fintype I]
    (R : I → ℝ) (d : I → ℕ) : ℝ :=
  ∏ i, Real.log (R i / (d i : ℝ))

noncomputable def gtDCConv {I : Type} [Fintype I] [DecidableEq I]
    (F H : (I → ℕ) → ℝ) (d : I → ℕ) : ℝ :=
  ∑ u ∈ Fintype.piFinset (fun i => (d i).divisors), H u * F (fun i => d i / u i)

theorem gtDC_divisor_convolution {I : Type} [Fintype I] [DecidableEq I]
    (R : I → ℝ) (hR : ∀ i, 0 ≤ R i) (F H : (I → ℕ) → ℝ) :
    (∑ d ∈ gtDCBox R, gtDCConv F H d * gtDCKernel R d) =
      ∑ u ∈ gtDCBox R, H u *
        ∑ v ∈ gtDCBox (fun i => R i / (u i : ℝ)),
          F v * gtDCKernel (fun i => R i / (u i : ℝ)) v := by
  classical
  let S := (gtDCBox R).sigma (fun d => Fintype.piFinset (fun i => (d i).divisors))
  let T := (gtDCBox R).sigma (fun u => gtDCBox (fun i => R i / (u i : ℝ)))
  let f (s : Σ _ : I → ℕ, I → ℕ) : ℝ :=
    (H s.2 * F (fun i => s.1 i / s.2 i)) * gtDCKernel R s.1
  let g (s : Σ _ : I → ℕ, I → ℕ) : ℝ :=
    H s.1 * (F s.2 * gtDCKernel (fun i => R i / (s.1 i : ℝ)) s.2)
  let ϕ (s : Σ _ : I → ℕ, I → ℕ) : Σ _ : I → ℕ, I → ℕ :=
    ⟨s.2, fun i => s.1 i / s.2 i⟩
  have hN (u : I → ℕ) (i : I) : 0 ≤ R i / (u i : ℝ) := div_nonneg (hR i) (by positivity)
  have hDv (s : Σ _ : I → ℕ, I → ℕ) (hs : s ∈ S) (i : I) :
      s.2 i ∣ s.1 i := (Nat.mem_divisors.mp (Fintype.mem_piFinset.mp (Finset.mem_sigma.mp hs).2 i)).1
  have hU (s : Σ _ : I → ℕ, I → ℕ) (hs : s ∈ S) (i : I) :
      0 < s.2 i ∧ s.2 i ≤ s.1 i := by
    have hd := ((gtDC_memBox R hR _).mp (Finset.mem_sigma.mp hs).1 i).1
    have hv : s.2 i ≤ s.1 i := Nat.le_of_dvd hd (hDv s hs i)
    have hp : s.2 i ≠ 0 := by
      intro he
      have hh := hDv s hs i
      rw [he, zero_dvd_iff] at hh
      exact hd.ne' hh
    exact ⟨Nat.pos_of_ne_zero hp, hv⟩
  have hmap (s : Σ _ : I → ℕ, I → ℕ) (hs : s ∈ S) : ϕ s ∈ T := by
    apply Finset.mem_sigma.mpr
    constructor
    · apply (gtDC_memBox R hR _).2
      intro i
      have h := hU s hs i
      exact ⟨h.1, (by exact_mod_cast h.2 : (s.2 i : ℝ) ≤ s.1 i).trans
        (((gtDC_memBox R hR _).mp (Finset.mem_sigma.mp hs).1 i).2)⟩
    · apply (gtDC_memBox _ (hN s.2) _).2
      intro i
      have h := hU s hs i
      change 0 < s.1 i / s.2 i ∧ ((s.1 i / s.2 i : ℕ) : ℝ) ≤ R i / (s.2 i : ℝ)
      refine ⟨Nat.div_pos h.2 h.1, (le_div_iff₀ (by exact_mod_cast h.1)).2 ?_⟩
      have h' : (s.1 i / s.2 i) * s.2 i = s.1 i := Nat.div_mul_cancel (hDv s hs i)
      have h'' : ((s.1 i / s.2 i : ℕ) : ℝ) * (s.2 i : ℝ) = (s.1 i : ℝ) := by exact_mod_cast h'
      rw [h'']
      exact (((gtDC_memBox R hR _).mp (Finset.mem_sigma.mp hs).1 i).2)
  have hleft : (∑ d ∈ gtDCBox R, gtDCConv F H d * gtDCKernel R d) = ∑ s ∈ S, f s := by
    simp only [S, f, Finset.sum_sigma, gtDCConv, Finset.sum_mul]
  have hright : (∑ s ∈ T, g s) =
      ∑ u ∈ gtDCBox R, H u * ∑ v ∈ gtDCBox (fun i => R i / (u i : ℝ)),
        F v * gtDCKernel (fun i => R i / (u i : ℝ)) v := by
    simp only [T, g, Finset.sum_sigma, Finset.mul_sum]
  rw [hleft, ← hright]
  refine Finset.sum_bij (fun s _ => ϕ s) hmap ?_ ?_ ?_
  · intro s hs t ht he
    have hu : s.2 = t.2 := congrArg Sigma.fst he
    have hv : (fun i => s.1 i / s.2 i) = (fun i => t.1 i / t.2 i) :=
      congrArg (fun x : Σ _ : I → ℕ, I → ℕ => x.2) he
    have hd : s.1 = t.1 := by
      funext i
      have hs' := Nat.div_mul_cancel (hDv s hs i)
      have ht' := Nat.div_mul_cancel (hDv t ht i)
      rw [congrFun hv i, congrFun hu i] at hs'
      exact hs'.symm.trans ht'
    exact Sigma.ext hd (heq_of_eq hu)
  · intro y hy
    let d : I → ℕ := fun i => y.1 i * y.2 i
    have hu i := (gtDC_memBox R hR _).mp (Finset.mem_sigma.mp hy).1 i
    have hv i := (gtDC_memBox _ (hN y.1) _).mp (Finset.mem_sigma.mp hy).2 i
    refine ⟨⟨d,y.1⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, ?_⟩
    · apply (gtDC_memBox R hR _).2
      intro i
      refine ⟨Nat.mul_pos (hu i).1 (hv i).1, ?_⟩
      have hh := (le_div_iff₀ (by exact_mod_cast (hu i).1 : (0 : ℝ) < y.1 i)).1 (hv i).2
      simpa only [d, Nat.cast_mul, mul_comm] using hh
    · exact Fintype.mem_piFinset.mpr (fun i => Nat.mem_divisors.mpr
        ⟨dvd_mul_right _ _, (Nat.mul_pos (hu i).1 (hv i).1).ne'⟩)
    · refine Sigma.ext (x := ϕ ⟨d,y.1⟩) (y := y) (by rfl) ?_
      apply heq_of_eq
      funext i
      exact Nat.mul_div_cancel_left _ (hu i).1
  · intro s hs
    have hk :
        gtDCKernel R s.1 = gtDCKernel (fun i => R i / (s.2 i : ℝ)) (fun i => s.1 i / s.2 i) := by
      unfold gtDCKernel
      apply Finset.prod_congr rfl
      intro i _
      have hh : ((s.1 i / s.2 i : ℕ) : ℝ) * (s.2 i : ℝ) = (s.1 i : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel (hDv s hs i)
      rw [div_div, mul_comm (s.2 i : ℝ), hh]
    change (H s.2 * F (fun i => s.1 i / s.2 i)) * gtDCKernel R s.1 =
      H s.2 * (F (fun i => s.1 i / s.2 i) *
        gtDCKernel (fun i => R i / (s.2 i : ℝ)) (fun i => s.1 i / s.2 i))
    rw [hk, mul_assoc]


theorem gtDC_factor_rows {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    (R : J → K → ℝ) (f : J → (K → ℕ) → ℝ) :
    (∑ x ∈ gtDCBox (Function.uncurry R),
      (∏ j, f j (fun b => x (j,b))) * gtDCKernel (Function.uncurry R) x) =
        ∏ j, ∑ v ∈ gtDCBox (R j), f j v * gtDCKernel (R j) v := by
  classical
  let E := (Equiv.curry J K ℕ).symm.toEmbedding
  have hmap : (Fintype.piFinset (fun j => gtDCBox (R j))).map E =
      gtDCBox (Function.uncurry R) := by
    ext x
    constructor
    · rintro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      apply Fintype.mem_piFinset.mpr
      rintro ⟨j,b⟩
      exact Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp ha j) b
    · intro hx
      refine Finset.mem_map.mpr ⟨(Equiv.curry J K ℕ) x, ?_, (Equiv.curry J K ℕ).symm_apply_apply x⟩
      exact Fintype.mem_piFinset.mpr (fun j => Fintype.mem_piFinset.mpr (fun b =>
        Fintype.mem_piFinset.mp hx (j,b)))
  rw [← hmap, Finset.sum_map, Finset.prod_univ_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hker : gtDCKernel (Function.uncurry R) (E a) = ∏ j, gtDCKernel (R j) (a j) := by
    unfold gtDCKernel
    rw [Fintype.prod_prod_type]
    rfl
  rw [hker, ← Finset.prod_mul_distrib]
  rfl

theorem gtDC_paired_convolution {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    (R : J → K → ℝ) (hR : ∀ j b, 0 ≤ R j b)
    (f : J → (K → ℕ) → ℝ) (H : (J × K → ℕ) → ℝ) :
    (∑ d ∈ gtDCBox (Function.uncurry R),
      gtDCConv (fun v => ∏ j, f j (fun b => v (j,b))) H d *
        gtDCKernel (Function.uncurry R) d) =
      ∑ u ∈ gtDCBox (Function.uncurry R), H u *
        ∏ j, ∑ v ∈ gtDCBox (fun b => R j b / (u (j,b) : ℝ)),
          f j v * gtDCKernel (fun b => R j b / (u (j,b) : ℝ)) v := by
  rw [gtDC_divisor_convolution (Function.uncurry R) (fun j => hR j.1 j.2)
    (fun v => ∏ j, f j (fun b => v (j,b))) H]
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  exact gtDC_factor_rows (fun j b => R j b / (u (j,b) : ℝ)) f

def gtDCPrimes (D : ℕ) : Finset ℕ :=
  (Finset.range (D+1)).filter Nat.Prime

def gtDCDivisorBox {I : Type} [Fintype I] [DecidableEq I]
    (d : I → ℕ) : Finset (I → ℕ) := Fintype.piFinset (fun i => (d i).divisors)

def gtDCPrimeBox {I : Type} [Fintype I] [DecidableEq I]
    (d : I → ℕ) (p : ℕ) : Finset (I → ℕ) :=
  Fintype.piFinset (fun i => Finset.Iic ((d i).factorization p))

def gtDCExpBox {I : Type} [Fintype I] [DecidableEq I]
    (P : Finset ℕ) (d : I → ℕ) : Finset (↥P → I → ℕ) :=
  Fintype.piFinset (fun p : ↥P => gtDCPrimeBox d p.val)

def gtDCExponents {I : Type} (P : Finset ℕ) (u : I → ℕ) (p : ↥P) (i : I) : ℕ :=
  (u i).factorization p.val

theorem gtDC_factorization_prime_prod {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (e : ↥P → ℕ) (p : ℕ) :
    (∏ q : ↥P, (q.val : ℕ) ^ e q).factorization p =
      if hp : p ∈ P then e ⟨p,hp⟩ else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun q _ => pow_ne_zero _ (hP q.val q.property).ne_zero)]
  by_cases hp : p ∈ P
  · rw [dite_eq_left hp]
    let q : ↥P := ⟨p,hp⟩
    rw [Finset.sum_eq_single q]
    · exact Nat.factorization_pow_self (hP p hp)
    · intro b _ hb
      have hn : b.val ≠ p := fun h => hb (Subtype.ext h)
      rw [(hP b.val b.property).factorization_pow, Finsupp.single_apply, ite_eq_right hn]
    · exact fun h => False.elim (h (Finset.mem_univ q))
  · rw [dite_eq_right hp]
    apply Finset.sum_eq_zero
    intro b _
    have hn : b.val ≠ p := fun h => hp (h ▸ b.property)
    rw [(hP b.val b.property).factorization_pow, Finsupp.single_apply, ite_eq_right hn]

theorem gtDC_divisor_exponents {I : Type} [Fintype I] [DecidableEq I]
    (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (d : I → ℕ)
    (hd : ∀ i, d i ≠ 0) (hcover : ∀ i, (d i).primeFactors ⊆ P) :
    Set.BijOn (gtDCExponents P : (I → ℕ) → ↥P → I → ℕ)
      (gtDCDivisorBox d : Set (I → ℕ)) (gtDCExpBox P d : Set (↥P → I → ℕ)) := by
  classical
  have hD (u : I → ℕ) (hu : u ∈ gtDCDivisorBox d) (i : I) : u i ∣ d i ∧ u i ≠ 0 := by
    have hh : u i ∣ d i := (Nat.mem_divisors.mp (Fintype.mem_piFinset.mp hu i)).1
    exact ⟨hh, fun h => hd i (zero_dvd_iff.mp (h ▸ hh))⟩
  have hLe (u : I → ℕ) (hu : u ∈ gtDCDivisorBox d) (i : I) :
      (u i).factorization ≤ (d i).factorization :=
    (Nat.factorization_le_iff_dvd (hD u hu i).2 (hd i)).2 (hD u hu i).1
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    apply Fintype.mem_piFinset.mpr
    intro p
    apply Fintype.mem_piFinset.mpr
    intro i
    exact Finset.mem_Iic.mpr (Finsupp.le_def.mp (hLe u hu i) p.val)
  · intro u hu v hv he
    funext i
    apply Nat.eq_of_factorization_eq (hD u hu i).2 (hD v hv i).2
    intro p
    by_cases hp : p ∈ P
    · exact congrFun (congrFun he (⟨p,hp⟩ : ↥P)) i
    · have hz : (d i).factorization p = 0 := Finsupp.notMem_support_iff.mp
        (fun h => hp (hcover i h))
      have h₁ := Finsupp.le_def.mp (hLe u hu i) p
      have h₂ := Finsupp.le_def.mp (hLe v hv i) p
      omega
  · intro e he
    let u (i : I) := ∏ p : ↥P, (p.val : ℕ) ^ e p i
    have hu (i : I) : u i ≠ 0 := Finset.prod_ne_zero_iff.mpr
      (fun p _ => pow_ne_zero _ (hP p.val p.property).ne_zero)
    have hc (p : ↥P) (i : I) : e p i ≤ (d i).factorization p.val :=
      Finset.mem_Iic.mp (Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp he p) i)
    have hf (i : I) (p : ℕ) : (u i).factorization p =
        if hp : p ∈ P then e ⟨p,hp⟩ i else 0 :=
      gtDC_factorization_prime_prod hP (fun q => e q i) p
    refine ⟨u, ?_, ?_⟩
    · apply Fintype.mem_piFinset.mpr
      intro i
      apply Nat.mem_divisors.mpr
      refine ⟨(Nat.factorization_le_iff_dvd (hu i) (hd i)).1 ?_, hd i⟩
      apply Finsupp.le_def.mpr
      intro p
      rw [hf]
      by_cases hp : p ∈ P
      · simpa only [dite_eq_left hp] using hc (⟨p,hp⟩ : ↥P) i
      · rw [dite_eq_right hp]
        exact Nat.zero_le _
    · funext p i
      change (u i).factorization p.val = e p i
      rw [hf, dite_eq_left p.property]

noncomputable def gtDCPrimeKernel {I : Type} (P : Finset ℕ)
    (f : ℕ → (I → ℕ) → ℝ) (d : I → ℕ) : ℝ :=
  ∏ p ∈ P, f p (fun i => (d i).factorization p)

set_option maxHeartbeats 800000 in
theorem gtDC_prime_convolution {I : Type} [Fintype I] [DecidableEq I]
    (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (d : I → ℕ)
    (hd : ∀ i, d i ≠ 0) (hcover : ∀ i, (d i).primeFactors ⊆ P)
    (f h : ℕ → (I → ℕ) → ℝ) :
    gtDCConv (gtDCPrimeKernel P f) (gtDCPrimeKernel P h) d =
      ∏ p ∈ P, ∑ e ∈ gtDCPrimeBox d p,
        h p e * f p (fun i => (d i).factorization p - e i) := by
  classical
  let g (p : ↥P) (e : I → ℕ) : ℝ :=
    h p.val e * f p.val (fun i => (d i).factorization p.val - e i)
  change (∑ u ∈ gtDCDivisorBox d, gtDCPrimeKernel P h u *
      gtDCPrimeKernel P f (fun i => d i / u i)) = _
  have hprod : (∏ p ∈ P, ∑ e ∈ gtDCPrimeBox d p,
      h p e * f p (fun i => (d i).factorization p - e i)) =
      ∑ E ∈ gtDCExpBox P d, ∏ p : ↥P, g p (E p) := by
    rw [← Finset.prod_coe_sort P]
    change (∏ p : ↥P, ∑ e ∈ gtDCPrimeBox d p.val, g p e) =
      ∑ E ∈ Fintype.piFinset (fun p : ↥P => gtDCPrimeBox d p.val), ∏ p : ↥P, g p (E p)
    exact Finset.prod_univ_sum (ι := ↥P) (R := ℝ) (κ := fun _ => I → ℕ)
      (fun p => gtDCPrimeBox d p.val) g
  rw [hprod]
  have hb := gtDC_divisor_exponents P hP d hd hcover
  refine Finset.sum_bij (fun u _ => gtDCExponents P u)
    (fun u hu => hb.1 hu) (fun _ hu _ hv he => hb.2.1 hu hv he)
    ?_ ?_
  · intro E hE
    obtain ⟨u, hu, he⟩ := hb.2.2 hE
    exact ⟨u, Finset.mem_coe.mp hu, he⟩
  · intro u hu
    have hdiv (i : I) : u i ∣ d i := (Nat.mem_divisors.mp (Fintype.mem_piFinset.mp hu i)).1
    unfold gtDCPrimeKernel
    simp only [← Finset.prod_coe_sort P, ← Finset.prod_mul_distrib, g, gtDCExponents]
    apply Finset.prod_congr rfl
    intro p _
    simp only [Nat.factorization_div (hdiv _), Finsupp.tsub_apply]
    rfl

theorem gtDC_prime_convolution_cutoff {I : Type} [Fintype I] [DecidableEq I]
    (D : ℕ) (d : I → ℕ) (hd : ∀ i, 0 < d i) (hD : ∀ i, d i ≤ D)
    (f h : ℕ → (I → ℕ) → ℝ) :
    gtDCConv (gtDCPrimeKernel (gtDCPrimes D) f) (gtDCPrimeKernel (gtDCPrimes D) h) d =
      ∏ p ∈ gtDCPrimes D, ∑ e ∈ gtDCPrimeBox d p,
        h p e * f p (fun i => (d i).factorization p - e i) := by
  apply gtDC_prime_convolution _ (fun p hp => (Finset.mem_filter.mp hp).2) d
    (fun i => (hd i).ne')
  intro i p hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hp).trans (hD i))), Nat.prime_of_mem_primeFactors hp⟩

theorem gtDC_prime_abs_sum {I : Type} [Fintype I] [DecidableEq I]
    (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (d : I → ℕ)
    (hd : ∀ i, d i ≠ 0) (hcover : ∀ i, (d i).primeFactors ⊆ P)
    (h : ℕ → (I → ℕ) → ℝ) :
    (∑ u ∈ gtDCDivisorBox d, |gtDCPrimeKernel P h u|) =
      ∏ p ∈ P, ∑ e ∈ gtDCPrimeBox d p, |h p e| := by
  classical
  have h1 (u : I → ℕ) : gtDCPrimeKernel P (fun _ _ => 1) u = 1 := by
    simp [gtDCPrimeKernel]
  have hAbs (u : I → ℕ) :
      gtDCPrimeKernel P (fun p e => |h p e|) u = |gtDCPrimeKernel P h u| := by
    simp only [gtDCPrimeKernel, Finset.abs_prod]
  simpa only [gtDCConv, gtDCDivisorBox, h1, hAbs, mul_one] using
    gtDC_prime_convolution P hP d hd hcover (fun _ _ => 1) (fun p e => |h p e|)


def gtDCCutoffExponent (D p : ℕ) : ℕ :=
  (Finset.Icc 1 D).sup (fun n => n.factorization p)

def gtDCCutoffPrimeBox {I : Type} [Fintype I] [DecidableEq I] (D p : ℕ) :
    Finset (I → ℕ) :=
  Fintype.piFinset (fun _ : I => Finset.Iic (gtDCCutoffExponent D p))

theorem gtDC_correction_L1_subset {I : Type} [Fintype I] [DecidableEq I]
    (D : ℕ) (A : Finset (I → ℕ))
    (hA : ∀ u ∈ A, ∀ i, 0 < u i ∧ u i ≤ D)
    (h : ℕ → (I → ℕ) → ℝ) (B : ℕ → ℝ)
    (hOne : ∀ p ∈ gtDCPrimes D, h p (fun _ => 0) = 1)
    (hLocal : ∀ p ∈ gtDCPrimes D,
      (∑ e ∈ gtDCCutoffPrimeBox (I := I) D p, |h p e|) ≤ 1 + B p) :
    (∑ u ∈ A.erase (fun _ => 1), |gtDCPrimeKernel (gtDCPrimes D) h u|) ≤
      (∏ p ∈ gtDCPrimes D, (1 + B p)) - 1 := by
  classical
  let P := gtDCPrimes D
  have hpP (p : ℕ) (hp : p ∈ P) := (Finset.mem_filter.mp hp).2
  have hPrimes {n : ℕ} (hn : n ≤ D) : n.primeFactors ⊆ P := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hp).trans hn)),
      Nat.prime_of_mem_primeFactors hp⟩
  let M : ℕ := ∏ p : ↥P, (p.val : ℕ) ^ gtDCCutoffExponent D p.val
  let d (_ : I) := M
  have hm : M ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun p _ => pow_ne_zero _ (hpP p.val p.property).ne_zero)
  have hfactor (p : ℕ) : M.factorization p =
      if p ∈ P then gtDCCutoffExponent D p else 0 := by
    have ht := gtDC_factorization_prime_prod hpP
      (fun p : ↥P => gtDCCutoffExponent D p.val) p
    by_cases hp : p ∈ P
    · simpa only [M, dite_eq_left hp, ite_eq_left hp] using ht
    · simpa only [M, dite_eq_right hp, ite_eq_right hp] using ht
  have hcover (i : I) : (d i).primeFactors ⊆ P := by
    intro p hp
    by_contra hp'
    have hs : p ∈ M.factorization.support := by simpa only [Nat.support_factorization] using hp
    have hz := Finsupp.mem_support_iff.mp hs
    rw [hfactor, ite_eq_right hp'] at hz
    exact hz rfl
  have hsub : A ⊆ gtDCDivisorBox d := by
    intro u hu
    apply Fintype.mem_piFinset.mpr
    intro i
    obtain ⟨hpos, hD⟩ := hA u hu i
    refine Nat.mem_divisors.mpr ⟨(Nat.factorization_le_iff_dvd hpos.ne' hm).1 ?_, hm⟩
    refine Finsupp.le_def.mpr fun p => ?_
    rw [hfactor]
    by_cases hp : p ∈ P
    · rw [ite_eq_left hp]
      exact Finset.le_sup (f := fun n => n.factorization p)
        (Finset.mem_Icc.mpr ⟨hpos,hD⟩)
    · rw [ite_eq_right hp]
      have hz : (u i).factorization p = 0 := Finsupp.notMem_support_iff.mp
        (fun hp' => hp (hPrimes hD hp'))
      exact hz.le
  have hbox (p : ℕ) (hp : p ∈ P) : gtDCPrimeBox d p = gtDCCutoffPrimeBox (I := I) D p := by
    unfold gtDCPrimeBox gtDCCutoffPrimeBox
    simp only [d, hfactor, ite_eq_left hp]
  have hmain : (∑ u ∈ gtDCDivisorBox d, |gtDCPrimeKernel P h u|) ≤
      ∏ p ∈ P, (1 + B p) := by
    rw [gtDC_prime_abs_sum P hpP d (fun _ => hm) hcover h]
    apply Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    intro p hp
    rw [hbox p hp]
    exact hLocal p hp
  let U : I → ℕ := fun _ => 1
  have hU : U ∈ gtDCDivisorBox d :=
    Fintype.mem_piFinset.mpr (fun _ => Nat.mem_divisors.mpr ⟨one_dvd _, hm⟩)
  have hval : |gtDCPrimeKernel P h U| = 1 := by
    have hh : gtDCPrimeKernel P h U = 1 := by
      unfold gtDCPrimeKernel
      simp only [U, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply]
      exact Finset.prod_eq_one (fun p hp => hOne p hp)
    rw [hh, abs_one]
  have hErase : A.erase U ⊆ (gtDCDivisorBox d).erase U := by
    intro u hu
    obtain ⟨hne,hMem⟩ := Finset.mem_erase.mp hu
    exact Finset.mem_erase.mpr ⟨hne,hsub hMem⟩
  calc
    _ ≤ ∑ u ∈ (gtDCDivisorBox d).erase U, |gtDCPrimeKernel P h u| :=
      Finset.sum_le_sum_of_subset_of_nonneg hErase (fun _ _ _ => abs_nonneg _)
    _ = (∑ u ∈ gtDCDivisorBox d, |gtDCPrimeKernel P h u|) - 1 := by
      have hh := Finset.sum_erase_add (f := fun u => |gtDCPrimeKernel P h u|) _ hU
      rw [hval] at hh
      linarith only [hh]
    _ ≤ _ := sub_le_sub_right hmain 1

theorem gtDC_correction_L1_cutoff {I : Type} [Fintype I] [DecidableEq I]
    (D : ℕ) (R : I → ℝ) (hR : ∀ i, 0 ≤ R i) (hD : ∀ i, R i ≤ D)
    (h : ℕ → (I → ℕ) → ℝ) (B : ℕ → ℝ)
    (hOne : ∀ p ∈ gtDCPrimes D, h p (fun _ => 0) = 1)
    (hLocal : ∀ p ∈ gtDCPrimes D,
      (∑ e ∈ gtDCCutoffPrimeBox (I := I) D p, |h p e|) ≤ 1 + B p) :
    (∑ u ∈ (gtDCBox R).erase (fun _ => 1), |gtDCPrimeKernel (gtDCPrimes D) h u|) ≤
      (∏ p ∈ gtDCPrimes D, (1 + B p)) - 1 := by
  apply gtDC_correction_L1_subset D (gtDCBox R) _ h B hOne hLocal
  intro u hu i
  obtain ⟨h₁,h₂⟩ := (gtDC_memBox R hR u).mp hu i
  exact ⟨h₁, by exact_mod_cast h₂.trans (hD i)⟩

def gtSBFlatBoolEquiv (m : ℕ) : (Fin m → ℕ × ℕ) ≃ (Fin m × Bool → ℕ) where
  toFun u a := if a.2 then (u a.1).1 else (u a.1).2
  invFun d i := (d (i,true), d (i,false))
  left_inv u := by funext i; simp
  right_inv d := by
    funext a
    rcases a with ⟨i,b⟩
    cases b <;> rfl

theorem gtSB_choices_flat (R : ℝ) (m : ℕ) :
    (gtSBChoices R m).map (gtSBFlatBoolEquiv m).toEmbedding =
      gtDCBox (fun _ : Fin m × Bool => R) := by
  classical
  ext d
  constructor
  · intro hd
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hd
    apply Fintype.mem_piFinset.mpr
    rintro ⟨i,b⟩
    have hi := Finset.mem_product.mp (Fintype.mem_piFinset.mp hu i)
    cases b
    · exact hi.2
    · exact hi.1
  · intro hd
    refine Finset.mem_map.mpr ⟨(gtSBFlatBoolEquiv m).symm d, ?_,
      (gtSBFlatBoolEquiv m).apply_symm_apply d⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    exact Finset.mem_product.mpr
      ⟨Fintype.mem_piFinset.mp hd (i,true), Fintype.mem_piFinset.mp hd (i,false)⟩

noncomputable def gtSBPairMu (d : Bool → ℕ) : ℝ :=
  (ArithmeticFunction.moebius (d true) : ℝ) * (ArithmeticFunction.moebius (d false) : ℝ)

noncomputable def gtSBPairKernel (W : ℕ) (d : Bool → ℕ) : ℝ :=
  gtSBPairMu d * gt97Density W ((d true).lcm (d false))

noncomputable def gtSBIndependentKernel (W : ℕ) {m : ℕ} (d : Fin m × Bool → ℕ) : ℝ :=
  ∏ i, gtSBPairKernel W (fun b => d (i,b))

noncomputable def gtSBRawKernel (W : ℕ) {m t : ℕ} (L : Fin m → Fin t → ℤ)
    (b : Fin m → ℤ) (d : Fin m × Bool → ℕ) : ℝ :=
  (∏ i, gtSBPairMu (fun s => d (i,s))) * gtSBDensity (fun i => (d (i,true), d (i,false))) (W : ℤ) L b

theorem gtSB_moment_flat (R : ℝ) (W : ℕ) {m t : ℕ}
    (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ) :
    gtSBMoment R (W : ℤ) L b =
      ∑ d ∈ gtDCBox (fun _ : Fin m × Bool => R),
        gtSBRawKernel W L b d * gtDCKernel (fun _ => R) d := by
  classical
  rw [← gtSB_choices_flat, Finset.sum_map, gtSBMoment]
  apply Finset.sum_congr rfl
  intro u _
  have hker : gtDCKernel (fun _ => R) (gtSBFlatBoolEquiv m u) =
      ∏ i, Real.log (R / ((u i).1 : ℝ)) * Real.log (R / ((u i).2 : ℝ)) := by
    rw [gtDCKernel, Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro i _
    simp [gtSBFlatBoolEquiv]
  have hcoef : gtSBCoeff R u =
      (∏ i, gtSBPairMu (fun s => gtSBFlatBoolEquiv m u (i,s))) *
      gtDCKernel (fun _ => R) (gtSBFlatBoolEquiv m u) := by
    rw [hker, ← Finset.prod_mul_distrib]
    unfold gtSBCoeff
    apply Finset.prod_congr rfl
    intro i _
    simp only [gtSBPairMu, gtSBFlatBoolEquiv, gt97Coeff, Equiv.coe_fn_mk,
      Bool.false_eq_true, ite_false, ite_true]
    ring
  have hu : (fun i => ((gtSBFlatBoolEquiv m u) (i,true), (gtSBFlatBoolEquiv m u) (i,false))) = u :=
    (gtSBFlatBoolEquiv m).symm_apply_apply u
  simp only [Equiv.toEmbedding_apply, gtSBRawKernel, hu, hcoef]
  ring

theorem gtSB_pair_box_eq_bilinear (W : ℕ) (R : Bool → ℝ) :
    (∑ d ∈ gtDCBox R, gtSBPairKernel W d * gtDCKernel R d) =
      gt97Bilinear W (R true) (R false) := by
  classical
  let e : ℕ × ℕ ≃ (Bool → ℕ) :=
    { toFun := fun q b => if b then q.1 else q.2
      invFun := fun d => (d true, d false)
      left_inv := fun q => by simp
      right_inv := fun d => by funext b; cases b <;> rfl }
  have he : ((gt97Indices (R true)) ×ˢ (gt97Indices (R false))).map e.toEmbedding = gtDCBox R := by
    ext d
    constructor
    · intro hd
      obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hd
      obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hq
      apply Fintype.mem_piFinset.mpr
      intro b
      cases b
      · exact h₂
      · exact h₁
    · intro hd
      refine Finset.mem_map.mpr ⟨e.symm d, ?_, e.apply_symm_apply d⟩
      exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hd true, Fintype.mem_piFinset.mp hd false⟩
  rw [← he, Finset.sum_map, gt97Bilinear, ← Finset.sum_product (gt97Indices (R true))
    (gt97Indices (R false)) (fun z => (gt97Coeff (R true) z.1 * gt97Coeff (R false) z.2) *
      gt97Density W (z.1.lcm z.2))]
  apply Finset.sum_congr rfl
  intro q _
  simp only [Equiv.toEmbedding_apply, gtSBPairKernel, gtSBPairMu, gtDCKernel, e,
    Fintype.prod_bool, Equiv.coe_fn_mk, Bool.false_eq_true, ite_false, ite_true, gt97Coeff]
  ring

theorem gtSB_moment_bilinear_decomp (R : ℝ) (hR : 0 ≤ R) (W : ℕ) {m t : ℕ}
    (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ) (H : (Fin m × Bool → ℕ) → ℝ)
    (hConv : ∀ d ∈ gtDCBox (fun _ => R),
      gtDCConv (gtSBIndependentKernel W) H d = gtSBRawKernel W L b d) :
    gtSBMoment R (W : ℤ) L b =
      ∑ u ∈ gtDCBox (fun _ => R), H u * ∏ i,
        gt97Bilinear W (R / (u (i,true) : ℝ)) (R / (u (i,false) : ℝ)) := by
  let S : Finset (Fin m × Bool → ℕ) := gtDCBox (fun _ => R)
  calc
    _ = ∑ d ∈ S, gtSBRawKernel W L b d * gtDCKernel (fun _ => R) d :=
      gtSB_moment_flat R W L b
    _ = ∑ d ∈ S, gtDCConv (gtSBIndependentKernel W) H d * gtDCKernel (fun _ => R) d := by
      exact Finset.sum_congr rfl (fun d hd => by rw [hConv d hd])
    _ = ∑ u ∈ S, H u * ∏ i,
      ∑ v ∈ gtDCBox (fun s => R / (u (i,s) : ℝ)),
        gtSBPairKernel W v * gtDCKernel (fun s => R / (u (i,s) : ℝ)) v :=
      gtDC_paired_convolution (fun (_ : Fin m) (_ : Bool) => R) (fun _ _ => hR) (fun _ => gtSBPairKernel W) H
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      exact gtSB_pair_box_eq_bilinear W (fun s => R / (u (i,s) : ℝ))

theorem gtSB_moment_bilinear_error (R : ℝ) (hR : 1 ≤ R) (W : ℕ) {m t : ℕ}
    (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ) (H : (Fin m × Bool → ℕ) → ℝ)
    (hConv : ∀ d ∈ gtDCBox (fun _ => R),
      gtDCConv (gtSBIndependentKernel W) H d = gtSBRawKernel W L b d)
    (hOne : H (fun _ => 1) = 1) (B C : ℝ) (hC : 0 ≤ C)
    (hH : (∑ u ∈ (gtDCBox (fun _ => R)).erase (fun _ => 1), |H u|) ≤ B)
    (hBilin : ∀ U V : ℝ, 0 ≤ U → U ≤ R → 0 ≤ V → V ≤ R → |gt97Bilinear W U V| ≤ C) :
    |gtSBMoment R (W : ℤ) L b - (gt97Quadratic W R)^m| ≤ B * C^m := by
  classical
  let S : Finset (Fin m × Bool → ℕ) := gtDCBox (fun _ => R)
  let U : Fin m × Bool → ℕ := fun _ => 1
  let f (u : Fin m × Bool → ℕ) : ℝ :=
    H u * ∏ i, gt97Bilinear W (R / (u (i,true) : ℝ)) (R / (u (i,false) : ℝ))
  have hU : U ∈ S :=
    (gtDC_memBox (fun _ => R) (fun _ => zero_le_one.trans hR) U).2
      (fun _ => ⟨Nat.one_pos, by simpa only [U, Nat.cast_one] using hR⟩)
  have hUvalue : f U = (gt97Quadratic W R)^m := by
    simp only [f, U, hOne, Nat.cast_one, div_one, gt97Bilinear_diag, one_mul,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hdecomp : gtSBMoment R (W : ℤ) L b - (gt97Quadratic W R)^m = ∑ u ∈ S.erase U, f u := by
    rw [gtSB_moment_bilinear_decomp R (zero_le_one.trans hR) W L b H hConv]
    change (∑ u ∈ S, f u) - (gt97Quadratic W R)^m = ∑ u ∈ S.erase U, f u
    rw [← hUvalue]
    linarith only [Finset.sum_erase_add (f := f) S hU]
  rw [hdecomp]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hf (u : Fin m × Bool → ℕ) (hu : u ∈ S.erase U) : |f u| ≤ |H u| * C^m := by
    have hcoord (p : Fin m × Bool) : 1 ≤ (u p : ℝ) := by
      have hh := (gtDC_memBox (fun _ => R) (fun _ => zero_le_one.trans hR) u).1
        (Finset.mem_erase.mp hu).2 p
      exact_mod_cast hh.1
    have ht (p : Fin m × Bool) : 0 ≤ R / (u p : ℝ) ∧ R / (u p : ℝ) ≤ R :=
      ⟨div_nonneg (zero_le_one.trans hR) (by positivity), div_le_self (zero_le_one.trans hR) (hcoord p)⟩
    simp only [f, abs_mul, Finset.abs_prod]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have h := Finset.prod_le_prod₀ (s := Finset.univ) (g := fun _ => C)
      (f := fun i : Fin m => |gt97Bilinear W (R / (u (i,true) : ℝ)) (R / (u (i,false) : ℝ))|)
      (fun _ _ => abs_nonneg _) (fun i _ => hBilin _ _ (ht (i,true)).1 (ht (i,true)).2
        (ht (i,false)).1 (ht (i,false)).2)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  calc
    _ ≤ ∑ u ∈ S.erase U, |H u| * C^m := Finset.sum_le_sum hf
    _ = (∑ u ∈ S.erase U, |H u|) * C^m := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hH (pow_nonneg hC _)

noncomputable def gtSPCReference (p : gtPrimeMod) (w : ℕ) {m : ℕ} (A : Finset (Fin m)) : ℝ :=
  if p.val ≤ w then (if A = ∅ then 1 else 0) else (p.val : ℝ)⁻¹ ^ A.card

noncomputable def gtSPCMass (p : gtPrimeMod) (w : ℕ) {m : ℕ} (ω : Finset (Fin m) → ℝ) : ℝ :=
  ∑ X ∈ (Finset.univ : Finset (Fin m)).powerset,
    ∑ Y ∈ (Finset.univ : Finset (Fin m)).powerset, |ω (X ∪ Y) - gtSPCReference p w (X ∪ Y)|

theorem gtSPC_omega_nonneg (p : gtPrimeMod) {m : ℕ} {α : Type} [Fintype α]
    (θ : Fin m → α → gtMod p) (X : Finset (Fin m)) : 0 ≤ gtOmega p θ X := by
  unfold gtOmega
  positivity

theorem gtSPC_omega_empty (p : gtPrimeMod) {m : ℕ} {α : Type} [Fintype α] [Nonempty α]
    (θ : Fin m → α → gtMod p) : gtOmega p θ ∅ = 1 := by
  have h0 : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card α).ne'
  simp [gtOmega,gtCommonZeros,h0]

theorem gtSPC_reference_empty (p : gtPrimeMod) (w m : ℕ) :
    gtSPCReference p w (∅ : Finset (Fin m)) = 1 := by
  simp [gtSPCReference]

theorem gtSPC_reference_singleton (p : gtPrimeMod) (w : ℕ) {m : ℕ}
    (hw : w < p.val) (X : Finset (Fin m)) (hX : X.card = 1) :
    gtSPCReference p w X = (p.val : ℝ)⁻¹ := by
  simp [gtSPCReference,not_le_of_gt hw,hX]

theorem gtSPC_small_exact (p : gtPrimeMod) (w : ℕ) {m : ℕ} (hw : p.val ≤ w)
    (ω : Finset (Fin m) → ℝ) (h0 : ω ∅ = 1)
    (hs : ∀ X, X.Nonempty → ω X = 0) (X : Finset (Fin m)) : ω X = gtSPCReference p w X := by
  by_cases h : X = ∅
  · rw [h,h0,gtSPC_reference_empty]
  · exact (hs X (Finset.nonempty_iff_ne_empty.2 h)).trans (by simp [gtSPCReference,hw,h])

theorem gtSPC_mass_small (p : gtPrimeMod) (w : ℕ) {m : ℕ} (hw : p.val ≤ w)
    (ω : Finset (Fin m) → ℝ) (h0 : ω ∅ = 1)
    (hs : ∀ X, X.Nonempty → ω X = 0) : gtSPCMass p w ω = 0 := by
  simp [gtSPCMass,gtSPC_small_exact p w hw ω h0 hs]

theorem gtSPC_large_under_two (p : gtPrimeMod) (w : ℕ) {m : ℕ} (hw : w < p.val)
    (ω : Finset (Fin m) → ℝ) (h0 : ω ∅ = 1)
    (h1 : ∀ X, X.card = 1 → ω X = (p.val : ℝ)⁻¹)
    (X : Finset (Fin m)) (hX : X.card < 2) : ω X = gtSPCReference p w X := by
  by_cases hX0 : X.card = 0
  · have h : X = ∅ := Finset.card_eq_zero.1 hX0
    rw [h,h0,gtSPC_reference_empty]
  · have hX1 : X.card = 1 := by omega
    rw [h1 X hX1,gtSPC_reference_singleton p w hw X hX1]

theorem gtSPC_large_pointwise (p : gtPrimeMod) (w : ℕ) {m : ℕ} (hw : w < p.val)
    (ω : Finset (Fin m) → ℝ) (h0 : ω ∅ = 1)
    (h1 : ∀ X, X.card = 1 → ω X = (p.val : ℝ)⁻¹)
    (hpos : ∀ X, 0 ≤ ω X) (j : ℕ) (hj : j ≤ 2)
    (hlarge : ∀ X, 2 ≤ X.card → ω X ≤ (p.val : ℝ)⁻¹ ^ j) (X : Finset (Fin m)) :
    |ω X - gtSPCReference p w X| ≤ (p.val : ℝ)⁻¹ ^ j := by
  have hp0 : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  by_cases hX : X.card < 2
  · rw [gtSPC_large_under_two p w hw ω h0 h1 X hX,sub_self,abs_zero]
    positivity
  · have hX' : 2 ≤ X.card := by omega
    have hInv : (p.val : ℝ)⁻¹ ≤ 1 := by
      rw [← one_div]
      exact (div_le_one hp0).2 (by exact_mod_cast p.property.one_lt.le)
    have hInv0 : 0 ≤ (p.val : ℝ)⁻¹ := inv_nonneg.mpr hp0.le
    have hR := pow_le_pow_of_le_one hInv0 hInv (hj.trans hX')
    have hR0 := pow_nonneg hInv0 X.card
    have hω := hlarge X hX'
    have hω0 := hpos X
    simp only [gtSPCReference,ite_eq_right (not_le_of_gt hw),abs_le]
    constructor <;> linarith

theorem gtSPC_mass_large (p : gtPrimeMod) (w : ℕ) {m : ℕ} (hw : w < p.val)
    (ω : Finset (Fin m) → ℝ) (h0 : ω ∅ = 1)
    (h1 : ∀ X, X.card = 1 → ω X = (p.val : ℝ)⁻¹)
    (hpos : ∀ X, 0 ≤ ω X) (j : ℕ) (hj : j ≤ 2)
    (hlarge : ∀ X, 2 ≤ X.card → ω X ≤ (p.val : ℝ)⁻¹ ^ j) :
    gtSPCMass p w ω ≤ ((2 : ℝ)^m)^2/(p.val : ℝ)^j := by
  let S := (Finset.univ : Finset (Fin m)).powerset
  have hS : (S.card : ℝ) = (2:ℝ)^m := by simp [S]
  calc
    _ ≤ ∑ X ∈ S, ∑ Y ∈ S, (p.val : ℝ)⁻¹ ^ j :=
      Finset.sum_le_sum fun X _ => Finset.sum_le_sum fun Y _ =>
        gtSPC_large_pointwise p w hw ω h0 h1 hpos j hj hlarge (X∪Y)
    _ = _ := by
      simp only [Finset.sum_const,nsmul_eq_mul,hS,inv_pow]
      rw [div_eq_mul_inv,pow_two,mul_assoc]

theorem gtSPC_forms (hc : claim_22) (m t w : ℕ) (hm : 0 < m) (ht : 0 < t)
    (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ)
    (hmax : ∀ i j, |(L i j : ℝ)| ≤ Real.sqrt w / 2) (hnz : ∀ i, ∃ j, L i j ≠ 0)
    (hpair : ∀ i i', i ≠ i' → ∀ q : ℚ, ∃ j, (L i j : ℚ) ≠ q * (L i' j : ℚ))
    (p : gtPrimeMod) :
    let ω := gtOmega p (gtLocalForms p w L b)
    (p.val ≤ w → gtSPCMass p w ω = 0) ∧
    (w < p.val → gtSPCMass p w ω ≤ ((2:ℝ)^m)^2/(p.val : ℝ)^2) := by
  let _ : Nonempty (Fin t → gtMod p) := ⟨fun _ => 0⟩
  let θ := gtLocalForms p w L b
  let ω := gtOmega p θ
  have h := hc m t w hm ht L b hmax hnz hpair p
  have h0 : ω ∅ = 1 := gtSPC_omega_empty p θ
  refine ⟨fun hp => gtSPC_mass_small p w hp ω h0 (h.1 hp).1, fun hp => ?_⟩
  exact gtSPC_mass_large p w hp ω h0 (fun X => (h.2 hp X).1)
    (gtSPC_omega_nonneg p θ) 2 le_rfl (fun X => (h.2 hp X).2)

theorem gtSPC_shifts (hc : claim_23) (m w : ℕ) (N : gtPrimeMod) (hm : 1 ≤ m)
    (h : Fin m → ℤ) (hh : Function.Injective h) (hhN : ∀ i, (h i).natAbs ≤ N.val^2)
    (p : gtPrimeMod) :
    let ω := gtOmega p (gtLocalShifts p w h)
    (p.val ≤ w → gtSPCMass p w ω = 0) ∧
    (w < p.val → ¬p.val ∣ gtDelta h → gtSPCMass p w ω ≤ ((2:ℝ)^m)^2/(p.val : ℝ)^2) ∧
    (w < p.val → gtSPCMass p w ω ≤ ((2:ℝ)^m)^2/(p.val : ℝ)) := by
  let _ : Nonempty (gtMod p) := ⟨0⟩
  let θ := gtLocalShifts p w h
  let ω := gtOmega p θ
  have hp' := hc m w N hm h hh hhN p
  have h0 : ω ∅ = 1 := gtSPC_omega_empty p θ
  refine ⟨fun hp => gtSPC_mass_small p w hp ω h0 (hp'.1 hp).1,?_,?_⟩
  · intro hp hgood
    apply gtSPC_mass_large p w hp ω h0 (fun X => (hp'.2 hp X).1)
      (gtSPC_omega_nonneg p θ) 2 le_rfl
    intro X hX
    have hz : ω X = 0 := (hp'.2 hp X).2 hX |>.2 hgood
    rw [hz]
    positivity
  · intro hp
    simpa only [pow_one] using (gtSPC_mass_large p w hp ω h0 (fun X => (hp'.2 hp X).1)
      (gtSPC_omega_nonneg p θ) 1 (by decide)
      (fun X hX => by simpa only [pow_one] using (hp'.2 hp X).2 hX |>.1))

theorem gtSPP_good_tail (B : ℝ) (hB : 0 ≤ B) (ε : ℝ) (hε : 0 < ε) :
    ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w → ∀ S : Finset ℕ, (∀ p ∈ S, w < p) →
      (∏ p ∈ S, (1+B/(p:ℝ)^2)) ≤ 1+ε := by
  let f : ℕ → ℝ := fun p => B/(p:ℝ)^2
  have hnonneg (p : ℕ) : 0 ≤ f p := by dsimp [f]; positivity
  have hs : Summable f := by
    have hp : Summable (fun p : ℕ => (1:ℝ)/(p:ℝ)^2) :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    simpa only [f,mul_one_div] using hp.mul_left B
  have hlog : 0 < Real.log (1+ε) := Real.log_pos (by linarith)
  obtain ⟨T,hT⟩ := summable_iff_vanishing_norm.1 hs (Real.log (1+ε)) hlog
  refine ⟨T.sup id,fun w hw S hS => ?_⟩
  have hdis : Disjoint S T := by
    apply Finset.disjoint_left.2
    intro p hp hpt
    have h : p ≤ T.sup id := Finset.le_sup (f := id) hpt
    exact (not_lt_of_ge (h.trans hw)) (hS p hp)
  have hsnp : 0 ≤ ∑ p ∈ S, f p := Finset.sum_nonneg (fun p _ => hnonneg p)
  have hslog := hT S hdis
  rw [Real.norm_of_nonneg hsnp] at hslog
  calc
    _ ≤ Real.exp (∑ p ∈ S, f p) := Real.prod_one_add_le_exp_sum S hnonneg
    _ ≤ Real.exp (Real.log (1+ε)) := Real.exp_le_exp.mpr hslog.le
    _ = _ := Real.exp_log (by linarith)

theorem gtSPP_bad_factor (B : ℝ) (hB : 0 ≤ B) (p : ℕ) (hp : p.Prime) :
    1+B/(p:ℝ) ≤ 1+B*(p:ℝ)^(-(1/2:ℝ)) := by
  have hp' : (1:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp.one_lt.le
  have h := Real.rpow_le_rpow_of_exponent_le hp' (show (-1:ℝ) ≤ -(1/2:ℝ) by norm_num)
  rw [Real.rpow_neg_one] at h
  have hh : B/(p:ℝ) ≤ B*(p:ℝ)^(-(1/2:ℝ)) := by
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h hB
  exact add_le_add le_rfl hh

theorem gtSPP_good_correction (B : ℝ) (hB : 0 ≤ B) (ε : ℝ) (hε : 0 < ε) :
    ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w → ∀ S : Finset ℕ, ∀ e : ℕ → ℝ,
      (∀ p ∈ S, 0 ≤ e p) →
      (∀ p ∈ S, p ≤ w → e p = 0) →
      (∀ p ∈ S, w < p → e p ≤ B/(p:ℝ)^2) →
      (∏ p ∈ S, (1+e p)) ≤ 1+ε := by
  obtain ⟨w₀,h⟩ := gtSPP_good_tail B hB ε hε
  refine ⟨w₀,fun w hw S e hnon hsmall hlarge => ?_⟩
  let T := S.filter (fun p => w < p)
  have hsub : T ⊆ S := Finset.filter_subset _ _
  have heq : (∏ p ∈ T, (1+e p)) = ∏ p ∈ S, (1+e p) := by
    apply Finset.prod_subset hsub
    intro p hp hpt
    have hp' : p ≤ w := Nat.le_of_not_gt (fun hlt => hpt (Finset.mem_filter.mpr ⟨hp,hlt⟩))
    rw [hsmall p hp hp',add_zero]
  rw [← heq]
  have hl : (∏ p ∈ T, (1+e p)) ≤ ∏ p ∈ T, (1+B/(p:ℝ)^2) :=
    Finset.prod_le_prod₀
      (fun p hp => by linarith [hnon p (hsub hp)])
      (fun p hp => add_le_add le_rfl (hlarge p (hsub hp) (Finset.mem_filter.mp hp).2))
  exact hl.trans (h w hw T fun _ hp => (Finset.mem_filter.mp hp).2)



theorem gtSPP_mixed_correction (B : ℝ) (hB : 0 ≤ B) (ε : ℝ) (hε : 0 < ε) :
    ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w → ∀ Δ : ℕ, Δ ≠ 0 → ∀ S : Finset ℕ, ∀ e : ℕ → ℝ,
      (∀ p ∈ S, p.Prime) →
      (∀ p ∈ S, 0 ≤ e p) →
      (∀ p ∈ S, p ≤ w → e p = 0) →
      (∀ p ∈ S, w < p → ¬p ∣ Δ → e p ≤ B/(p:ℝ)^2) →
      (∀ p ∈ S, w < p → p ∣ Δ → e p ≤ B/(p:ℝ)) →
      (∏ p ∈ S, (1+e p)) ≤
        (1+ε)*∏ p ∈ Δ.primeFactors, (1+B*(p:ℝ)^(-(1/2:ℝ))) := by
  classical
  obtain ⟨w₀,hgood⟩ := gtSPP_good_correction B hB ε hε
  refine ⟨w₀,fun w hw Δ hΔ S e hS hnon hsmall hlarge hbad => ?_⟩
  let A := S.filter (fun p => ¬p ∣ Δ)
  let D := S.filter (fun p => p ∣ Δ)
  let F (p : ℕ) := 1+B*(p:ℝ)^(-(1/2:ℝ))
  have hA : (∏ p ∈ A, (1+e p)) ≤ 1+ε :=
    hgood w hw A e
      (fun p hp => hnon p (Finset.mem_filter.mp hp).1)
      (fun p hp => hsmall p (Finset.mem_filter.mp hp).1)
      (fun p hp hwp => hlarge p (Finset.mem_filter.mp hp).1 hwp (Finset.mem_filter.mp hp).2)
  have hF (p : ℕ) : 1 ≤ F p := by
    dsimp [F]
    exact le_add_of_nonneg_right (by positivity)
  have hD₁ : (∏ p ∈ D, (1+e p)) ≤ ∏ p ∈ D, F p := by
    apply Finset.prod_le_prod₀
    · intro p hp
      linarith [hnon p (Finset.mem_filter.mp hp).1]
    · intro p hp
      obtain ⟨hpS,hpd⟩ := Finset.mem_filter.mp hp
      by_cases hwp : w < p
      · exact (add_le_add le_rfl (hbad p hpS hwp hpd)).trans (gtSPP_bad_factor B hB p (hS p hpS))
      · rw [hsmall p hpS (Nat.le_of_not_gt hwp),add_zero]
        exact hF p
  have hD₂ : (∏ p ∈ D, F p) ≤ ∏ p ∈ Δ.primeFactors, F p := by
    apply Finset.prod_le_prod_of_subset_of_one_le₀
    · intro p hp
      obtain ⟨hpS,hpd⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨hS p hpS,hpd,hΔ⟩
    · exact fun p _ => zero_le_one.trans (hF p)
    · exact fun p _ _ => hF p
  have heq : (∏ p ∈ D, (1+e p))*(∏ p ∈ A, (1+e p)) = ∏ p ∈ S, (1+e p) :=
    Finset.prod_filter_mul_prod_filter_not S (fun p => p ∣ Δ) (fun p => 1+e p)
  have hDn : 0 ≤ ∏ p ∈ D, (1+e p) :=
    Finset.prod_nonneg (fun p hp => by linarith [hnon p (Finset.mem_filter.mp hp).1])
  rw [← heq,mul_comm]
  exact mul_le_mul hA (hD₁.trans hD₂) hDn (by linarith)

theorem gtSPP_delta_ne_zero {m : ℕ} (h : Fin m → ℤ) (hh : Function.Injective h) :
    gtDelta h ≠ 0 := by
  apply Nat.ne_of_gt
  unfold gtDelta
  apply Finset.prod_pos
  intro ij hij
  have hij' := (Finset.mem_filter.mp hij).2
  exact Int.natAbs_pos.mpr (sub_ne_zero.mpr (fun he => (ne_of_lt hij') (hh he)))

open scoped BigOperators


noncomputable def gtPLMass {ι : Type*} (f : MvPolynomial ι ℝ) : ℝ :=
  ∑ e ∈ f.support, |f.coeff e|

theorem gtPL_mass_nonneg {ι : Type*} (f : MvPolynomial ι ℝ) : 0 ≤ gtPLMass f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem gtPL_mass_eq_sum {ι : Type*} (f : MvPolynomial ι ℝ) {S : Finset (ι →₀ ℕ)}
    (h : f.support ⊆ S) : gtPLMass f = ∑ e ∈ S, |f.coeff e| := by
  classical
  apply Finset.sum_subset h
  intro e _ he
  rw [MvPolynomial.notMem_support_iff.mp he, abs_zero]

@[simp] theorem gtPL_mass_zero {ι : Type*} : gtPLMass (0 : MvPolynomial ι ℝ) = 0 := by simp [gtPLMass]

@[simp] theorem gtPL_mass_monomial {ι : Type*} (a : ι →₀ ℕ) (r : ℝ) :
    gtPLMass (MvPolynomial.monomial a r) = |r| := by
  classical
  rw [gtPL_mass_eq_sum _ MvPolynomial.support_monomial_subset,Finset.sum_singleton]
  simp

@[simp] theorem gtPL_mass_one {ι : Type*} : gtPLMass (1 : MvPolynomial ι ℝ) = 1 := by
  rw [MvPolynomial.one_def, gtPL_mass_monomial, abs_one]

theorem gtPL_mass_add {ι : Type*} (f g : MvPolynomial ι ℝ) :
    gtPLMass (f+g) ≤ gtPLMass f + gtPLMass g := by
  classical
  let S := f.support ∪ g.support
  rw [gtPL_mass_eq_sum (f+g) (show (f+g).support ⊆ S from MvPolynomial.support_add),
    gtPL_mass_eq_sum f (show f.support ⊆ S from Finset.subset_union_left),
    gtPL_mass_eq_sum g (show g.support ⊆ S from Finset.subset_union_right), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ => by rw [MvPolynomial.coeff_add]; exact abs_add_le _ _

theorem gtPL_mass_sum {ι κ : Type*} (S : Finset κ) (f : κ → MvPolynomial ι ℝ) :
    gtPLMass (∑ k ∈ S, f k) ≤ ∑ k ∈ S, gtPLMass (f k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (gtPL_mass_add _ _).trans (add_le_add_right ih _)

theorem gtPL_mass_mul {ι : Type*} (f g : MvPolynomial ι ℝ) :
    gtPLMass (f*g) ≤ gtPLMass f * gtPLMass g := by
  classical
  let a := fun e => MvPolynomial.monomial e (f.coeff e)
  let b := fun e => MvPolynomial.monomial e (g.coeff e)
  have he : f*g = ∑ u ∈ f.support ×ˢ g.support, a u.1 * b u.2 := by
    calc
      _ = (∑ e ∈ f.support, a e)*(∑ e ∈ g.support, b e) :=
        congrArg₂ (· * ·) f.as_sum g.as_sum
      _ = _ := by
        simp only [Finset.sum_product,Finset.sum_mul,Finset.mul_sum]
        exact Finset.sum_comm
  rw [he]
  apply (gtPL_mass_sum _ _).trans
  unfold a b
  simp only [MvPolynomial.monomial_mul_monomial,gtPL_mass_monomial,abs_mul]
  simp [gtPLMass,Finset.sum_product,← Finset.mul_sum,← Finset.sum_mul]

theorem gtPL_mass_pow {ι : Type*} (f : MvPolynomial ι ℝ) (n : ℕ) :
    gtPLMass (f^n) ≤ gtPLMass f ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (gtPL_mass_mul _ _).trans (mul_le_mul_of_nonneg_right ih (gtPL_mass_nonneg _))

noncomputable def gtPLCorrection {ι : Type*} (F G : MvPolynomial ι ℝ) (K : ℕ) :
    MvPolynomial ι ℝ :=
  1 + (G-F)*∑ j ∈ Finset.range K, (1-F)^j

theorem gtPL_correction_identity {ι : Type*} (F G : MvPolynomial ι ℝ) (K : ℕ) :
    F*gtPLCorrection F G K = G - (G-F)*(1-F)^K := by
  simp only [gtPLCorrection]
  have H := geom_sum_mul_neg (1-F) K
  rw [sub_sub_cancel] at H
  calc
    _ = F + (G-F)*((∑ j ∈ Finset.range K, (1-F)^j)*F) := by ring
    _ = _ := by rw [H]; ring

theorem gtPL_correction_mass {ι : Type*} (F G : MvPolynomial ι ℝ) (K : ℕ)
    (h : gtPLMass (1-F) ≤ 1/2) :
    gtPLMass (gtPLCorrection F G K-1) ≤ 2*gtPLMass (G-F) := by
  unfold gtPLCorrection
  rw [add_sub_cancel_left]
  apply (gtPL_mass_mul _ _).trans
  rw [mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (gtPL_mass_nonneg _)
  apply (gtPL_mass_sum _ _).trans
  calc
    _ ≤ ∑ j ∈ Finset.range K, (1/2:ℝ)^j := Finset.sum_le_sum
      fun j _ => (gtPL_mass_pow _ _).trans (pow_le_pow_left₀ (gtPL_mass_nonneg _) h _)
    _ ≤ _ := by
      rw [geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
      have hn := pow_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) K
      norm_num
      linarith

def gtPLDeg {ι : Type*} [Fintype ι] (a : ι →₀ ℕ) : ℕ := ∑ i, a i

theorem gtPL_deg_add {ι : Type*} [Fintype ι] (a b : ι →₀ ℕ) :
    gtPLDeg (a+b) = gtPLDeg a + gtPLDeg b := by simp [gtPLDeg,Finsupp.add_apply,Finset.sum_add_distrib]

def gtPLVanish {ι : Type*} [Fintype ι] (k : ℕ) (P : MvPolynomial ι ℝ) : Prop :=
  ∀ e, gtPLDeg e < k → P.coeff e = 0

theorem gtPL_vanish_mul {ι : Type*} [Fintype ι] (k l : ℕ) (P Q : MvPolynomial ι ℝ)
    (hP : gtPLVanish k P) (hQ : gtPLVanish l Q) :
    gtPLVanish (k+l) (P*Q) := by
  classical
  intro e he
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro ab hab
  have h := Finset.mem_antidiagonal.mp hab
  have h' : gtPLDeg ab.1 + gtPLDeg ab.2 = gtPLDeg e := (gtPL_deg_add _ _).symm.trans (congrArg gtPLDeg h)
  by_cases ha : gtPLDeg ab.1 < k
  · rw [hP _ ha,zero_mul]
  · rw [hQ _ (by omega),mul_zero]

theorem gtPL_vanish_pow {ι : Type*} [Fintype ι] (P : MvPolynomial ι ℝ)
    (hP : gtPLVanish 1 P) (K : ℕ) : gtPLVanish K (P^K) := by
  induction K with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ K ih =>
    rw [pow_succ]
    exact gtPL_vanish_mul K 1 _ _ ih hP

theorem gtPL_correction_coeff {ι : Type*} [Fintype ι] (F G : MvPolynomial ι ℝ)
    (K : ℕ) (hF : gtPLVanish 1 (1-F)) (e : ι →₀ ℕ) (h : gtPLDeg e < K) :
    (F*gtPLCorrection F G K).coeff e = G.coeff e := by
  rw [gtPL_correction_identity,MvPolynomial.coeff_sub]
  rw [gtPL_vanish_mul 0 K _ _ (fun _ h => (Nat.not_lt_zero _ h).elim)
    (gtPL_vanish_pow _ hF K) e (by simpa using h),sub_zero]

noncomputable def gtPLMask {m : ℕ} (X Y : Finset (Fin m)) : (Fin m × Bool) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm
    (fun z => if z.2 then (if z.1 ∈ X then 1 else 0) else (if z.1 ∈ Y then 1 else 0))

@[simp] theorem gtPL_mask_inl {m : ℕ} (X Y : Finset (Fin m)) (i : Fin m) :
    gtPLMask X Y (i,true) = (if i ∈ X then 1 else 0) := by
  simp [gtPLMask]

@[simp] theorem gtPL_mask_inr {m : ℕ} (X Y : Finset (Fin m)) (i : Fin m) :
    gtPLMask X Y (i,false) = (if i ∈ Y then 1 else 0) := by
  simp [gtPLMask]

theorem gtPL_mask_inj {m : ℕ} {X Y X' Y' : Finset (Fin m)} (h : gtPLMask X Y = gtPLMask X' Y') :
    X = X' ∧ Y = Y' := by
  constructor
  · ext i
    have H := congrArg (fun f => f (i,true)) h
    simp only [gtPL_mask_inl] at H
    by_cases h₁ : i ∈ X <;> by_cases h₂ : i ∈ X' <;> simp_all
  · ext i
    have H := congrArg (fun f => f (i,false)) h
    simp only [gtPL_mask_inr] at H
    by_cases h₁ : i ∈ Y <;> by_cases h₂ : i ∈ Y' <;> simp_all

@[simp] theorem gtPL_mask_empty {m : ℕ} :
    gtPLMask (∅ : Finset (Fin m)) ∅ = 0 := by
  ext z
  obtain ⟨j,s⟩ := z
  cases s <;> simp

noncomputable def gtPLLocal {m : ℕ} (ω : Finset (Fin m) → ℝ) : MvPolynomial (Fin m × Bool) ℝ :=
  ∑ X ∈ (Finset.univ : Finset (Fin m)).powerset,
    ∑ Y ∈ (Finset.univ : Finset (Fin m)).powerset,
      MvPolynomial.monomial (gtPLMask X Y) (((-1:ℝ)^(X.card + Y.card))*ω (X∪Y))

theorem gtPL_local_coeff_mask {m : ℕ} (ω : Finset (Fin m) → ℝ) (X Y : Finset (Fin m)) :
    (gtPLLocal ω).coeff (gtPLMask X Y) = ((-1:ℝ)^(X.card + Y.card))*ω (X∪Y) := by
  classical
  unfold gtPLLocal
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single X]
  · rw [Finset.sum_eq_single Y,ite_eq_left rfl]
    · intro Y' _ hY'
      rw [ite_eq_right (fun he => hY' (gtPL_mask_inj he).2)]
    · simp
  · intro X' _ hX'
    exact Finset.sum_eq_zero fun Y' _ => ite_eq_right (fun he => hX' (gtPL_mask_inj he).1)
  · simp

theorem gtPL_local_coeff_not_mask {m : ℕ} (ω : Finset (Fin m) → ℝ) (a : (Fin m × Bool) →₀ ℕ)
    (ha : ∃ i, 2 ≤ a i) :
    (gtPLLocal ω).coeff a = 0 := by
  classical
  obtain ⟨i,hi⟩ := ha
  unfold gtPLLocal
  simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
  apply Finset.sum_eq_zero
  intro X _
  apply Finset.sum_eq_zero
  intro Y _
  rw [ite_eq_right]
  intro h
  have H := congrArg (fun f => f i) h
  obtain ⟨j,s⟩ := i
  cases s with
  | false =>
    by_cases hY : j ∈ Y <;> simp [hY] at H <;> omega
  | true =>
    by_cases hX : j ∈ X <;> simp [hX] at H <;> omega

theorem gtPL_local_sub {m : ℕ} (f g : Finset (Fin m) → ℝ) :
    gtPLLocal f - gtPLLocal g = gtPLLocal (fun X => f X - g X) := by
  unfold gtPLLocal
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro X _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro Y _
  rw [← map_sub,mul_sub]

theorem gtPL_local_mass_diff {m : ℕ} (f g : Finset (Fin m) → ℝ) :
    gtPLMass (gtPLLocal f - gtPLLocal g) ≤
      ∑ X ∈ (Finset.univ : Finset (Fin m)).powerset,
        ∑ Y ∈ (Finset.univ : Finset (Fin m)).powerset, |f (X∪Y) - g (X∪Y)| := by
  rw [gtPL_local_sub,gtPLLocal]
  apply (gtPL_mass_sum _ _).trans
  apply Finset.sum_le_sum
  intro X _
  apply (gtPL_mass_sum _ _).trans
  apply Finset.sum_le_sum
  intro Y _
  simp [abs_mul]

theorem gtPL_local_unit {m : ℕ} :
    gtPLLocal (fun X : Finset (Fin m) => if X = ∅ then 1 else 0) = 1 := by
  classical
  unfold gtPLLocal
  rw [Finset.sum_eq_single ∅]
  · rw [Finset.sum_eq_single ∅]
    · simp
    · intro Y _ hY
      simp [hY]
    · simp
  · intro X _ hX
    apply Finset.sum_eq_zero
    intro Y _
    have hXY : X ∪ Y ≠ ∅ := fun h => hX ((Finset.union_eq_empty.mp h).1)
    simp [hXY]
  · simp

theorem gtPL_local_reference_close {m : ℕ} (p : gtPrimeMod) (w : ℕ) :
    gtPLMass (1-gtPLLocal (gtSPCReference p w : Finset (Fin m) → ℝ)) ≤
      ((2:ℝ)^m)^2 / (p.val:ℝ) := by
  let g (X : Finset (Fin m)) : ℝ := if X = ∅ then 1 else 0
  rw [← gtPL_local_unit (m := m)]
  apply (gtPL_local_mass_diff g _).trans
  have hP : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  have hp : (1:ℝ) ≤ p.val := by exact_mod_cast p.property.one_lt.le
  let S := (Finset.univ : Finset (Fin m)).powerset
  calc
    _ ≤ ∑ _ ∈ S, ∑ _ ∈ S, 1/(p.val:ℝ) := by
      apply Finset.sum_le_sum
      intro X _
      apply Finset.sum_le_sum
      intro Y _
      by_cases hXY : X ∪ Y = ∅
      · simp [g,hXY,gtSPC_reference_empty]
      by_cases hw : p.val ≤ w
      · simp [g,gtSPCReference,hw,hXY]
      · simp only [g,hXY,ite_false,gtSPCReference,hw,zero_sub,abs_neg,abs_of_nonneg (by positivity :
          0 ≤ ((p.val:ℝ)⁻¹)^((X ∪ Y).card))]
        rw [one_div]
        simpa only [pow_one] using
          (pow_le_pow_of_le_one (inv_nonneg.mpr hP.le) (inv_le_one_of_one_le₀ hp)
            (show 1 ≤ (X ∪ Y).card from Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.mpr hXY)))
    _ = _ := by simp [S,nsmul_eq_mul,div_eq_mul_inv]; ring

theorem gtPL_local_vanish_one {m : ℕ} (ω : Finset (Fin m) → ℝ)
    (h : ω ∅ = 1) : gtPLVanish 1 (1-gtPLLocal ω) := by
  intro e he
  have H : gtPLDeg e = 0 := by omega
  have he0 : e = 0 := by
    ext i
    have hbound : e i ≤ gtPLDeg e := Finset.single_le_sum (f := fun j => e j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [Finsupp.zero_apply]
    omega
  rw [he0,MvPolynomial.coeff_sub]
  have he' := gtPL_local_coeff_mask ω ∅ ∅
  simp [h] at he'
  rw [he']
  simp

theorem gtPL_local_zero_coeff {m : ℕ} (ω : Finset (Fin m) → ℝ) :
    (gtPLLocal ω).coeff 0 = ω ∅ := by
  simpa using gtPL_local_coeff_mask ω ∅ ∅

noncomputable def gtPLActive {m : ℕ} (e : (Fin m × Bool) → ℕ) (side : Bool) :
    Finset (Fin m) :=
  Finset.univ.filter fun j => e (j,side) = 1

theorem gtPL_mask_all {m : ℕ} (e : (Fin m × Bool) → ℕ) (he : ∀ i, e i ≤ 1) :
    gtPLMask (gtPLActive e true) (gtPLActive e false) = Finsupp.equivFunOnFinite.symm e := by
  ext i
  have H := he i
  obtain ⟨j,s⟩ := i
  cases s with
  | false =>
    by_cases h : e (j,false) = 1
    · simp [gtPLActive,h]
    · have h0 : e (j,false) = 0 := by omega
      simp [gtPLActive,h0]
  | true =>
    by_cases h : e (j,true) = 1
    · simp [gtPLActive,h]
    · have h0 : e (j,true) = 0 := by omega
      simp [gtPLActive,h0]

noncomputable def gtPLCoeff {ι : Type*} [Fintype ι] (F : MvPolynomial ι ℝ) (e : ι → ℕ) : ℝ :=
  F.coeff (Finsupp.equivFunOnFinite.symm e)

theorem gtPL_local_coeff {m : ℕ} (ω : Finset (Fin m) → ℝ) (e : (Fin m × Bool) → ℕ) :
    gtPLCoeff (gtPLLocal ω) e =
      if ∀ i, e i ≤ 1 then
        ((-1:ℝ)^((gtPLActive e true).card+(gtPLActive e false).card))*
          ω (gtPLActive e true ∪ gtPLActive e false) else 0 := by
  unfold gtPLCoeff
  by_cases h : ∀ i, e i ≤ 1
  · rw [ite_eq_left h, ← gtPL_mask_all e h, gtPL_local_coeff_mask]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact gtPL_local_coeff_not_mask _ _ ⟨i,by simpa using Nat.succ_le_of_lt hi⟩

theorem gtPL_local_correction {m : ℕ} (ω : Finset (Fin m) → ℝ)
    (p : gtPrimeMod) (w K : ℕ) (h0 : ω ∅ = 1) (hp : ((2:ℝ)^m)^2/(p.val:ℝ) ≤ 1/2) :
    let F := gtPLLocal (gtSPCReference p w : Finset (Fin m) → ℝ)
    let G := gtPLLocal ω
    let H := gtPLCorrection F G K
    gtPLCoeff H 0 = 1 ∧ gtPLMass (H-1) ≤ 2*gtSPCMass p w ω ∧
      ∀ e : (Fin m × Bool) → ℕ, ∑ i, e i < K →
        gtPLCoeff (F*H) e = gtPLCoeff G e := by
  let F := gtPLLocal (gtSPCReference p w : Finset (Fin m) → ℝ)
  let G := gtPLLocal ω
  let H := gtPLCorrection F G K
  change gtPLCoeff H 0 = 1 ∧ gtPLMass (H-1) ≤ 2*gtSPCMass p w ω ∧ _
  have hF : F.coeff 0 = 1 := (gtPL_local_zero_coeff _).trans (gtSPC_reference_empty p w m)
  have hG : G.coeff 0 = 1 := (gtPL_local_zero_coeff _).trans h0
  refine ⟨?_,?_,?_⟩
  · unfold gtPLCoeff
    have he : Finsupp.equivFunOnFinite.symm (0 : (Fin m × Bool) → ℕ) = 0 := by ext; simp
    rw [he]
    change (gtPLCorrection F G K).coeff 0 = 1
    simp [gtPLCorrection, MvPolynomial.coeff_mul, hF,hG]
  · exact (gtPL_correction_mass F G K ((gtPL_local_reference_close p w).trans hp)).trans
      (mul_le_mul_of_nonneg_left (gtPL_local_mass_diff ω (gtSPCReference p w)) (by norm_num))
  · intro e he
    unfold gtPLCoeff
    exact gtPL_correction_coeff F G K
      (gtPL_local_vanish_one _ (gtSPC_reference_empty p w m)) _ (by simpa [gtPLDeg] using he)

theorem gtPL_coeff_mul_box {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q : MvPolynomial ι ℝ) (d : ι → ℕ) :
    gtPLCoeff (P*Q) d =
      ∑ e ∈ Fintype.piFinset (fun j => Finset.Iic (d j)),
        gtPLCoeff Q e * gtPLCoeff P (fun j => d j-e j) := by
  classical
  change (P*Q).coeff (Finsupp.equivFunOnFinite.symm d) = _
  rw [MvPolynomial.coeff_mul]
  let A := Finsupp.equivFunOnFinite.symm d
  have he (ab : (ι →₀ ℕ) × (ι →₀ ℕ)) (h : ab ∈ Finset.antidiagonal A) :
      ∀ j, ab.1 j + ab.2 j = d j := by
    intro j
    simpa [A,Finsupp.add_apply] using congrArg (fun f => f j) (Finset.mem_antidiagonal.mp h)
  apply Finset.sum_bij (fun ab _ j => ab.2 j)
  · intro ab hab
    apply Fintype.mem_piFinset.mpr
    intro j
    exact Finset.mem_Iic.mpr (by have H := he ab hab j; omega)
  · intro a ha b hb h
    apply Prod.ext
    · ext j
      have Ha := he a ha j
      have Hb := he b hb j
      have H := congrFun h j
      omega
    · exact Finsupp.ext (congrFun h)
  · intro e h
    let q := Finsupp.equivFunOnFinite.symm e
    let p := Finsupp.equivFunOnFinite.symm (fun j => d j-e j)
    refine ⟨(p,q),Finset.mem_antidiagonal.mpr ?_,?_⟩
    · ext j
      have hj := Finset.mem_Iic.mp (Fintype.mem_piFinset.mp h j)
      simp [p,q,Finsupp.add_apply,Nat.sub_add_cancel hj]
    · funext j
      simp [q]
  · intro ab hab
    have ha : Finsupp.equivFunOnFinite.symm (fun j => d j-ab.2 j) = ab.1 := by
      ext j
      have H := he ab hab j
      simp
      omega
    have hb : Finsupp.equivFunOnFinite.symm (fun j => ab.2 j) = ab.2 := by ext; simp
    rw [gtPLCoeff,gtPLCoeff,ha,hb,mul_comm]

theorem gtPL_vanish_of_constant {ι : Type*} [Fintype ι] (P : MvPolynomial ι ℝ)
    (hP : P.coeff 0 = 0) : gtPLVanish 1 P := by
  intro e he
  have H : e = 0 := by
    ext i
    have hi : e i ≤ gtPLDeg e := Finset.single_le_sum (f := fun j => e j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [Finsupp.zero_apply]
    omega
  rw [H,hP]

theorem gtPL_coeff_zero_of_coeff0 {ι : Type*} [Fintype ι]
    (P : MvPolynomial ι ℝ) : gtPLCoeff P 0 = P.coeff 0 := by
  have h : Finsupp.equivFunOnFinite.symm (0 : ι → ℕ) = 0 := by ext; simp
  rw [gtPLCoeff,h]

theorem gtPL_correction_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F G : MvPolynomial ι ℝ) (hF : F.coeff 0 = 1) (hG : G.coeff 0 = 1) (K : ℕ) :
    gtPLCoeff (gtPLCorrection F G K) 0 = 1 := by
  rw [gtPL_coeff_zero_of_coeff0]
  simp [gtPLCorrection, MvPolynomial.coeff_mul, hF,hG]

theorem gtPL_factorization_le {d p D : ℕ} (hp : Nat.Prime p) (hD : d ≤ D) :
    d.factorization p ≤ D := by
  exact ((Nat.le_mul_of_pos_left _ hp.pos).trans Nat.mul_factorization_le).trans hD

noncomputable def gtPLPrimeCorrected {ι : Type*} [Fintype ι] (D : ℕ)
    (F G : ℕ → MvPolynomial ι ℝ) (p : ℕ) : MvPolynomial ι ℝ :=
  gtPLCorrection (F p) (G p) (Fintype.card ι*D+1)

theorem gtPL_global_correction {ι : Type} [Fintype ι] [DecidableEq ι] (D : ℕ)
    (F G : ℕ → MvPolynomial ι ℝ) (hF : ∀ p ∈ gtDCPrimes D, (F p).coeff 0 = 1)
    (d : ι → ℕ) (hd : ∀ i, 0 < d i) (hD : ∀ i, d i ≤ D) :
    gtDCConv (gtDCPrimeKernel (gtDCPrimes D) (fun p => gtPLCoeff (F p)))
      (gtDCPrimeKernel (gtDCPrimes D) (fun p => gtPLCoeff (gtPLPrimeCorrected D F G p))) d =
      gtDCPrimeKernel (gtDCPrimes D) (fun p => gtPLCoeff (G p)) d := by
  rw [gtDC_prime_convolution_cutoff D d hd hD]
  apply Finset.prod_congr rfl
  intro p hp
  rw [gtDCPrimeBox, ← gtPL_coeff_mul_box]
  have hdeg : (∑ i, (d i).factorization p) < Fintype.card ι*D+1 := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun i _ =>
      gtPL_factorization_le (Finset.mem_filter.mp hp).2 (hD i)
    simpa [nsmul_eq_mul] using Nat.lt_succ_of_le h
  have H : gtPLVanish 1 (1-F p) := gtPL_vanish_of_constant _ (by simp [hF p hp])
  exact gtPL_correction_coeff _ _ _ H _ (by simpa [gtPLDeg] using hdeg)

theorem gtPL_rect_mass_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial ι ℝ) (Z : Finset (ι → ℕ)) (hZ : 0 ∉ Z) :
    ∑ e ∈ Z, |gtPLCoeff P e| ≤ gtPLMass (P-1) := by
  classical
  let E : (ι → ℕ) ↪ (ι →₀ ℕ) := Finsupp.equivFunOnFinite.symm.toEmbedding
  let S := Z.map E ∪ (P-1).support
  rw [gtPL_mass_eq_sum _ (show (P-1).support ⊆ S from Finset.subset_union_right)]
  calc
    _ = ∑ a ∈ Z.map E, |(P-1).coeff a| := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro e he
      have hh : E e ≠ 0 := by
        intro h
        have H : Finsupp.equivFunOnFinite.symm e = Finsupp.equivFunOnFinite.symm 0 := by
          have h0 : Finsupp.equivFunOnFinite.symm (0 : ι → ℕ) = 0 := by ext; simp
          exact h.trans h0.symm
        exact hZ ((Finsupp.equivFunOnFinite.symm.injective H) ▸ he)
      change Finsupp.equivFunOnFinite.symm e ≠ 0 at hh
      simp [gtPLCoeff,E,MvPolynomial.coeff_one,Ne.symm hh]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => abs_nonneg _

theorem gtPL_cutoff_box_mass {ι : Type} [Fintype ι] [DecidableEq ι]
    (D p : ℕ) (P : MvPolynomial ι ℝ) (h : gtPLCoeff P 0 = 1) :
    ∑ e ∈ gtDCCutoffPrimeBox (I := ι) D p, |gtPLCoeff P e| ≤ 1+gtPLMass (P-1) := by
  classical
  have h0 : (0:ι → ℕ) ∈ gtDCCutoffPrimeBox D p := by
    apply Fintype.mem_piFinset.mpr
    intro i
    exact Finset.mem_Icc.mpr ⟨by simp, Nat.zero_le _⟩
  rw [← Finset.sum_erase_add _ _ h0,h,abs_one]
  have H := gtPL_rect_mass_le P ((gtDCCutoffPrimeBox D p).erase 0) (Finset.notMem_erase _ _)
  linarith

noncomputable def gtPLPrimeValue {m : ℕ} (ω : gtPrimeMod → Finset (Fin m) → ℝ)
    (p : ℕ) (X : Finset (Fin m)) : ℝ :=
  if hp : p.Prime then ω ⟨p,hp⟩ X else 1

noncomputable def gtPLPrimeLocal {m : ℕ} (ω : gtPrimeMod → Finset (Fin m) → ℝ)
    (p : ℕ) : MvPolynomial (Fin m × Bool) ℝ :=
  gtPLLocal (gtPLPrimeValue ω p)

theorem gtPL_prime_coeff0 {m : ℕ} (ω : gtPrimeMod → Finset (Fin m) → ℝ)
    (h : ∀ p, ω p ∅ = 1) (p : ℕ) :
    (gtPLPrimeLocal ω p).coeff 0 = 1 := by
  rw [gtPLPrimeLocal,gtPL_local_zero_coeff,gtPLPrimeValue]
  split <;> simp_all

theorem gtPL_active_eq {m : ℕ} (d : Fin m × Bool → ℕ) (hs : ∀ j, Squarefree (d j))
    (p : gtPrimeMod) (b : Bool) :
    gtPLActive (fun j => (d j).factorization p.val) b = gtSC_Active (fun i => d (i,b)) p := by
  classical
  ext i
  simp only [gtPLActive,Finset.mem_filter,Finset.mem_univ,true_and,gtSC_mem_active,gtSC_mem_primeDigits,
    Nat.mem_primeFactors_of_ne_zero (hs (i,b)).ne_zero]
  refine ⟨fun h => ⟨p.property,(p.property.dvd_iff_one_le_factorization (hs (i,b)).ne_zero).2
    (by rw [h])⟩, fun h => Nat.factorization_eq_one_of_squarefree (hs (i,b)) p.property h.2⟩

theorem gtPL_actives_card {m : ℕ} (e : (Fin m × Bool) → ℕ)
    (he : ∀ j, e j ≤ 1) (b : Bool) :
    (gtPLActive e b).card = ∑ j, e (j,b) := by
  rw [gtPLActive,Finset.card_eq_sum_ones,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  have H := he (j,b)
  split <;> omega

theorem gtPL_cutoff_cover {d D : ℕ} (hd : d ≤ D) : d.primeFactors ⊆ gtDCPrimes D := by
  intro p hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hp).trans hd)),
    Nat.prime_of_mem_primeFactors hp⟩

theorem gtPL_actual_density {m t : ℕ} (D w : ℕ) (L : Fin m → Fin t → ℤ)
    (b : Fin m → ℤ) (d : Fin m × Bool → ℕ) (hs : ∀ j, Squarefree (d j)) (hD : ∀ j, d j ≤ D) :
    gtSBDensity (fun i => (d (i,true),d (i,false))) (gtW w) L b =
      ∏ p ∈ gtDCPrimes D,
        gtPLPrimeValue (fun p => gtOmega p (gtLocalForms p w L b)) p
          (gtPLActive (fun i => (d i).factorization p) true ∪ gtPLActive (fun i => (d i).factorization p) false) := by
  classical
  let u := fun i => (d (i,true),d (i,false))
  let q := gtSBPeriod u
  let P := gtDCPrimes D
  let ω := fun p => gtOmega p (gtLocalForms p w L b)
  let X (p : ℕ) := gtPLActive (fun i => (d i).factorization p) true ∪
    gtPLActive (fun i => (d i).factorization p) false
  have hq := gtSB_period_squarefree u (fun i => hs (i,true)) (fun i => hs (i,false))
  have hP : ∀ p ∈ P, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2
  have hU (i : Fin m × Bool) : d i ∣ ∏ p ∈ P, p := by
    rw [← Nat.prod_primeFactors_of_squarefree (hs i)]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (gtPL_cutoff_cover (hD i))
  have hqD : q ∣ ∏ p ∈ P, p := Finset.lcm_dvd
    (fun i _ => Nat.lcm_dvd (hU (i,true)) (hU (i,false)))
  have hQ : q.primeFactors ⊆ P := by
    have H := Nat.primeFactors_mono hqD (Finset.prod_pos (fun p hp => (hP p hp).pos)).ne'
    simpa only [Nat.primeFactors_prod hP] using H
  change gtSBDensity u (gtW w) L b = ∏ p ∈ P, gtPLPrimeValue ω p (X p)
  rw [gtSB_crt_density u _ L b hq, ← Finset.prod_subset hQ]
  · calc
      _ = ∏ p : q.primeFactors, gtPLPrimeValue ω p.val (X p.val) := by
        apply Finset.prod_congr rfl
        intro p _
        let p' : gtPrimeMod := ⟨p.val,Nat.prime_of_mem_primeFactors p.property⟩
        have H := gtSB_forms_local_density u w L b p'
          (fun i => (hs (i,true)).ne_zero) (fun i => (hs (i,false)).ne_zero)
        rw [show X p.val = gtSC_Active (fun i => (u i).1) p' ∪ gtSC_Active (fun i => (u i).2) p'
          from congrArg₂ (· ∪ ·) (gtPL_active_eq d hs p' true) (gtPL_active_eq d hs p' false),
          gtPLPrimeValue, dite_eq_left p'.property]
        exact H
      _ = _ := Finset.prod_coe_sort q.primeFactors (fun p => gtPLPrimeValue ω p (X p))
  · intro p hp hnot
    have hPr := hP p hp
    have hn (i : Fin m × Bool) : (d i).factorization p ≠ 1 := by
      intro h
      have H : p ∣ d i := (hPr.dvd_iff_one_le_factorization (hs i).ne_zero).2 (by rw [h])
      obtain ⟨i,s⟩ := i
      have hh : p ∣ gtSBRowMod u i := by
        cases s
        · exact H.trans (Nat.dvd_lcm_right _ _)
        · exact H.trans (Nat.dvd_lcm_left _ _)
      exact hnot (Nat.mem_primeFactors.mpr ⟨hPr,hh.trans (gtSB_row_dvd_period u _),hq.ne_zero⟩)
    have hX (b : Bool) : gtPLActive (fun i => (d i).factorization p) b = ∅ := by
      ext j
      simp only [gtPLActive,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
      exact hn (j,b)
    have hY : X p = ∅ := by simp [X,hX]
    rw [hY,gtPLPrimeValue,dite_eq_left hPr]
    let p' : gtPrimeMod := ⟨p,hPr⟩
    letI : NeZero p := ⟨hPr.ne_zero⟩
    exact gtSPC_omega_empty p' (gtLocalForms p' w L b)

theorem gtPL_prod_moebius {n D : ℕ} (hn : Squarefree n) (hD : n ≤ D) :
    (∏ p ∈ gtDCPrimes D, (-1:ℝ)^(n.factorization p)) = (ArithmeticFunction.moebius n:ℝ) := by
  rw [Finset.prod_pow_eq_pow_sum, ArithmeticFunction.moebius_apply_of_squarefree hn,
    Int.cast_pow, Int.cast_neg, Int.cast_one, ArithmeticFunction.cardFactors_eq_sum_factorization]
  congr 1
  symm
  apply Finsupp.sum_of_support_subset _ (gtPL_cutoff_cover hD)
  simp

theorem gtPL_actual_kernel {m t : ℕ} (D w : ℕ) (L : Fin m → Fin t → ℤ)
    (b : Fin m → ℤ) (d : Fin m × Bool → ℕ) (hd : ∀ j, 0 < d j) (hD : ∀ j, d j ≤ D) :
    gtDCPrimeKernel (gtDCPrimes D)
      (fun p => gtPLCoeff (gtPLPrimeLocal (fun p => gtOmega p (gtLocalForms p w L b)) p)) d =
      gtSBRawKernel (gtW w) L b d := by
  classical
  let P := gtDCPrimes D
  let ω := fun p => gtOmega p (gtLocalForms p w L b)
  let J (p : ℕ) := fun i => (d i).factorization p
  let X (p : ℕ) := gtPLActive (J p) true ∪ gtPLActive (J p) false
  by_cases hs : ∀ j, Squarefree (d j)
  · have hCoeff (p : ℕ) (hp : p ∈ P) :
        gtPLCoeff (gtPLPrimeLocal ω p) (J p) =
          (∏ i : Fin m, (-1:ℝ)^(d (i,true)).factorization p *
            (-1:ℝ)^(d (i,false)).factorization p) * gtPLPrimeValue ω p (X p) := by
      have H : ∀ i, J p i ≤ 1 := fun i => (hs i).natFactorization_le_one p
      rw [gtPLPrimeLocal,gtPL_local_coeff,ite_eq_left H,gtPL_actives_card _ H true, gtPL_actives_card _ H false,
        pow_add, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum]
    unfold gtDCPrimeKernel gtSBRawKernel
    change (∏ p ∈ P, gtPLCoeff (gtPLPrimeLocal ω p) (J p)) =
      (∏ i, gtSBPairMu (fun s => d (i,s))) * _
    rw [Finset.prod_congr rfl hCoeff,Finset.prod_mul_distrib, ← gtPL_actual_density D w L b d hs hD]
    congr 1
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro i _
    rw [Finset.prod_mul_distrib,gtPL_prod_moebius (hs _) (hD _),gtPL_prod_moebius (hs _) (hD _)]
    rfl
  · push Not at hs
    obtain ⟨j,hj⟩ := hs
    have H : ¬ ∀ p, (d j).factorization p ≤ 1 :=
      fun h => hj ((Nat.squarefree_iff_factorization_le_one (hd j).ne').2 h)
    push Not at H
    obtain ⟨p,hp⟩ := H
    have hf : (d j).factorization p ≠ 0 := (zero_lt_one.trans hp).ne'
    have hpS : p ∈ (d j).primeFactors := Finsupp.mem_support_iff.mpr hf
    have hpP : p ∈ P := gtPL_cutoff_cover (hD j) hpS
    have hz : gtPLCoeff (gtPLPrimeLocal ω p) (J p) = 0 := by
      rw [gtPLPrimeLocal,gtPL_local_coeff,ite_eq_right (fun h => (not_le_of_gt hp) (h j))]
    unfold gtDCPrimeKernel gtSBRawKernel
    rw [Finset.prod_eq_zero hpP hz]
    obtain ⟨i,s⟩ := j
    have hμ := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hj
    suffices (∏ i, gtSBPairMu (fun s => d (i,s))) = 0 by simp [this]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases s <;> simp [gtSBPairMu,hμ]

noncomputable def gtSRRow (p w a b : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius (p^a) : ℝ) * (ArithmeticFunction.moebius (p^b) : ℝ)) *
    gt97Density (gtW w) (p^(max a b))

theorem gtSR_prime_dvd_W {p : ℕ} (hp : Nat.Prime p) (w : ℕ) :
    p ∣ gtW w ↔ p ≤ w := by
  classical
  unfold gtW
  constructor
  · intro h
    obtain ⟨q,hq,hPQ⟩ := (hp.prime.dvd_finsetProd_iff (fun n : ℕ => n)).mp h
    obtain ⟨hq₁,hq₂⟩ := Finset.mem_filter.mp hq
    rw [(Nat.prime_dvd_prime_iff_eq hp hq₂).mp hPQ]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hq₁)
  · intro h
    exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h),hp⟩)

theorem gtSR_density_one (W : ℕ) : gt97Density W 1 = 1 := by
  simp [gt97Density]

theorem gtSR_density_prime (p : gtPrimeMod) (w : ℕ) :
    gt97Density (gtW w) p.val = if p.val ≤ w then 0 else (p.val : ℝ)⁻¹ := by
  have hc : (gtW w).Coprime p.val ↔ ¬ p.val ≤ w :=
    (Nat.coprime_comm.trans p.property.coprime_iff_not_dvd).trans (not_congr (gtSR_prime_dvd_W p.property w))
  by_cases hw : p.val ≤ w
  · simp [gt97Density, hc, hw]
  · simp [gt97Density, hc, hw, one_div]

theorem gtSR_reference_rows {m : ℕ} (p : gtPrimeMod) (w : ℕ) (A : Finset (Fin m)) :
    gtSPCReference p w A =
      ∏ i : Fin m, if i ∈ A then (if p.val ≤ w then (0 : ℝ) else (p.val : ℝ)⁻¹) else 1 := by
  classical
  let B : ℝ := if p.val ≤ w then 0 else (p.val : ℝ)⁻¹
  have hprod : (∏ i : Fin m, if i ∈ A then B else 1) = B ^ A.card := by
    rw [← Finset.prod_filter, Finset.prod_const]
    simp
  change gtSPCReference p w A = ∏ i : Fin m, if i ∈ A then B else 1
  rw [hprod]
  by_cases hw : p.val ≤ w
  · by_cases hA : A = ∅
    · simp [gtSPCReference, B, hw, hA]
    · have ha : A.card ≠ 0 := (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA)).ne'
      simp [gtSPCReference, B, hw, hA, zero_pow ha]
  · simp [gtSPCReference, B, hw]

theorem gtSR_active_card {m : ℕ} (e : Fin m × Bool → ℕ) (s : Bool) (he : ∀ i, e i ≤ 1) :
    (gtPLActive e s).card = ∑ i : Fin m, e (i,s) := by
  classical
  calc
    _ = ∑ _i ∈ gtPLActive e s, (1 : ℕ) := by simp
    _ = ∑ i : Fin m, if e (i,s) = 1 then 1 else 0 := by rw [gtPLActive, Finset.sum_filter]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have hh := he (i,s)
      split <;> omega

theorem gtSR_local_reference_eq {m : ℕ} (p : gtPrimeMod) (w : ℕ)
    (e : Fin m × Bool → ℕ) :
    gtPLCoeff (gtPLLocal (gtSPCReference p w)) e =
      ∏ i : Fin m, gtSRRow p.val w (e (i,true)) (e (i,false)) := by
  classical
  rw [gtPL_local_coeff]
  by_cases h : ∀ i, e i ≤ 1
  · rw [ite_eq_left h, gtSR_active_card e true h, gtSR_active_card e false h,
      ← Finset.sum_add_distrib, ← Finset.prod_pow_eq_pow_sum,
      gtSR_reference_rows, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have h₁ := h (i,true)
    have h₂ := h (i,false)
    have hpow (a : ℕ) (ha : a ≤ 1) :
        (ArithmeticFunction.moebius (p.val^a) : ℝ) = (-1 : ℝ)^a := by
      have hh : a = 0 ∨ a = 1 := by omega
      rcases hh with rfl | rfl
      · simp
      · simp [ArithmeticFunction.moebius_apply_prime p.property]
    rw [gtSRRow,hpow _ h₁,hpow _ h₂, ← pow_add]
    congr 1
    by_cases hA : i ∈ gtPLActive e true ∪ gtPLActive e false
    · have ha : e (i,true) = 1 ∨ e (i,false) = 1 := by simpa [gtPLActive] using hA
      have hmax : max (e (i,true)) (e (i,false)) = 1 := by omega
      rw [ite_eq_left hA, hmax, pow_one, gtSR_density_prime p w]
    · have ha : ¬ (e (i,true) = 1 ∨ e (i,false) = 1) := by simpa [gtPLActive] using hA
      have hmax : max (e (i,true)) (e (i,false)) = 0 := by omega
      rw [ite_eq_right hA, hmax, pow_zero, gtSR_density_one]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨⟨i,s⟩,hi⟩ := h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have hzero : ArithmeticFunction.moebius (p.val ^ e (i,s)) = 0 := by
      rw [ArithmeticFunction.moebius_apply_prime_pow p.property (by omega), ite_eq_right (by omega)]
    cases s <;> simp [gtSRRow, hzero]

theorem gtSR_factor_support_subset {p n : ℕ} {P : Finset ℕ}
    (hP : n.primeFactors ⊆ P) (hp : p ∉ P) : n.factorization p = 0 :=
  Finsupp.notMem_support_iff.mp (fun h => hp (hP h))

theorem gtSR_moebius_prod (P : Finset ℕ) {n : ℕ} (hn : n ≠ 0)
    (hcover : n.primeFactors ⊆ P) :
    (∏ p ∈ P, (ArithmeticFunction.moebius (p ^ n.factorization p) : ℝ)) =
      (ArithmeticFunction.moebius n : ℝ) := by
  classical
  have hmob := ArithmeticFunction.IsMultiplicative.multiplicative_factorization ArithmeticFunction.moebius
    ArithmeticFunction.isMultiplicative_moebius hn
  rw [Nat.prod_factorization_eq_prod_primeFactors] at hmob
  have hs : (ArithmeticFunction.moebius n : ℝ) =
      ∏ p ∈ n.primeFactors, (ArithmeticFunction.moebius (p ^ n.factorization p) : ℝ) := by
    exact_mod_cast hmob
  rw [hs]
  symm
  apply Finset.prod_subset hcover
  intro p _ hp
  have hzero : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
  simp [hzero]

theorem gtSR_density_mul (W a b : ℕ) :
    gt97Density W (a*b) = gt97Density W a * gt97Density W b := by
  by_cases ha : W.Coprime a
  · by_cases hb : W.Coprime b
    · have hab : W.Coprime (a*b) := Nat.coprime_mul_iff_right.mpr ⟨ha,hb⟩
      simp only [gt97Density, ite_eq_left hab, ite_eq_left ha, ite_eq_left hb, Nat.cast_mul]
      rw [div_mul_div_comm, one_mul]
    · have hab : ¬ W.Coprime (a*b) := fun h => hb (Nat.coprime_mul_iff_right.mp h).2
      simp only [gt97Density, ite_eq_right hab, ite_eq_right hb, mul_zero]
  · have hab : ¬ W.Coprime (a*b) := fun h => ha (Nat.coprime_mul_iff_right.mp h).1
    simp only [gt97Density, ite_eq_right hab, ite_eq_right ha, zero_mul]

theorem gtSR_density_finset {I : Type} (W : ℕ) (S : Finset I) (f : I → ℕ) :
    gt97Density W (∏ i ∈ S, f i) = ∏ i ∈ S, gt97Density W (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [gtSR_density_one]
  | @insert i s hi ih => simp [Finset.prod_insert hi, gtSR_density_mul, ih]

theorem gtSR_density_prod (W : ℕ) (P : Finset ℕ) {n : ℕ} (hn : n ≠ 0)
    (hcover : n.primeFactors ⊆ P) :
    (∏ p ∈ P, gt97Density W (p ^ n.factorization p)) = gt97Density W n := by
  classical
  have he : (∏ p ∈ P, p ^ n.factorization p) = n := by
    calc
      _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
        symm
        apply Finset.prod_subset hcover
        intro p _ hp
        have hzero : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
        simp [hzero]
      _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm
  rw [← gtSR_density_finset, he]

theorem gtSR_row_global (w : ℕ) (P : Finset ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hA : a.primeFactors ⊆ P) (hB : b.primeFactors ⊆ P) :
    (∏ p ∈ P, gtSRRow p w (a.factorization p) (b.factorization p)) =
      ((ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius b : ℝ)) *
        gt97Density (gtW w) (a.lcm b) := by
  have hE (p : ℕ) : (a.lcm b).factorization p = max (a.factorization p) (b.factorization p) := by
    rw [Nat.factorization_lcm ha hb]
    rfl
  have hAB : (a.lcm b).primeFactors ⊆ P := by
    intro p hp
    by_contra hh
    have hz : (a.lcm b).factorization p ≠ 0 := Finsupp.mem_support_iff.mp
      (by simpa only [Nat.support_factorization] using hp)
    rw [hE, gtSR_factor_support_subset hA hh, gtSR_factor_support_subset hB hh] at hz
    exact hz rfl
  simp only [gtSRRow, Finset.prod_mul_distrib, gtSR_moebius_prod P ha hA,
    gtSR_moebius_prod P hb hB, ← hE, gtSR_density_prod (gtW w) P (Nat.lcm_ne_zero ha hb) hAB]

noncomputable def gtSRLocalCoeff {m : ℕ} (p w : ℕ) (e : Fin m × Bool → ℕ) : ℝ := by
  classical
  exact if hp : Nat.Prime p then gtPLCoeff (gtPLLocal (gtSPCReference ⟨p,hp⟩ w)) e else 0

theorem gtSR_global_reference {m : ℕ} (w D : ℕ) (d : Fin m × Bool → ℕ)
    (hd : ∀ i, 0 < d i) (hD : ∀ i, d i ≤ D) :
    (∏ p ∈ gtDCPrimes D, gtSRLocalCoeff p w (fun i => (d i).factorization p)) =
      gtSBIndependentKernel (gtW w) d := by
  classical
  let P := gtDCPrimes D
  have hcover (i : Fin m × Bool) : (d i).primeFactors ⊆ P := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_of_mem_primeFactors hp).trans (hD i))), Nat.prime_of_mem_primeFactors hp⟩
  calc
    _ = ∏ p ∈ P, ∏ i : Fin m, gtSRRow p w ((d (i,true)).factorization p)
        ((d (i,false)).factorization p) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hh : Nat.Prime p := (Finset.mem_filter.mp hp).2
      unfold gtSRLocalCoeff
      rw [dite_eq_left hh]
      exact gtSR_local_reference_eq ⟨p,hh⟩ w _
    _ = ∏ i : Fin m, ∏ p ∈ P, gtSRRow p w ((d (i,true)).factorization p)
        ((d (i,false)).factorization p) := Finset.prod_comm
    _ = _ := by
      unfold gtSBIndependentKernel gtSBPairKernel gtSBPairMu
      exact Finset.prod_congr rfl (fun i _ => gtSR_row_global w P (hd (i,true)).ne'
        (hd (i,false)).ne' (hcover (i,true)) (hcover (i,false)))

theorem gtSR_global_reference_poly {m : ℕ} (w D : ℕ) (d : Fin m × Bool → ℕ)
    (hd : ∀ i, 0 < d i) (hD : ∀ i, d i ≤ D) :
    (∏ p ∈ gtDCPrimes D,
      gtPLCoeff (gtPLPrimeLocal (fun q => gtSPCReference q w) p) (fun i => (d i).factorization p)) =
        gtSBIndependentKernel (gtW w) d := by
  rw [← gtSR_global_reference w D d hd hD]
  apply Finset.prod_congr rfl
  intro p hp
  have hP : Nat.Prime p := (Finset.mem_filter.mp hp).2
  have he : gtPLPrimeValue (fun q => (gtSPCReference q w : Finset (Fin m) → ℝ)) p =
      gtSPCReference ⟨p,hP⟩ w := by
    funext X
    simp only [gtPLPrimeValue, dite_eq_left hP]
  rw [gtPLPrimeLocal, he, gtSRLocalCoeff, dite_eq_left hP]

noncomputable def gtPLPrimeBudget {m : ℕ} (w : ℕ)
    (ω : gtPrimeMod → Finset (Fin m) → ℝ) (p : ℕ) : ℝ :=
  if hp : p.Prime then 2*gtSPCMass ⟨p,hp⟩ w (ω ⟨p,hp⟩) else 0

theorem gtPL_prime_budget_nonneg {m : ℕ} (w : ℕ)
    (ω : gtPrimeMod → Finset (Fin m) → ℝ) (p : ℕ) : 0 ≤ gtPLPrimeBudget w ω p := by
  unfold gtPLPrimeBudget
  split
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _)
  · exact le_rfl

theorem gtPL_budget_at_prime {m : ℕ} (w : ℕ)
    (ω : gtPrimeMod → Finset (Fin m) → ℝ) (p : gtPrimeMod) :
    gtPLPrimeBudget w ω p.val = 2*gtSPCMass p w (ω p) := by
  rw [gtPLPrimeBudget,dite_eq_left p.property]

theorem gtPL_prime_local_at {m : ℕ} (ω : gtPrimeMod → Finset (Fin m) → ℝ) (p : gtPrimeMod) :
    gtPLPrimeLocal ω p.val = gtPLLocal (ω p) := by
  apply congrArg gtPLLocal
  funext X
  exact dif_pos p.property

theorem gtPL_prime_correction_mass_core {m : ℕ} (w K : ℕ)
    (ω : Finset (Fin m) → ℝ) (hW : 2*((2:ℝ)^m)^2 ≤ (w:ℝ)) (p : gtPrimeMod) :
    gtPLMass (gtPLCorrection (gtPLLocal (gtSPCReference p w)) (gtPLLocal ω) K - 1) ≤
      2*gtSPCMass p w ω := by
  let F := gtPLLocal (gtSPCReference p w : Finset (Fin m) → ℝ)
  let G := gtPLLocal ω
  have hSmall : gtPLMass (1-F) ≤ 1/2 := by
    by_cases hh : p.val ≤ w
    · have hF : F = 1 := by
        have He : (gtSPCReference p w : Finset (Fin m) → ℝ) = fun X => if X = ∅ then 1 else 0 := by
          funext X
          unfold gtSPCReference
          exact ite_eq_left hh
        dsimp only [F]
        rw [He,gtPL_local_unit]
      rw [hF,sub_self,gtPL_mass_zero]
      norm_num
    · have hp0 : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
      have H := gtPL_local_reference_close (m := m) p w
      apply H.trans
      rw [div_le_iff₀ hp0]
      have hP : (w:ℝ) ≤ p.val := by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge hh))
      linarith only [hW,hP]
  exact (gtPL_correction_mass F G K hSmall).trans (mul_le_mul_of_nonneg_left
    (gtPL_local_mass_diff ω (gtSPCReference p w)) (by norm_num))

theorem gtPL_prime_correction_mass {m : ℕ} (D w : ℕ)
    (ω : gtPrimeMod → Finset (Fin m) → ℝ) (hW : 2*((2:ℝ)^m)^2 ≤ (w:ℝ)) (p : ℕ) (hp : p.Prime) :
    gtPLMass (gtPLPrimeCorrected D (gtPLPrimeLocal (fun p => gtSPCReference p w)) (gtPLPrimeLocal ω) p - 1) ≤
      gtPLPrimeBudget w ω p := by
  let q : gtPrimeMod := ⟨p,hp⟩
  change gtPLMass (gtPLPrimeCorrected D (gtPLPrimeLocal (fun p => gtSPCReference p w))
    (gtPLPrimeLocal ω) q.val - 1) ≤ gtPLPrimeBudget w ω q.val
  rw [gtPLPrimeCorrected, gtPL_prime_local_at, gtPL_prime_local_at, gtPL_budget_at_prime]
  exact gtPL_prime_correction_mass_core w _ (ω q) hW q

theorem gtPL_moment_error {m t : ℕ} (R : ℝ) (D w : ℕ) (hR : 1 ≤ R) (hD : R ≤ D)
    (hW : 2*((2:ℝ)^m)^2 ≤ (w:ℝ)) (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ)
    (hRef : ∀ d : Fin m × Bool → ℕ, (∀ i, 0 < d i) → (∀ i, d i ≤ D) →
      gtDCPrimeKernel (gtDCPrimes D)
        (fun p => gtPLCoeff (gtPLPrimeLocal (fun p => gtSPCReference p w) p)) d =
        gtSBIndependentKernel (gtW w) d)
    (C : ℝ) (hC : 0 ≤ C)
    (hBilin : ∀ U V : ℝ, 0 ≤ U → U ≤ R → 0 ≤ V → V ≤ R → |gt97Bilinear (gtW w) U V| ≤ C) :
    |gtSBMoment R (gtW w : ℤ) L b - (gt97Quadratic (gtW w) R)^m| ≤
      ((∏ p ∈ gtDCPrimes D, (1+gtPLPrimeBudget w (fun p => gtOmega p (gtLocalForms p w L b)) p))-1) * C^m := by
  classical
  let ω := fun p => gtOmega p (gtLocalForms p w L b)
  let F := gtPLPrimeLocal (fun p => (gtSPCReference p w : Finset (Fin m) → ℝ))
  let G := gtPLPrimeLocal ω
  let H := gtPLPrimeCorrected D F G
  let P := gtDCPrimes D
  let f := gtDCPrimeKernel P (fun p => gtPLCoeff (F p))
  let h := gtDCPrimeKernel P (fun p => gtPLCoeff (H p))
  let e := gtPLPrimeBudget w ω
  have hF (p : ℕ) : (F p).coeff 0 = 1 := gtPL_prime_coeff0 _ (fun p => gtSPC_reference_empty p w m) p
  have hG (p : ℕ) : (G p).coeff 0 = 1 := gtPL_prime_coeff0 _ (fun p => gtSPC_omega_empty _ _) p
  have hH (p : ℕ) : gtPLCoeff (H p) 0 = 1 := gtPL_correction_zero _ _ (hF p) (hG p) _
  have h₁ : h (fun _ => 1) = 1 := by
    unfold h gtDCPrimeKernel
    simp only [Nat.factorization_one,Finsupp.zero_apply]
    exact Finset.prod_eq_one fun p _ => hH p
  have hL1 := gtDC_correction_L1_cutoff D (fun _ : Fin m × Bool => R)
    (fun _ => zero_le_one.trans hR) (fun _ => hD) (fun p => gtPLCoeff (H p)) e
    (fun p _ => hH p) (fun p hp => (gtPL_cutoff_box_mass D p _ (hH p)).trans
      (add_le_add_right (gtPL_prime_correction_mass D w ω hW p (Finset.mem_filter.mp hp).2) 1))
  refine gtSB_moment_bilinear_error R hR (gtW w) L b h ?_ h₁ _ C hC hL1 hBilin
  intro d hd
  have Hd := (gtDC_memBox (fun _ : Fin m × Bool => R) (fun _ => zero_le_one.trans hR) d).1 hd
  have bD (i : Fin m × Bool) : d i ≤ D := by exact_mod_cast (Hd i).2.trans hD
  calc
    _ = gtDCConv f h d := by
      unfold gtDCConv
      apply Finset.sum_congr rfl
      intro a ha
      congr 1
      symm
      apply hRef
      · intro i
        have hh := (Nat.mem_divisors.mp (Fintype.mem_piFinset.mp ha i)).1
        exact Nat.div_pos (Nat.le_of_dvd (Hd i).1 hh) (Nat.pos_of_dvd_of_pos hh (Hd i).1)
      · exact fun i => (Nat.div_le_self _ _).trans (bD i)
    _ = gtDCPrimeKernel P (fun p => gtPLCoeff (G p)) d :=
      gtPL_global_correction D F G (fun p _ => hF p) d (fun i => (Hd i).1) bD
    _ = _ := gtPL_actual_kernel D w L b d (fun i => (Hd i).1) bD

def gtPLReferenceIdentity : Prop :=
  ∀ (m D w : ℕ) (d : Fin m × Bool → ℕ), (∀ i, 0 < d i) → (∀ i, d i ≤ D) →
    gtDCPrimeKernel (gtDCPrimes D)
      (fun p => gtPLCoeff (gtPLPrimeLocal (fun p => gtSPCReference p w) p)) d =
      gtSBIndependentKernel (gtW w) d

theorem gtPL_bilinear_eventual (hQ : gt97FixedQuadraticAsymptotic) (k : ℕ) (hk : 3 ≤ k)
    (w : ℕ) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ N in gtPrimeLimit, ∀ U V : ℝ, 0 ≤ U → U ≤ gtR k N.val → 0 ≤ V → V ≤ gtR k N.val →
      |gt97Bilinear (gtW w) U V| ≤ (1+η)*gtMainTerm k N.val w := by
  filter_upwards [(gtSB_R_tendsto k hk).eventually (gt97Bilinear_fixed_uniform hQ w η hη)]
    with N hN U V hU hUr hV hVr
  have H := hN U V hU hUr hV hVr
  convert H using 1
  unfold gtMainTerm
  ring

set_option maxHeartbeats 800000 in
theorem gtPL_LF_asymptotic (hQ : gt97FixedQuadraticAsymptotic) (hRef : gtPLReferenceIdentity)
    (h22 : claim_22) : gtSFAFixedLF := by
  intro k m t hk hm ht ε hε
  let B := 2*((2:ℝ)^m)^2
  let δ := ε/(2*(2:ℝ)^m)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨w₀,hw₀⟩ := gtSPP_good_correction B (by dsimp [B]; positivity) δ hδ
  obtain ⟨w₁,hw₁⟩ := exists_nat_ge B
  refine ⟨max w₀ w₁,?_⟩
  intro w hw
  have hW : B ≤ (w:ℝ) := hw₁.trans (by exact_mod_cast (le_max_right _ _).trans hw)
  have hR := gtSB_R_tendsto k hk
  have hh := ((hQ w).comp hR).pow m
  rw [one_pow] at hh
  have he := Metric.tendsto_nhds.1 hh (ε/2) (by positivity)
  filter_upwards [he,tendsto_atTop.1 hR 1,gtSB_main_ge_one k hk,
    gtPL_bilinear_eventual hQ k hk w 1 zero_lt_one] with N hE hR1 hM hBi L b hL hNZ hNP
  let R := gtR k N.val
  let T := gtMainTerm k N.val w
  let Q := gt97Quadratic (gtW w) R
  let D := ⌈R⌉₊
  let ω := fun p => gtOmega p (gtLocalForms p w L b)
  let E := gtPLPrimeBudget w ω
  let S := gtDCPrimes D
  have hT : 1 ≤ T := hM w
  have hTm : 0 < T^m := pow_pos (zero_lt_one.trans_le hT) _
  have hP := hw₀ w ((le_max_left _ _).trans hw) S E
    (fun p _ => gtPL_prime_budget_nonneg w ω p) ?_ ?_
  swap
  · intro p hp hpw
    let p' : gtPrimeMod := ⟨p,(Finset.mem_filter.mp hp).2⟩
    have H := (gtSPC_forms h22 m t w hm ht L b hL hNZ hNP p').1 hpw
    change gtPLPrimeBudget w ω p'.val = 0
    rw [gtPL_budget_at_prime,show gtSPCMass p' w (ω p') = 0 from H,mul_zero]
  swap
  · intro p hp hwp
    let p' : gtPrimeMod := ⟨p,(Finset.mem_filter.mp hp).2⟩
    have H := (gtSPC_forms h22 m t w hm ht L b hL hNZ hNP p').2 hwp
    have H' := mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ) ≤ 2)
    change gtPLPrimeBudget w ω p'.val ≤ B/(p:ℝ)^2
    rw [gtPL_budget_at_prime]
    simpa [B,mul_div_assoc] using H'
  have hR_D : R ≤ (D:ℝ) := Nat.le_ceil R
  have hErr := gtPL_moment_error R D w hR1 hR_D hW L b (hRef m D w) (2*T)
    (mul_nonneg (by norm_num) (zero_le_one.trans hT)) (by norm_num at hBi; exact hBi)
  have hErr' : |gtSBMoment R (gtW w) L b-Q^m|/T^m ≤ ε/2 := by
    apply (div_le_iff₀ hTm).2
    have H : (∏ p ∈ S, (1+E p))-1 ≤ δ := by linarith only [hP]
    apply hErr.trans
    calc
      _ ≤ δ*(2*T)^m := mul_le_mul_of_nonneg_right H (by positivity)
      _ = (ε/2)*T^m := by
        rw [mul_pow]
        dsimp [δ]
        field_simp
  have hNear : |Q^m/T^m-1| < ε/2 := by
    rw [← div_pow]
    change dist ((Q/T)^m) 1 < ε/2 at hE
    exact (Real.dist_eq _ _) ▸ hE
  change |gtSBMoment R (gtW w) L b/T^m-1| < ε
  rw [show gtSBMoment R (gtW w) L b/T^m-1 =
    (gtSBMoment R (gtW w) L b-Q^m)/T^m+(Q^m/T^m-1) by ring]
  apply (abs_add_le _ _).trans_lt
  rw [abs_div, abs_of_pos hTm]
  linarith only [hErr',hNear]

set_option maxHeartbeats 800000 in
theorem gtPL_Corr_asymptotic (hQ : gt97FixedQuadraticAsymptotic) (hRef : gtPLReferenceIdentity)
    (h23 : claim_23) : gtSFAFixedCorr := by
  intro k m hk hm
  let B := 2*((2:ℝ)^m)^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B,hB,?_⟩
  intro ε hε
  let δ := min (ε/4) (1/2:ℝ)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδU : δ ≤ 1/2 := min_le_right _ _
  have hδε : 4*δ ≤ ε := by have H : δ ≤ ε/4 := min_le_left _ _; linarith
  let η := δ/(2:ℝ)^m
  have hη : 0 < η := by dsimp [η]; positivity
  have hηU : η ≤ 1 := (div_le_one (by positivity)).2
    (hδU.trans ((by norm_num : (1/2:ℝ) ≤ 1).trans (one_le_pow₀ one_le_two)))
  have hpow : (1+η)^m ≤ 1+δ := by
    have H := gtSB_prod_near_one (Finset.univ : Finset (Fin m)) (fun _ => 1+η)
      η hηU (fun _ _ => by simpa [abs_of_pos hη] using (le_rfl : η ≤ η))
    simp only [Finset.prod_const, Finset.card_univ,Fintype.card_fin] at H
    have H' := (le_abs_self _).trans H
    have HT : ((2:ℝ)^m-1)*η ≤ δ := by
      exact (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hη.le).trans_eq (by
        dsimp [η]; field_simp)
    linarith only [H',HT]
  have hε' : (1+δ)*(1+η)^m ≤ 1+ε := by
    calc
      _ ≤ (1+δ)*(1+δ) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ _ := by
        nlinarith only [hδε,hδ.le,mul_le_mul_of_nonneg_right hδU hδ.le]
  obtain ⟨w₀,hw₀⟩ := gtSPP_mixed_correction B hB δ hδ
  obtain ⟨w₁,hw₁⟩ := exists_nat_ge B
  refine ⟨max w₀ w₁,?_⟩
  intro w hw
  have hW : B ≤ (w:ℝ) := hw₁.trans (by exact_mod_cast (le_max_right _ _).trans hw)
  filter_upwards [tendsto_atTop.1 (gtSB_R_tendsto k hk) 1,gtSB_main_ge_one k hk,
    gtPL_bilinear_eventual hQ k hk w η hη] with N hR1 hM hBi h hh hhN
  let R := gtR k N.val
  let T := gtMainTerm k N.val w
  let Q := gt97Quadratic (gtW w) R
  let D := ⌈R⌉₊
  let L : Fin m → Fin 1 → ℤ := fun _ _ => 1
  let ω := fun p => gtOmega p (gtLocalForms p w L h)
  have hω (p : gtPrimeMod) : ω p = gtOmega p (gtLocalShifts p w h) :=
    funext (gtSB_shift_omega_eq p w h)
  let E := gtPLPrimeBudget w ω
  let S := gtDCPrimes D
  let C := (1+η)*T
  have hT : 0 < T := zero_lt_one.trans_le (hM w)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let Δ := gtDelta h
  let P := ∏ p ∈ S, (1+E p)
  let A := ∏ p ∈ Δ.primeFactors, (1+B*(p:ℝ)^(-(1/2:ℝ)))
  have hA : 0 ≤ A := Finset.prod_nonneg fun _ _ => by positivity
  have hP : P ≤ (1+δ)*A := by
    apply hw₀ w ((le_max_left _ _).trans hw) Δ (gtSPP_delta_ne_zero h hh) S E
    · exact fun p hp => (Finset.mem_filter.mp hp).2
    · exact fun p _ => gtPL_prime_budget_nonneg w ω p
    · intro p hp hpw
      let p' : gtPrimeMod := ⟨p,(Finset.mem_filter.mp hp).2⟩
      have H := (gtSPC_shifts h23 m w N hm h hh hhN p').1 hpw
      change gtPLPrimeBudget w ω p'.val = 0
      rw [gtPL_budget_at_prime,hω p',H,mul_zero]
    · intro p hp hwp hΔ
      let p' : gtPrimeMod := ⟨p,(Finset.mem_filter.mp hp).2⟩
      have H := (gtSPC_shifts h23 m w N hm h hh hhN p').2.1 hwp hΔ
      have hh := mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ) ≤ 2)
      change gtPLPrimeBudget w ω p'.val ≤ B/(p:ℝ)^2
      rw [gtPL_budget_at_prime,hω p']
      simpa [B,mul_div_assoc] using hh
    · intro p hp hwp hΔ
      let p' : gtPrimeMod := ⟨p,(Finset.mem_filter.mp hp).2⟩
      have H := (gtSPC_shifts h23 m w N hm h hh hhN p').2.2 hwp
      have hh := mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ) ≤ 2)
      change gtPLPrimeBudget w ω p'.val ≤ B/(p:ℝ)
      rw [gtPL_budget_at_prime,hω p']
      simpa [B,mul_div_assoc] using hh
  have hR_D : R ≤ (D:ℝ) := Nat.le_ceil R
  have hErr : |gtSBMoment R (gtW w) L h-Q^m| ≤ (P-1)*C^m :=
    gtPL_moment_error R D w hR1 hR_D hW L h (hRef m D w) C hC hBi
  have hQabs : |Q| ≤ C := by
    simpa only [gt97Bilinear_diag] using
      hBi R R (zero_le_one.trans hR1) le_rfl (zero_le_one.trans hR1) le_rfl
  have hQ' : Q^m ≤ C^m :=
    (le_abs_self _).trans (by simpa only [abs_pow] using pow_le_pow_left₀ (abs_nonneg _) hQabs m)
  change gtSBMoment R (gtW w) L h ≤ (1+ε)*T^m*A
  calc
    _ ≤ Q^m+(P-1)*C^m := by
      have H := (le_abs_self _).trans hErr
      linarith only [H]
    _ ≤ C^m+(P-1)*C^m := add_le_add_left hQ' _
    _ = P*C^m := by ring
    _ ≤ ((1+δ)*A)*C^m := mul_le_mul_of_nonneg_right hP (by positivity)
    _ = ((1+δ)*(1+η)^m)*T^m*A := by dsimp [C]; rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε' (by positivity)) hA

theorem gtPL_reference_identity : gtPLReferenceIdentity := by
  intro m D w d hd hD
  exact gtSR_global_reference_poly w D d hd hD

theorem gtPL_verified_quadratic : gt97FixedQuadraticAsymptotic :=
  gt97_fixed_quadratic_of_mobius gt97_mass_limit gt97_uniform_global gt97_uniform_close

theorem gtPL_exact_16 : Audit.A2540.claim_16 :=
  gtSB_lf_of_arithmetic (gtSFA_lf_of_fixed (gtPL_LF_asymptotic
    gtPL_verified_quadratic gtPL_reference_identity Audit.A2540.prove_claim_22))

theorem gtPL_exact_17 : Audit.A2540.claim_17 :=
  gtSB_corr_of_arithmetic (gtSFA_corr_of_fixed (gtPL_Corr_asymptotic
    gtPL_verified_quadratic gtPL_reference_identity Audit.A2540.prove_claim_23))

theorem gtSieveMean_of_LF {ν : gtWeights} {M T L : ℕ} (hM : 1 ≤ M) (hT : 1 ≤ T) (hL : 1 ≤ L)
    (hLF : gtLF ν M T L) : Tendsto (fun N => gtAvg (gtMod N) (ν N)) gtPrimeLimit (nhds 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let E (N : gtPrimeMod) : (Fin 1 → gtMod N) ≃ gtMod N :=
    { toFun := fun x => x 0
      invFun := fun x _ => x
      left_inv := fun x => funext fun i => congrArg x (Subsingleton.elim 0 i)
      right_inv := fun _ => rfl }
  have hf := hLF 1 1 hM hT (fun _ _ => 1)
    (fun _ _ => by simpa using And.intro hL hL)
    (fun _ => ⟨0, one_ne_zero⟩)
    (fun i i' hi => False.elim (hi (Subsingleton.elim i i'))) ε hε
  filter_upwards [hf] with N hN
  have H := hN.2 (fun _ => 0)
  have HE : (gtAvg (Fin 1 → gtMod N) fun x => ∏ i : Fin 1,
      ν N ((∑ j : Fin 1, ((((1 : ℚ).num : ℤ) : gtMod N) / ((1 : ℚ).den : gtMod N)) * x j) + 0)) =
      gtAvg (gtMod N) (ν N) := by
    rw [← gtAvg_equiv (E N) (ν N)]
    congr 1
    funext x
    simp [E]
  rw [HE] at H
  simpa only [Real.dist_eq] using H

theorem gtMain_progressions_infinite (A : Set ℕ) (k : ℕ) (hk : 0 < k)
    (h : ∀ B : ℕ, ∃ a d : ℕ, B < a ∧ 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A) :
    (gtProgressions A k).Infinite := by
  classical
  intro hf
  have hfinite : (⋃ S ∈ gtProgressions A k, S).Finite := by
    apply hf.biUnion
    intro S hS
    obtain ⟨a, d, _, rfl, _⟩ := hS
    exact Set.finite_range _
  obtain ⟨B, hB⟩ := hfinite.bddAbove
  obtain ⟨a, d, ha, hd, hA⟩ := h B
  have ha' : a ∈ ⋃ S ∈ gtProgressions A k, S := by
    apply Set.mem_iUnion₂.mpr
    refine ⟨Set.range (fun i : Fin k => a + i.val * d), ⟨a,d,hd,rfl,?_⟩, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact hA i
    · exact ⟨⟨0,hk⟩, by simp⟩
  exact (not_lt_of_ge (hB ha')) ha

theorem gtMain_epsilon_pos (k : ℕ) : 0 < gtEpsilon k := by
  unfold gtEpsilon
  positivity

theorem gtMain_two_epsilon (k : ℕ) (hk : 3 ≤ k) : 2 * gtEpsilon k < 1 := by
  have hp : (8 : ℝ) ≤ (2 : ℝ)^k := by
    calc
      (8 : ℝ) = 2^3 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hk
  have hf : (1 : ℝ) ≤ ((k+4).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (k+4)
  have hden : (8 : ℝ) ≤ (2 : ℝ)^k * ((k+4).factorial : ℝ) := by
    calc
      8 ≤ (2 : ℝ)^k := hp
      _ = (2 : ℝ)^k * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hf (by positivity)
  rw [gtEpsilon, mul_one_div]
  exact (div_lt_one (by positivity)).2 (by linarith)

theorem gtMain_unwrap (N : gtPrimeMod) {k : ℕ} (hk : 3 ≤ k)
    (x r : gtMod N) (hr : r ≠ 0)
    (hbox : ∀ i : Fin k, gtInBox k N.val ((x+(i.val : gtMod N)*r).val : ℤ)) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, ∃ j : Fin k,
      a + i.val*d = (x+(j.val : gtMod N)*r).val := by
  let u : ℕ → ℤ := fun i => (x+(i : gtMod N)*r).val
  have huc (i : ℕ) : (u i : gtMod N) = x + (i : gtMod N)*r := by
    simp [u]
  have hub (i : ℕ) (hi : i < k) :
      gtEpsilon k * N.val ≤ (u i : ℝ) ∧ (u i : ℝ) ≤ 2*gtEpsilon k*N.val := hbox ⟨i,hi⟩
  have hN : (0 : ℝ) < N.val := by exact_mod_cast N.property.pos
  have hsmall : 2*gtEpsilon k * N.val < N.val := by
    simpa using mul_lt_mul_of_pos_right (gtMain_two_epsilon k hk) hN
  have hrec (i : ℕ) (hi : i+2 < k) :
      u (i+2) - 2*u (i+1) + u i = 0 := by
    by_contra hnz
    have h0 := hub i (by omega)
    have h1 := hub (i+1) (by omega)
    have h2 := hub (i+2) hi
    have hsz : |((u (i+2) - 2*u (i+1) + u i : ℤ) : ℝ)| < N.val := by
      push_cast
      rw [abs_lt]
      exact ⟨by linarith [h0.1,h1.2,h2.1], by linarith [h0.2,h1.1,h2.2]⟩
    apply gtSmall_int_cast_ne_zero N _ hnz hsz
    push_cast
    simp only [huc, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  let t : ℤ := u 1 - u 0
  have ht : t ≠ 0 := by
    intro ht0
    have hu : u 1 = u 0 := by dsimp [t] at ht0; omega
    have h := congrArg (fun v : ℤ => (v : gtMod N)) hu
    apply hr
    simpa [huc] using h
  have hlin (i : ℕ) (hi : i+1 < k) :
      u i = u 0+(i : ℤ)*t ∧ u (i+1) = u 0+((i+1 : ℕ) : ℤ)*t := by
    induction i with
    | zero =>
      constructor
      · simp
      · simp [t]
    | succ i ih =>
      have hp := ih (by omega)
      have hq := hrec i (by omega)
      refine ⟨hp.2,?_⟩
      push_cast at hp ⊢
      linarith [hp.1,hp.2]
  have hu (i : ℕ) (hi : i < k) : u i = u 0+(i : ℤ)*t := by
    cases i with
    | zero => simp
    | succ i => exact (hlin i (by omega)).2
  have hun (i : ℕ) : 0 ≤ u i := by dsimp [u]; positivity
  rcases lt_or_gt_of_ne ht with htneg | htpos
  · let a := (u (k-1)).toNat
    let d := (-t).toNat
    have ha : (a : ℤ) = u (k-1) := Int.toNat_of_nonneg (hun _)
    have hd : (d : ℤ) = -t := Int.toNat_of_nonneg (by omega)
    refine ⟨a,d,by omega, fun i => ?_⟩
    let j : Fin k := ⟨k-1-i.val,by omega⟩
    refine ⟨j,?_⟩
    have hj : (j.val : ℤ) = (↑(k-1 : ℕ) : ℤ) - i.val := by
      dsimp [j]
      omega
    apply Int.ofNat_inj.mp
    change ((a+i.val*d : ℕ) : ℤ) = u j.val
    push_cast
    rw [ha, hd, hu j.val j.isLt, hu (k-1) (by omega), hj]
    ring
  · let a := (u 0).toNat
    let d := t.toNat
    have ha : (a : ℤ) = u 0 := Int.toNat_of_nonneg (hun _)
    have hd : (d : ℤ) = t := Int.toNat_of_nonneg (by omega)
    refine ⟨a,d,by omega, fun i => ⟨i,?_⟩⟩
    apply Int.ofNat_inj.mp
    change ((a+i.val*d : ℕ) : ℤ) = u i.val
    push_cast
    rw [ha,hd,hu i.val i.isLt]
theorem gtMain_ap_off_diagonal (N : gtPrimeMod) (k : ℕ)
    (f : gtMod N → ℝ) (M : ℝ) (_hM : 0 ≤ M)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M)
    (hav : M^k / N.val < gtAPAvg N k (fun _ => f)) :
    ∃ x r : gtMod N, r ≠ 0 ∧ ∀ i : Fin k, 0 < f (x+(i.val : gtMod N)*r) := by
  classical
  by_contra! hno
  have hprod (x r : gtMod N) :
      (∏ i : Fin k, f (x + (i.val : gtMod N)*r)) ≤ (if r=0 then M^k else 0) := by
    split_ifs with hr
    · calc
        _ ≤ ∏ _i : Fin k, M := Finset.prod_le_prod₀ (fun _ _ => (hf _).1) (fun _ _ => (hf _).2)
        _ = _ := by simp
    · obtain ⟨i, hi⟩ := hno x r hr
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (le_antisymm hi (hf _).1)]
  have hnR : (0 : ℝ) < N.val := by exact_mod_cast N.property.pos
  have hN2 : ((Fintype.card (gtMod N × gtMod N) : ℕ) : ℝ) = (N.val : ℝ)*(N.val : ℝ) := by
    simp [Fintype.card_prod, ZMod.card]
  apply not_le_of_gt hav
  unfold gtAPAvg gtAvg
  rw [hN2]
  calc
    _ ≤ (∑ xr : gtMod N × gtMod N, if xr.2=0 then M^k else 0) / ((N.val : ℝ)*N.val) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun xr _ => hprod xr.1 xr.2)) (by positivity)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [ZMod.card]
      field_simp

theorem gtMain_tendsto_val : Tendsto (fun N : gtPrimeMod => (N.val : ℝ)) gtPrimeLimit atTop := by
  have hNat : Tendsto (Subtype.val : gtPrimeMod → ℕ) gtPrimeLimit atTop :=
    Filter.tendsto_comap
  exact tendsto_natCast_atTop_atTop.comp hNat

theorem gtMain_tendsto_diagonal (k : ℕ) :
    Tendsto (fun N : gtPrimeMod => (2*Real.log (N.val : ℝ))^k / N.val) gtPrimeLimit (nhds 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp gtMain_tendsto_val
  have h' := (h.const_mul (2^k : ℝ))
  simpa [Function.comp_def, mul_pow, mul_div_assoc] using h'

theorem gtMain_log_nonneg (N : gtPrimeMod) : 0 ≤ 2 * Real.log (N.val : ℝ) := by
  exact mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast N.property.one_lt.le))


theorem gtMain_from_weight (h6 : claim_6) (A : Set ℕ) (k : ℕ) (hk : 3 ≤ k)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (ν f : gtWeights) (hν : gtPseudorandom ν k)
    (hf : ∀ᶠ N in gtPrimeLimit, ∀ x, 0 ≤ f N x ∧ f N x ≤ ν N x ∧
      f N x ≤ 2 * Real.log (N.val : ℝ))
    (hmean : ∃ᶠ N in gtPrimeLimit, δ ≤ gtAvg (gtMod N) (f N))
    (W b : gtPrimeMod → ℕ) (hW : ∀ N, 0 < W N)
    (hsupport : ∀ N x, 0 < f N x →
      gtInBox k N.val (x.val : ℤ) ∧ W N*x.val+b N ∈ A) :
    ∀ B : ℕ, ∃ a d : ℕ, B < a ∧ 0 < d ∧ ∀ i : Fin k, a + i.val*d ∈ A := by
  obtain ⟨c,hc,_,htransfer⟩ := h6 k hk δ hδ hδ1
  intro B
  have hT := htransfer ν hν (c/2) (by positivity)
  have hD : ∀ᶠ N in gtPrimeLimit, (2*Real.log (N.val : ℝ))^k / N.val < c/2 :=
    (gtMain_tendsto_diagonal k).eventually_lt_const (by positivity)
  have hB : ∀ᶠ N in gtPrimeLimit, (B : ℝ) < gtEpsilon k * (N.val : ℝ) :=
    ((tendsto_const_mul_atTop_of_pos (gtMain_epsilon_pos k)).2 gtMain_tendsto_val).eventually_gt_atTop _
  obtain ⟨N, hNmean, hNt, hNd, hNb, hNf⟩ := (hmean.and_eventually (hT.and (hD.and (hB.and hf)))).exists
  have hAp := hNt (f N) (fun x => ⟨(hNf x).1,(hNf x).2.1⟩) hNmean
  obtain ⟨x,r,hr,hxr⟩ := gtMain_ap_off_diagonal N k (f N) _ (gtMain_log_nonneg N)
    (fun x => ⟨(hNf x).1,(hNf x).2.2⟩) (by linarith)
  obtain ⟨a,d,hd,hterms⟩ := gtMain_unwrap N hk x r hr (fun i => (hsupport _ _ (hxr i)).1)
  have ha : B < a := by
    obtain ⟨j,hj⟩ := hterms ⟨0,by omega⟩
    have hb := (hsupport _ _ (hxr j)).1.1
    have haj : a = (x+(j.val : gtMod N)*r).val := by simpa using hj
    rw [← haj] at hb
    push_cast at hb
    exact_mod_cast hNb.trans_le hb
  refine ⟨W N*a+b N,W N*d,?_,Nat.mul_pos (hW N) hd,?_⟩
  · exact ha.trans_le ((Nat.le_mul_of_pos_left _ (hW N)).trans (Nat.le_add_right _ _))
  · intro i
    obtain ⟨j,hj⟩ := hterms i
    have hm := (hsupport _ _ (hxr j)).2
    rw [← hj] at hm
    convert hm using 1
    ring

theorem gtMain_lift_lengths (A : Set ℕ)
    (h : ∀ k : ℕ, 3 ≤ k → ∀ B : ℕ, ∃ a d : ℕ, B < a ∧ 0 < d ∧
      ∀ i : Fin k, a+i.val*d ∈ A) :
    ∀ k : ℕ, 0 < k → (gtProgressions A k).Infinite := by
  intro k hk
  apply gtMain_progressions_infinite A k hk
  intro B
  obtain ⟨a,d,ha,hd,hmem⟩ := h (max k 3) (le_max_right _ _) B
  exact ⟨a,d,ha,hd,fun i => hmem (Fin.castLE (le_max_left _ _) i)⟩


noncomputable def gtMainF (k w : ℕ) (N : gtPrimeMod) (x : gtMod N) : ℝ := by
  classical
  exact if gtInBox k N.val (x.val : ℤ) then gtScale k * gtPrimeWeight w x.val else 0

theorem gtMain_scale_pos (k : ℕ) (hk : 3 ≤ k) : 0 < gtScale k := by
  unfold gtScale
  have h : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  positivity

theorem gtMain_scale_le_one (k : ℕ) (hk : 3 ≤ k) : gtScale k ≤ 1 := by
  have hp : (1 : ℝ) ≤ (2 : ℝ)^(k+5) := one_le_pow₀ (by norm_num)
  have hi : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  rw [gtScale]
  exact (div_le_one (by positivity)).2 (one_le_mul_of_one_le_of_one_le hi hp)

theorem gtMain_weight_nonneg (w n : ℕ) : 0 ≤ gtPrimeWeight w n := by
  unfold gtPrimeWeight
  split_ifs
  · have ht : (1 : ℝ) ≤ (↑(gtW w * n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ gtW w*n+1 by omega)
    exact mul_nonneg (by positivity) (Real.log_nonneg ht)
  · exact le_rfl

theorem gtMain_f_nonneg (k w : ℕ) (hk : 3 ≤ k) (N : gtPrimeMod) (x : gtMod N) :
    0 ≤ gtMainF k w N x := by
  unfold gtMainF
  split_ifs
  · exact mul_nonneg (gtMain_scale_pos k hk).le (gtMain_weight_nonneg _ _)
  · exact le_rfl

theorem gtMain_f_le_log (k w : ℕ) (hk : 3 ≤ k) (N : gtPrimeMod) (hW : gtW w ≤ N.val)
    (x : gtMod N) : gtMainF k w N x ≤ 2 * Real.log (N.val : ℝ) := by
  have hN : 0 < N.val := N.property.pos
  have hx : x.val < N.val := ZMod.val_lt x
  have hpp : gtW w * x.val + 1 ≤ N.val * N.val := by
    calc
      _ ≤ N.val*x.val+1 := Nat.succ_le_succ (Nat.mul_le_mul_right _ hW)
      _ ≤ N.val*x.val+N.val := by omega
      _ = N.val*(x.val+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  unfold gtMainF
  split_ifs with hb
  · calc
      _ ≤ 1 * gtPrimeWeight w x.val :=
        mul_le_mul_of_nonneg_right (gtMain_scale_le_one k hk) (gtMain_weight_nonneg _ _)
      _ ≤ _ := by
        rw [one_mul,gtPrimeWeight]
        split_ifs with hp
        · have hdiv : ((gtW w).totient : ℝ)/(gtW w : ℝ) ≤ 1 :=
            (div_le_one (by exact_mod_cast gtW_pos w)).2 (by exact_mod_cast Nat.totient_le (gtW w))
          have hp' : (0 : ℝ) < (↑(gtW w*x.val+1 : ℕ) : ℝ) := by positivity
          calc
            _ ≤ 1 * Real.log (↑(gtW w*x.val+1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hdiv (Real.log_nonneg (by exact_mod_cast (show 1 ≤ gtW w*x.val+1 by omega)))
            _ ≤ Real.log ((N.val : ℝ)^2) := by
              rw [one_mul]
              apply Real.log_le_log hp'
              rw [pow_two]
              exact_mod_cast hpp
            _ = _ := by rw [Real.log_pow]; norm_num
        · exact gtMain_log_nonneg N
  · exact gtMain_log_nonneg N

theorem gtMain_f_support (k w : ℕ) (N : gtPrimeMod) (x : gtMod N) (hx : 0 < gtMainF k w N x) :
    gtInBox k N.val (x.val : ℤ) ∧ Nat.Prime (gtW w*x.val+1) := by
  unfold gtMainF gtPrimeWeight at hx
  split_ifs at hx with h p
  · exact ⟨h,p⟩
  · simp at hx
  · exact False.elim ((lt_irrefl (0 : ℝ)) hx)

noncomputable def gtMainThetaAP (q : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q]), Real.log p

theorem gtMain_fixed_theta (k w : ℕ) :
    Tendsto (fun N : gtPrimeMod =>
      (gtMainThetaAP (gtW w) (gtW w * (2*gtEpsilon k*(N.val : ℝ))+1) -
       gtMainThetaAP (gtW w) (gtW w * (gtEpsilon k*(N.val : ℝ))+1)) / N.val)
        gtPrimeLimit (nhds ((gtW w : ℝ)*gtEpsilon k / (gtW w).totient)) := by
  let q := gtW w
  let _ : NeZero q := ⟨(gtW_pos w).ne'⟩
  have hP : Tendsto (fun x : ℝ => gtMainThetaAP q x / x) atTop (nhds (((q.totient : ℝ))⁻¹)) :=
    Chebyshev.tendsto_sum_log_prime_modEq_div_atTop (q := q) (a := 1) (by simp)
  have H (ρ : ℝ) (hρ : 0 < ρ) :
      Tendsto (fun N : gtPrimeMod => gtMainThetaAP q ((q : ℝ)*(ρ*N.val)+1) / N.val)
        gtPrimeLimit (nhds (((q.totient : ℝ))⁻¹*((q : ℝ)*ρ))) := by
    have hqp : 0 < (q : ℝ) := by exact_mod_cast gtW_pos w
    have htA : Tendsto (fun N : gtPrimeMod => (q : ℝ)*(ρ*N.val)+1) gtPrimeLimit atTop := by
      refine tendsto_atTop.2 fun C => ?_
      filter_upwards [((tendsto_const_mul_atTop_of_pos (mul_pos hqp hρ)).2
        gtMain_tendsto_val).eventually_ge_atTop C] with N hN

      linarith
    have htB := hP.comp htA
    have htC : Tendsto (fun N : gtPrimeMod => ((q : ℝ)*(ρ*N.val)+1)/(N.val : ℝ))
        gtPrimeLimit (nhds ((q : ℝ)*ρ)) := by
      have hinv := tendsto_inv_atTop_zero.comp gtMain_tendsto_val
      have hh := hinv.const_add ((q : ℝ)*ρ)
      convert hh using 1
      · ext N
        have hne : (N.val : ℝ) ≠ 0 := by exact_mod_cast N.property.ne_zero
        dsimp [Function.comp_def]
        field_simp
      · simp
    convert htB.mul htC using 1
    ext N
    have hN : 0 < (N.val : ℝ) := by exact_mod_cast N.property.pos
    have hz : (q : ℝ)*(ρ*N.val)+1 ≠ 0 := by positivity
    dsimp [Function.comp_def]
    field_simp
  have hh := (H (2*gtEpsilon k) (by have := gtMain_epsilon_pos k; positivity)).sub
    (H (gtEpsilon k) (gtMain_epsilon_pos k))
  convert hh using 1
  · ext N
    exact sub_div _ _ _
  · congr 1
    rw [div_eq_mul_inv]
    ring

theorem gtMain_theta_le_f (k w : ℕ) (hk : 3 ≤ k) (N : gtPrimeMod) :
    ((gtScale k * (gtW w).totient / (gtW w : ℝ)) *
      ((gtMainThetaAP (gtW w) (gtW w*(2*gtEpsilon k*(N.val : ℝ))+1) -
        gtMainThetaAP (gtW w) (gtW w*(gtEpsilon k*(N.val : ℝ))+1)) / N.val))
      ≤ gtAvg (gtMod N) (gtMainF k w N) := by
  classical
  let q := gtW w
  let c : ℝ := gtScale k * ((q.totient : ℝ)/(q : ℝ))
  let L : ℝ := (q : ℝ)*(gtEpsilon k*(N.val : ℝ))+1
  let U : ℝ := (q : ℝ)*(2*gtEpsilon k*(N.val : ℝ))+1
  let S (x : ℝ) := (Finset.Ioc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q])
  have hN : 0 < (N.val : ℝ) := by exact_mod_cast N.property.pos
  have hq : 0 < (q : ℝ) := by exact_mod_cast gtW_pos w
  have hE := mul_pos (gtMain_epsilon_pos k) hN
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hLU : L ≤ U := by dsimp [L,U]; nlinarith [mul_pos hq hE]
  have hsub : S L ⊆ S U := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hp'.1).1, ?_⟩,hp'.2⟩
    exact (Finset.mem_Ioc.mp hp'.1).2.trans (Nat.floor_mono hLU)
  let T := S U \ S L
  let e (p : ℕ) : gtMod N := ((((p-1)/q : ℕ)) : gtMod N)
  have H (p : ℕ) (hp : p ∈ T) :
      gtInBox k N.val ((e p).val : ℤ) ∧ Nat.Prime p ∧ q*(e p).val+1 = p := by
    have hpU := Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1
    have hp1 : 1 ≤ p := hpU.2.1.one_lt.le
    have hd : q ∣ p-1 := hpU.2.2.symm.dvd'
    have heq : q * ((p-1)/q)+1 = p := by
      rw [Nat.mul_div_cancel' hd]
      omega
    have hpl : L < (p : ℝ) := by
      by_contra! hle
      apply (Finset.mem_sdiff.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpU.2.1.pos,(Nat.le_floor_iff hL).2 hle⟩,hpU.2⟩
    have hpu : (p : ℝ) ≤ U := (Nat.le_floor_iff (hL.trans hLU)).1 (Finset.mem_Ioc.mp hpU.1).2
    have hpe : (q : ℝ) * (↑((p-1)/q) : ℝ)+1 = (p : ℝ) := by exact_mod_cast heq
    have hL' : gtEpsilon k*(N.val : ℝ) ≤ (↑((p-1)/q) : ℝ) := by
      apply le_of_lt
      apply (mul_lt_mul_iff_of_pos_left hq).1
      dsimp [L] at hpl
      linarith
    have hU' : (↑((p-1)/q) : ℝ) ≤ 2*gtEpsilon k*(N.val : ℝ) := by
      apply (mul_le_mul_iff_of_pos_left hq).1
      dsimp [U] at hpu
      linarith
    have hsmall : ((p-1)/q) < N.val := by
      have hlt : ((↑((p-1)/q) : ℝ)) < (N.val : ℝ) := hU'.trans_lt
        (by simpa using mul_lt_mul_of_pos_right (gtMain_two_epsilon k hk) hN)
      exact_mod_cast hlt
    have he : (e p).val = (p-1)/q := ZMod.val_natCast_of_lt hsmall
    have hb : gtInBox k N.val ((e p).val : ℤ) := by
      simp only [gtInBox,he,Int.cast_natCast]
      exact ⟨hL',hU'⟩
    exact ⟨hb,hpU.2.1,by simpa only [he] using heq⟩
  have hθ : gtMainThetaAP q U - gtMainThetaAP q L = ∑ p ∈ T, Real.log p := by
    symm
    exact Finset.sum_sdiff_eq_sub hsub

  have hsum : (∑ p ∈ T, c*Real.log p) ≤ ∑ x : gtMod N, gtMainF k w N x := by
    apply Finset.sum_le_sum_of_injOn e
    · intro p hp p' hp' he
      rw [← (H p hp).2.2, ← (H p' hp').2.2, he]
    · exact Finset.subset_univ _
    · intro p hp
      have ⟨hbox,hprime,he⟩ := H p hp
      rw [gtMainF,ite_eq_left hbox,gtPrimeWeight]
      have hprime' : Nat.Prime (gtW w*(e p).val+1) := by rw [show gtW w*(e p).val+1 = p from he]; exact hprime
      rw [ite_eq_left hprime']
      change c*Real.log p ≤ gtScale k * ((q.totient : ℝ)/(q : ℝ)*Real.log (↑(q*(e p).val+1 : ℕ)))
      rw [he]
      dsimp [c]
      rw [mul_assoc]
    · exact fun x _ _ => gtMain_f_nonneg k w hk N x
  unfold gtAvg
  rw [ZMod.card]
  change ((gtScale k * (q.totient : ℝ) / q) * ((gtMainThetaAP q U - gtMainThetaAP q L) / N.val)) ≤ _

  have hc' : gtScale k * (q.totient : ℝ) / (q : ℝ) = c := by dsimp [c]; ring
  rw [hθ, hc', ← mul_div_assoc, Finset.mul_sum]
  exact div_le_div_of_nonneg_right hsum hN.le

theorem gtMain_fixed_mean (k w : ℕ) (hk : 3 ≤ k) :
    ∀ᶠ N in gtPrimeLimit, gtScale k * gtEpsilon k / 2 ≤ gtAvg (gtMod N) (gtMainF k w N) := by
  have hS := (gtMain_fixed_theta k w).const_mul ((gtScale k * (gtW w).totient / (gtW w : ℝ)))
  have hq : (gtW w : ℝ) ≠ 0 := by exact_mod_cast (gtW_pos w).ne'
  have hφ : ((gtW w).totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (gtW_pos w)).ne'
  have hval : (gtScale k * (gtW w).totient / (gtW w : ℝ)) *
      ((gtW w : ℝ)*gtEpsilon k / (gtW w).totient) = gtScale k * gtEpsilon k := by
    field_simp
  rw [hval] at hS
  have hb : gtScale k * gtEpsilon k / 2 < gtScale k * gtEpsilon k := by
    have := mul_pos (gtMain_scale_pos k hk) (gtMain_epsilon_pos k)
    linarith
  filter_upwards [hS.eventually_const_lt hb] with N hN
  exact hN.le.trans (gtMain_theta_le_f k w hk N)


theorem gtMain_slow_selector (P : gtPrimeMod → ℕ → Prop)
    (hP : ∀ w, ∀ᶠ N in gtPrimeLimit, P N w)
    (u v : gtPrimeMod → ℕ) (hu : Tendsto u gtPrimeLimit atTop)
    (hv : Tendsto v gtPrimeLimit atTop) :
    ∃ w : gtPrimeMod → ℕ, Tendsto w gtPrimeLimit atTop ∧
      (∀ N, w N ≤ u N ∧ w N ≤ v N) ∧ (∀ᶠ N in gtPrimeLimit, P N (w N)) := by
  classical
  let S (N : gtPrimeMod) := (Finset.range (min (u N) (v N)+1)).filter (P N)
  let w (N : gtPrimeMod) := (insert 0 (S N)).max' (Finset.insert_nonempty _ _)
  have hmem (N : gtPrimeMod) : w N ∈ insert 0 (S N) := Finset.max'_mem _ _
  have hbds (N : gtPrimeMod) : w N ≤ u N ∧ w N ≤ v N := by
    rcases Finset.mem_insert.mp (hmem N) with hp|hp
    · simp [hp]
    · exact le_min_iff.mp (by have hp' := Finset.mem_range.mp (Finset.mem_filter.mp hp).1; omega)
  have hw : Tendsto w gtPrimeLimit atTop := by
    refine tendsto_atTop.2 fun B => ?_
    filter_upwards [hu.eventually_ge_atTop B, hv.eventually_ge_atTop B, hP B] with N hNu hNv hNb
    apply Finset.le_max'
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min hNu hNv)), hNb⟩)
  refine ⟨w,hw,hbds,?_⟩
  filter_upwards [hP 0] with N hp0
  rcases Finset.mem_insert.mp (hmem N) with hp|hp
  · rwa [hp]
  · exact (Finset.mem_filter.mp hp).2

theorem gtMain_prime_nebot : NeBot gtPrimeLimit := by
  constructor
  intro hbot
  have hf : ∀ᶠ N in gtPrimeLimit, False := by simp [hbot]
  obtain ⟨B,hB⟩ := (gtEventuallyPrime _).1 hf
  obtain ⟨p,hp,hp'⟩ := Nat.exists_infinite_primes B
  exact hB ⟨p,hp'⟩ hp

theorem gtMain_claim1_of_6_10 (h6 : claim_6) (h10 : claim_10) : claim_1 := by
  apply gtMain_lift_lengths
  intro k hk
  obtain ⟨w₀,hw₀,hmajor⟩ := h10 k hk
  let δ := gtScale k * gtEpsilon k / 2
  have hδ : 0 < δ := by
    dsimp [δ]
    have := gtMain_scale_pos k hk
    have := gtMain_epsilon_pos k
    positivity
  have hδ1 : δ ≤ 1 := by
    have hε : gtEpsilon k ≤ 1 := by linarith [gtMain_two_epsilon k hk]
    have h : gtScale k * gtEpsilon k ≤ 1 :=
      (mul_le_mul_of_nonneg_right (gtMain_scale_le_one k hk) (gtMain_epsilon_pos k).le).trans (by simpa using hε)
    dsimp [δ]
    linarith
  obtain ⟨w,hw,hwle,hwmean⟩ := gtMain_slow_selector
    (fun N j => δ ≤ gtAvg (gtMod N) (gtMainF k j N)) (fun j => gtMain_fixed_mean k j hk)
    w₀ gtWCap hw₀ gtWCap_tendsto
  obtain ⟨ν,hν,hmaj⟩ := hmajor w hw (Filter.Eventually.of_forall fun N => (hwle N).1)
  let _ : NeBot gtPrimeLimit := gtMain_prime_nebot
  refine gtMain_from_weight h6 _ k hk δ hδ hδ1 ν (fun N => gtMainF k (w N) N) hν ?_
    hwmean.frequently (fun N => gtW (w N)) (fun _ => 1) (fun N => gtW_pos (w N)) ?_
  · filter_upwards [hmaj] with N hN
    intro x
    refine ⟨gtMain_f_nonneg k (w N) hk N x,?_,
      gtMain_f_le_log k (w N) hk N (gtW_le_of_le_cap N (w N) (hwle N).2) x⟩
    unfold gtMainF
    split_ifs with hbox
    · exact hN x hbox
    · exact hν.1.1 N x
  · intro N x hx
    exact gtMain_f_support k (w N) N x hx

noncomputable def gtMainSubsetF (A : Set ℕ) (k w b : ℕ) (N : gtPrimeMod) (x : gtMod N) : ℝ := by
  classical
  exact if gtInBox k N.val (x.val : ℤ) ∧ gtW w*x.val+b ∈ A then
    gtScale k * ((gtW w).totient / (gtW w : ℝ)) * Real.log (↑(gtW w*x.val+b : ℕ))
  else 0


def gtMainUniformMajorant : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∃ w₀ : gtPrimeMod → ℕ, Tendsto w₀ gtPrimeLimit atTop ∧
    ∀ w : gtPrimeMod → ℕ, Tendsto w gtPrimeLimit atTop →
      (∀ᶠ N in gtPrimeLimit, w N ≤ w₀ N) →
      ∀ b : gtPrimeMod → ℕ, (∀ᶠ N in gtPrimeLimit, b N < gtW (w N) ∧ (b N).Coprime (gtW (w N))) →
      ∃ ν : gtWeights, gtPseudorandom ν k ∧ ∀ᶠ N in gtPrimeLimit, ∀ n : gtMod N,
        gtInBox k N.val (n.val : ℤ) → Nat.Prime (gtW (w N)*n.val+b N) →
        gtScale k * ((gtW (w N)).totient / (gtW (w N) : ℝ)) *
          Real.log (↑(gtW (w N)*n.val+b N : ℕ)) ≤ ν N n

def gtMainFixedSubsetDensity (A : Set ℕ) (k : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ w : ℕ,
    ∃ᶠ N in gtPrimeLimit, ∃ b : ℕ, b < gtW w ∧ b.Coprime (gtW w) ∧
      δ ≤ gtAvg (gtMod N) (gtMainSubsetF A k w b N)

theorem gtMain_subset_support (A : Set ℕ) (k w b : ℕ) (N : gtPrimeMod) (x : gtMod N)
    (hx : 0 < gtMainSubsetF A k w b N x) :
    gtInBox k N.val (x.val : ℤ) ∧ gtW w*x.val+b ∈ A := by
  unfold gtMainSubsetF at hx
  split_ifs at hx with h
  · exact h
  · simp at hx

theorem gtMain_subset_bounds (A : Set ℕ) (hA : ∀ p ∈ A, Nat.Prime p)
    (k w b : ℕ) (hk : 3 ≤ k) (N : gtPrimeMod) (hW : gtW w ≤ N.val) (hb : b < gtW w)
    (x : gtMod N) : 0 ≤ gtMainSubsetF A k w b N x ∧
      gtMainSubsetF A k w b N x ≤ 2 * Real.log (N.val : ℝ) := by
  unfold gtMainSubsetF
  split_ifs with h
  · have hP := hA _ h.2
    have hPN : (1 : ℝ) ≤ (↑(gtW w*x.val+b : ℕ) : ℝ) := by exact_mod_cast hP.one_lt.le
    have hlog := Real.log_nonneg hPN
    have hq : (0 : ℝ) < gtW w := by exact_mod_cast gtW_pos w
    have hdiv : ((gtW w).totient : ℝ)/(gtW w : ℝ) ≤ 1 :=
      (div_le_one hq).2 (by exact_mod_cast Nat.totient_le (gtW w))
    have hcoef : 0 ≤ gtScale k * ((gtW w).totient / (gtW w : ℝ)) := by
      exact mul_nonneg (gtMain_scale_pos k hk).le (by positivity)
    refine ⟨mul_nonneg hcoef hlog,?_⟩
    have hcoef' : gtScale k * ((gtW w).totient / (gtW w : ℝ)) ≤ 1 := by
      calc
        _ ≤ 1 * ((gtW w).totient / (gtW w : ℝ)) :=
          mul_le_mul_of_nonneg_right (gtMain_scale_le_one k hk) (by positivity)
        _ ≤ _ := by simpa using hdiv
    have hpp : gtW w*x.val+b ≤ N.val*N.val := by
      have hx := ZMod.val_lt x
      calc
        _ ≤ N.val*x.val+N.val := Nat.add_le_add (Nat.mul_le_mul_right _ hW) (hb.le.trans hW)
        _ = N.val*(x.val+1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    calc
      _ ≤ 1 * Real.log (↑(gtW w*x.val+b : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hcoef' hlog
      _ ≤ Real.log ((N.val : ℝ)^2) := by
        have hP' : (0 : ℝ) < (↑(gtW w*x.val+b : ℕ) : ℝ) := by exact_mod_cast hP.pos
        rw [one_mul]
        apply Real.log_le_log hP'
        rw [pow_two]
        exact_mod_cast hpp
      _ = _ := by rw [Real.log_pow]; norm_num
  · exact ⟨le_rfl,gtMain_log_nonneg N⟩

theorem gtMain_frequently_prime (P : gtPrimeMod → Prop) :
    (∃ᶠ N in gtPrimeLimit, P N) ↔ ∀ B : ℕ, ∃ N : gtPrimeMod, B ≤ N.val ∧ P N := by
  rw [Filter.frequently_iff_forall_eventually_exists_and]
  constructor
  · intro h B
    have hB : ∀ᶠ N in gtPrimeLimit, B ≤ N.val := (gtEventuallyPrime _).2 ⟨B,fun _ h => h⟩
    obtain ⟨N,hPN,hN⟩ := h hB
    exact ⟨N,hN,hPN⟩
  · intro h Q hQ
    obtain ⟨B,hB⟩ := (gtEventuallyPrime _).1 hQ
    obtain ⟨N,hN,hPN⟩ := h B
    exact ⟨N,hPN,hB N hN⟩

theorem gtMain_slow_frequent_selector (P : gtPrimeMod → ℕ → ℕ → Prop)
    (hP : ∀ w, ∃ᶠ N in gtPrimeLimit, ∃ b, P N w b)
    (u v : gtPrimeMod → ℕ) (hu : Tendsto u gtPrimeLimit atTop)
    (hv : Tendsto v gtPrimeLimit atTop) (b₀ : ℕ → ℕ) :
    ∃ w b : gtPrimeMod → ℕ, Tendsto w gtPrimeLimit atTop ∧
      (∀ N, w N ≤ u N ∧ w N ≤ v N) ∧
      (∀ N, P N (w N) (b N) ∨ b N = b₀ (w N)) ∧
      (∃ᶠ N in gtPrimeLimit, P N (w N) (b N)) := by
  classical
  have H (j B : ℕ) : ∃ N b, B < N.val ∧ j ≤ u N ∧ j ≤ v N ∧ P N j b := by
    have hB : ∀ᶠ N in gtPrimeLimit, B < N.val :=
      (gtEventuallyPrime _).2 ⟨B+1,fun _ h => h⟩
    obtain ⟨N,⟨b,hP'⟩,hBn,hun,hvn⟩ :=
      ((hP j).and_eventually (hB.and ((hu.eventually_ge_atTop j).and (hv.eventually_ge_atTop j)))).exists
    exact ⟨N,b,hBn,hun,hvn,hP'⟩
  choose g t hBt huj hvj hPt using H
  let s : ℕ → gtPrimeMod := Nat.rec (g 0 0) (fun j prev => g (j+1) prev.val)
  let d : ℕ → ℕ := fun j => Nat.casesOn j (t 0 0) (fun l => t (l+1) (s l).val)
  have hmono : StrictMono fun j => (s j).val := strictMono_nat_of_lt_succ (fun j => hBt (j+1) (s j).val)
  have hinj : Function.Injective s := fun _ _ h => hmono.injective (congrArg Subtype.val h)
  have hs (j : ℕ) : j ≤ u (s j) ∧ j ≤ v (s j) ∧ P (s j) j (d j) := by
    cases j with
    | zero => exact ⟨huj 0 0,hvj 0 0,hPt 0 0⟩
    | succ j => exact ⟨huj (j+1) (s j).val,hvj (j+1) (s j).val,hPt (j+1) (s j).val⟩
  let w (N : gtPrimeMod) : ℕ := @dite ℕ (∃ j : ℕ, s j = N) (Classical.propDecidable _)
    (fun h => Classical.choose h) (fun _ => min (u N) (v N))
  let b (N : gtPrimeMod) : ℕ := @dite ℕ (∃ j : ℕ, s j = N) (Classical.propDecidable _)
    (fun h => d (Classical.choose h)) (fun _ => b₀ (w N))
  have hwj (j : ℕ) : w (s j) = j := by
    have hj : ∃ l, s l = s j := ⟨j,rfl⟩
    dsimp only [w]
    rw [dite_eq_left hj]
    exact hinj (Classical.choose_spec hj)
  have hbj (j : ℕ) : b (s j) = d j := by
    have hj : ∃ l, s l = s j := ⟨j,rfl⟩
    dsimp only [b]
    rw [dite_eq_left hj,show Classical.choose hj = j from hinj (Classical.choose_spec hj)]
  have hw : Tendsto w gtPrimeLimit atTop := by
    refine tendsto_atTop.2 fun B => ?_
    have hB : ∀ᶠ N in gtPrimeLimit, (s B).val ≤ N.val :=
      (gtEventuallyPrime _).2 ⟨(s B).val,fun _ h => h⟩
    filter_upwards [hB, hu.eventually_ge_atTop B, hv.eventually_ge_atTop B] with N hN huN hvN
    rcases Classical.em (∃ j : ℕ, s j = N) with ⟨j,hj⟩ | hy
    · subst N
      rw [hwj]
      exact hmono.le_iff_le.mp hN
    · dsimp only [w]
      rw [dite_eq_right hy]
      exact le_min huN hvN
  refine ⟨w,b,hw,?_,?_,(gtMain_frequently_prime _).2 ?_⟩
  · intro N
    rcases Classical.em (∃ j : ℕ, s j = N) with ⟨j,hj⟩ | hy
    · subst N
      rw [hwj]
      exact ⟨(hs j).1,(hs j).2.1⟩
    · dsimp only [w]
      rw [dite_eq_right hy]
      exact ⟨min_le_left _ _,min_le_right _ _⟩
  · intro N
    rcases Classical.em (∃ j : ℕ, s j = N) with ⟨j,hj⟩ | hy
    · subst N
      rw [hwj,hbj]
      exact Or.inl (hs j).2.2
    · right
      dsimp only [b]
      rw [dite_eq_right hy]
  · intro B
    refine ⟨s B,?_,?_⟩
    · exact hmono.id_le B
    · rw [hwj,hbj]
      exact (hs B).2.2

theorem gtMain_claim2_of_uniform_and_density (h6 : claim_6) (hU : gtMainUniformMajorant)
    (hD : ∀ A : Set ℕ, (∀ p ∈ A, Nat.Prime p) → gtPositiveRelativeUpperDensity A →
      ∀ k : ℕ, 3 ≤ k → gtMainFixedSubsetDensity A k) : claim_2 := by
  intro A hA hδA
  apply gtMain_lift_lengths
  intro k hk
  obtain ⟨δ,hδ,hδ1,hfreq⟩ := hD A hA hδA k hk
  obtain ⟨w₀,hw₀,hUₖ⟩ := hU k hk
  obtain ⟨w,b,hw,hwb,hn,hP⟩ := gtMain_slow_frequent_selector _ hfreq
    w₀ gtWCap hw₀ gtWCap_tendsto (fun j => 1 % gtW j)
  have hred (N : gtPrimeMod) : b N < gtW (w N) ∧ (b N).Coprime (gtW (w N)) := by
    rcases hn N with hN|hN
    · exact ⟨hN.1,hN.2.1⟩
    · rw [hN]
      exact ⟨Nat.mod_lt _ (gtW_pos _), by simp⟩
  obtain ⟨ν,hν,hmaj⟩ := hUₖ w hw (Eventually.of_forall fun N => (hwb N).1) b (Eventually.of_forall hred)
  refine gtMain_from_weight h6 A k hk δ hδ hδ1 ν (fun N => gtMainSubsetF A k (w N) (b N) N) hν
    ?_ (hP.mono (fun _ h => h.2.2)) (fun N => gtW (w N)) b (fun N => gtW_pos (w N)) ?_
  · filter_upwards [hmaj] with N hN
    intro x
    have hB := gtMain_subset_bounds A hA k (w N) (b N) hk N
      (gtW_le_of_le_cap N (w N) (hwb N).2) (hred N).1 x
    refine ⟨hB.1,?_,hB.2⟩
    unfold gtMainSubsetF
    split_ifs with hb
    · exact hN x hb.1 (hA _ hb.2)
    · exact hν.1.1 N x
  · exact fun N x hx => gtMain_subset_support A k (w N) (b N) N x hx

noncomputable def gtMainATheta (A : Set ℕ) (X : ℕ) : ℝ := by
  classical
  exact ∑ p ∈ (Finset.Ioc 0 X).filter (fun p => p.Prime ∧ p ∈ A), Real.log p

theorem gtMain_aTheta_mono (A : Set ℕ) : Monotone (gtMainATheta A) := by
  classical
  intro X Y hXY
  unfold gtMainATheta
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    simp only [Finset.mem_filter,Finset.mem_Ioc] at hp ⊢
    exact ⟨⟨hp.1.1,hp.1.2.trans hXY⟩,hp.2⟩
  · intro p hp _
    have hp' := (Finset.mem_filter.mp hp).2.1
    exact Real.log_nonneg (by exact_mod_cast hp'.one_lt.le)

theorem gtMain_theta_density (A : Set ℕ) (hA : ∀ p ∈ A, Nat.Prime p)
    (hD : gtPositiveRelativeUpperDensity A) :
    ∃ d : ℝ, 0 < d ∧ ∃ᶠ X : ℕ in atTop, d*(X : ℝ) ≤ gtMainATheta A X := by
  classical
  obtain ⟨δ,hδ,hfreq⟩ := hD
  let T (X : ℕ) := (Finset.Ioc 0 X).filter (fun p => p.Prime ∧ p ∈ A)
  have hT (X : ℕ) : (T X).card = ((Finset.Icc 1 X).filter (fun p => p ∈ A)).card := by
    congr 1
    ext p
    simp only [T,Finset.mem_filter,Finset.mem_Ioc,Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hp,hpX⟩,_,hpA⟩
      exact ⟨⟨hp,hpX⟩,hpA⟩
    · rintro ⟨⟨hp,hpX⟩,hpA⟩
      exact ⟨⟨hp,hpX⟩,hA _ hpA,hpA⟩
  have hNat : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hPiRaw := Chebyshev.tendsto_theta_div_atTop.add
    Chebyshev.isLittleO_primeCounting_mul_log_sub_theta.tendsto_div_nhds_zero
  have hPi : Tendsto (fun X : ℕ => (X.primeCounting : ℝ)*Real.log X/(X : ℝ)) atTop (nhds 1) := by
    have hC := hPiRaw.comp hNat
    simp only [add_zero] at hC
    refine hC.congr ?_
    intro X
    dsimp [Function.comp_def]
    rw [Nat.floor_natCast, ← add_div]
    ring_nf
  have hLittle := Chebyshev.isLittleO_card_prime_with_mul_log_sum_prime_log_with (fun p => p ∈ A)
  have hEraw := hLittle.tendsto_div_nhds_zero.comp hNat
  have hE : Tendsto (fun X : ℕ =>
      (((T X).card : ℝ)*Real.log X - gtMainATheta A X)/(X : ℝ)) atTop (nhds 0) := by
    refine hEraw.congr ?_
    intro X
    simp [T,gtMainATheta]
  refine ⟨δ/4,by positivity,?_⟩
  have h1 := hPi.eventually_const_lt (show (1/2 : ℝ) < 1 by norm_num)
  have h2 := hE.eventually_lt_const (show 0 < δ/4 by positivity)
  apply (hfreq.and_eventually (h1.and h2)).mono
  rintro X ⟨⟨h2X,hδX⟩,hPX,hEX⟩
  have hX : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hLX : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have hπ : 0 < (X.primeCounting : ℝ) := by
    by_contra! hz
    have hprod := mul_nonpos_of_nonpos_of_nonneg hz hLX
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hprod hX.le))
      ((by norm_num : (0:ℝ) < 1/2).trans hPX)
  rw [gtRelativeDensity, ← hT] at hδX
  have hδX' := (le_div_iff₀ hπ).1 hδX
  have hδK := mul_le_mul_of_nonneg_right hδX' hLX
  have hPX' := (lt_div_iff₀ hX).1 hPX
  have hEX' := (div_lt_iff₀ hX).1 hEX
  nlinarith [mul_lt_mul_of_pos_left hPX' hδ]

theorem gtMain_theta_window (A : Set ℕ) (hA : ∀ p ∈ A, Nat.Prime p)
    (hD : gtPositiveRelativeUpperDensity A) :
    ∃ a : ℝ, 0 < a ∧ ∃ᶠ X : ℕ in atTop,
      a*(X : ℝ) ≤ gtMainATheta A X - gtMainATheta A (X*2/3) := by
  obtain ⟨d,hd,hfreq⟩ := gtMain_theta_density A hA hD
  refine ⟨d/6,by positivity,?_⟩
  by_contra hn
  rw [Filter.not_frequently] at hn
  obtain ⟨B,hB⟩ := Filter.eventually_atTop.1 hn
  have H (X : ℕ) : gtMainATheta A X ≤ gtMainATheta A B + (d/2)*(X : ℝ) := by
    induction X using Nat.strong_induction_on with
    | ind X ih =>
      by_cases hx : X ≤ B
      · exact (gtMain_aTheta_mono A hx).trans (le_add_of_nonneg_right (by positivity))
      · have hBs : B ≤ X := by omega
        have hXs : X*2/3 < X := by omega
        have hS : ((X*2/3 : ℕ) : ℝ) ≤ (2/3)*(X : ℝ) := by
          have hc : (X*2/3)*3 ≤ X*2 := by omega
          have hc' : ((X*2/3 : ℕ) : ℝ)*3 ≤ (X : ℝ)*2 := by exact_mod_cast hc
          linarith
        have ht := ih (X*2/3) hXs
        have ht' := mul_le_mul_of_nonneg_left hS (show 0 ≤ d/2 by positivity)
        have hh := lt_of_not_ge (hB X hBs)
        linarith
  have hbig : ∀ᶠ X : ℕ in atTop, gtMainATheta A B < (d/2)*(X : ℝ) :=
    ((tendsto_const_mul_atTop_of_pos (show 0 < d/2 by positivity)).2
      tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  obtain ⟨X,hXd,hXbig⟩ := (hfreq.and_eventually hbig).exists
  linarith [H X]

theorem gtMain_select_prime_box (k q : ℕ) (hqN : 0 < q) :
    ∀ᶠ X : ℕ in atTop, ∃ N : gtPrimeMod,
      (11/20 : ℝ)*(X : ℝ) < (q : ℝ)*gtEpsilon k*(N.val : ℝ) ∧
      (q : ℝ)*gtEpsilon k*(N.val : ℝ) ≤ (3/5 : ℝ)*(X : ℝ) := by
  let α := (11/20 : ℝ)/((q : ℝ)*gtEpsilon k)
  have hq : 0 < (q : ℝ) := by exact_mod_cast hqN
  have hQ := mul_pos hq (gtMain_epsilon_pos k)
  have hα : 0 < α := by dsimp [α]; positivity
  have hz : (q : ℝ)*gtEpsilon k*α = (11/20 : ℝ) := by
    dsimp [α]
    field_simp [ne_of_gt (gtMain_epsilon_pos k)]
  have ht : Tendsto (fun X : ℕ => α*(X : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hα).2 tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (Nat.eventually_exists_prime_mem_Ioc (ε := 1/20) (by norm_num))]
    with X hX
  obtain ⟨p,hp,hLp,hUp⟩ := hX
  refine ⟨⟨p,hp⟩,?_,?_⟩
  · have h := mul_lt_mul_of_pos_left hLp hQ
    rw [← mul_assoc, hz] at h
    exact h
  · have h := mul_le_mul_of_nonneg_left hUp hQ.le
    calc
      _ ≤ (q : ℝ)*gtEpsilon k*((1+1/20)*(α*(X : ℝ))) := h
      _ = (1+1/20)*(11/20)*(X : ℝ) := by rw [← hz]; ring
      _ ≤ _ := by linarith [(Nat.cast_nonneg X : (0 : ℝ) ≤ (X : ℝ))]

noncomputable def gtMainAWindow (A : Set ℕ) (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc (X*2/3) X).filter (fun p => p.Prime ∧ p ∈ A)

theorem gtMain_aTheta_window_eq (A : Set ℕ) (X : ℕ) :
    gtMainATheta A X - gtMainATheta A (X*2/3) =
      ∑ p ∈ gtMainAWindow A X, Real.log p := by
  classical
  let T (Y : ℕ) := (Finset.Ioc 0 Y).filter (fun p => p.Prime ∧ p ∈ A)
  have hX : X*2/3 ≤ X := by omega
  have hsub : T (X*2/3) ⊆ T X := by
    intro p hp
    simp only [T,Finset.mem_filter,Finset.mem_Ioc] at hp ⊢
    exact ⟨⟨hp.1.1,hp.1.2.trans hX⟩,hp.2⟩
  have hdiff : T X \ T (X*2/3) = gtMainAWindow A X := by
    ext p
    simp only [T,gtMainAWindow,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨hp,hpX⟩,hprime,hpA⟩,hn⟩
      refine ⟨⟨?_,hpX⟩,hprime,hpA⟩
      by_contra! hle
      exact hn ⟨⟨hp,hle⟩,hprime,hpA⟩
    · rintro ⟨⟨hp,hpX⟩,hprime,hpA⟩
      exact ⟨⟨⟨by omega,hpX⟩,hprime,hpA⟩, fun h => (not_le_of_gt hp) h.1.2⟩
  rw [← hdiff]
  symm
  exact Finset.sum_sdiff_eq_sub hsub

theorem gtMain_subset_window_bin (A : Set ℕ) (hA : ∀ p ∈ A, Nat.Prime p) (k w X : ℕ) (hk : 3 ≤ k)
    (N : gtPrimeMod) (hXbig : 20*gtW w < X)
    (hNlo : (11/20 : ℝ)*(X : ℝ) < (gtW w : ℝ)*gtEpsilon k*(N.val : ℝ))
    (hNhi : (gtW w : ℝ)*gtEpsilon k*(N.val : ℝ) ≤ (3/5 : ℝ)*(X : ℝ))
    (a : ℝ) (ha : 0 < a)
    (hwa : a*(X : ℝ) ≤ ∑ p ∈ gtMainAWindow A X, Real.log p) :
    ∃ b : ℕ, b < gtW w ∧ b.Coprime (gtW w) ∧
      gtScale k * gtEpsilon k * a / 2 ≤ gtAvg (gtMod N) (gtMainSubsetF A k w b N) := by
  classical
  let q := gtW w
  let T := gtMainAWindow A X
  let R := (Finset.range q).filter (fun b => q.Coprime b)
  let F (b : ℕ) := T.filter (fun p => p % q = b)
  have hq : 0 < q := gtW_pos w
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hX : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hn : 0 < (N.val : ℝ) := by exact_mod_cast N.property.pos
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hR : R.card = q.totient := (Nat.totient_eq_card_coprime q).symm
  have H (p : ℕ) (hp : p ∈ T) : (2/3 : ℝ)*(X : ℝ) < (p : ℝ) ∧ p ≤ X ∧ p.Prime ∧ p ∈ A := by
    have hm := hp
    dsimp [T,gtMainAWindow] at hm
    simp only [Finset.mem_filter,Finset.mem_Ioc] at hm
    have hp' : X*2 < p*3 := by omega
    have hp'' : (X : ℝ)*2 < (p : ℝ)*3 := by exact_mod_cast hp'
    exact ⟨by linarith,hm.1.2,hm.2⟩
  have hmaps (p : ℕ) (hp : p ∈ T) : p % q ∈ R := by
    have hp' := H p hp
    have hX' : 20*(q : ℝ) < (X : ℝ) := by exact_mod_cast hXbig
    have hqP : q < p := by
      have hreal : (q : ℝ) < (p : ℝ) := by linarith
      exact_mod_cast hreal
    have hcop : q.Coprime p := (hp'.2.2.1.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt hq hqP)).symm
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq),?_⟩
    rw [Nat.Coprime, Nat.gcd_comm q (p % q), ← Nat.gcd_rec]
    exact hcop
  have hsum : (∑ b ∈ R, ∑ p ∈ F b, Real.log p) = ∑ p ∈ T, Real.log p := by
    exact Finset.sum_fiberwise_of_maps_to hmaps (fun p => Real.log p)
  obtain ⟨b,hbR,hbsum⟩ : ∃ b ∈ R, a*(X : ℝ)/(2*q.totient) ≤ ∑ p ∈ F b, Real.log p := by
    by_contra! hnone
    have hh : (∑ b ∈ R, ∑ p ∈ F b, Real.log p) ≤
        ∑ _b ∈ R, a*(X : ℝ)/(2*q.totient) :=
      Finset.sum_le_sum (fun b hb => (hnone b hb).le)
    rw [hsum, Finset.sum_const, nsmul_eq_mul, hR] at hh
    have hqφ : (q.totient : ℝ) * (a*(X : ℝ)/(2*q.totient)) = a*(X : ℝ)/2 := by
      field_simp
    change a*(X : ℝ) ≤ ∑ p ∈ T, Real.log p at hwa
    rw [hqφ] at hh
    linarith [mul_pos ha hX]
  have hb := Finset.mem_filter.mp hbR
  have hblt : b < q := Finset.mem_range.mp hb.1
  let e (p : ℕ) : gtMod N := ((p/q : ℕ) : gtMod N)
  have hE (p : ℕ) (hp : p ∈ F b) :
      gtInBox k N.val ((e p).val : ℤ) ∧ p ∈ A ∧ q*(e p).val+b = p := by
    have hpF := Finset.mem_filter.mp hp
    have hp' := H p hpF.1
    have hdecomp : q*(p/q)+b = p := by
      have hh := Nat.mod_add_div p q
      rw [hpF.2] at hh
      omega
    have hdecomp' : (q : ℝ)*(↑(p/q) : ℝ)+(b : ℝ) = (p : ℝ) := by exact_mod_cast hdecomp
    have hX' : 20*(q : ℝ) < (X : ℝ) := by exact_mod_cast hXbig
    have hb' : (b : ℝ) < (q : ℝ) := by exact_mod_cast hblt
    have hpX : (p : ℝ) ≤ (X : ℝ) := by exact_mod_cast hp'.2.1
    have hb0 : 0 ≤ (b : ℝ) := Nat.cast_nonneg _
    have hNhi' : (q : ℝ)*(gtEpsilon k*(N.val : ℝ)) ≤ (3/5 : ℝ)*(X : ℝ) := by
      simpa only [← mul_assoc] using hNhi
    have hNlo' : (11/20 : ℝ)*(X : ℝ) < (q : ℝ)*(gtEpsilon k*(N.val : ℝ)) := by
      simpa only [← mul_assoc] using hNlo
    have hL : gtEpsilon k*(N.val : ℝ) ≤ (↑(p/q) : ℝ) := by
      apply (mul_le_mul_iff_of_pos_left hq').1
      linarith [hp'.1]
    have hU : (↑(p/q) : ℝ) ≤ 2*gtEpsilon k*(N.val : ℝ) := by
      apply (mul_le_mul_iff_of_pos_left hq').1
      linarith
    have hnsmall : (↑(p/q) : ℝ) < (N.val : ℝ) := hU.trans_lt
      (by simpa using mul_lt_mul_of_pos_right (gtMain_two_epsilon k hk) hn)
    have hval : (e p).val = p/q := ZMod.val_natCast_of_lt (by exact_mod_cast hnsmall)
    refine ⟨?_,hp'.2.2.2,by rw [hval,hdecomp]⟩
    simp only [gtInBox,hval,Int.cast_natCast]
    exact ⟨hL,hU⟩
  let C : ℝ := gtScale k*((q.totient : ℝ)/(q : ℝ))
  have hC : 0 < C := mul_pos (gtMain_scale_pos k hk) (div_pos hφ hq')
  have hsubsum : (∑ p ∈ F b, C*Real.log p) ≤ ∑ x : gtMod N, gtMainSubsetF A k w b N x := by
    apply Finset.sum_le_sum_of_injOn e
    · intro p hp p' hp' he
      rw [← (hE p hp).2.2, ← (hE p' hp').2.2, he]
    · exact Finset.subset_univ _
    · intro p hp
      have he := (hE p hp).2.2
      have hpA : gtW w*(e p).val+b ∈ A := by rw [show gtW w*(e p).val+b = p from he]; exact (hE p hp).2.1
      rw [gtMainSubsetF,ite_eq_left ⟨(hE p hp).1,hpA⟩]
      change C*Real.log p ≤ C*Real.log (↑(q*(e p).val+b : ℕ))
      rw [he]
    · intro x _ _
      unfold gtMainSubsetF
      split_ifs with hs
      · have hp := hA _ hs.2
        apply mul_nonneg hC.le
        apply Real.log_nonneg
        exact_mod_cast hp.one_lt.le
      · exact le_rfl
  refine ⟨b,hblt,hb.2.symm,?_⟩
  unfold gtAvg
  rw [ZMod.card]
  apply (le_div_iff₀ hn).2
  have hCmul : C * (a*(X : ℝ)/(2*q.totient)) = gtScale k*a*((X : ℝ)/(q : ℝ))/2 := by
    dsimp [C]
    field_simp
  have hz : gtEpsilon k*(N.val : ℝ) ≤ (X : ℝ)/(q : ℝ) := (le_div_iff₀ hq').2 (by
    have hin := mul_nonneg (show 0 ≤ (2/5 : ℝ) by norm_num) hX.le
    linarith [hNhi])
  have hs := mul_le_mul_of_nonneg_left hz (mul_pos (gtMain_scale_pos k hk) ha).le
  have hS := mul_le_mul_of_nonneg_left hbsum hC.le
  rw [hCmul,Finset.mul_sum] at hS
  exact (show gtScale k * gtEpsilon k * a / 2 * (N.val : ℝ) ≤ _ by linarith).trans
    (hS.trans hsubsum)

theorem gtMain_fixed_subset_density (A : Set ℕ) (hA : ∀ p ∈ A, Nat.Prime p)
    (hD : gtPositiveRelativeUpperDensity A) (k : ℕ) (hk : 3 ≤ k) : gtMainFixedSubsetDensity A k := by
  obtain ⟨a,ha,hF⟩ := gtMain_theta_window A hA hD
  let δ := min 1 (gtScale k * gtEpsilon k * a / 2)
  have hδ : 0 < δ := by
    have := gtMain_epsilon_pos k
    have := gtMain_scale_pos k hk
    exact lt_min (by norm_num) (by positivity)
  refine ⟨δ,hδ,min_le_left _ _,fun w => (gtMain_frequently_prime _).2 ?_⟩
  intro B
  let q := gtW w
  have hq : 0 < q := gtW_pos w
  have hp := gtMain_select_prime_box k q hq
  have hB : Tendsto (fun X : ℕ => (11/20 : ℝ)*(X : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num)).2 tendsto_natCast_atTop_atTop
  have hXbig : ∀ᶠ X : ℕ in atTop, 20*q < X := eventually_gt_atTop _
  have hBB := hB.eventually_gt_atTop ((q : ℝ)*gtEpsilon k*(B : ℝ))
  obtain ⟨X,hwa,⟨N,hNlo,hNhi⟩,hXX,hXB⟩ := (hF.and_eventually (hp.and (hXbig.and hBB))).exists
  have hN : B ≤ N.val := by
    have hlt : (q : ℝ)*gtEpsilon k*(B : ℝ) < (q : ℝ)*gtEpsilon k*(N.val : ℝ) := hXB.trans hNlo
    have hlt' := (mul_lt_mul_iff_of_pos_left (mul_pos (by exact_mod_cast hq) (gtMain_epsilon_pos k))).1 hlt
    exact le_of_lt (by exact_mod_cast hlt')
  rw [gtMain_aTheta_window_eq] at hwa
  obtain ⟨b,hb,hbc,hm⟩ := gtMain_subset_window_bin A hA k w X hk N hXX hNlo hNhi a ha hwa
  exact ⟨N,hN,b,hb,hbc,(min_le_right _ _).trans hm⟩

theorem gtMain_claim2_of_uniform (h6 : claim_6) (hU : gtMainUniformMajorant) : claim_2 :=
  gtMain_claim2_of_uniform_and_density h6 hU gtMain_fixed_subset_density

theorem gtMain_w_two : gtW 2 = 2 := by
  have h : (Finset.range (2+1)).filter Nat.Prime = {2} := by decide
  rw [gtW,h,Finset.prod_singleton]

theorem gtMain_claim10_of_uniform (hU : gtMainUniformMajorant) : claim_10 := by
  intro k hk
  obtain ⟨w₀,hw₀,hU'⟩ := hU k hk
  refine ⟨w₀,hw₀,?_⟩
  intro w hw hww
  have htwo : ∀ᶠ N in gtPrimeLimit, 2 ≤ gtW (w N) := by
    filter_upwards [hw.eventually_ge_atTop 2] with N hN
    simpa only [gtMain_w_two] using (gtW_mono hN)
  have hred : ∀ᶠ N in gtPrimeLimit, (1 : ℕ) < gtW (w N) ∧ (1 : ℕ).Coprime (gtW (w N)) :=
    htwo.mono (fun _ h => ⟨h, Nat.coprime_one_left _⟩)
  obtain ⟨ν,hν,hM⟩ := hU' w hw hww (fun _ => 1) hred
  refine ⟨ν,hν,?_⟩
  filter_upwards [hM] with N hN
  intro x hx
  unfold gtPrimeWeight
  split_ifs with hp
  · simpa only [mul_assoc] using hN x hx hp
  · simpa using hν.1.1 N x

theorem gtResidue_coprime_factor (W b d : ℕ) (hb : W.Coprime b)
    (x : ℤ) (hd : (d:ℤ) ∣ (W:ℤ)*x+b) : W.Coprime d := by
  let z := W.gcd d
  have hzW : z ∣ W := Nat.gcd_dvd_left _ _
  have hzd : z ∣ d := Nat.gcd_dvd_right _ _
  have hzW' : (z:ℤ) ∣ (W:ℤ)*x :=
    dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hzW) _
  have hzb' := dvd_sub ((Int.natCast_dvd_natCast.mpr hzd).trans hd) hzW'
  have hzb : z ∣ b := by
    apply Int.natCast_dvd_natCast.mp
    simpa using hzb'
  have hz1 : z ∣ 1 := by
    have ht := Nat.dvd_gcd hzW hzb
    rwa [hb.gcd_eq_one] at ht
  exact Nat.dvd_one.mp hz1



theorem gtResidue_truncated_translate (W b : ℕ) (hb : W.Coprime b) (R : ℝ) :
    ∃ c : ℤ, ∀ x : ℤ,
      gtTruncated R ((W:ℤ)*x+b) = gtTruncated R ((W:ℤ)*(x+c)+1) := by
  classical
  let S := (Finset.Icc 1 ⌊R⌋₊).filter (fun d => W.Coprime d)
  let P : ℤ := ∏ d ∈ S, (d:ℤ)
  have hP : IsCoprime (W:ℤ) P :=
    IsCoprime.prod_right (fun d hd => (Finset.mem_filter.mp hd).2.isCoprime)
  obtain ⟨u,v,huv⟩ := hP
  let c := u*((b:ℤ)-1)
  refine ⟨c,fun x => ?_⟩
  have hdiff : (W:ℤ)*(x+c)+1-((W:ℤ)*x+b) = P*(-(v*((b:ℤ)-1))) := by
    dsimp [c]
    linear_combination ((b:ℤ)-1)*huv
  have hsets : ((Finset.Icc 1 ⌊R⌋₊).filter fun d : ℕ => (d:ℤ) ∣ (W:ℤ)*x+b) =
      ((Finset.Icc 1 ⌊R⌋₊).filter fun d : ℕ => (d:ℤ) ∣ (W:ℤ)*(x+c)+1) := by
    ext d
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro hd
    have H (hc : W.Coprime d) :
        (d:ℤ) ∣ (W:ℤ)*(x+c)+1-((W:ℤ)*x+b) := by
      have hPd : (d:ℤ) ∣ P := Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hd,hc⟩)
      rw [hdiff]
      exact dvd_mul_of_dvd_left hPd _
    constructor
    · intro h
      have h' := dvd_add (H (gtResidue_coprime_factor W b d hb x h)) h
      simpa using h'
    · intro h
      have h' := dvd_sub h (H (gtResidue_coprime_factor W 1 d (Nat.coprime_one_right W) (x+c) h))
      simpa using h'
  unfold gtTruncated
  rw [hsets]

def gtResidueLFInput : Prop :=
  ∀ (k m t : ℕ), 3 ≤ k → 0 < m → 0 < t → gtSlow fun w =>
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in gtPrimeLimit,
      ∀ (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ) (r : Fin m → ℕ) (B : Fin t → Set ℝ),
        (∀ i, (gtW (w N)).Coprime (r i)) →
        (∀ i j, |(L i j : ℝ)| ≤ Real.sqrt (w N) / 2) →
        (∀ i, ∃ j, L i j ≠ 0) →
        (∀ i i', i ≠ i' → ∀ q : ℚ, ∃ j, (L i j : ℚ) ≠ q * (L i' j : ℚ)) →
        (∀ j, gtInterval (B j) (gtR k N.val ^ (10 * m))) →
        |gtAvgFinset (Fintype.piFinset fun j => gtIntegerPoints (B j)) (fun x =>
          ∏ i, gtTruncated (gtR k N.val) ((gtW (w N) : ℤ) * ((∑ j, L i j * x j) + b i) + (r i : ℤ)) ^ 2) /
          gtMainTerm k N.val (w N) ^ m - 1| < ε

theorem gtResidue_lf_of_claim_16 (h : claim_16) : gtResidueLFInput := by
  intro k m t hk hm ht
  obtain ⟨w₀,hw₀,hmajor⟩ := h k m t hk hm ht
  refine ⟨w₀,hw₀,?_⟩
  intro w hw hww ε hε
  filter_upwards [hmajor w hw hww ε hε] with N hN
  intro L b r B hr hL₁ hL₂ hL₃ hB
  choose c hc using (fun i => gtResidue_truncated_translate (gtW (w N)) (r i) (hr i) (gtR k N.val))
  have hF : (fun x : Fin t → ℤ => ∏ i,
      gtTruncated (gtR k N.val) ((gtW (w N) : ℤ) * ((∑ j, L i j * x j) + b i) + (r i : ℤ)) ^ 2) =
      (fun x : Fin t → ℤ => ∏ i,
      gtTruncated (gtR k N.val) ((gtW (w N) : ℤ) * ((∑ j, L i j * x j) + (b i+c i)) + 1) ^ 2) := by
    ext x
    apply Finset.prod_congr rfl
    intro i _
    rw [hc i]
    rw [add_assoc]
  rw [hF]
  exact hN L (fun i => b i+c i) B hL₁ hL₂ hL₃ hB

theorem gtResidue_interval_translate (I : Set ℝ) (s : ℝ) (h : gtInterval I s) (c : ℤ) :
    gtInterval ((fun y : ℝ => y+(c:ℝ)) '' I) s := by
  let e : ℝ ≃o ℝ := OrderIso.addRight (c:ℝ)
  let _ : Set.OrdConnected I := h.1
  change gtInterval (e '' I) s
  refine ⟨Set.ordConnected_image e, h.2.1.image e,
    e.bddAbove_image.mpr h.2.2.1, e.bddBelow_image.mpr h.2.2.2.1,?_⟩
  rw [← e.map_csSup' h.2.1 h.2.2.1, ← e.map_csInf' h.2.1 h.2.2.2.1]
  change s ≤ sSup I+(c:ℝ)-(sInf I+(c:ℝ))
  linarith [h.2.2.2.2]

theorem gtResidue_mem_integerPoints (I : Set ℝ) (h₁ : BddAbove I) (h₂ : BddBelow I) (z : ℤ) :
    z ∈ gtIntegerPoints I ↔ (z:ℝ) ∈ I := by
  classical
  unfold gtIntegerPoints
  constructor
  · exact fun hz => (Finset.mem_filter.mp hz).2
  · intro hz
    have hlo : (⌊sInf I⌋ : ℝ) ≤ (z:ℝ) := (Int.floor_le _).trans (csInf_le h₂ hz)
    have hhi : (z:ℝ) ≤ (⌈sSup I⌉ : ℝ) := (le_csSup h₁ hz).trans (Int.le_ceil _)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast hlo,by exact_mod_cast hhi⟩,hz⟩

theorem gtResidue_avg_translate (I : Set ℝ) (s : ℝ) (hI : gtInterval I s)
    (c : ℤ) (F : ℤ → ℝ) :
    gtAvgFinset (gtIntegerPoints ((fun y : ℝ => y+(c:ℝ)) '' I)) F =
      gtAvgFinset (gtIntegerPoints I) (fun x => F (x+c)) := by
  let e : ℤ ↪ ℤ := ⟨fun z => z+c, fun _ _ hab => add_right_cancel hab⟩
  let J := (fun y : ℝ => y+(c:ℝ)) '' I
  have hJ : gtInterval J s := gtResidue_interval_translate I s hI c
  have hmap : gtIntegerPoints J = (gtIntegerPoints I).map e := by
    ext z
    rw [gtResidue_mem_integerPoints J hJ.2.2.1 hJ.2.2.2.1, Finset.mem_map]
    constructor
    · rintro ⟨y,hy,hz⟩
      have hEq : y = ((z-c : ℤ) : ℝ) := by push_cast; linarith
      refine ⟨z-c,(gtResidue_mem_integerPoints I hI.2.2.1 hI.2.2.2.1 _).2 (hEq ▸ hy),?_⟩
      change z-c+c = z
      omega
    · rintro ⟨y,hy,hyz⟩
      have hh := (gtResidue_mem_integerPoints I hI.2.2.1 hI.2.2.2.1 _).1 hy
      change y+c = z at hyz
      refine ⟨(y:ℝ),hh,?_⟩
      change ((y:ℝ)+(c:ℝ)) = (z:ℝ)
      exact_mod_cast hyz
  change gtAvgFinset (gtIntegerPoints J) F = _
  rw [hmap,gtAvgFinset,Finset.card_map,Finset.sum_map]
  rfl

def gtResidueCorrInput : Prop :=
  ∀ (k m : ℕ), 3 ≤ k → 1 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ gtSlow fun w =>
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in gtPrimeLimit, ∀ (I : Set ℝ) (h : Fin m → ℤ) (r : ℕ),
      (gtW (w N)).Coprime r →
      gtInterval I (gtR k N.val ^ (10 * m)) → Function.Injective h →
        (∀ i, (h i).natAbs ≤ N.val ^ 2) →
        gtAvgFinset (gtIntegerPoints I) (fun x => ∏ i,
          gtTruncated (gtR k N.val) ((gtW (w N) : ℤ) * (x + h i) + (r : ℤ)) ^ 2) ≤
          (1 + ε) * gtMainTerm k N.val (w N) ^ m *
            ∏ p ∈ (gtDelta h).primeFactors, (1 + C * (p : ℝ) ^ (-(1 / 2 : ℝ)))

theorem gtResidue_corr_of_claim_17 (h : claim_17) : gtResidueCorrInput := by
  intro k m hk hm
  obtain ⟨C,hC,w₀,hw₀,hmajor⟩ := h k m hk hm
  refine ⟨C,hC,w₀,hw₀,?_⟩
  intro w hw hww ε hε
  filter_upwards [hmajor w hw hww ε hε] with N hN
  intro I h r hr hI hinj hh
  obtain ⟨c,hc⟩ := gtResidue_truncated_translate (gtW (w N)) r hr (gtR k N.val)
  let J := (fun y : ℝ => y+(c:ℝ)) '' I
  have hJ : gtInterval J (gtR k N.val ^ (10 * m)) := gtResidue_interval_translate I _ hI c
  have hineq := hN J h hJ hinj hh
  rw [gtResidue_avg_translate I _ hI c] at hineq
  convert hineq using 1
  congr 1
  ext x
  apply Finset.prod_congr rfl
  intro i _
  rw [hc (x+h i)]
  congr 3
  ring

noncomputable def gtResidueMajorant (k : ℕ) (w b : gtPrimeMod → ℕ) : gtWeights := by
  classical
  exact fun N x => if gtInBox k N.val (x.val : ℤ) then
    ((gtW (w N)).totient : ℝ) / (gtW (w N) : ℝ) *
      gtTruncated (gtR k N.val) ((gtW (w N) * x.val + b N : ℕ) : ℤ) ^ 2 / Real.log (gtR k N.val)
    else 1

theorem gtResidue_rExponent_pos (k : ℕ) (hk : 3 ≤ k) : 0 < gtRExponent k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  unfold gtRExponent
  positivity

theorem gtResidue_rExponent_lt_one (k : ℕ) (hk : 3 ≤ k) : gtRExponent k < 1 := by
  unfold gtRExponent
  have h3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk' : (0 : ℝ) < k := by linarith
  have hKpow : (1 : ℝ) ≤ 2 ^ (k + 4) := one_le_pow₀ (by norm_num)
  have hh : (k : ℝ) * 1 ≤ (k : ℝ) * 2 ^ (k + 4) := mul_le_mul_of_nonneg_left hKpow hk'.le
  apply (div_lt_iff₀ (mul_pos hk' (by positivity))).2
  linarith

theorem gtResidue_R_gt_one (k : ℕ) (hk : 3 ≤ k) (N : gtPrimeMod) : 1 < gtR k N.val := by
  have hNgt : (1 : ℝ) < (N.val : ℝ) := by exact_mod_cast N.property.one_lt
  unfold gtR
  simpa using Real.rpow_lt_rpow_of_exponent_lt hNgt (gtResidue_rExponent_pos k hk)

theorem gtResidue_majorant_nonneg (k : ℕ) (hk : 3 ≤ k) (w b : gtPrimeMod → ℕ) (N : gtPrimeMod)
    (x : gtMod N) : 0 ≤ gtResidueMajorant k w b N x := by
  unfold gtResidueMajorant
  split_ifs
  · exact div_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      (Real.log_pos (gtResidue_R_gt_one k hk N)).le
  · norm_num


theorem gtResidue_domination (k : ℕ) (hk : 3 ≤ k) :
    ∀ᶠ N in gtPrimeLimit, ∀ w b : gtPrimeMod → ℕ,
      gtW (w N) ≤ N.val → b N < gtW (w N) → ∀ n : gtMod N,
        gtInBox k N.val (n.val : ℤ) → Nat.Prime (gtW (w N)*n.val+b N) →
        gtScale k * ((gtW (w N)).totient / (gtW (w N) : ℝ)) *
          Real.log (↑(gtW (w N)*n.val+b N : ℕ)) ≤ gtResidueMajorant k w b N n := by
  have hε : 0 < gtEpsilon k := by unfold gtEpsilon; positivity
  have hNcast : Tendsto (fun N : gtPrimeMod => (N.val : ℝ)) gtPrimeLimit atTop :=
    tendsto_natCast_atTop_atTop.comp Filter.tendsto_comap
  have hgrow : ∀ᶠ N in gtPrimeLimit,
      1 / gtEpsilon k + 1 ≤ (N.val : ℝ) ^ (1 - gtRExponent k) :=
    (tendsto_atTop.1 ((tendsto_rpow_atTop (sub_pos.mpr (gtResidue_rExponent_lt_one k hk))).comp hNcast)) _
  filter_upwards [hgrow] with N hgrowN
  intro w b hWle hb n hn hp
  let W := gtW (w N)
  let p := W*n.val+b N
  let F : ℝ := (W.totient : ℝ)/W
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hNpos : (0 : ℝ) < N.val := by exact_mod_cast N.property.pos
  have hRgt : 1 < gtR k N.val := gtResidue_R_gt_one k hk N
  have hLogR : 0 < Real.log (gtR k N.val) := Real.log_pos hRgt
  have hRle : gtR k N.val < gtEpsilon k * N.val := by
    have hEquality : (N.val : ℝ) ^ (1 - gtRExponent k) = (N.val : ℝ) / gtR k N.val := by
      rw [Real.rpow_sub hNpos, Real.rpow_one, gtR]
    rw [hEquality] at hgrowN
    have ha : 1 / gtEpsilon k < (N.val : ℝ) / gtR k N.val := by linarith
    have hb := (lt_div_iff₀ (zero_lt_one.trans hRgt)).mp ha
    have hc := (div_lt_iff₀ hε).mp (show gtR k N.val / gtEpsilon k < (N.val : ℝ) by
      simpa [div_eq_mul_inv,mul_comm] using hb)
    linarith
  have hnp : (n.val : ℝ) ≤ p := by
    have h : n.val ≤ W*n.val := Nat.le_mul_of_pos_left _ (gtW_pos (w N))
    exact_mod_cast h.trans (Nat.le_add_right _ _)
  have hlower : gtR k N.val < (p : ℝ) := hRle.trans_le (by
    have h := hn.1
    push_cast at h
    exact h.trans hnp)
  have hupper : (p : ℝ) ≤ (N.val : ℝ)^2 := by
    have hnp : p ≤ N.val * N.val := by
      calc
        p ≤ N.val*n.val+N.val := Nat.add_le_add (Nat.mul_le_mul_right _ hWle) (hb.le.trans hWle)
        _ = N.val*(n.val+1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt n.val_lt)
    rw [pow_two]
    exact_mod_cast hnp
  have hlogp : Real.log (p : ℝ) ≤ 2 * Real.log (N.val : ℝ) := by
    simpa [Real.log_pow] using Real.log_le_log hp0 hupper
  have hRel : gtRExponent k = 2 * gtScale k := by
    unfold gtRExponent gtScale
    rw [show k + 5 = (k + 4) + 1 by omega, pow_succ]
    field_simp
    ring
  have hcomparison : gtScale k * Real.log (p : ℝ) ≤ Real.log (gtR k N.val) := by
    have hsc : 0 ≤ gtScale k := by unfold gtScale; positivity
    rw [gtR, Real.log_rpow hNpos, hRel]
    nlinarith [mul_le_mul_of_nonneg_left hlogp hsc]
  have htr := gtTruncated_prime (gtR k N.val) p hp hRgt.le hlower
  unfold gtResidueMajorant
  rw [ite_eq_left hn]
  change gtScale k*F*Real.log (p:ℝ) ≤ F * gtTruncated (gtR k N.val) (p:ℤ)^2 / Real.log (gtR k N.val)
  rw [htr,pow_two,← mul_assoc F,mul_div_cancel_right₀ _ hLogR.ne']
  calc
    _ = F * (gtScale k * Real.log (p : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcomparison hF

def gtResidueMajorantLF : Prop :=
  ∀ k : ℕ, 3 ≤ k → gtSlow fun w =>
    ∀ b : gtPrimeMod → ℕ, (∀ᶠ N in gtPrimeLimit, (gtW (w N)).Coprime (b N)) →
      gtLF (gtResidueMajorant k w b) (k*2^(k-1)) (3*k-4) k

def gtResidueMajorantCorr : Prop :=
  ∀ k : ℕ, 3 ≤ k → gtSlow fun w =>
    ∀ b : gtPrimeMod → ℕ,
      (∀ᶠ N in gtPrimeLimit, b N < gtW (w N) ∧ (gtW (w N)).Coprime (b N)) →
      gtCorr (gtResidueMajorant k w b) (2^(k-1))

theorem gtResidue_uniform_of_lf_corr (hLF : gtResidueMajorantLF) (hC : gtResidueMajorantCorr) :
    gtMainUniformMajorant := by
  intro k hk
  obtain ⟨u,hu,hU⟩ := hLF k hk
  obtain ⟨v,hv,hV⟩ := hC k hk
  let w₀ (N : gtPrimeMod) := min (gtWCap N) (min (u N) (v N))
  refine ⟨w₀,?_,?_⟩
  · apply tendsto_atTop.2
    intro B
    filter_upwards [gtWCap_tendsto.eventually_ge_atTop B,
      hu.eventually_ge_atTop B,hv.eventually_ge_atTop B] with N h₁ h₂ h₃
    exact le_min h₁ (le_min h₂ h₃)
  · intro w hw hww b hb
    have hu' : ∀ᶠ N in gtPrimeLimit, w N ≤ u N := hww.mono fun _ h =>
      h.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hv' : ∀ᶠ N in gtPrimeLimit, w N ≤ v N := hww.mono fun _ h =>
      h.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hcap : ∀ᶠ N in gtPrimeLimit, w N ≤ gtWCap N := hww.mono fun _ h => h.trans (min_le_left _ _)
    have hbcop := hb.mono fun _ h => h.2.symm
    have hν := hU w hw hu' b hbcop
    have hν' := hV w hw hv' b (hb.mono fun _ h => ⟨h.1,h.2.symm⟩)
    have hM : 1 ≤ k*2^(k-1) := Nat.mul_pos (by omega) (by positivity)
    have hm := gtSieveMean_of_LF hM (by omega) (by omega) hν
    refine ⟨gtResidueMajorant k w b,⟨⟨gtResidue_majorant_nonneg k hk w b,hm⟩,hν,hν'⟩,?_⟩
    filter_upwards [gtResidue_domination k hk,hcap,hb] with N h hW hb'
    exact h w b (gtW_le_of_le_cap N _ hW) hb'.1

theorem gtResidue_majorant_one (k : ℕ) (w : gtPrimeMod → ℕ) :
    gtResidueMajorant k w (fun _ => 1) = gtMajorant k w := rfl

theorem gtResidue_claim14_of_lf (h : gtResidueMajorantLF) : claim_14 := by
  intro k hk
  obtain ⟨u,hu,hU⟩ := h k hk
  refine ⟨u,hu,fun w hw hww => ?_⟩
  simpa only [gtResidue_majorant_one] using
    hU w hw hww (fun _ => 1) (Eventually.of_forall fun _ => Nat.coprime_one_right _)

theorem gtResidue_claim15_of_corr (h : gtResidueMajorantCorr) : claim_15 := by
  intro k hk
  obtain ⟨u,hu,hU⟩ := h k hk
  refine ⟨u,hu,fun w hw hww => ?_⟩
  have hb : ∀ᶠ N in gtPrimeLimit, 1 < gtW (w N) ∧ (gtW (w N)).Coprime 1 := by
    filter_upwards [hw.eventually_ge_atTop 2] with N hN
    have hmem : 2 ∈ (Finset.range (w N+1)).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Nat.prime_two⟩
    have hdvd : 2 ∣ gtW (w N) := Finset.dvd_prod_of_mem (fun p : ℕ => p) hmem
    exact ⟨Nat.le_of_dvd (gtW_pos _) hdvd,Nat.coprime_one_right _⟩
  simpa only [gtResidue_majorant_one] using
    hU w hw hww (fun _ => 1) hb

noncomputable def gt98Den {m t : ℕ} (a : Fin m → Fin t → ℚ) : ℕ :=
  ∏ i, ∏ j, (a i j).den

noncomputable def gt98Int {m t : ℕ} (a : Fin m → Fin t → ℚ) (i : Fin m) (j : Fin t) : ℤ :=
  (a i j).num * ↑(gt98Den a / (a i j).den)

theorem gt98Den_pos {m t : ℕ} (a : Fin m → Fin t → ℚ) : 0 < gt98Den a := by
  unfold gt98Den
  exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (a i j).den_pos

theorem gt98Den_dvd {m t : ℕ} (a : Fin m → Fin t → ℚ) (i : Fin m) (j : Fin t) :
    (a i j).den ∣ gt98Den a := by
  exact (Finset.dvd_prod_of_mem (fun j' => (a i j').den) (Finset.mem_univ j)).trans
    (Finset.dvd_prod_of_mem (fun i' => ∏ j', (a i' j').den) (Finset.mem_univ i))

theorem gt98Int_rat {m t : ℕ} (a : Fin m → Fin t → ℚ) (i : Fin m) (j : Fin t) :
    (gt98Int a i j : ℚ) = (gt98Den a : ℚ) * a i j := by
  have hd : ((a i j).den : ℚ) ≠ 0 := by exact_mod_cast (a i j).den_ne_zero
  have h := Nat.div_mul_cancel (gt98Den_dvd a i j)
  have h' := congrArg (fun n : ℕ => (n : ℚ)) h
  simp only [Nat.cast_mul] at h'
  unfold gt98Int
  simp only [Int.cast_mul, Int.cast_natCast]
  conv_rhs => rw [← (a i j).num_div_den]
  rw [← mul_div_assoc]
  apply (eq_div_iff hd).2
  calc
    ((a i j).num : ℚ) * ((gt98Den a / (a i j).den : ℕ) : ℚ) * (a i j).den
        = ((a i j).num : ℚ) * (((gt98Den a / (a i j).den : ℕ) : ℚ) * (a i j).den) := by ring
    _ = ((gt98Den a : ℚ) * (a i j).num) := by rw [h', mul_comm]

theorem gt98Int_nonzero {m t : ℕ} (a : Fin m → Fin t → ℚ)
    (ha : ∀ i, ∃ j, a i j ≠ 0) : ∀ i, ∃ j, gt98Int a i j ≠ 0 := by
  intro i
  obtain ⟨j, hj⟩ := ha i
  refine ⟨j, fun hz => ?_⟩
  have hd : (gt98Den a : ℚ) ≠ 0 := by exact_mod_cast (gt98Den_pos a).ne'
  apply mul_ne_zero hd hj
  rw [← gt98Int_rat, hz, Int.cast_zero]

theorem gt98Int_nonprop {m t : ℕ} (a : Fin m → Fin t → ℚ)
    (ha : ∀ i i', i ≠ i' → ∀ q : ℚ, ∃ j, a i j ≠ q * a i' j) :
    ∀ i i', i ≠ i' → ∀ q : ℚ, ∃ j, (gt98Int a i j : ℚ) ≠ q * (gt98Int a i' j : ℚ) := by
  intro i i' hij q
  obtain ⟨j, hj⟩ := ha i i' hij q
  refine ⟨j, fun h => ?_⟩
  have hd : (gt98Den a : ℚ) ≠ 0 := by exact_mod_cast (gt98Den_pos a).ne'
  apply hj
  apply mul_left_cancel₀ hd
  rw [gt98Int_rat, gt98Int_rat, mul_left_comm q] at h
  exact h

theorem gt98Int_mod {m t : ℕ} (a : Fin m → Fin t → ℚ) (N : gtPrimeMod)
    (hN : gt98Den a < N.val) (i : Fin m) (j : Fin t) :
    (gt98Int a i j : gtMod N) =
      ((a i j).num : gtMod N) / ((a i j).den : gtMod N) * (gt98Den a : gtMod N) := by
  have hden := Nat.le_of_dvd (gt98Den_pos a) (gt98Den_dvd a i j)
  have hd : ((a i j).den : gtMod N) ≠ 0 := by
    intro h
    have hh := congrArg (fun x : gtMod N => x.val) h
    rw [ZMod.val_natCast_of_lt (hden.trans_lt hN), ZMod.val_zero] at hh
    exact (a i j).den_ne_zero hh
  have h := Nat.div_mul_cancel (gt98Den_dvd a i j)
  have h' := congrArg (fun n : ℕ => (n : gtMod N)) h
  simp only [Nat.cast_mul] at h'
  unfold gt98Int
  simp only [Int.cast_mul, Int.cast_natCast]
  calc
    _ = (((a i j).num : gtMod N) * (gt98Den a / (a i j).den : ℕ)) := rfl
    _ = ((a i j).num : gtMod N) * (gt98Den a : gtMod N) / ((a i j).den : gtMod N) := by
      apply (eq_div_iff hd).2
      rw [mul_assoc, h']
    _ = _ := by rw [div_mul_eq_mul_div]

theorem gt98ClearDen {m t : ℕ} (a : Fin m → Fin t → ℚ) (N : gtPrimeMod)
    (hN : gt98Den a < N.val) (b : Fin m → gtMod N) (f : gtMod N → ℝ) :
    (gtAvg (Fin t → gtMod N) fun x => ∏ i,
      f ((∑ j, (((a i j).num : gtMod N) / ((a i j).den : gtMod N)) * x j) + b i))
    = gtAvg (Fin t → gtMod N) (fun x => ∏ i,
      f ((∑ j, (gt98Int a i j : gtMod N) * x j) + b i)) := by
  have hd : (gt98Den a : gtMod N) ≠ 0 := by
    intro h
    have hh := congrArg (fun x : gtMod N => x.val) h
    rw [ZMod.val_natCast_of_lt hN, ZMod.val_zero] at hh
    exact (gt98Den_pos a).ne' hh
  let e : (Fin t → gtMod N) ≃ (Fin t → gtMod N) :=
    Equiv.piCongrRight (fun _ => Equiv.mulLeft₀ (gt98Den a : gtMod N) hd)
  rw [← gtAvg_equiv e]
  congr 1
  funext x
  apply Finset.prod_congr rfl
  intro i _
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rw [gt98Int_mod a N hN]
  change (((a i j).num : gtMod N) / ((a i j).den : gtMod N)) *
      ((gt98Den a : gtMod N) * x j) = _
  rw [mul_assoc]


noncomputable def gtUSieve (k : ℕ) (N : gtPrimeMod) (w ρ : ℕ) (z : ℤ) : ℝ :=
  gtTruncated (gtR k N.val) ((gtW w : ℤ) * z + (ρ : ℤ))^2 / gtMainTerm k N.val w

theorem gtUNormalize (k : ℕ) (hk : 3 ≤ k) (N : gtPrimeMod) (w ρ : gtPrimeMod → ℕ)
    (x : gtMod N) (hx : gtInBox k N.val x.val) :
    gtResidueMajorant k w ρ N x = gtUSieve k N (w N) (ρ N) x.val := by
  have hW : (gtW (w N) : ℝ) ≠ 0 := by exact_mod_cast (gtW_pos (w N)).ne'
  have hφ : ((gtW (w N)).totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (gtW_pos (w N))).ne'
  have hN : (1 : ℝ) < N.val := by exact_mod_cast N.property.one_lt
  have hR : 1 < gtR k N.val := by
    unfold gtR
    simpa using Real.rpow_lt_rpow_of_exponent_lt hN (gt97Exponent_pos k hk)
  have hLog := (Real.log_pos hR).ne'
  simp only [gtResidueMajorant, hx, ite_true, Nat.cast_add, Nat.cast_mul, gtMainTerm, gtUSieve]
  field_simp

noncomputable def gt98Box (t H : ℕ) : Finset (Fin t → ℤ) :=
  Fintype.piFinset fun _ => gtIntegerPoints (Set.Icc (0 : ℝ) H)

theorem gt98Box_nonempty (t H : ℕ) : (gt98Box t H).Nonempty := by
  refine ⟨fun _ => 0, Fintype.mem_piFinset.mpr fun i => ?_⟩
  rw [gt97MemIntegerPoints _ _ (by positivity)]
  exact ⟨by norm_num, by positivity⟩

theorem gt98AvgConst {α : Type} (S : Finset α) (hS : S.Nonempty) (c : ℝ) :
    gtAvgFinset S (fun _ => c) = c := by
  unfold gtAvgFinset
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hx : (S.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hS
  field_simp

theorem gt98AvgMono {α : Type} (S : Finset α) (f g : α → ℝ)
    (h : ∀ x ∈ S, f x ≤ g x) :
    gtAvgFinset S f ≤ gtAvgFinset S g := by
  unfold gtAvgFinset
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum h) (by positivity)

theorem gt98AvgSum {α β : Type} [Fintype β] (S : Finset α) (f : β → α → ℝ) :
    gtAvgFinset S (fun x => ∑ j, f j x) = ∑ j, gtAvgFinset S (f j) := by
  unfold gtAvgFinset
  rw [← Finset.sum_div, Finset.sum_comm]

theorem gt98AvgDiv {α : Type} (S : Finset α) (f : α → ℝ) (c : ℝ) :
    gtAvgFinset S f / c = gtAvgFinset S (fun x => f x / c) := by
  unfold gtAvgFinset
  rw [div_right_comm (∑ x ∈ S, f x) (S.card : ℝ) c, ← Finset.sum_div]

theorem gt98Slow_all {ι : Type} [Fintype ι] (P : ι → (gtPrimeMod → ℕ) → Prop)
    (h : ∀ i, gtSlow (P i)) : gtSlow (fun w => ∀ i, P i w) := by
  classical
  have hand : ∀ s : Finset ι, gtSlow (fun w => ∀ i ∈ s, P i w) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        exact ⟨Subtype.val, Filter.tendsto_comap, fun _ _ _ i hi => (Finset.notMem_empty i hi).elim⟩
    | @insert i s hi ih =>
        obtain ⟨u, hu, hU⟩ := h i
        obtain ⟨v, hv, hV⟩ := ih
        refine ⟨fun N => min (u N) (v N), ?_, fun w hw hb j hj => ?_⟩
        · apply tendsto_atTop.2
          intro d
          filter_upwards [tendsto_atTop.1 hu d, tendsto_atTop.1 hv d] with N h₁ h₂
          exact le_min h₁ h₂
        · rcases Finset.mem_insert.mp hj with rfl | hj
          · exact hU w hw (hb.mono fun N hn => hn.trans (min_le_left _ _))
          · exact hV w hw (hb.mono fun N hn => hn.trans (min_le_right _ _)) j hj
  obtain ⟨u, hu, hU⟩ := hand Finset.univ
  exact ⟨u, hu, fun w hw hb i => hU w hw hb i (Finset.mem_univ i)⟩

def gtU98SliceBound (k r t : ℕ) (w : gtPrimeMod → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N in gtPrimeLimit,
    ∀ (L : Fin r → Fin t → ℤ) (b : Fin r → ℤ) (ρ : Fin r → ℕ) (B : Fin t → Set ℝ),
      (∀ i, (gtW (w N)).Coprime (ρ i)) →
      (∀ i j, |(L i j : ℝ)| ≤ Real.sqrt (w N) / 2) →
      (∀ i, ∃ j, L i j ≠ 0) →
      (∀ i i', i ≠ i' → ∀ q : ℚ, ∃ j, (L i j : ℚ) ≠ q * (L i' j : ℚ)) →
      (∀ j, gtInterval (B j) (gtR k N.val ^ (10 * r))) →
      |gtAvgFinset (Fintype.piFinset fun j => gtIntegerPoints (B j)) (fun x =>
        ∏ i, gtTruncated (gtR k N.val) ((gtW (w N) : ℤ) * ((∑ j, L i j * x j) + b i) + (ρ i : ℤ)) ^ 2) /
        gtMainTerm k N.val (w N) ^ r - 1| < ε

theorem gtU98SubsetBound (h16 : gtResidueLFInput) (k : ℕ) (hk : 3 ≤ k) (M t : ℕ)
    (ht : 0 < t) :
    gtSlow fun w => ∀ ε : ℝ, 0 < ε → ∀ᶠ N in gtPrimeLimit,
      ∀ (H m : ℕ), m ≤ M → gtR k N.val ^ (10 * M) ≤ H →
      ∀ (L : Fin m → Fin t → ℤ) (b : Fin m → ℤ) (ρ : ℕ),
        (gtW (w N)).Coprime ρ →
        (∀ i j, |(L i j : ℝ)| ≤ Real.sqrt (w N) / 2) →
        (∀ i, ∃ j, L i j ≠ 0) →
        (∀ i i', i ≠ i' → ∀ q : ℚ, ∃ j, (L i j : ℚ) ≠ q * (L i' j : ℚ)) →
        ∀ S : Finset (Fin m), |gtAvgFinset (gt98Box t H) (fun x =>
          ∏ i ∈ S, gtUSieve k N (w N) ρ ((∑ j, L i j * x j) + b i)) - 1| < ε := by
  classical
  let R := {r : Fin (M + 1) // 0 < r.val}
  have hsmall (r : R) : gtSlow (gtU98SliceBound k r.val.val t) :=
    h16 k r.val.val t hk r.property ht
  obtain ⟨u, hu, hU⟩ := gt98Slow_all (fun r : R => gtU98SliceBound k r.val.val t) hsmall
  refine ⟨u, hu, fun w hw hbound ε hε => ?_⟩
  have he := Filter.eventually_all.mpr fun r : R => hU w hw hbound r ε hε
  filter_upwards [he] with N hN
  intro H m hm hH L b ρ hCoprime hcoeff hnonzero hnonprop S
  by_cases hS : S.Nonempty
  · let e : Fin S.card ≃ ↥S := S.equivFin.symm
    have hcard : S.card ≤ M :=
      S.card_le_univ.trans (show Fintype.card (Fin m) ≤ M by simpa using hm)
    let r : R := ⟨⟨S.card, by omega⟩, Finset.card_pos.mpr hS⟩
    have hR : 1 ≤ gtR k N.val := by
      unfold gtR
      exact Real.one_le_rpow (by exact_mod_cast N.property.one_lt.le) (gt97Exponent_pos k hk).le
    have hI : gtInterval (Set.Icc (0 : ℝ) H) (gtR k N.val ^ (10 * S.card)) := by
      have hH₀ : (0 : ℝ) ≤ H := by positivity
      refine ⟨Set.ordConnected_Icc, Set.nonempty_Icc.mpr hH₀, bddAbove_Icc, bddBelow_Icc, ?_⟩
      rw [csInf_Icc hH₀, csSup_Icc hH₀, sub_zero]
      exact (pow_le_pow_right₀ hR (Nat.mul_le_mul_left _ hcard)).trans hH
    have hed := hN r (fun i => L (e i).val) (fun i => b (e i).val) (fun _ => ρ) (fun _ => Set.Icc 0 (H : ℝ))
      (fun _ => hCoprime)
      (fun i j => hcoeff _ _) (fun i => hnonzero _)
      (fun i i' hij q => hnonprop _ _ (fun h => hij (e.injective (Subtype.ext h))) q)
      (fun _ => hI)
    change |gtAvgFinset (gt98Box t H) (fun x =>
        ∏ i : Fin S.card, gtTruncated (gtR k N.val) ((gtW (w N) : ℤ) *
          ((∑ j, L (e i).val j * x j) + b (e i).val) + (ρ : ℤ))^2) /
        gtMainTerm k N.val (w N) ^ S.card - 1| < ε at hed
    rw [gt98AvgDiv] at hed
    have hp (x : Fin t → ℤ) :
        (∏ i : Fin S.card, gtTruncated (gtR k N.val) ((gtW (w N) : ℤ) *
          ((∑ j, L (e i).val j * x j) + b (e i).val) + (ρ : ℤ))^2) /
          gtMainTerm k N.val (w N) ^ S.card =
        ∏ i ∈ S, gtUSieve k N (w N) ρ ((∑ j, L i j * x j) + b i) := by
      have hd : (∏ _i : Fin S.card, gtMainTerm k N.val (w N)) =
          gtMainTerm k N.val (w N) ^ S.card := by simp
      rw [← hd, ← Finset.prod_div_distrib]
      change (∏ i : Fin S.card, gtUSieve k N (w N) ρ ((∑ j, L (e i).val j * x j) + b (e i).val)) = _
      rw [e.prod_comp (fun i : ↥S => gtUSieve k N (w N) ρ ((∑ j, L i.val j * x j) + b i.val))]
      exact Finset.prod_coe_sort S (fun i => gtUSieve k N (w N) ρ ((∑ j, L i j * x j) + b i))
    simpa only [hp] using hed
  · have hs : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simpa only [hs, Finset.prod_empty, gt98AvgConst _ (gt98Box_nonempty t H), sub_self, abs_zero] using hε

theorem gt98BadBox_bound {α : Type} {m : ℕ} (S : Finset α)
    (f : α → Fin m → Fin 3 → ℝ) (g : α → Fin m → ℝ)
    (hf : ∀ x ∈ S, ∀ i, 0 ≤ g x i ∧ g x i ≤ 1 + ∑ q, f x i q)
    (hprod : ∀ v : Fin m → Option (Fin 3),
      gtAvgFinset S (fun x => ∏ i, (v i).elim 1 (fun q => f x i q)) ≤ 2) :
    gtAvgFinset S (fun x => ∏ i, g x i) ≤ 2 * (4 : ℝ)^m := by
  classical
  have ht (x : α) (hx : x ∈ S) :
      (∏ i, g x i) ≤ ∑ v : Fin m → Option (Fin 3), ∏ i, (v i).elim 1 (fun q => f x i q) := by
    rw [← Fintype.prod_sum (fun (i : Fin m) (v : Option (Fin 3)) => v.elim 1 (fun q => f x i q))]
    simp only [Fintype.sum_option, Option.elim]
    gcongr with i
    · exact fun i _ => (hf x hx i).1
    · exact (hf x hx i).2
  calc
    _ ≤ gtAvgFinset S (fun x => ∑ v : Fin m → Option (Fin 3), ∏ i, (v i).elim 1 (fun q => f x i q)) :=
      gt98AvgMono _ _ _ ht
    _ = ∑ v : Fin m → Option (Fin 3), gtAvgFinset S (fun x =>
        ∏ i, (v i).elim 1 (fun q => f x i q)) := gt98AvgSum _ _
    _ ≤ ∑ _v : Fin m → Option (Fin 3), (2 : ℝ) := Finset.sum_le_sum fun v _ => hprod v
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

theorem gtUSieve_nonneg (k : ℕ) (hk : 3 ≤ k) (N : gtPrimeMod) (w ρ : ℕ) (z : ℤ) :
    0 ≤ gtUSieve k N w ρ z := by
  have hN : (1 : ℝ) < N.val := by exact_mod_cast N.property.one_lt
  have hR : 1 < gtR k N.val := by
    unfold gtR
    simpa using Real.rpow_lt_rpow_of_exponent_lt hN (gt97Exponent_pos k hk)
  have hlog := Real.log_nonneg hR.le
  unfold gtUSieve gtMainTerm
  positivity

theorem gt98Slope_abs {t H C : ℕ} {a x : Fin t → ℤ} (hx : x ∈ gt98Box t H)
    (ha : ∑ j, |a j| ≤ (C : ℤ)) :
    |∑ j, a j * x j| ≤ ((C * H : ℕ) : ℤ) := by
  have hb (j : Fin t) : 0 ≤ x j ∧ x j ≤ (H : ℤ) := by
    have h := Fintype.mem_piFinset.mp hx j
    rw [gt97MemIntegerPoints _ _ (by positivity)] at h
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  calc
    _ ≤ ∑ j, |a j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |a j| * x j := Finset.sum_congr rfl fun j _ => by
      rw [abs_mul, abs_of_nonneg (hb j).1]
    _ ≤ ∑ j, |a j| * (H : ℤ) := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hb j).2 (abs_nonneg _)
    _ = (∑ j, |a j|) * (H : ℤ) := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := by push_cast; exact mul_le_mul_of_nonneg_right ha (by positivity)

theorem gt98Val_safe (N : gtPrimeMod) (z : ℤ) (hz : 0 ≤ z) (hN : z < (N.val : ℤ)) :
    (((z : gtMod N).val : ℕ) : ℤ) = z := by
  rw [ZMod.val_intCast, Int.emod_eq_of_lt hz hN]

theorem gt98Val_shift (N : gtPrimeMod) (z : ℤ)
    (hlo : -(N.val : ℤ) ≤ z) (hhi : z < 2 * (N.val : ℤ)) :
    ∃ q : Fin 3, (((z : gtMod N).val : ℕ) : ℤ) =
      z + ((q.val : ℤ) - 1) * (N.val : ℤ) := by
  by_cases hz : z < 0
  · have hcast : ((z + (N.val : ℤ) : ℤ) : gtMod N) = (z : gtMod N) := by
      simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]
    refine ⟨2, ?_⟩
    have he := gt98Val_safe N (z + (N.val : ℤ)) (by omega) (by omega)
    rw [hcast] at he
    simpa using he
  · by_cases hN : z < (N.val : ℤ)
    · exact ⟨1, by simpa using gt98Val_safe N z (by omega) hN⟩
    · have hcast : ((z - (N.val : ℤ) : ℤ) : gtMod N) = (z : gtMod N) := by
        simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, sub_zero]
      refine ⟨0, ?_⟩
      have he := gt98Val_safe N (z - (N.val : ℤ)) (by omega) (by omega)
      rw [hcast] at he
      simpa [sub_eq_add_neg] using he

theorem gt98SameSide {x y c T : ℝ} (hfar : T < |x-c|) (hnear : |y-x| ≤ T) :
    (x < c ↔ y < c) ∧ (x ≤ c ↔ y ≤ c) := by
  have hpos := abs_nonneg (y-x)
  have h₁ := (abs_le.mp hnear).1
  have h₂ := (abs_le.mp hnear).2
  by_cases hc : x < c
  · rw [abs_of_neg (sub_neg.mpr hc)] at hfar
    have hy : y < c := by linarith only [hfar, h₂]
    simp [hc, hc.le, hy, hy.le]
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hc))] at hfar
    have hx : c < x := by linarith only [hfar, hnear, hpos]
    have hy : c < y := by linarith only [hfar, h₁]
    simp [hx.not_ge, hx.not_gt, hy.not_ge, hy.not_gt]

noncomputable def gt98Boundaries (k : ℕ) (N : gtPrimeMod) : Fin 4 → ℝ :=
  ![0, N.val, gtEpsilon k * N.val, 2 * gtEpsilon k * N.val]

open scoped Classical in
theorem gtU98Nice (k : ℕ) (hk : 3 ≤ k) (N : gtPrimeMod) (w ρ : gtPrimeMod → ℕ)
    (c : gtMod N) (a : ℤ) (T : ℕ) (ha : |a| ≤ (T : ℤ))
    (hfar : ∀ j : Fin 4, (T : ℝ) < |(c.val : ℝ) - gt98Boundaries k N j|) :
    gtResidueMajorant k w ρ N ((a : gtMod N) + c) =
      if gtInBox k N.val c.val then gtUSieve k N (w N) (ρ N) (a + c.val) else 1 := by
  classical
  let z : ℤ := a + c.val
  have hzreal : (z : ℝ) - (c.val : ℝ) = (a : ℝ) := by
    dsimp [z]
    push_cast
    ring
  have hg : |(z : ℝ) - (c.val : ℝ)| ≤ (T : ℝ) := by
    rw [hzreal]
    exact_mod_cast ha
  have hg₀ : 0 ≤ (z : ℝ) := by
    have hc : 0 ≤ (c.val : ℝ) := by positivity
    have hz := (gt98SameSide (hfar 0) hg).1
    have hp : ¬ (z : ℝ) < 0 := (by simpa [gt98Boundaries] using hz : (c.val : ℝ) < 0 ↔ (z : ℝ) < 0).not.mp hc.not_gt
    exact le_of_not_gt hp
  have hgN : (z : ℝ) < N.val := by
    have hz := (gt98SameSide (hfar 1) hg).1
    exact (by simpa [gt98Boundaries] using hz : (c.val : ℝ) < (N.val : ℝ) ↔ (z : ℝ) < N.val).mp
      (by exact_mod_cast ZMod.val_lt c)
  have hcast : (z : gtMod N) = (a : gtMod N) + c := by
    simp only [z, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hz := gt98Val_safe N z (by exact_mod_cast hg₀) (by exact_mod_cast hgN)
  rw [hcast] at hz
  have hbox : gtInBox k N.val ((a : gtMod N) + c).val ↔ gtInBox k N.val c.val := by
    unfold gtInBox
    rw [hz]
    have h₂ := (gt98SameSide (hfar 2) hg).1
    have h₃ := (gt98SameSide (hfar 3) hg).2
    have hl : (c.val : ℝ) < gtEpsilon k * N.val ↔ (z : ℝ) < gtEpsilon k * N.val := by
      simpa [gt98Boundaries] using h₂
    have hu : (c.val : ℝ) ≤ 2 * gtEpsilon k * N.val ↔ (z : ℝ) ≤ 2 * gtEpsilon k * N.val := by
      simpa [gt98Boundaries] using h₃
    rw [← not_lt, ← hl, not_lt, ← hu]
    rfl
  by_cases hc : gtInBox k N.val c.val
  · rw [ite_eq_left hc, gtUNormalize k hk N w ρ _ (hbox.mpr hc), hz]
  · simp only [gtResidueMajorant, ite_eq_right hc, ite_eq_right (hbox.not.mpr hc)]

theorem gtU98Any (k : ℕ) (hk : 3 ≤ k) (N : gtPrimeMod) (w ρ : gtPrimeMod → ℕ)
    (c : gtMod N) (a : ℤ) (T : ℕ) (ha : |a| ≤ (T : ℤ)) (hT : T < N.val) :
    0 ≤ gtResidueMajorant k w ρ N ((a : gtMod N) + c) ∧
      gtResidueMajorant k w ρ N ((a : gtMod N) + c) ≤
        1 + ∑ q : Fin 3, gtUSieve k N (w N) (ρ N) (a + c.val + ((q.val : ℤ) - 1) * (N.val : ℤ)) := by
  classical
  let z : ℤ := a + c.val
  have hs (q : Fin 3) :
      0 ≤ gtUSieve k N (w N) (ρ N) (a + c.val + ((q.val : ℤ) - 1) * (N.val : ℤ)) :=
    gtUSieve_nonneg k hk N (w N) (ρ N) _
  have hcast : (z : gtMod N) = (a : gtMod N) + c := by
    simp only [z, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
  by_cases hc : gtInBox k N.val ((a : gtMod N) + c).val
  · have hval : (c.val : ℤ) < (N.val : ℤ) := by exact_mod_cast ZMod.val_lt c
    have hlo : -(N.val : ℤ) ≤ z := by
      have hi := (abs_le.mp ha).1
      dsimp [z]
      omega
    have hhi : z < 2 * (N.val : ℤ) := by
      have hi := (abs_le.mp ha).2
      dsimp [z]
      omega
    obtain ⟨q, hq⟩ := gt98Val_shift N z hlo hhi
    rw [hcast] at hq
    rw [gtUNormalize k hk N w ρ _ hc, hq]
    change 0 ≤ gtUSieve k N (w N) (ρ N) _ ∧ gtUSieve k N (w N) (ρ N) _ ≤ 1 + _
    refine ⟨hs q, ?_⟩
    have hb := Finset.single_le_sum (f := fun q : Fin 3 =>
      gtUSieve k N (w N) (ρ N) (a + c.val + ((q.val : ℤ) - 1) * (N.val : ℤ)))
      (fun j _ => hs j) (Finset.mem_univ q)
    dsimp only [z]
    linarith only [hb]
  · simp only [gtResidueMajorant, ite_eq_right hc]
    have ht : 0 ≤ ∑ q : Fin 3, gtUSieve k N (w N) (ρ N)
      (a + c.val + ((q.val : ℤ) - 1) * (N.val : ℤ)) := Finset.sum_nonneg (fun j _ => hs j)
    exact ⟨by norm_num, by linarith only [ht]⟩

theorem gt98BoxShiftAvg (N : gtPrimeMod) {t H : ℕ} (f : (Fin t → gtMod N) → ℝ) :
    (gtAvg (Fin t → gtMod N) fun y =>
      gtAvgFinset (gt98Box t H) (fun x => f (y + fun j => (x j : gtMod N)))) =
      gtAvg (Fin t → gtMod N) f := by
  have hs : ((gt98Box t H).card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr (gt98Box_nonempty t H)
  have hm (x : Fin t → ℤ) :
      (∑ y : Fin t → gtMod N, f (y + fun j => (x j : gtMod N))) = ∑ y, f y :=
    Equiv.sum_comp (Equiv.addRight (fun j => (x j : gtMod N))) f
  unfold gtAvg gtAvgFinset
  simp only [← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [hm, Finset.sum_const, nsmul_eq_mul]
  congr 1
  field_simp

noncomputable def gt98Ind (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

theorem gt98Ind_nonneg (P : Prop) : 0 ≤ gt98Ind P := by
  unfold gt98Ind
  split <;> norm_num

noncomputable def gt98Band (N : gtPrimeMod) (T : ℕ) (s : ℝ) : Finset (gtMod N) := by
  classical
  exact Finset.univ.filter fun u => |(u.val : ℝ) - s| ≤ (T : ℝ)

theorem gt98Band_card (N : gtPrimeMod) (T : ℕ) (s : ℝ) :
    (gt98Band N T s).card ≤ 2 * T + 2 := by
  classical
  let A := Finset.Icc (⌊s⌋ - (T : ℤ)) (⌊s⌋ + (T : ℤ) + 1)
  have hcard : A.card = 2 * T + 2 := by
    dsimp [A]
    rw [Int.card_Icc]
    omega
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (gt97ValEmbedding N) _ (gt97ValEmbedding N).injective.injOn
  intro x hx
  have hx' : |(x.val : ℝ) - s| ≤ T := (Finset.mem_filter.mp hx).2
  have hle := Int.floor_le s
  have hlt := Int.lt_floor_add_one s
  have h₁ : (⌊s⌋ : ℝ) - (T : ℝ) ≤ (x.val : ℝ) := by linarith only [hle, (abs_le.mp hx').1]
  have h₂ : (x.val : ℝ) ≤ (⌊s⌋ : ℝ) + (T : ℝ) + 1 := by linarith only [hlt, (abs_le.mp hx').2]
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

theorem gt98BandAvg (N : gtPrimeMod) (T : ℕ) (s : ℝ) :
    (gtAvg (gtMod N) fun u => gt98Ind (|(u.val : ℝ) - s| ≤ (T : ℝ))) ≤
      ((2 * T + 2 : ℕ) : ℝ) / (N.val : ℝ) := by
  classical
  unfold gtAvg
  rw [ZMod.card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have ht : (∑ u : gtMod N, gt98Ind (|(u.val : ℝ) - s| ≤ (T : ℝ))) =
      ((gt98Band N T s).card : ℝ) := by
    simp [gt98Ind, gt98Band]
  rw [ht]
  exact_mod_cast gt98Band_card N T s

theorem gt98BadFrac (k : ℕ) (N : gtPrimeMod) {m t : ℕ} (T : ℕ)
    (L : Fin m → Fin t → gtMod N) (b : Fin m → gtMod N)
    (hL : ∀ i, ∃ j, L i j ≠ 0) :
    (gtAvg (Fin t → gtMod N) (fun y => gt98Ind
      (¬∀ i p, (T : ℝ) < |((gtLin (L i) y + b i).val : ℝ) - gt98Boundaries k N p|))) ≤
      ((m : ℝ) * 4) * (((2 * T + 2 : ℕ) : ℝ) / N.val) := by
  classical
  let A (i : Fin m) (p : Fin 4) (y : Fin t → gtMod N) :=
    gt98Ind (|((gtLin (L i) y + b i).val : ℝ) - gt98Boundaries k N p| ≤ (T : ℝ))
  have hbound (y : Fin t → gtMod N) :
      gt98Ind (¬∀ i p, (T : ℝ) < |((gtLin (L i) y + b i).val : ℝ) - gt98Boundaries k N p|) ≤
        ∑ i, ∑ p, A i p y := by
    by_cases h : ∀ i p, (T : ℝ) < |((gtLin (L i) y + b i).val : ℝ) - gt98Boundaries k N p|
    · rw [gt98Ind, ite_eq_right (not_not.mpr h)]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun p _ => gt98Ind_nonneg _
    · have h' := h
      push Not at h'
      obtain ⟨i, p, hp⟩ := h'
      have hp' : A i p y = 1 := by simp only [A, gt98Ind, ite_eq_left hp]
      rw [gt98Ind, ite_eq_left h, ← hp']
      exact (Finset.single_le_sum (f := fun p' => A i p' y)
          (fun p' _ => gt98Ind_nonneg _) (Finset.mem_univ p)).trans
        (Finset.single_le_sum (f := fun i' => ∑ p', A i' p' y)
          (fun i' _ => Finset.sum_nonneg fun p' _ => gt98Ind_nonneg _)
          (Finset.mem_univ i))
  have hrow (i : Fin m) (p : Fin 4) : gtAvg (Fin t → gtMod N) (A i p) ≤
      ((2 * T + 2 : ℕ) : ℝ) / N.val := by
    obtain ⟨j, hj⟩ := hL i
    exact (gtAvg_affine_uniform N (L i) (b i) j hj (fun z =>
      gt98Ind (|(z.val : ℝ) - gt98Boundaries k N p| ≤ (T : ℝ)))).le.trans
        (gt98BandAvg N T _)
  calc
    _ ≤ gtAvg (Fin t → gtMod N) (fun y => ∑ i, ∑ p, A i p y) :=
      gt98AvgMono _ _ _ (fun y _ => hbound y)
    _ = ∑ i, ∑ p, gtAvg (Fin t → gtMod N) (A i p) := by
      change gtAvgFinset Finset.univ _ = _
      rw [gt98AvgSum]
      exact Finset.sum_congr rfl (fun i _ => gt98AvgSum _ _)
    _ ≤ ∑ _i : Fin m, ∑ _p : Fin 4, (((2 * T + 2 : ℕ) : ℝ) / N.val) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun p _ => hrow i p
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num; ring

theorem gt98GlobalError {α : Type} [Fintype α] [Nonempty α] (F : α → ℝ) (Good : α → Prop)
    (B η : ℝ) (hη : 0 ≤ η) (hB : 0 ≤ B)
    (hF : ∀ y, 0 ≤ F y ∧ F y ≤ B) (hGood : ∀ y, Good y → |F y - 1| ≤ η) :
    |gtAvg α F - 1| ≤ η + (B + 1) * gtAvg α (fun y => gt98Ind (¬ Good y)) := by
  classical
  have hpt (y : α) : |F y - 1| ≤ η + (B + 1) * gt98Ind (¬ Good y) := by
    by_cases h : Good y
    · simpa [gt98Ind, h] using hGood y h
    · simp only [gt98Ind, h, not_false_eq_true, ite_true, mul_one]
      obtain ⟨h₁, h₂⟩ := hF y
      exact abs_le.mpr ⟨by linarith only [hη, hB, h₁], by linarith only [hη, h₂]⟩
  have hcard : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsum : gtAvg α F - 1 = gtAvg α (fun y => F y - 1) := by
    unfold gtAvg
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, sub_div]
    rw [div_self hcard]
  have hadd : (gtAvg α fun y => η + (B + 1) * gt98Ind (¬Good y)) =
      η + (B + 1) * gtAvg α (fun y => gt98Ind (¬Good y)) := by
    unfold gtAvg
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  rw [hsum, ← hadd]
  calc
    _ ≤ gtAvg α (fun y => |F y - 1|) := by
      unfold gtAvg
      rw [abs_div, abs_of_nonneg (show 0 ≤ (Fintype.card α : ℝ) by positivity)]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ _ := gt98AvgMono _ _ _ (fun y _ => hpt y)

theorem gt98AvgCongr {α : Type} (S : Finset α) (f g : α → ℝ) (h : ∀ x ∈ S, f x = g x) :
    gtAvgFinset S f = gtAvgFinset S g := by
  unfold gtAvgFinset
  rw [Finset.sum_congr rfl h]

noncomputable def gt98Psi (N : gtPrimeMod) {m t : ℕ} (L : Fin m → Fin t → ℤ)
    (b : Fin m → gtMod N) (i : Fin m) (y : Fin t → gtMod N) : gtMod N :=
  gtLin (fun j => (L i j : gtMod N)) y + b i

noncomputable def gtU98BoxMean (k : ℕ) (N : gtPrimeMod) (w ρ : gtPrimeMod → ℕ)
    {m t : ℕ} (H : ℕ) (L : Fin m → Fin t → ℤ) (b : Fin m → gtMod N) (y : Fin t → gtMod N) : ℝ :=
  gtAvgFinset (gt98Box t H) (fun x =>
    ∏ i, gtResidueMajorant k w ρ N (gt98Psi N L b i (y + fun j => (x j : gtMod N))))

def gt98Good (k : ℕ) (N : gtPrimeMod) {m t : ℕ} (T : ℕ)
    (L : Fin m → Fin t → ℤ) (b : Fin m → gtMod N) (y : Fin t → gtMod N) : Prop :=
  ∀ i p, (T : ℝ) < |((gt98Psi N L b i y).val : ℝ) - gt98Boundaries k N p|

theorem gtU98BoxMean_bounds (k : ℕ) (hk : 3 ≤ k) (N : gtPrimeMod) (w ρ : gtPrimeMod → ℕ)
    {m t H C : ℕ} (L : Fin m → Fin t → ℤ) (b : Fin m → gtMod N)
    (η : ℝ) (hη1 : η ≤ 1)
    (hL : ∀ i, ∑ j, |L i j| ≤ (C : ℤ))
    (hT : C * H < N.val)
    (hsub : ∀ (β : Fin m → ℤ) (S : Finset (Fin m)),
      |gtAvgFinset (gt98Box t H) (fun x =>
        ∏ i ∈ S, gtUSieve k N (w N) (ρ N) ((∑ j, L i j * x j) + β i)) - 1| < η) :
    (∀ y, 0 ≤ gtU98BoxMean k N w ρ H L b y ∧ gtU98BoxMean k N w ρ H L b y ≤ 2 * (4 : ℝ)^m) ∧
    (∀ y, gt98Good k N (C * H) L b y → |gtU98BoxMean k N w ρ H L b y - 1| ≤ η) := by
  classical
  let S := gt98Box t H
  let T := C * H
  let ψ := gt98Psi N L b
  let l (i : Fin m) := fun x : Fin t → ℤ => ∑ j, L i j * x j
  let G (y : Fin t → gtMod N) (x : Fin t → ℤ) (i : Fin m) :=
    gtResidueMajorant k w ρ N (ψ i (y + fun j => (x j : gtMod N)))
  let Good (y : Fin t → gtMod N) := ∀ i p, (T : ℝ) <
    |((ψ i y).val : ℝ) - gt98Boundaries k N p|
  let F := fun y => gtAvgFinset S (fun x => ∏ i, G y x i)
  let B := 2 * (4 : ℝ)^m
  have hψ (i : Fin m) (x : Fin t → ℤ) (y : Fin t → gtMod N) :
      ψ i (y + fun j => (x j : gtMod N)) = (l i x : gtMod N) + ψ i y := by
    simp only [ψ, gt98Psi, l, gtLin, Pi.add_apply, mul_add, Finset.sum_add_distrib, Int.cast_sum, Int.cast_mul]
    ring
  have hslope (i : Fin m) (x : Fin t → ℤ) (hx : x ∈ S) :
      |l i x| ≤ (T : ℤ) := gt98Slope_abs hx (hL i)
  have hall (y : Fin t → gtMod N) : 0 ≤ F y ∧ F y ≤ B := by
    let d (x : Fin t → ℤ) (i : Fin m) (q : Fin 3) :=
      gtUSieve k N (w N) (ρ N) (l i x + (ψ i y).val + ((q.val : ℤ) - 1) * (N.val : ℤ))
    have hp (x : Fin t → ℤ) (hx : x ∈ S) (i : Fin m) :
        0 ≤ G y x i ∧ G y x i ≤ 1 + ∑ q, d x i q := by
      simp only [G, hψ]
      exact gtU98Any k hk N w ρ (ψ i y) (l i x) T (hslope i x hx) hT
    constructor
    · unfold F gtAvgFinset
      exact div_nonneg (Finset.sum_nonneg fun x hx =>
        Finset.prod_nonneg fun i _ => (hp x hx i).1) (by positivity)
    · apply gt98BadBox_bound S d (G y) hp
      intro v
      let U : Finset (Fin m) := Finset.univ.filter fun i => (v i).isSome
      let β (i : Fin m) : ℤ := (ψ i y).val + ((((v i).getD 0).val : ℤ) - 1) * (N.val : ℤ)
      have hf (x : Fin t → ℤ) : (∏ i, (v i).elim 1 (fun q => d x i q)) =
          ∏ i ∈ U, gtUSieve k N (w N) (ρ N) (l i x + β i) := by
        rw [Finset.prod_filter]
        apply Finset.prod_congr rfl
        intro i _
        cases hs : v i <;> simp only [β, d, hs, Option.elim, Option.isSome, Option.getD,
          ite_true, ite_false, Bool.false_eq_true, add_assoc]
      have ht := (abs_lt.mp (hsub β U)).2
      simp only [hf]
      change gtAvgFinset (gt98Box t H) (fun x =>
        ∏ i ∈ U, gtUSieve k N (w N) (ρ N) ((∑ j, L i j * x j) + β i)) ≤ 2
      linarith only [ht, hη1]
  have hgood (y : Fin t → gtMod N) (hy : Good y) : |F y - 1| ≤ η := by
    let U : Finset (Fin m) := Finset.univ.filter fun i => gtInBox k N.val (ψ i y).val
    have hf (x : Fin t → ℤ) (hx : x ∈ S) :
        (∏ i, G y x i) = ∏ i ∈ U, gtUSieve k N (w N) (ρ N) (l i x + (ψ i y).val) := by
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro i _
      simp only [G, hψ]
      exact gtU98Nice k hk N w ρ (ψ i y) (l i x) T (hslope i x hx) (hy i)
    have he := gt98AvgCongr _ _ _ hf
    change |gtAvgFinset S (fun x => ∏ i, G y x i) - 1| ≤ η
    rw [he]
    exact (hsub (fun i => (ψ i y).val) U).le
  exact ⟨hall, hgood⟩

theorem gtU98Localize (k : ℕ) (hk : 3 ≤ k) (N : gtPrimeMod) (w ρ : gtPrimeMod → ℕ)
    {m t H C : ℕ} (L : Fin m → Fin t → ℤ) (b : Fin m → gtMod N)
    (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hL : ∀ i, ∑ j, |L i j| ≤ (C : ℤ))
    (hnz : ∀ i, ∃ j, (L i j : gtMod N) ≠ 0) (hT : C * H < N.val)
    (hsub : ∀ (β : Fin m → ℤ) (S : Finset (Fin m)),
      |gtAvgFinset (gt98Box t H) (fun x =>
        ∏ i ∈ S, gtUSieve k N (w N) (ρ N) ((∑ j, L i j * x j) + β i)) - 1| < η) :
    |(gtAvg (Fin t → gtMod N) (fun y =>
      ∏ i, gtResidueMajorant k w ρ N (gtLin (fun j => (L i j : gtMod N)) y + b i))) - 1| ≤
      η + (2 * (4 : ℝ)^m + 1) * ((m : ℝ) * 4) * (((2 * (C * H) + 2 : ℕ) : ℝ) / N.val) := by
  let T := C * H
  let F := gtU98BoxMean k N w ρ H L b
  let Good := gt98Good k N T L b
  let B := 2 * (4 : ℝ)^m
  obtain ⟨hall, hgood⟩ := gtU98BoxMean_bounds k hk N w ρ L b η hη1 hL hT hsub
  have hf := gt98GlobalError F Good B η hη.le (by positivity) hall hgood
  have hbad := gt98BadFrac k N T (fun i j => (L i j : gtMod N)) b hnz
  change gtAvg (Fin t → gtMod N) (fun y => gt98Ind (¬Good y)) ≤ _ at hbad
  have huv : (gtAvg (Fin t → gtMod N) F) =
      gtAvg (Fin t → gtMod N) (fun y => ∏ i, gtResidueMajorant k w ρ N (gt98Psi N L b i y)) :=
    gt98BoxShiftAvg (H := H) N (fun y => ∏ i, gtResidueMajorant k w ρ N (gt98Psi N L b i y))
  rw [huv] at hf
  have hmono := mul_le_mul_of_nonneg_left hbad (show 0 ≤ B + 1 by positivity)
  dsimp only [B, T] at hmono
  exact hf.trans (by
    rw [mul_assoc]
    exact add_le_add_right hmono η)

theorem gt98Exponent_mul (k : ℕ) (hk : 3 ≤ k) :
    gtRExponent k * ((10 * (k * 2^(k-1)) : ℕ) : ℝ) < 1 := by
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hpow : k + 4 = (k - 1) + 5 := by omega
  have hd : (k : ℝ) * 2^(k+4) = 32 * ((k : ℝ) * 2^(k-1)) := by
    rw [hpow, pow_add]
    norm_num
    ring
  unfold gtRExponent
  push_cast
  rw [div_mul_eq_mul_div, one_mul, hd]
  apply (div_lt_iff₀ (by positivity)).2
  have hh : 0 < (k : ℝ) * 2^(k-1) := by positivity
  linarith only [hh]

theorem gt98BoxLong (k : ℕ) (hk : 3 ≤ k) (D : ℕ) (hD : 0 < D) :
    ∀ᶠ N in gtPrimeLimit,
      gtR k N.val ^ (10 * (k * 2^(k-1))) ≤ (⌊(N.val : ℝ) / (D : ℝ)⌋₊ : ℝ) ∧
      (D : ℝ) ≤ N.val := by
  let M := 10 * (k * 2^(k-1))
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hNcast : Tendsto (fun N : gtPrimeMod => (N.val : ℝ)) gtPrimeLimit atTop :=
    tendsto_natCast_atTop_atTop.comp Filter.tendsto_comap
  have hExp : 0 < 1 - gtRExponent k * (M : ℝ) := sub_pos.mpr (gt98Exponent_mul k hk)
  have hg : ∀ᶠ N in gtPrimeLimit, 2 * (D : ℝ) ≤ (N.val : ℝ) ^ (1 - gtRExponent k * (M : ℝ)) :=
    (tendsto_atTop.1 ((tendsto_rpow_atTop hExp).comp hNcast)) _
  have hDlarge : ∀ᶠ N in gtPrimeLimit, 2 * (D : ℝ) ≤ N.val :=
    tendsto_atTop.1 hNcast _
  filter_upwards [hg, hDlarge] with N hN hDL
  have hn : 0 < (N.val : ℝ) := by exact_mod_cast N.property.pos
  let H := ⌊(N.val : ℝ) / (D : ℝ)⌋₊
  have hpow : gtR k N.val ^ M * (N.val : ℝ) ^ (1 - gtRExponent k * (M : ℝ)) = N.val := by
    unfold gtR
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le, ← Real.rpow_add hn, add_sub_cancel]
    exact Real.rpow_one _
  have hp := mul_le_mul_of_nonneg_left hN (show 0 ≤ gtR k N.val ^ M by unfold gtR; positivity)
  rw [hpow] at hp
  have hlt : (N.val : ℝ) / (D : ℝ) < (H : ℝ) + 1 := Nat.lt_floor_add_one _
  have h₂ : 2 ≤ (N.val : ℝ) / (D : ℝ) := (le_div_iff₀ hD').2 hDL
  have hl : (N.val : ℝ) / (2 * (D : ℝ)) ≤ (H : ℝ) := by
    rw [mul_comm, ← div_div]
    linarith only [hlt, h₂]
  exact ⟨((le_div_iff₀ (by positivity)).2 hp).trans hl, by linarith only [hDL, hD']⟩

theorem gt98_choose_radius (C : ℕ) (B ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℕ, C < D ∧ 0 < D ∧ B * (2 * (C : ℝ) + 2) / D < ε / 2 := by
  obtain ⟨D : ℕ, hD⟩ := exists_nat_gt
    (max ((C : ℝ) + 1) (B * (2 * (C : ℝ) + 2) / (ε / 2)))
  have hC : (C : ℝ) < (D : ℝ) := by linarith only [(le_max_left _ _).trans_lt hD]
  have hDpos : 0 < (D : ℝ) := lt_of_le_of_lt (by positivity : 0 ≤ (C : ℝ)) hC
  refine ⟨D, by exact_mod_cast hC, by exact_mod_cast hDpos, ?_⟩
  apply (div_lt_iff₀ hDpos).2
  rw [mul_comm (ε / 2) (D : ℝ)]
  exact (div_lt_iff₀ (by positivity : (0 : ℝ) < ε / 2)).1 ((le_max_right _ _).trans_lt hD)

theorem gt98_radius_bounds (N : gtPrimeMod) (C D : ℕ) (hC : C < D)
    (hND : (D : ℝ) ≤ N.val) :
    let H := ⌊(N.val : ℝ) / (D : ℝ)⌋₊
    C * H < N.val ∧ (((2 * (C * H) + 2 : ℕ) : ℝ) / N.val) ≤ (2 * (C : ℝ) + 2) / D := by
  let H := ⌊(N.val : ℝ) / (D : ℝ)⌋₊
  have hD : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hN : 0 < (N.val : ℝ) := by exact_mod_cast N.property.pos
  have hF : (H : ℝ) ≤ (N.val : ℝ) / D := Nat.floor_le (by positivity)
  have hT : (((C * H : ℕ) : ℝ)) ≤ (C : ℝ) * ((N.val : ℝ) / D) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hF (by positivity)
  have hratio : 0 < (N.val : ℝ) / D := by positivity
  have hC' : (C : ℝ) < (D : ℝ) := by exact_mod_cast hC
  have ht' := mul_lt_mul_of_pos_right hC' hratio
  rw [mul_div_cancel₀ _ hD.ne'] at ht'
  have hT' : C * H < N.val := by exact_mod_cast hT.trans_lt ht'
  refine ⟨hT', ?_⟩
  have hf : 1 ≤ (N.val : ℝ) / D := (le_div_iff₀ hD).2 (by simpa using hND)
  apply (div_le_iff₀ hN).2
  push_cast
  calc
    _ ≤ 2 * ((C : ℝ) * ((N.val : ℝ) / D)) + 2 := by
      have h := mul_le_mul_of_nonneg_left hT (by norm_num : (0 : ℝ) ≤ 2)
      push_cast at h
      linarith only [h]
    _ ≤ (2 * (C : ℝ) + 2) * ((N.val : ℝ) / D) := by nlinarith only [hf]
    _ = (2 * (C : ℝ) + 2) / D * (N.val : ℝ) := by ring

set_option maxHeartbeats 3000000 in
theorem gtULF_of_residue (h16 : gtResidueLFInput) :
    ∀ k : ℕ, 3 ≤ k → gtSlow fun w => ∀ ρ : gtPrimeMod → ℕ,
      (∀ᶠ N in gtPrimeLimit, (gtW (w N)).Coprime (ρ N)) →
      gtLF (gtResidueMajorant k w ρ) (k*2^(k-1)) (3*k-4) k := by
  classical
  intro k hk
  let M := k * 2^(k-1)
  let T := 3*k-4
  let J := {t : Fin (T + 1) // 0 < t.val}
  have hJ (t : J) := gtU98SubsetBound h16 k hk M t.val.val t.property
  obtain ⟨u, hu, hU⟩ := gt98Slow_all _ hJ
  refine ⟨u, hu, fun w hw hb ρ hCoprime => ?_⟩
  intro m t hm ht a ha hNon hProp ε hε
  have hlarge : ∀ᶠ N in gtPrimeLimit, k < N.val := (gtEventuallyPrime _).2 ⟨k+1, by omega⟩
  by_cases hm0 : m = 0
  · subst m
    filter_upwards [hlarge] with N hN
    refine ⟨hN, fun b => ?_⟩
    simpa only [Finset.univ_eq_empty, Finset.prod_empty, gtAvg_const, sub_self, abs_zero] using hε
  have ht0 : 0 < t := by
    obtain ⟨j, _⟩ := hNon (⟨0, by omega⟩ : Fin m)
    exact Nat.zero_lt_of_lt j.isLt
  let tj : J := ⟨⟨t, by omega⟩, ht0⟩
  let L := gt98Int a
  let C : ℕ := 1 + ∑ i, ∑ j, (L i j).natAbs
  have hLe (i : Fin m) : ∑ j, (L i j).natAbs ≤ C := by
    have hQ := Finset.single_le_sum (f := fun i => ∑ j, (L i j).natAbs)
      (fun i' _ => Nat.zero_le _) (Finset.mem_univ i)
    dsimp [C]
    omega
  have hCi (i : Fin m) : ∑ j, |L i j| ≤ (C : ℤ) := by
    have h := show ((∑ j, (L i j).natAbs : ℕ) : ℤ) ≤ (C : ℤ) by exact_mod_cast hLe i
    simpa only [Nat.cast_sum, Int.natCast_natAbs] using h
  have hCij (i : Fin m) (j : Fin t) : (L i j).natAbs ≤ C := by
    have hA := Finset.single_le_sum (f := fun j => (L i j).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    exact hA.trans (hLe i)
  have hLinNz := gt98Int_nonzero a hNon
  have hLinPr := gt98Int_nonprop a hProp
  let K : ℝ := (2 * (4 : ℝ)^m + 1) * ((m : ℝ) * 4)
  let η : ℝ := min (ε / 2) 1
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  obtain ⟨D, hCD, hD, hKD⟩ := gt98_choose_radius C K ε hε
  have hW4 : ∀ᶠ N in gtPrimeLimit, (2 * C)^2 ≤ w N := tendsto_atTop.1 hw _
  have hCden : ∀ᶠ N in gtPrimeLimit, C < N.val ∧ gt98Den a < N.val :=
    (gtEventuallyPrime _).2
      ⟨max C (gt98Den a) + 1, fun N hN => by
        have hmax : max C (gt98Den a) < N.val := Nat.lt_of_succ_le hN
        exact ⟨(le_max_left C (gt98Den a)).trans_lt hmax,
          (le_max_right C (gt98Den a)).trans_lt hmax⟩⟩
  have hB := hU w hw hb tj η hη
  filter_upwards [hlarge, hCden, hW4, gt98BoxLong k hk D hD, hB, hCoprime] with N hkN hCN hWN hDlong hNest hρ
  refine ⟨hkN, fun b => ?_⟩
  rw [gt98ClearDen a N hCN.2 b (gtResidueMajorant k w ρ N)]
  let H := ⌊(N.val : ℝ) / (D : ℝ)⌋₊
  have hrad := gt98_radius_bounds N C D hCD hDlong.2
  have hcoeff (i : Fin m) (j : Fin t) : |(L i j : ℝ)| ≤ Real.sqrt (w N) / 2 := by
    have hl : |(L i j : ℝ)| ≤ (C : ℝ) := by
      exact_mod_cast (show |L i j| ≤ (C : ℤ) by rw [← Int.natCast_natAbs]; exact_mod_cast hCij i j)
    have hZ : (2 * (C : ℝ))^2 ≤ (w N : ℝ) := by exact_mod_cast hWN
    have hs := Real.sqrt_le_sqrt hZ
    rw [Real.sqrt_sq (by positivity : 0 ≤ 2 * (C : ℝ))] at hs
    linarith only [hl, hs]
  have hcz (i : Fin m) : ∃ j, (L i j : gtMod N) ≠ 0 := by
    obtain ⟨j, hj⟩ := hLinNz i
    refine ⟨j, fun h => hj ?_⟩
    have hdvd := (CharP.intCast_eq_zero_iff (gtMod N) N.val (L i j)).1 h
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd
    simpa only [Int.natAbs_natCast] using (hCij i j).trans_lt hCN.1
  have hs (β : Fin m → ℤ) (S : Finset (Fin m)) :=
    hNest H m hm hDlong.1 L β (ρ N) hρ hcoeff hLinNz hLinPr S
  have hp := gtU98Localize k hk N w ρ L b η hη (min_le_right _ _) hCi hcz hrad.1 hs
  refine hp.trans_lt ?_
  have hP := mul_le_mul_of_nonneg_left hrad.2 (show 0 ≤ K by positivity)
  have hη2 : η ≤ ε/2 := min_le_left _ _
  have hfd : K * ((2 * (C : ℝ) + 2) / (D : ℝ)) = K * (2 * (C : ℝ) + 2) / D :=
    (mul_div_assoc _ _ _).symm
  rw [hfd] at hP
  change η + K * (((2 * (C * H) + 2 : ℕ) : ℝ) / N.val) < ε
  linarith only [hP, hKD, hη2]

theorem gtULF_of_claim16 (h16 : claim_16) : gtResidueMajorantLF :=
  gtULF_of_residue (gtResidue_lf_of_claim_16 h16)

theorem gt98_of_goldston_yildirim (h16 : claim_16) : claim_14 :=
  gtResidue_claim14_of_lf (gtULF_of_claim16 h16)

noncomputable def gt910Euler (C : ℝ) (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, (1 + C * (p : ℝ)^(-(1/2 : ℝ)))

theorem gt910Euler_one_le {C : ℝ} (hC : 0 ≤ C) (n : ℕ) : 1 ≤ gt910Euler C n := by
  unfold gt910Euler
  exact Finset.one_le_prod₀ fun p _ => le_add_of_nonneg_right (by positivity)

theorem gt910Euler_mono {C D : ℝ} (hC : 0 ≤ C) (hCD : C ≤ D) (n : ℕ) :
    gt910Euler C n ≤ gt910Euler D n := by
  unfold gt910Euler
  gcongr with p hp

theorem gt910Euler_mul {C : ℝ} (hC : 0 ≤ C) (a b : ℕ) :
    gt910Euler C (a*b) ≤ gt910Euler C a * gt910Euler C b := by
  by_cases hA : a = 0
  · subst a
    have hzero : gt910Euler C 0 = 1 := by simp [gt910Euler]
    simpa only [Nat.zero_mul, hzero, one_mul] using gt910Euler_one_le hC b
  by_cases hB : b = 0
  · subst b
    have hzero : gt910Euler C 0 = 1 := by simp [gt910Euler]
    simpa only [Nat.mul_zero, hzero, mul_one] using gt910Euler_one_le hC a
  let f := fun p : ℕ => 1 + C * (p : ℝ)^(-(1/2 : ℝ))
  have hh : 1 ≤ ∏ p ∈ a.primeFactors ∩ b.primeFactors, f p :=
    Finset.one_le_prod₀ (fun p _ => by dsimp [f]; exact le_add_of_nonneg_right (by positivity))
  unfold gt910Euler
  rw [Nat.primeFactors_mul hA hB, ← Finset.prod_union_inter]
  exact (mul_one _).symm.le.trans
    (mul_le_mul_of_nonneg_left hh (Finset.prod_nonneg fun p _ => by positivity))

theorem gt910Euler_prod {ι : Type} {C : ℝ} (hC : 0 ≤ C) (S : Finset ι) (f : ι → ℕ) :
    gt910Euler C (∏ i ∈ S, f i) ≤ ∏ i ∈ S, gt910Euler C (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [gt910Euler]
  | @insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (gt910Euler_mul hC _ _).trans
        (mul_le_mul_of_nonneg_left ih (zero_le_one.trans (gt910Euler_one_le hC _)))

theorem gt910Prod_to_sum {ι : Type} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    (h₀ : ∀ i ∈ s, 1 ≤ f i) (P : ℕ) (hP : s.card ≤ P) :
    (∏ i ∈ s, f i) ≤ ∑ i ∈ s, f i ^ P := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s f hs
  calc
    _ ≤ ∏ _j ∈ s, f i := Finset.prod_le_prod₀ (fun j hj => zero_le_one.trans (h₀ j hj)) hmax
    _ = f i ^ s.card := Finset.prod_const _
    _ ≤ f i ^ P := pow_le_pow_right₀ (h₀ i hi) hP
    _ ≤ _ := Finset.single_le_sum (fun j hj => pow_nonneg (zero_le_one.trans (h₀ j hj)) _) hi

theorem gt910Pairs_nonempty {m : ℕ} (hm : 1 < m) : (gtPairs m).Nonempty := by
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  exact ⟨(i,j), by simp [gtPairs, i, j]⟩

theorem gt910Euler_delta {m : ℕ} (hm : 1 < m) (h : Fin m → ℤ)
    {C : ℝ} (hC : 0 ≤ C) (P : ℕ) (hP : m*m ≤ P) :
    gt910Euler C (gtDelta h) ≤
      ∑ ij ∈ gtPairs m, gt910Euler C (h ij.1 - h ij.2).natAbs ^ P := by
  have hc : (gtPairs m).card ≤ m*m := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using Finset.card_le_univ (gtPairs m)
  exact (gt910Euler_prod hC _ _).trans
    (gt910Prod_to_sum _ (gt910Pairs_nonempty hm) _ (fun _ _ => gt910Euler_one_le hC _) P (hc.trans hP))

noncomputable def gt910Lift (N : gtPrimeMod) (z : gtMod N) (q : Fin 4) : ℤ :=
  (z.val : ℤ) + ((q.val : ℤ) - 2) * (N.val : ℤ)

theorem gt910Lift_complete (N : gtPrimeMod) (d : ℤ)
    (hlo : -2 * (N.val : ℤ) ≤ d) (hhi : d < 2 * (N.val : ℤ)) :
    ∃ q : Fin 4, gt910Lift N (d : gtMod N) q = d := by
  have hN : (0 : ℤ) < N.val := by exact_mod_cast N.property.pos
  have he (a : ℤ) : ((d + a * (N.val : ℤ) : ℤ) : gtMod N) = (d : gtMod N) := by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, add_zero]
  by_cases h₀ : d < -(N.val : ℤ)
  · have h := gt98Val_safe N (d + 2 * (N.val : ℤ)) (by omega) (by omega)
    rw [he] at h
    refine ⟨0, ?_⟩
    change (((d : gtMod N).val : ℕ) : ℤ) + (0-2) * (N.val : ℤ) = d
    omega
  by_cases h₁ : d < 0
  · have h := gt98Val_safe N (d + 1 * (N.val : ℤ)) (by omega) (by omega)
    rw [he] at h
    refine ⟨1, ?_⟩
    change (((d : gtMod N).val : ℕ) : ℤ) + (1-2) * (N.val : ℤ) = d
    omega
  by_cases h₂ : d < (N.val : ℤ)
  · have h := gt98Val_safe N d (by omega) h₂
    exact ⟨2, by simpa [gt910Lift] using h⟩
  · have h := gt98Val_safe N (d + (-1) * (N.val : ℤ)) (by omega) (by omega)
    rw [he] at h
    refine ⟨3, ?_⟩
    change (((d : gtMod N).val : ℕ) : ℤ) + (3-2) * (N.val : ℤ) = d
    omega

noncomputable def gt910PairWeight (C : ℝ) (P : ℕ) (N : gtPrimeMod) (z : gtMod N) : ℝ :=
  ∑ q : Fin 4, gt910Euler C (gt910Lift N z q).natAbs ^ P

theorem gt910PairWeight_one_le {C : ℝ} (hC : 0 ≤ C) (P : ℕ)
    (N : gtPrimeMod) (z : gtMod N) : 1 ≤ gt910PairWeight C P N z := by
  unfold gt910PairWeight
  calc
    _ ≤ gt910Euler C (gt910Lift N z 0).natAbs^P := one_le_pow₀ (gt910Euler_one_le hC _)
    _ ≤ _ := Finset.single_le_sum (f := fun q => gt910Euler C (gt910Lift N z q).natAbs^P)
      (fun q _ => pow_nonneg (zero_le_one.trans (gt910Euler_one_le hC _)) _) (Finset.mem_univ 0)

theorem gt910PairWeight_gt {C : ℝ} (hC : 0 ≤ C) (P : ℕ) (N : gtPrimeMod)
    (d : ℤ) (hlo : -2 * (N.val : ℤ) ≤ d) (hhi : d < 2 * (N.val : ℤ)) :
    gt910Euler C d.natAbs ^ P ≤ gt910PairWeight C P N (d : gtMod N) := by
  obtain ⟨q, hq⟩ := gt910Lift_complete N d hlo hhi
  calc
    _ = gt910Euler C (gt910Lift N (d : gtMod N) q).natAbs ^ P := by rw [hq]
    _ ≤ _ := Finset.single_le_sum (f := fun q => gt910Euler C (gt910Lift N (d : gtMod N) q).natAbs^P)
      (fun q _ => pow_nonneg (zero_le_one.trans (gt910Euler_one_le hC _)) _) (Finset.mem_univ q)

def gt910Shift (N : gtPrimeMod) (z : gtMod N) (q : Fin 2) : ℤ :=
  (z.val : ℤ) - (q.val : ℤ) * (N.val : ℤ)

theorem gt910Shift_cast (N : gtPrimeMod) (z : gtMod N) (q : Fin 2) :
    (gt910Shift N z q : gtMod N) = z := by
  simp only [gt910Shift, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
    ZMod.natCast_self, mul_zero, sub_zero]

theorem gt910Shift_small (N : gtPrimeMod) (z : gtMod N) (q : Fin 2) :
    -(N.val : ℤ) ≤ gt910Shift N z q ∧ gt910Shift N z q < (N.val : ℤ) := by
  have hz : (z.val : ℤ) < (N.val : ℤ) := by exact_mod_cast ZMod.val_lt z
  have hq := q.isLt
  unfold gt910Shift
  interval_cases h : q.val <;> push_cast <;> omega

theorem gtU910Majorant_le (k : ℕ) (hk : 3 ≤ k) (w ρ : gtPrimeMod → ℕ) (N : gtPrimeMod)
    (x z : gtMod N) : 0 ≤ gtResidueMajorant k w ρ N (x + z) ∧
      gtResidueMajorant k w ρ N (x + z) ≤
        1 + ∑ q : Fin 2, gtUSieve k N (w N) (ρ N) ((x.val : ℤ) + gt910Shift N z q) := by
  classical
  have hs (q : Fin 2) :
      0 ≤ gtUSieve k N (w N) (ρ N) ((x.val : ℤ) + gt910Shift N z q) := gtUSieve_nonneg k hk _ _ _ _
  by_cases h : gtInBox k N.val (x + z).val
  · have hx : (x.val : ℤ) < (N.val : ℤ) := by exact_mod_cast ZMod.val_lt x
    have hz : (z.val : ℤ) < (N.val : ℤ) := by exact_mod_cast ZMod.val_lt z
    have hrepr : ∃ q : Fin 2, ((x+z).val : ℤ) = (x.val : ℤ) + gt910Shift N z q := by
      have hcast (q : Fin 2) : (((x.val : ℤ) + gt910Shift N z q : ℤ) : gtMod N) = x+z := by
        simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, gt910Shift_cast]
      by_cases hu : (x.val : ℤ) + (z.val : ℤ) < (N.val : ℤ)
      · refine ⟨0, ?_⟩
        have hz := gt98Val_safe N ((x.val : ℤ) + gt910Shift N z 0) (by
          change 0 ≤ (x.val : ℤ) + ((z.val : ℤ) - 0 * (N.val : ℤ))
          omega) (by change (x.val : ℤ) + ((z.val : ℤ) - 0 * (N.val : ℤ)) < (N.val : ℤ); omega)
        simpa only [hcast] using hz
      · refine ⟨1, ?_⟩
        have hz := gt98Val_safe N ((x.val : ℤ) + gt910Shift N z 1)
          (by change 0 ≤ (x.val : ℤ) + ((z.val : ℤ) - 1 * (N.val : ℤ)); omega)
          (by change (x.val : ℤ) + ((z.val : ℤ) - 1 * (N.val : ℤ)) < (N.val : ℤ); omega)
        simpa only [hcast] using hz
    obtain ⟨q, hq⟩ := hrepr
    rw [gtUNormalize k hk N w ρ (x+z) h, hq]
    change 0 ≤ gtUSieve k N (w N) (ρ N) ((x.val : ℤ) + gt910Shift N z q) ∧ _
    refine ⟨hs q, ?_⟩
    have hh := Finset.single_le_sum (f := fun q =>
      gtUSieve k N (w N) (ρ N) ((x.val : ℤ) + gt910Shift N z q)) (fun q _ => hs q) (Finset.mem_univ q)
    change gtUSieve k N (w N) (ρ N) ((x.val : ℤ) + gt910Shift N z q) ≤ _
    linarith only [hh]
  · rw [gtResidueMajorant, ite_eq_right h]
    have hnon : 0 ≤ ∑ q : Fin 2, gtUSieve k N (w N) (ρ N) ((x.val : ℤ) + gt910Shift N z q) :=
      Finset.sum_nonneg fun q _ => hs q
    exact ⟨by norm_num, by linarith only [hnon]⟩

theorem gt910IntegerUniverse (N : gtPrimeMod) :
    (Finset.univ : Finset (gtMod N)).map (gt97ValEmbedding N) =
      gtIntegerPoints (Set.Icc (0 : ℝ) ((N.val : ℝ) - 1)) := by
  classical
  have hN : (1 : ℝ) ≤ N.val := by exact_mod_cast N.property.one_lt.le
  ext z
  rw [Finset.mem_map, gt97MemIntegerPoints _ _ (sub_nonneg.mpr hN)]
  constructor
  · rintro ⟨x, _, rfl⟩
    have hx := Nat.le_sub_one_of_lt (ZMod.val_lt x)
    have he : ((N.val - 1 : ℕ) : ℝ) = (N.val : ℝ) - 1 := by
      exact Nat.cast_sub N.property.one_lt.le
    change (0 : ℝ) ≤ ((x.val : ℤ) : ℝ) ∧ ((x.val : ℤ) : ℝ) ≤ (N.val : ℝ) - 1
    push_cast
    refine ⟨by positivity, ?_⟩
    rw [← he]
    exact_mod_cast hx
  · intro h
    have h0 : 0 ≤ z := by exact_mod_cast h.1
    have hpos : (z : ℝ) < N.val := by linarith only [h.2]
    have hz : z < (N.val : ℤ) := by exact_mod_cast hpos
    exact ⟨(z : gtMod N), Finset.mem_univ _, gt98Val_safe N z h0 hz⟩

theorem gt910AvgLift (N : gtPrimeMod) (f : ℤ → ℝ) :
    (gtAvg (gtMod N) fun x => f (x.val : ℤ)) =
      gtAvgFinset (gtIntegerPoints (Set.Icc (0 : ℝ) ((N.val : ℝ)-1))) f := by
  rw [← gt910IntegerUniverse N]
  simp only [gtAvgFinset, Finset.sum_map, Finset.card_map, Finset.card_univ, gtAvg]
  rfl

def gtU910Slice (k r : ℕ) (C : ℝ) (w : gtPrimeMod → ℕ) : Prop :=
  ∀ᶠ N in gtPrimeLimit, ∀ (ρ : ℕ) (h : Fin r → ℤ),
    (gtW (w N)).Coprime ρ →
    Function.Injective h → (∀ i, (h i).natAbs ≤ N.val) →
    (gtAvg (gtMod N) fun x => ∏ i, gtUSieve k N (w N) ρ ((x.val : ℤ) + h i)) ≤
      2 * gt910Euler C (gtDelta h)

theorem gtU910Slice_of_residue (h17 : gtResidueCorrInput) (k r : ℕ) (hk : 3 ≤ k) (hr : 1 ≤ r)
    (hrM : r ≤ 2^(k-1)) : ∃ C : ℝ, 0 ≤ C ∧ gtSlow (gtU910Slice k r C) := by
  obtain ⟨C, hC, u, hu, h⟩ := h17 k r hk hr
  refine ⟨C, hC, u, hu, fun w hw hcap => ?_⟩
  filter_upwards [h w hw hcap 1 (by norm_num), gt98BoxLong k hk 2 (by decide)] with N hEst hlong
  intro ρ a hCoprime ha hSmall
  have hR₁ : 1 ≤ gtR k N.val := by
    unfold gtR
    exact Real.one_le_rpow (by exact_mod_cast N.property.one_lt.le) (gt97Exponent_pos k hk).le
  have hN₁ : (1 : ℝ) ≤ (N.val : ℝ) := by exact_mod_cast N.property.one_lt.le
  let I := Set.Icc (0 : ℝ) ((N.val : ℝ)-1)
  have hI : gtInterval I (gtR k N.val ^ (10*r)) := by
    have he : (0 : ℝ) ≤ (N.val : ℝ)-1 := sub_nonneg.mpr hN₁
    refine ⟨Set.ordConnected_Icc, Set.nonempty_Icc.mpr he, bddAbove_Icc, bddBelow_Icc, ?_⟩
    dsimp only [I]
    rw [csInf_Icc he, csSup_Icc he, sub_zero]
    have hr' : r ≤ k*2^(k-1) := hrM.trans (Nat.le_mul_of_pos_left _ (by omega))
    apply (pow_le_pow_right₀ hR₁ (Nat.mul_le_mul_left _ hr')).trans
    apply hlong.1.trans
    have hn : (2 : ℝ) ≤ N.val := by exact_mod_cast N.property.two_le
    exact (Nat.floor_le (by positivity : 0 ≤ (N.val : ℝ)/(2 :ℝ))).trans (by linarith only [hn])
  have hs i : (a i).natAbs ≤ N.val^2 := (hSmall i).trans (by nlinarith [N.property.two_le])
  have H := hEst I a ρ hCoprime hI ha hs
  have hc : 0 < gtMainTerm k N.val (w N) := by
    have hlog := Real.log_pos (show 1 < gtR k N.val by
      unfold gtR
      exact Real.one_lt_rpow (by exact_mod_cast N.property.one_lt) (gt97Exponent_pos k hk))
    have hwpos : (0 : ℝ) < (gtW (w N) : ℝ) := by exact_mod_cast gtW_pos (w N)
    have htpos : 0 < ((gtW (w N)).totient : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr (gtW_pos (w N)))
    unfold gtMainTerm
    positivity
  let F (y : ℤ) := ∏ i, gtTruncated (gtR k N.val) ((gtW (w N) : ℤ) * (y+a i) + (ρ : ℤ))^2
  have hdiv (y : ℤ) : (∏ i, gtUSieve k N (w N) ρ (y+a i)) =
      F y / gtMainTerm k N.val (w N)^r := by
    unfold F gtUSieve
    rw [Finset.prod_div_distrib]
    simp
  simp only [hdiv]
  rw [gt910AvgLift N (fun y => F y / gtMainTerm k N.val (w N)^r), ← gt98AvgDiv]
  apply (div_le_iff₀ (pow_pos hc _)).2
  convert H using 1
  unfold gt910Euler
  ring

theorem gtU910Slice_mono (k r : ℕ) {C D : ℝ} (hC : 0 ≤ C) (hCD : C ≤ D)
    (w : gtPrimeMod → ℕ) (h : gtU910Slice k r C w) : gtU910Slice k r D w := by
  filter_upwards [h] with N hN
  intro ρ a hc hi hl
  exact (hN ρ a hc hi hl).trans (mul_le_mul_of_nonneg_left (gt910Euler_mono hC hCD _) (by norm_num))

theorem gt910Shift_abs (N : gtPrimeMod) (z : gtMod N) (q : Fin 2) :
    (gt910Shift N z q).natAbs ≤ N.val := by
  have hs := gt910Shift_small N z q
  obtain ⟨h₁, h₂⟩ := hs
  have habs : |gt910Shift N z q| ≤ (N.val : ℤ) := abs_le.mpr ⟨h₁, h₂.le⟩
  rw [← Int.natCast_natAbs] at habs
  exact_mod_cast habs

set_option maxHeartbeats 1500000 in
theorem gtU910Distinct_of_residue (h17 : gtResidueCorrInput) (k m : ℕ) (hk : 3 ≤ k)
    (hm : 1 < m) (hmM : m ≤ 2^(k-1)) :
    ∃ C : ℝ, 0 ≤ C ∧ gtSlow fun w => ∀ᶠ N in gtPrimeLimit,
      ∀ (ρ : gtPrimeMod → ℕ) (h : Fin m → gtMod N), (gtW (w N)).Coprime (ρ N) → Function.Injective h →
        (gtAvg (gtMod N) fun x => ∏ i, gtResidueMajorant k w ρ N (x+h i)) ≤
          (2 * (3 : ℝ)^m) * ∑ ij ∈ gtPairs m, gt910PairWeight C (m*m) N (h ij.1 - h ij.2) := by
  classical
  let J := {r : Fin (m+1) // 0 < r.val}
  have hex (r : J) := gtU910Slice_of_residue h17 k r.val.val hk r.property
    ((Nat.lt_succ_iff.mp r.val.isLt).trans hmM)
  choose C hC hSlow using hex
  let D : ℝ := ∑ r, C r
  have hD : 0 ≤ D := Finset.sum_nonneg fun r _ => hC r
  refine ⟨D, hD, ?_⟩
  obtain ⟨u, hu, hU⟩ := gt98Slow_all (fun r : J => gtU910Slice k r.val.val (C r)) hSlow
  refine ⟨u, hu, fun w hw hwu => ?_⟩
  have he := Filter.eventually_all.mpr fun r : J => gtU910Slice_mono k r.val.val
    (hC r) (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ r)) w (hU w hw hwu r)
  filter_upwards [he] with N hN ρ h hCoprime hInjective
  let g (x : gtMod N) (i : Fin m) (q : Fin 2) :=
    gtUSieve k N (w N) (ρ N) ((x.val : ℤ) + gt910Shift N (h i) q)
  let R : ℝ := ∑ ij ∈ gtPairs m, gt910PairWeight D (m*m) N (h ij.1 - h ij.2)
  have hR : 1 ≤ R := by
    obtain ⟨ij, hij⟩ := gt910Pairs_nonempty hm
    have hs : gt910PairWeight D (m*m) N (h ij.1-h ij.2) ≤ R :=
      Finset.single_le_sum (s := gtPairs m)
        (f := fun ij : Fin m × Fin m => gt910PairWeight D (m*m) N (h ij.1-h ij.2))
        (fun ab _ => zero_le_one.trans (gt910PairWeight_one_le hD (m*m) N (h ab.1 - h ab.2))) hij
    exact (gt910PairWeight_one_le hD _ _ _).trans hs
  have hpt (x : gtMod N) : (∏ i, gtResidueMajorant k w ρ N (x+h i)) ≤
      ∑ v : Fin m → Option (Fin 2), ∏ i, (v i).elim 1 (g x i) := by
    rw [← Fintype.prod_sum (fun (i : Fin m) (v : Option (Fin 2)) => v.elim 1 (g x i))]
    simp only [Fintype.sum_option, Option.elim]
    gcongr with i
    · exact fun i _ => (gtU910Majorant_le k hk w ρ N x (h i)).1
    · exact (gtU910Majorant_le k hk w ρ N x (h i)).2
  have hmonomial (v : Fin m → Option (Fin 2)) :
      (gtAvg (gtMod N) fun x => ∏ i, (v i).elim 1 (g x i)) ≤ 2 * R := by
    let S : Finset (Fin m) := Finset.univ.filter fun i => (v i).isSome
    have hh (x : gtMod N) : (∏ i, (v i).elim 1 (g x i)) =
        ∏ i ∈ S, g x i ((v i).getD 0) := by
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro i _
      cases v i <;> simp only [Option.elim, Option.isSome, Option.getD,
        ite_false, ite_true, Bool.false_eq_true]
    simp only [hh]
    by_cases hS : S.Nonempty
    · let e : Fin S.card ≃o ↥S := S.orderIsoOfFin rfl
      have hrm : S.card ≤ m := by simpa using S.card_le_univ
      let r : J := ⟨⟨S.card, by omega⟩, Finset.card_pos.mpr hS⟩
      let a (i : Fin S.card) := gt910Shift N (h (e i).val) ((v (e i).val).getD 0)
      have hac (i : Fin S.card) : (a i : gtMod N) = h (e i).val := gt910Shift_cast _ _ _
      have hai : Function.Injective a := by
        intro i i' he
        apply e.injective
        apply Subtype.ext
        apply hInjective
        have hcast := congrArg (fun z : ℤ => (z : gtMod N)) he
        rwa [hac, hac] at hcast
      have hMain := hN r (ρ N) a hCoprime hai (fun i => gt910Shift_abs _ _ _)
      have hp (x : gtMod N) : (∏ i ∈ S, g x i ((v i).getD 0)) =
          ∏ i, gtUSieve k N (w N) (ρ N) ((x.val : ℤ) + a i) := by
        rw [← Finset.prod_coe_sort S (fun i => g x i ((v i).getD 0))]
        exact (e.toEquiv.prod_comp (fun i : ↥S => g x i.val ((v i.val).getD 0))).symm
      simp only [hp]
      apply hMain.trans
      have hA : gt910Euler D (gtDelta a) ≤ R := by
        by_cases hr1 : 1 < S.card
        · apply (gt910Euler_delta hr1 a hD (m*m) (Nat.mul_le_mul hrm hrm)).trans
          let em := (S.orderEmbOfFin rfl).toEmbedding
          let emb := em.prodMap em
          have hmap : (gtPairs S.card).map emb ⊆ gtPairs m := by
            intro ij hij
            obtain ⟨ab, hab, rfl⟩ := Finset.mem_map.mp hij
            have H : ab.1 < ab.2 := (Finset.mem_filter.mp hab).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (S.orderEmbOfFin rfl).strictMono H⟩
          calc
            _ ≤ ∑ ij ∈ gtPairs S.card, gt910PairWeight D (m*m) N
                (h (e ij.1).val - h (e ij.2).val) := by
              apply Finset.sum_le_sum
              intro ij _
              have hcast : ((a ij.1 - a ij.2 : ℤ) : gtMod N) =
                  h (e ij.1).val - h (e ij.2).val := by simp only [Int.cast_sub, hac]
              rw [← hcast]
              obtain ⟨hl₁, hl₂⟩ := gt910Shift_small N (h (e ij.1).val) ((v (e ij.1).val).getD 0)
              obtain ⟨hr₁, hr₂⟩ := gt910Shift_small N (h (e ij.2).val) ((v (e ij.2).val).getD 0)
              exact gt910PairWeight_gt hD _ N _ (by dsimp [a]; omega) (by dsimp [a]; omega)
            _ = ∑ ij ∈ (gtPairs S.card).map emb, gt910PairWeight D (m*m) N (h ij.1 - h ij.2) := by
              rw [Finset.sum_map]
              rfl
            _ ≤ R := Finset.sum_le_sum_of_subset_of_nonneg hmap
              (fun _ _ _ => zero_le_one.trans (gt910PairWeight_one_le hD _ _ _))
        · have hpair : gtPairs S.card = ∅ := by
            ext ij
            have hz : ¬ij.1 < ij.2 := by have h₂ := ij.2.isLt; change ¬ij.1.val < ij.2.val; omega
            simp [gtPairs, hz]
          simpa [gtDelta, hpair, gt910Euler] using hR
      exact mul_le_mul_of_nonneg_left hA (by norm_num)
    · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      simp only [he, Finset.prod_empty, gtAvg_const]
      linarith only [hR]
  calc
    _ ≤ gtAvg (gtMod N) (fun x => ∑ v : Fin m → Option (Fin 2), ∏ i, (v i).elim 1 (g x i)) :=
      gtAvg_mono (fun x => hpt x)
    _ = ∑ v : Fin m → Option (Fin 2), gtAvg (gtMod N) (fun x => ∏ i, (v i).elim 1 (g x i)) :=
      gt98AvgSum Finset.univ _
    _ ≤ ∑ _v : Fin m → Option (Fin 2), (2 * R) := Finset.sum_le_sum fun v _ => hmonomial v
    _ = _ := by simp [nsmul_eq_mul, R]; ring

theorem gt910PowSmall (C x : ℝ) (hx : 0 ≤ x) (hCx : x ≤ C) (n : ℕ) :
    (1+x)^n ≤ 1 + (n : ℝ)*(1+C)^n*x := by
  have hC := hx.trans hCx
  induction n with
  | zero => simp
  | succ n ih =>
      have hmono : (1+x)^n ≤ (1+C)^n :=
        pow_le_pow_left₀ (by positivity) (add_le_add_right hCx 1) _
      have hmono' : (1+C)^n ≤ (1+C)^(n+1) :=
        pow_le_pow_right₀ (by linarith only [hC]) (by omega)
      calc
        _ = (1+x)^n + (1+x)^n*x := by rw [pow_succ]; ring
        _ ≤ (1 + (n : ℝ)*(1+C)^n*x) + (1+C)^n*x :=
          add_le_add ih (mul_le_mul_of_nonneg_right hmono hx)
        _ = 1 + ((n+1 : ℕ):ℝ)*(1+C)^n*x := by push_cast; ring
        _ ≤ _ := by gcongr

theorem gt910CountMult (X d : ℕ) (hd : 0 < d) :
    (((Finset.Icc 1 X).filter fun n => d ∣ n).card : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
  classical
  let S := (Finset.Icc 1 X).filter fun n => d ∣ n
  have hmaps : Set.MapsTo (fun n => n/d) (S : Set ℕ) (Finset.Icc 1 (X/d) : Finset ℕ) := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hI := Finset.mem_Icc.mp hn'.1
    have hn0 : 0 < n := hI.1
    have hdle : d ≤ n := Nat.le_of_dvd hn0 hn'.2
    exact Finset.mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hd).2 (by simpa using hdle),
      Nat.div_le_div_right hI.2⟩
  have hinj : (S : Set ℕ).InjOn fun n => n/d := by
    intro a ha b hb he
    have hda := Nat.div_mul_cancel (Finset.mem_filter.mp ha).2
    have hdb := Nat.div_mul_cancel (Finset.mem_filter.mp hb).2
    exact hda.symm.trans ((congrArg (fun u : ℕ => u*d) he).trans hdb)
  have hc := Finset.card_le_card_of_injOn _ hmaps hinj
  have hcn : S.card ≤ X/d := by simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hc
  have hp : (S.card : ℝ) ≤ ((X/d : ℕ) : ℝ) := by exact_mod_cast hcn
  exact hp.trans Nat.cast_div_le

theorem gt910EulerMean_aux (X : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    (∑ n ∈ Finset.Icc 1 X, gt910Euler A n) ≤
      (X : ℝ) * Real.exp (A * ∑' n : ℕ, (n : ℝ)^(-(3/2 : ℝ))) := by
  classical
  let U := (Finset.Icc 1 X).filter Nat.Prime
  let G (p : ℕ) := A * (p : ℝ)^(-(1/2 : ℝ))
  let term (s : Finset ℕ) := ∏ p ∈ s, G p
  have hterm (s : Finset ℕ) : 0 ≤ term s := Finset.prod_nonneg fun p _ => by dsimp [G]; positivity
  have hsub (n : ℕ) (hn : n ∈ Finset.Icc 1 X) : n.primeFactors ⊆ U := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨(Nat.prime_of_mem_primeFactors hp).one_lt.le,
       (Nat.le_of_mem_primeFactors hp).trans (Finset.mem_Icc.mp hn).2⟩,
       Nat.prime_of_mem_primeFactors hp⟩
  have hexpand (n : ℕ) (hn : n ∈ Finset.Icc 1 X) :
      gt910Euler A n = ∑ s ∈ U.powerset, if s ⊆ n.primeFactors then term s else 0 := by
    unfold gt910Euler
    rw [Finset.prod_one_add, ← Finset.sum_filter]
    congr 1
    ext s
    simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun hs => ⟨hs.trans (hsub n hn), hs⟩, And.right⟩
  have hbound (s : Finset ℕ) (hs : s ∈ U.powerset) :
      (∑ n ∈ Finset.Icc 1 X, if s ⊆ n.primeFactors then term s else 0) ≤
        (X : ℝ) * ∏ p ∈ s, G p / (p : ℝ) := by
    let d := ∏ p ∈ s, p
    have hd : 0 < d := Finset.prod_pos fun p hp =>
      ((Finset.mem_filter.mp ((Finset.mem_powerset.mp hs) hp)).2).pos
    have this (n : ℕ) (hn : s ⊆ n.primeFactors) : d ∣ n :=
      (Finset.prod_dvd_prod_of_subset _ _ _ hn).trans (Nat.prod_primeFactors_dvd n)
    calc
      _ ≤ ∑ n ∈ Finset.Icc 1 X, if d ∣ n then term s else 0 := by
        apply Finset.sum_le_sum
        intro n _
        by_cases h : s ⊆ n.primeFactors
        · simp only [ite_eq_left h, ite_eq_left (this n h), le_refl]
        · rw [ite_eq_right h]
          split
          · exact hterm s
          · exact le_rfl
      _ = (((Finset.Icc 1 X).filter fun n => d ∣ n).card : ℝ) * term s := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((X : ℝ) / (d : ℝ)) * term s := mul_le_mul_of_nonneg_right (gt910CountMult X d hd) (hterm s)
      _ = _ := by
        simp only [Finset.prod_div_distrib, d, Nat.cast_prod, term]
        ring
  let b (x : ℕ) : ℝ := (x : ℝ)^(-(3/2 : ℝ))
  have hbS : Summable b := Real.summable_nat_rpow.mpr (by norm_num)
  have hEq (p : ℕ) (hp : p ∈ U) : G p / (p : ℝ) = A * b p := by
    have hpos : (0 : ℝ) < p := by exact_mod_cast ((Finset.mem_filter.mp hp).2).pos
    have he := Real.rpow_sub hpos (-(1/2 : ℝ)) 1
    rw [Real.rpow_one] at he
    have hEq : -(1/2 : ℝ) - 1 = -(3/2 : ℝ) := by norm_num
    rw [hEq] at he
    dsimp only [G, b]
    rw [mul_div_assoc, ← he]
  calc
    _ = ∑ n ∈ Finset.Icc 1 X, ∑ s ∈ U.powerset, if s ⊆ n.primeFactors then term s else 0 :=
      Finset.sum_congr rfl hexpand
    _ = ∑ s ∈ U.powerset, ∑ n ∈ Finset.Icc 1 X, if s ⊆ n.primeFactors then term s else 0 :=
      Finset.sum_comm
    _ ≤ ∑ s ∈ U.powerset, (X : ℝ) * ∏ p ∈ s, G p / (p : ℝ) := Finset.sum_le_sum hbound
    _ = (X : ℝ) * ∏ p ∈ U, (1+G p/(p : ℝ)) := by rw [Finset.prod_one_add, Finset.mul_sum]
    _ ≤ (X : ℝ) * ∏ p ∈ U, Real.exp (A * b p) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.prod_le_prod₀ (fun _ _ => by dsimp [G]; positivity)
      intro p hp
      simpa only [hEq p hp, add_comm (1 : ℝ)] using Real.add_one_le_exp (A * b p)
    _ ≤ _ := by
      rw [← Real.exp_sum, ← Finset.mul_sum]
      gcongr
      exact hbS.sum_le_tsum U fun _ _ => by dsimp [b]; positivity

theorem gt910EulerMoment (C : ℝ) (hC : 0 ≤ C) (P : ℕ) (q : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ X : ℕ,
      (∑ n ∈ Finset.Icc 0 X, (gt910Euler C n ^ P) ^ q) ≤ 1 + (X : ℝ) * B := by
  obtain ⟨r : ℕ, hr⟩ := exists_nat_ge ((P : ℝ)*q)
  let A := (r : ℝ) * (1+C)^r * C
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨Real.exp (A * ∑' n : ℕ, (n : ℝ)^(-(3/2 : ℝ))), Real.exp_pos _, fun X => ?_⟩
  have hp (n : ℕ) : (gt910Euler C n ^ P)^q ≤ gt910Euler A n := by
    have hn := gt910Euler_one_le hC n
    calc
      _ = gt910Euler C n ^ ((P : ℝ)*q) := by
        rw [Real.rpow_mul (zero_le_one.trans hn), Real.rpow_natCast]
      _ ≤ gt910Euler C n ^ (r : ℝ) := Real.rpow_le_rpow_of_exponent_le hn hr
      _ = (gt910Euler C n)^r := Real.rpow_natCast _ _
      _ ≤ _ := by
        unfold gt910Euler
        rw [← Finset.prod_pow]
        apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
        intro p hp
        have hpos : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
        have hy : (p : ℝ)^(-(1/2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hpos (by norm_num)
        have hx := mul_le_of_le_one_right hC hy
        have hb := gt910PowSmall C (C*(p : ℝ)^(-(1/2 : ℝ))) (by positivity) hx r
        dsimp only [A]
        convert hb using 1
        ring
  have hS : Finset.Icc 0 X = insert 0 (Finset.Icc 1 X) := by
    ext n
    simp only [Finset.mem_Icc, zero_le, true_and, Finset.mem_insert]
    omega
  rw [hS, Finset.sum_insert (by simp)]
  simp only [gt910Euler, Nat.primeFactors_zero, Finset.prod_empty, one_pow, Real.one_rpow]
  
  apply add_le_add_right
  exact (Finset.sum_le_sum fun _ _ => hp _).trans (gt910EulerMean_aux X A hA)

theorem gt910SumRpow {ι : Type} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (q : ℝ) (hq : 0 ≤ q) :
    (∑ i ∈ s, f i)^q ≤ (s.card : ℝ)^q * ∑ i ∈ s, f i ^ q := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s f hs
  have hS : (∑ j ∈ s, f j) ≤ (s.card : ℝ) * f i := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hmax
  calc
    _ ≤ ((s.card : ℝ) * f i)^q := Real.rpow_le_rpow (Finset.sum_nonneg hf) hS hq
    _ = (s.card : ℝ)^q * (f i)^q := Real.mul_rpow (by positivity) (hf i hi)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun j => f j^q) (fun j hj => Real.rpow_nonneg (hf j hj) _) hi) (by positivity)

theorem gt910Lift_bounds (N : gtPrimeMod) (z : gtMod N) (j : Fin 4) :
    -(2 * (N.val : ℤ)) ≤ gt910Lift N z j ∧ gt910Lift N z j < 2 * (N.val : ℤ) := by
  have hz : (z.val : ℤ) < (N.val : ℤ) := by exact_mod_cast ZMod.val_lt z
  have hj := j.isLt
  unfold gt910Lift
  interval_cases h : j.val <;> push_cast <;> omega

theorem gt910Lift_abs_bound (N : gtPrimeMod) (z : gtMod N) (j : Fin 4) :
    (gt910Lift N z j).natAbs ≤ 2*N.val := by
  have hl := gt910Lift_bounds N z j
  have hF := abs_le.mpr ⟨hl.1, hl.2.le⟩
  rw [← Int.natCast_natAbs] at hF
  exact_mod_cast hF

theorem gt910Lift_abs_inj (N : gtPrimeMod) (j : Fin 4) :
    Function.Injective (fun z : gtMod N => (gt910Lift N z j).natAbs) := by
  intro a b h
  have ha : (a.val : ℤ) < (N.val : ℤ) := by exact_mod_cast ZMod.val_lt a
  have hb : (b.val : ℤ) < (N.val : ℤ) := by exact_mod_cast ZMod.val_lt b
  obtain he | he := Int.natAbs_eq_natAbs_iff.mp h
  · have hv : a.val = b.val := by dsimp only [gt910Lift] at he; omega
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun x : ℕ => (x : gtMod N)) hv
  · have hj := j.isLt
    have hv : a.val = b.val := by
      dsimp only [gt910Lift] at he
      interval_cases h : j.val <;> push_cast at he <;> omega
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun x : ℕ => (x : gtMod N)) hv

theorem gt910PairMoment (C : ℝ) (hC : 0 ≤ C) (P : ℕ) (q : ℝ) (hq : 0 ≤ q) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : gtPrimeMod, (gtAvg (gtMod N) fun z =>
      (gt910PairWeight C P N z)^q) ≤ B := by
  obtain ⟨B, hB, hsum⟩ := gt910EulerMoment C hC P q
  refine ⟨(4 : ℝ)^q * (4 * (1+2*B)), by positivity, ?_⟩
  intro N
  have hN : 0 < (N.val : ℝ) := by exact_mod_cast N.property.pos
  have hN1 : (1 : ℝ) ≤ N.val := by exact_mod_cast N.property.one_lt.le
  let A (z : gtMod N) (j : Fin 4) := gt910Euler C (gt910Lift N z j).natAbs^P
  have hA (z : gtMod N) (j : Fin 4) : 0 ≤ A z j :=
    pow_nonneg (zero_le_one.trans (gt910Euler_one_le hC _)) _
  have hr (j : Fin 4) : (gtAvg (gtMod N) fun z => (A z j)^q) ≤ 1+2*B := by
    let E : gtMod N ↪ ℕ := ⟨fun z => (gt910Lift N z j).natAbs, gt910Lift_abs_inj N j⟩
    have hsub : (Finset.univ : Finset (gtMod N)).map E ⊆ Finset.Icc 0 (2*N.val) := by
      intro n hn
      obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hn
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, gt910Lift_abs_bound N z j⟩
    unfold gtAvg
    rw [ZMod.card]
    apply (div_le_iff₀ hN).2
    calc
      _ = ∑ n ∈ (Finset.univ : Finset (gtMod N)).map E, (gt910Euler C n ^ P)^q := by
        rw [Finset.sum_map]
        rfl
      _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ =>
        Real.rpow_nonneg (pow_nonneg (zero_le_one.trans (gt910Euler_one_le hC n)) _) _)).trans
        ((hsum _).trans (by push_cast; nlinarith only [hN1]))
  have hpt (z : gtMod N) :
      (gt910PairWeight C P N z)^q ≤ (4 : ℝ)^q * ∑ j : Fin 4, (A z j)^q := by
    have h := gt910SumRpow (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty (A z) (fun i _ => hA z i) q hq
    simpa only [gt910PairWeight, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] using h
  calc
    _ ≤ gtAvg (gtMod N) (fun z => (4 : ℝ)^q * ∑ j : Fin 4, (A z j)^q) := gtAvg_mono hpt
    _ = (4 : ℝ)^q * ∑ j : Fin 4, (gtAvg (gtMod N) fun z => (A z j)^q) := by
      have hs : (gtAvg (gtMod N) (fun z => ∑ j : Fin 4, (A z j)^q)) =
          ∑ j : Fin 4, (gtAvg (gtMod N) fun z => (A z j)^q) := gt98AvgSum Finset.univ _
      rw [← hs]
      unfold gtAvg
      rw [← Finset.mul_sum, mul_div_assoc]
    _ ≤ (4 : ℝ)^q * ∑ _j : Fin 4, (1+2*B) := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => hr j) (by positivity)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

theorem gt910Divisor_subpower (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n : ℕ, 0 < n →
      (n.divisors.card : ℝ) ≤ B * (n : ℝ)^δ := by
  obtain ⟨Q : ℕ, hQ⟩ := exists_nat_gt ((2 : ℝ)^(1/δ))
  have hQ₁ : 2 ≤ (Q : ℝ)^δ := by
    have h := Real.rpow_le_rpow (by positivity) hQ.le hδ.le
    rw [← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), one_div_mul_cancel hδ.ne', Real.rpow_one] at h
    exact h
  let A := (2 : ℝ)^δ - 1
  have hA : 0 < A := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hδ)
  let D := 1 + A⁻¹
  have hD : 1 ≤ D := le_add_of_nonneg_right (inv_nonneg.mpr hA.le)
  refine ⟨D^Q, one_le_pow₀ hD, fun n hn => ?_⟩
  have hsmall (p : ℕ) (hp : p ∈ n.primeFactors) (e : ℕ) :
      (e : ℝ) + 1 ≤ D * ((p : ℝ)^δ)^e := by
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have h₁ := Real.rpow_le_rpow (by norm_num : 0 ≤ (2 : ℝ)) hp₂ hδ.le
    have h₂ := one_add_mul_le_pow (a := A) (by linarith only [hA]) e
    have h₃ : 1 + A = (2 : ℝ)^δ := by dsimp [A]; ring
    rw [h₃] at h₂
    have h₄ := h₂.trans (pow_le_pow_left₀ (by positivity) h₁ e)
    have h₅ : (e : ℝ) ≤ (((p : ℝ)^δ)^e) / A := by
      apply (le_div_iff₀ hA).2
      linarith only [h₄]
    have hx : 1 ≤ ((p : ℝ)^δ)^e :=
      one_le_pow₀ (Real.one_le_rpow (by linarith only [hp₂]) hδ.le)
    calc
      _ ≤ ((p : ℝ)^δ)^e / A + ((p : ℝ)^δ)^e := add_le_add h₅ hx
      _ = _ := by dsimp [D]; ring
  have hbig (p : ℕ) (hp : Q ≤ p) (e : ℕ) :
      (e : ℝ) + 1 ≤ ((p : ℝ)^δ)^e := by
    have hM : (2 : ℝ) ≤ (p : ℝ)^δ :=
      hQ₁.trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hp) hδ.le)
    have h := one_add_mul_le_pow (a := (1 : ℝ)) (by norm_num) e
    have hl : 1 + (1 : ℝ) = 2 := by norm_num
    rw [hl, mul_one] at h
    exact (by linarith only [h] : (e : ℝ)+1 ≤ (2 : ℝ)^e).trans (pow_le_pow_left₀ (by norm_num) hM e)
  let S := n.primeFactors.filter (fun p => p < Q)
  have hcard : S.card ≤ Q := by
    have hsub : S ⊆ Finset.range Q := fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    simpa only [Finset.card_range] using Finset.card_le_card hsub
  have hd := Nat.card_divisors hn.ne'
  rw [hd, Nat.cast_prod]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < Q then D else 1) * ((p : ℝ)^δ)^(n.factorization p) := by
      apply Finset.prod_le_prod₀ (fun i _ => by positivity)
      intro p hp
      push_cast
      by_cases hpQ : p < Q
      · rw [ite_eq_left hpQ]
        exact hsmall p hp _
      · rw [ite_eq_right hpQ, one_mul]
        exact hbig p (Nat.le_of_not_gt hpQ) _
    _ = D^S.card * (n : ℝ)^δ := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const]
      congr 1
      have hf (p : ℕ) : ((p : ℝ)^δ)^(n.factorization p) = ((p : ℝ)^(n.factorization p))^δ := by
        rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast_mul (by positivity), mul_comm]
      simp only [hf]
      rw [Real.finsetProd_rpow n.primeFactors _ (fun p _ => by positivity) δ]
      have h := congrArg (fun x : ℕ => (x : ℝ)) (Nat.prod_primeFactors_pow_factorization hn.ne')
      simp only [Nat.cast_prod, Nat.cast_pow] at h
      rw [h]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD hcard) (by positivity)

theorem gt910Truncated_abs (R : ℝ) (hR : 1 < R) (n : ℕ) (hn : 0 < n) :
    |gtTruncated R n| ≤ (n.divisors.card : ℝ) * Real.log R := by
  classical
  let S := (Finset.Icc 1 ⌊R⌋₊).filter (fun d : ℕ => (d : ℤ) ∣ (n : ℤ))
  have hs (d : ℕ) (hd : d ∈ S) : d ∈ n.divisors := by
    have h := (Finset.mem_filter.mp hd).2
    exact Nat.mem_divisors.mpr ⟨by exact_mod_cast h, hn.ne'⟩
  have hb (d : ℕ) (hd : d ∈ S) :
      |(ArithmeticFunction.moebius d : ℝ) * Real.log (R/(d : ℝ))| ≤ Real.log R := by
    have h := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast h.1
    have hdR : (d : ℝ) ≤ R := (by exact_mod_cast h.2 : (d : ℝ) ≤ (⌊R⌋₊ : ℝ)).trans
      (Nat.floor_le (by linarith only [hR]))
    have hd₀ : (0 : ℝ) < d := by linarith only [hd₁]
    have hl : 0 ≤ Real.log (R/(d : ℝ)) := Real.log_nonneg ((one_le_div hd₀).2 hdR)
    have hL : Real.log (R/(d : ℝ)) ≤ Real.log R :=
      Real.log_le_log (by positivity) (div_le_self (by linarith only [hR]) hd₁)
    have hm : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    rw [abs_mul, abs_of_nonneg hl]
    exact (mul_le_of_le_one_left hl hm).trans hL
  calc
    _ ≤ ∑ d ∈ S, |(ArithmeticFunction.moebius d : ℝ) * Real.log (R/(d : ℝ))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ S, Real.log R := Finset.sum_le_sum hb
    _ = (S.card : ℝ) * Real.log R := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hs) (Real.log_nonneg hR.le)

theorem gtU910Majorant_subpower (k : ℕ) (hk : 3 ≤ k) (δ : ℝ) (hδ : 0 < δ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (w ρ : gtPrimeMod → ℕ) (N : gtPrimeMod),
      gtW (w N) ≤ N.val → ρ N < gtW (w N) → ∀ x : gtMod N,
      gtResidueMajorant k w ρ N x ≤ D * (N.val : ℝ)^δ := by
  obtain ⟨B, hB, hDiv⟩ := gt910Divisor_subpower (δ/8) (by positivity)
  let D := max 1 (B^2 / (δ/2))
  refine ⟨D, le_max_left _ _, fun w ρ N hW hρ x => ?_⟩
  have hN1 : (1 : ℝ) < (N.val : ℝ) := by exact_mod_cast N.property.one_lt
  have hNp : (0 : ℝ) < (N.val : ℝ) := zero_lt_one.trans hN1
  have hNpow : 1 ≤ (N.val : ℝ)^δ := Real.one_le_rpow hN1.le hδ.le
  have hR : 1 < gtR k N.val := by
    unfold gtR
    exact Real.one_lt_rpow hN1 (gt97Exponent_pos k hk)
  have hRN : gtR k N.val ≤ (N.val : ℝ) := by
    unfold gtR
    have hExp : gtRExponent k ≤ 1 := by
      have hh := gt97Exponent_small k hk
      linarith only [hh, gt97Exponent_pos k hk]
    simpa using Real.rpow_le_rpow_of_exponent_le hN1.le hExp
  classical
  by_cases hx : gtInBox k N.val x.val
  · let n := gtW (w N) * x.val + ρ N
    let R := gtR k N.val
    have hxpos : 0 < x.val := by
      by_contra! hz
      have hzero : x.val = 0 := Nat.eq_zero_of_le_zero hz
      have hbad : gtEpsilon k * (N.val : ℝ) ≤ 0 := by
        simpa only [hzero, Int.cast_natCast, Nat.cast_zero, Int.cast_zero] using hx.1
      have hε : 0 < gtEpsilon k := by unfold gtEpsilon; positivity
      exact (not_le_of_gt (mul_pos hε hNp)) hbad
    have hn : 0 < n := Nat.add_pos_left (Nat.mul_pos (gtW_pos (w N)) hxpos) _
    have hnN : n ≤ N.val^2 := by
      have hm := Nat.mul_le_mul_right x.val hW
      have hz := ZMod.val_lt x
      have hZ := Nat.mul_le_mul_left N.val (show x.val+1 ≤ N.val by omega)
      dsimp [n]
      nlinarith only [hm, hZ, hρ, hW]
    have hLog : 0 < Real.log R := Real.log_pos hR
    have hbound : gtResidueMajorant k w ρ N x ≤ (n.divisors.card : ℝ)^2 * Real.log R := by
      have hτ : ((gtW (w N)).totient : ℝ) / (gtW (w N) : ℝ) ≤ 1 :=
        (div_le_one (by exact_mod_cast gtW_pos (w N))).2 (by exact_mod_cast Nat.totient_le (gtW (w N)))
      have hsq : gtTruncated R n ^ 2 ≤ ((n.divisors.card : ℝ) * Real.log R)^2 := by
        have h := pow_le_pow_left₀ (abs_nonneg (gtTruncated R n)) (gt910Truncated_abs R hR n hn) 2
        rwa [sq_abs] at h
      rw [gtResidueMajorant, ite_eq_left hx]
      change (((gtW (w N)).totient : ℝ) / (gtW (w N) : ℝ)) *
        gtTruncated R n ^ 2 / Real.log R ≤ _
      apply (div_le_iff₀ hLog).2
      calc
        _ ≤ gtTruncated R n ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hτ
        _ ≤ _ := hsq.trans_eq (by ring)
    have hdiv : (n.divisors.card : ℝ) ≤ B * (N.val : ℝ)^(δ/4) := by
      apply (hDiv n hn).trans
      have he : (n : ℝ)^(δ/8) ≤ ((N.val : ℝ)^2)^(δ/8) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnN) (by positivity)
      rw [← Real.rpow_natCast_mul hNp.le, Nat.cast_ofNat, show 2*(δ/8)=δ/4 by ring] at he
      exact mul_le_mul_of_nonneg_left he (zero_le_one.trans hB)
    have hlogN : Real.log R ≤ (N.val : ℝ)^(δ/2) / (δ/2) :=
      (Real.log_le_log (one_pos.trans hR) hRN).trans (Real.log_le_rpow_div hNp.le (by positivity))
    calc
      _ ≤ _ := hbound
      _ ≤ (B * (N.val : ℝ)^(δ/4))^2 * ((N.val : ℝ)^(δ/2)/(δ/2)) := by
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hdiv 2) hlogN hLog.le (by positivity)
      _ = B^2 / (δ/2) * (N.val : ℝ)^δ := by
        rw [mul_pow, ← Real.rpow_mul_natCast hNp.le, Nat.cast_ofNat,
          show δ/4*2=δ/2 by ring]
        calc
          _ = B^2 / (δ/2) * ((N.val : ℝ)^(δ/2) * (N.val : ℝ)^(δ/2)) := by ring
          _ = _ := by rw [← Real.rpow_add hNp, show δ/2+δ/2=δ by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · rw [gtResidueMajorant, ite_eq_right hx]
    exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) hNpow

noncomputable def gtU910SupWeight (k : ℕ) (w ρ : gtPrimeMod → ℕ) (N : gtPrimeMod) : ℝ :=
  max 1 ((Finset.univ : Finset (gtMod N)).sup' Finset.univ_nonempty (gtResidueMajorant k w ρ N))

theorem gtU910SupWeight_le {k : ℕ} {w ρ : gtPrimeMod → ℕ} {N : gtPrimeMod} {B : ℝ} (hB : 1 ≤ B)
    (h : ∀ x, gtResidueMajorant k w ρ N x ≤ B) : gtU910SupWeight k w ρ N ≤ B :=
  max_le hB (Finset.sup'_le _ _ fun x _ => h x)

theorem gtU910SupWeight_ge (k : ℕ) (w ρ : gtPrimeMod → ℕ) (N : gtPrimeMod) (x : gtMod N) :
    gtResidueMajorant k w ρ N x ≤ gtU910SupWeight k w ρ N :=
  (Finset.le_sup' (gtResidueMajorant k w ρ N) (Finset.mem_univ x)).trans (le_max_right _ _)

noncomputable def gtU910Tau (k m : ℕ) (C : ℝ) (w ρ : gtPrimeMod → ℕ) : gtWeights := by
  classical
  exact fun N z => if z = 0 then gtU910SupWeight k w ρ N ^ m
    else (2 * (3 : ℝ)^m) * gt910PairWeight C (m*m) N z

theorem gtU910Tau_nonneg (k m : ℕ) {C : ℝ} (hC : 0 ≤ C) (w ρ : gtPrimeMod → ℕ)
    (N : gtPrimeMod) (z : gtMod N) : 0 ≤ gtU910Tau k m C w ρ N z := by
  unfold gtU910Tau
  split
  · exact pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  · exact mul_nonneg (by positivity) (zero_le_one.trans (gt910PairWeight_one_le hC _ _ _))

theorem gtU910Tau_moment (k m : ℕ) (hk : 3 ≤ k) (hm : 1 < m) {C : ℝ} (hC : 0 ≤ C)
    (w ρ : gtPrimeMod → ℕ) (hwn : ∀ᶠ N in gtPrimeLimit, gtW (w N) ≤ N.val)
    (hρn : ∀ᶠ N in gtPrimeLimit, ρ N < gtW (w N))
    (q : ℝ) (hq : 1 ≤ q) : ∃ B : ℝ, 0 < B ∧ ∀ᶠ N in gtPrimeLimit,
    (gtAvg (gtMod N) fun z => (gtU910Tau k m C w ρ N z)^q) ≤ B := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hq' : 0 < q := zero_lt_one.trans_le hq
  let J : ℝ := (m : ℝ)*q
  have hJ : 0 < J := mul_pos hm' hq'
  let δ := 1/J
  have hδ : 0 < δ := one_div_pos.mpr hJ
  obtain ⟨D, hD, hbound⟩ := gtU910Majorant_subpower k hk δ hδ
  obtain ⟨E, hE, hMoment⟩ := gt910PairMoment C hC (m*m) q hq'.le
  let A := 2 * (3 : ℝ)^m
  refine ⟨A^q * E + D^J, by positivity, ?_⟩
  filter_upwards [hwn,hρn] with N hwN hρN
  have hn : 0 < (N.val : ℝ) := by exact_mod_cast N.property.pos
  have hn₁ : (1 : ℝ) ≤ N.val := by exact_mod_cast N.property.one_lt.le
  have hMax : gtU910SupWeight k w ρ N ≤ D * (N.val : ℝ)^δ :=
    gtU910SupWeight_le (one_le_mul_of_one_le_of_one_le hD (Real.one_le_rpow hn₁ hδ.le))
      (hbound w ρ N hwN hρN)
  have hδJ : δ*J = 1 := one_div_mul_cancel hJ.ne'
  have hSup : (gtU910SupWeight k w ρ N ^ m)^q ≤ D^J * (N.val : ℝ) := by
    have hn₀ : 0 ≤ gtU910SupWeight k w ρ N := zero_le_one.trans (le_max_left _ _)
    rw [← Real.rpow_natCast_mul hn₀]
    have hd0 := zero_le_one.trans hD
    have he := Real.rpow_le_rpow hn₀ hMax hJ.le
    rw [Real.mul_rpow hd0 (by positivity), ← Real.rpow_mul hn.le, hδJ, Real.rpow_one] at he
    exact he
  let f (z : gtMod N) := (gt910PairWeight C (m*m) N z)^q
  let g (z : gtMod N) := if z = 0 then (gtU910SupWeight k w ρ N ^ m)^q else 0
  have hpt (z : gtMod N) : (gtU910Tau k m C w ρ N z)^q ≤ A^q * f z + g z := by
    have hf : 0 ≤ A^q * f z := mul_nonneg (by positivity)
      (Real.rpow_nonneg (zero_le_one.trans (gt910PairWeight_one_le hC _ _ _)) _)
    by_cases h : z = 0
    · simp only [gtU910Tau, g, ite_eq_left h]
      linarith only [hf]
    · simp only [gtU910Tau, g, ite_eq_right h, add_zero]
      change (A * gt910PairWeight C (m*m) N z)^q ≤ A^q * f z
      exact (Real.mul_rpow (by positivity) (zero_le_one.trans (gt910PairWeight_one_le hC _ _ _))).le
  have hsumg : (∑ z, g z) = (gtU910SupWeight k w ρ N ^ m)^q := by
    simp only [g, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  calc
    _ ≤ gtAvg (gtMod N) (fun z => A^q * f z + g z) := gtAvg_mono hpt
    _ = A^q * gtAvg (gtMod N) f + (gtU910SupWeight k w ρ N ^ m)^q / (N.val : ℝ) := by
      unfold gtAvg
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsumg, Fintype.card_congr (Equiv.refl _), ZMod.card,
        add_div, mul_div_assoc]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hMoment N) (by positivity))
      ((div_le_iff₀ hn).2 hSup)

theorem gtU910Tau_bound (k m : ℕ) (hk : 3 ≤ k) {C : ℝ} (hC : 0 ≤ C)
    (w ρ : gtPrimeMod → ℕ) (N : gtPrimeMod)
    (hDistinct : ∀ h : Fin m → gtMod N, Function.Injective h →
      (gtAvg (gtMod N) fun x => ∏ i, gtResidueMajorant k w ρ N (x+h i)) ≤
        (2 * (3 : ℝ)^m) * ∑ ij ∈ gtPairs m, gt910PairWeight C (m*m) N (h ij.1 - h ij.2))
    (h : Fin m → gtMod N) :
    (gtAvg (gtMod N) fun x => ∏ i, gtResidueMajorant k w ρ N (x+h i)) ≤
      ∑ ij ∈ gtPairs m, gtU910Tau k m C w ρ N (h ij.1 - h ij.2) := by
  classical
  by_cases hi : Function.Injective h
  · apply (hDistinct h hi).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ij hij
    have hne : h ij.1 - h ij.2 ≠ 0 :=
      fun hz => ((Finset.mem_filter.mp hij).2).ne (hi (sub_eq_zero.mp hz))
    simp only [gtU910Tau, ite_eq_right hne, le_refl]
  · have ex : ∃ ij ∈ gtPairs m, h ij.1 - h ij.2 = 0 := by
      rw [Function.Injective] at hi
      push Not at hi
      obtain ⟨i, j, heq, hne⟩ := hi
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, sub_eq_zero.mpr heq⟩
      · exact ⟨(j,i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩, sub_eq_zero.mpr heq.symm⟩
    obtain ⟨ij, hij, heq⟩ := ex
    calc
      _ ≤ gtAvg (gtMod N) (fun _ => gtU910SupWeight k w ρ N ^ m) := by
        apply gtAvg_mono
        intro x
        have hp (i : Fin m) : 0 ≤ gtResidueMajorant k w ρ N (x+h i) := (gtU910Majorant_le k hk w ρ N x (h i)).1
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
          (Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i : Fin m => gtResidueMajorant k w ρ N (x+h i))
            (g := fun _ => gtU910SupWeight k w ρ N) (fun i _ => hp i) (fun i _ => gtU910SupWeight_ge k w ρ N (x+h i)))
      _ = gtU910Tau k m C w ρ N (h ij.1 - h ij.2) := by
        rw [gtAvg_const, heq, gtU910Tau, ite_eq_left rfl]
      _ ≤ _ := Finset.single_le_sum
        (f := fun ab : Fin m × Fin m => gtU910Tau k m C w ρ N (h ab.1-h ab.2))
        (fun ab _ => gtU910Tau_nonneg k m hC w ρ N (h ab.1-h ab.2)) hij

theorem gtUCorr_of_residue (h17 : gtResidueCorrInput) : gtResidueMajorantCorr := by
  classical
  intro k hk
  let M := 2^(k-1)
  let J := {m : Fin (M+1) // 1 < m.val}
  have hex (j : J) := gtU910Distinct_of_residue h17 k j.val.val hk j.property
    (Nat.lt_succ_iff.mp j.val.isLt)
  choose C hC hD using hex
  obtain ⟨u, hu, hU⟩ := gt98Slow_all _ hD
  refine ⟨fun N => min (u N) (gtWCap N), ?_, fun w hw hwmin ρ hResidue => ?_⟩
  · apply tendsto_atTop.2
    intro b
    filter_upwards [tendsto_atTop.1 hu b, tendsto_atTop.1 gtWCap_tendsto b] with N h₁ h₂
    exact le_min h₁ h₂
  · intro m hm hM
    let j : J := ⟨⟨m, by omega⟩, hm⟩
    have hWu : ∀ᶠ N in gtPrimeLimit, gtW (w N) ≤ N.val :=
      hwmin.mono fun N hN => gtW_le_of_le_cap N (w N) (hN.trans (min_le_right _ _))
    have hAll := hU w hw (hwmin.mono fun N hN => hN.trans (min_le_left _ _)) j
    refine ⟨gtU910Tau k m (C j) w ρ, gtU910Tau_nonneg k m (hC j) w ρ,
      gtU910Tau_moment k m hk hm (hC j) w ρ hWu (hResidue.mono fun _ h => h.1), ?_⟩
    filter_upwards [hAll,hResidue] with N hN hρ
    exact gtU910Tau_bound k m hk (hC j) w ρ N (fun h hi => hN ρ h hρ.2 hi)

theorem gtUCorr_of_claim17 (h17 : claim_17) : gtResidueMajorantCorr :=
  gtUCorr_of_residue (gtResidue_corr_of_claim_17 h17)

theorem gt910_of_goldston_yildirim (h17 : claim_17) : claim_15 :=
  gtResidue_claim15_of_corr (gtUCorr_of_claim17 h17)

theorem gtUMajorant_of_analytic (h16 : claim_16) (h17 : claim_17) : gtMainUniformMajorant :=
  gtResidue_uniform_of_lf_corr (gtULF_of_claim16 h16) (gtUCorr_of_claim17 h17)

theorem gtPL_exact_uniform : gtMainUniformMajorant :=
  gtUMajorant_of_analytic gtPL_exact_16 gtPL_exact_17

theorem gtPL_exact_10 : Audit.A2540.claim_10 :=
  gtMain_claim10_of_uniform gtPL_exact_uniform

theorem gtPL_exact_1 : Audit.A2540.claim_1 :=
  gtMain_claim1_of_6_10 Audit.A2540.prove_claim_6 gtPL_exact_10

theorem gtPL_exact_2 : Audit.A2540.claim_2 :=
  gtMain_claim2_of_uniform Audit.A2540.prove_claim_6 gtPL_exact_uniform

theorem gtPL_exact_14 : Audit.A2540.claim_14 :=
  gt98_of_goldston_yildirim gtPL_exact_16

theorem gtPL_exact_15 : Audit.A2540.claim_15 :=
  gt910_of_goldston_yildirim gtPL_exact_17

theorem solution : Audit.A2540.claim_14 := gtPL_exact_14

end Sub.S2559
