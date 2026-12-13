import Audit.A2540
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.WienerIkehara
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

set_option autoImplicit false

namespace Sub.S2551

open Audit.A2540
open Filter
open scoped BigOperators Topology

/- Lemma 9.7: specialize Proposition 9.5 to the identity in one variable
   and restore the constant-one part of the cyclic majorant. -/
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

-- Identity-form congruence calculation, before the Euler-factor estimate.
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

-- The exact remaining one-variable Euler-sum asymptotic, with the small-prime product fixed.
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

-- Summation of a harmonic convolution retains just the mass of the summable defect.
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

/- Adapted from Mathlib PR 45844 by Terence Tao and contributors.
   Apache-2.0, https://github.com/leanprover-community/mathlib4/pull/45844 .
   Uses the same Wiener–Ikehara argument and the toolchain pinned by the audit. -/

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

theorem solution : Audit.A2540.claim_13 :=
  gt97_of_fixed_quadratic
    (gt97_fixed_quadratic_of_mobius gt97_mass_limit gt97_uniform_global gt97_uniform_close)

end Sub.S2551
