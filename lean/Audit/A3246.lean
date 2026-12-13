import Mathlib

set_option autoImplicit false

namespace Audit.A3246

open scoped BigOperators Classical

/-! Core definitions for 1108.3887 (Hamming Weights in Irreducible Cyclic Codes) -/

noncomputable def canonAddChar (F : Type*) [Field F] [Fintype F] : AddChar F ℂ :=
  let p := ringChar F
  letI : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  letI : Algebra (ZMod p) F := ZMod.algebra F p
  (AddChar.zmodChar p (by
    rw [← Complex.exp_nat_mul]
    have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hmul : (p : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [hp]
    rw [hmul, Complex.exp_two_pi_mul_I] :
      (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))) ^ p = 1)).compAddMonoidHom
    (Algebra.trace (ZMod p) F).toAddMonoidHom

noncomputable def quadCharC (F : Type*) [Field F] [Fintype F] [DecidableEq F] : MulChar F ℂ :=
  (quadraticChar F).ringHomComp (Int.castRingHom ℂ)

noncomputable def cycloClass {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : Fˣ) (N : ℕ) (i : ℕ) : Finset F := by
  classical
  exact Finset.univ.filter (fun x : F =>
    ∃ u : Fˣ, (u : F) = x ∧ ∃ w ∈ Subgroup.zpowers (α ^ N), u = α ^ i * w)

noncomputable def cycloNum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : Fˣ) (N : ℕ) (i j : ℕ) : ℕ :=
  ((cycloClass α N i).image (· + 1) ∩ cycloClass α N j).card

noncomputable def gaussPeriod {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : Fˣ) (N : ℕ) (i : ℕ) : ℂ :=
  ∑ x ∈ cycloClass α N i, canonAddChar F x

noncomputable def periodPoly {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : Fˣ) (N : ℕ) : Polynomial ℂ :=
  ∏ i ∈ Finset.range N, (Polynomial.X - Polynomial.C (gaussPeriod α N i))

noncomputable def irredCyclicMap (K L : Type*) [Field K] [Field L] [Fintype L] [Algebra K L]
    (α : Lˣ) (N : ℕ) : L →ₗ[K] (Fin ((Fintype.card L - 1) / N) → K) where
  toFun β j := Algebra.trace K L (β * ((α : L) ^ N) ^ (j : ℕ))
  map_add' x y := by
    ext j
    simp [add_mul, map_add]
  map_smul' c x := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Algebra.smul_def, mul_assoc]
    rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]

noncomputable def irredCyclicCode (K L : Type*) [Field K] [Field L] [Fintype L] [Algebra K L]
    (α : Lˣ) (N : ℕ) : Submodule K (Fin ((Fintype.card L - 1) / N) → K) :=
  LinearMap.range (irredCyclicMap K L α N)

def hammingWt {K : Type*} [Zero K] [DecidableEq K] {n : ℕ} (v : Fin n → K) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => v j ≠ 0)).card

noncomputable def weightEnum {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}
    (C : Submodule K (Fin n → K)) : Polynomial ℕ := by
  classical
  exact ∑ v ∈ Finset.univ.filter (fun v : Fin n → K => v ∈ C), Polynomial.X ^ (hammingWt v)

def isMinDist {K : Type*} [Field K] [DecidableEq K] {n : ℕ}
    (C : Submodule K (Fin n → K)) (d : ℕ) : Prop :=
  (∀ c ∈ C, c ≠ 0 → d ≤ hammingWt c) ∧ (∃ c ∈ C, c ≠ 0 ∧ hammingWt c = d)

/-! Helper arithmetic & character lemmas -/

private lemma poly_natCast_eq_C (k : ℕ) : (k : Polynomial ℕ) = Polynomial.C k := by
  rw [← Polynomial.C_eq_natCast, Nat.cast_id]

private lemma eval_one_X_pow (n : ℕ) : Polynomial.eval 1 ((Polynomial.X : Polynomial ℕ) ^ n) = 1 := by
  rw [Polynomial.eval_pow, Polynomial.eval_X, one_pow]

private lemma nat_sub_one_dvd_pow (q m : ℕ) : (q - 1) ∣ (q ^ m - 1) := by
  simpa using Nat.sub_dvd_pow_sub_pow q 1 m

private lemma isPrimitiveRoot_exp_prime (p : ℕ) (hp : p.Prime) :
    IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))) p :=
  Complex.isPrimitiveRoot_exp p hp.ne_zero

private lemma canonAddChar_ne_one (F : Type*) [Field F] [Fintype F] :
    canonAddChar F ≠ 1 := by
  set p := ringChar F
  have hp : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  have _ : NeZero p := ⟨hp.1.ne_zero⟩
  obtain ⟨a, ha⟩ := FiniteField.trace_to_zmod_nondegenerate F (one_ne_zero : (1 : F) ≠ 0)
  rw [one_mul] at ha
  refine AddChar.ne_one_iff.mpr ⟨a, ?_⟩
  have hprim : AddChar.IsPrimitive (AddChar.zmodChar p (by
      rw [← Complex.exp_nat_mul]
      have hpc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.1.ne_zero
      have hmul : (p : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) = 2 * Real.pi * Complex.I := by
        field_simp [hpc]
      rw [hmul, Complex.exp_two_pi_mul_I] :
        (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))) ^ p = 1)) :=
    AddChar.zmodChar_primitive_of_primitive_root p (isPrimitiveRoot_exp_prime p hp.1)
  intro h1
  exact ha ((hprim.zmod_char_eq_one_iff p (Algebra.trace (ZMod p) F a)).mp h1)

private lemma canonAddChar_isPrimitive (F : Type*) [Field F] [Fintype F] :
    AddChar.IsPrimitive (canonAddChar F) :=
  AddChar.IsPrimitive.of_ne_one (canonAddChar_ne_one F)

private lemma canonAddChar_eq_of_ringChar (F : Type*) [Field F] [Fintype F]
    {p : ℕ} (hp : ringChar F = p) [CharP F p] (x : F) :
    letI : Algebra (ZMod p) F := ZMod.algebra F p
    canonAddChar F x =
      (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))) ^
        (Algebra.trace (ZMod p) F x).val := by
  subst hp
  rfl

private lemma canonAddChar_trace_eq (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] (x : L) :
    canonAddChar K (Algebra.trace K L x) = canonAddChar L x := by
  have hchar : ringChar K = ringChar L := Algebra.ringChar_eq K L
  set p := ringChar K with hp_def
  have hp : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  have _ : CharP K p := ringChar.charP K
  have _ : CharP L p := hchar ▸ ringChar.charP L
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  let _ : Algebra (ZMod p) L := ZMod.algebra L p
  have _ : IsScalarTower (ZMod p) K L := IsScalarTower.of_algebraMap_eq (fun r => by
    have : (algebraMap K L).comp (algebraMap (ZMod p) K) = algebraMap (ZMod p) L :=
      Subsingleton.elim _ _
    exact DFunLike.congr_fun this.symm r)
  have htr : Algebra.trace (ZMod p) K (Algebra.trace K L x) = Algebra.trace (ZMod p) L x :=
    Algebra.trace_trace (R := ZMod p) (S := K) (T := L) x
  rw [canonAddChar_eq_of_ringChar K hp_def.symm, canonAddChar_eq_of_ringChar L hchar.symm, htr]

private lemma sum_canonAddChar_units (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    ∑ x ∈ Finset.univ.erase (0 : F), canonAddChar F x = -1 := by
  have hsum : ∑ x : F, canonAddChar F x = 0 :=
    AddChar.sum_eq_zero_of_ne_one (canonAddChar_ne_one F)
  have hsplit : ∑ x ∈ Finset.univ.erase (0 : F), canonAddChar F x + canonAddChar F 0 =
      ∑ x : F, canonAddChar F x :=
    Finset.sum_erase_add Finset.univ (fun x => canonAddChar F x) (Finset.mem_univ 0)
  rw [AddChar.map_zero_eq_one, hsum] at hsplit
  linear_combination hsplit

private lemma sum_canonAddChar_mul_units (F : Type*) [Field F] [Fintype F] [DecidableEq F] (a : F) :
    ∑ x ∈ Finset.univ.erase (0 : F), canonAddChar F (x * a) =
      if a = 0 then (Fintype.card F : ℂ) - 1 else -1 := by
  have hsum : ∑ x : F, canonAddChar F (x * a) = if a = 0 then (Fintype.card F : ℂ) else 0 := by
    simpa using AddChar.sum_mulShift (ψ := canonAddChar F) a (canonAddChar_isPrimitive F)
  have hsplit : ∑ x ∈ Finset.univ.erase (0 : F), canonAddChar F (x * a) + canonAddChar F (0 * a) =
      ∑ x : F, canonAddChar F (x * a) :=
    Finset.sum_erase_add Finset.univ (fun x => canonAddChar F (x * a)) (Finset.mem_univ 0)
  rw [zero_mul, AddChar.map_zero_eq_one, hsum] at hsplit
  split_ifs at hsplit ⊢ <;> linear_combination hsplit

/-! Helper lemmas on cyclotomic classes -/

private lemma card_units_eq (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card Fˣ = Fintype.card F - 1 := by
  rw [Fintype.card_units]

private lemma pow_inj_lt_orderOf {G : Type*} [Group G] {x : G} {a b : ℕ}
    (ha : a < orderOf x) (hb : b < orderOf x) (h : x ^ a = x ^ b) : a = b := by
  wlog hle : a ≤ b generalizing a b
  · exact (this hb ha h.symm (le_of_not_ge hle)).symm
  have hd : orderOf x ∣ b - a := orderOf_dvd_iff_pow_eq_one.mpr (by
    apply mul_left_cancel (a := x ^ a)
    rw [← pow_add, Nat.add_sub_of_le hle, mul_one, h])
  have hlt : b - a < orderOf x := by omega
  have h0 : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
  omega

private lemma orderOf_gen {F : Type*} [Field F] [Fintype F]
    {α : Fˣ} (hα : ∀ u : Fˣ, u ∈ Subgroup.zpowers α) :
    orderOf α = Fintype.card F - 1 := by
  classical
  have htop : Subgroup.zpowers α = ⊤ := eq_top_iff.mpr (fun x _ => hα x)
  have hcard : Nat.card (Subgroup.zpowers α) = Fintype.card Fˣ := by
    rw [htop, Nat.card_eq_fintype_card, Fintype.card_congr Subgroup.topEquiv.toEquiv]
  rw [Nat.card_zpowers, card_units_eq] at hcard
  exact hcard

private lemma mem_cycloClass_iff_exists_unit {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : Fˣ) (N i : ℕ) (x : F) :
    x ∈ cycloClass α N i ↔
      ∃ u : Fˣ, (u : F) = x ∧ ∃ w ∈ Subgroup.zpowers (α ^ N), u = α ^ i * w := by
  classical
  simp [cycloClass]

private lemma mem_cycloClass_iff_zpow {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : Fˣ) (N i : ℕ) (u : Fˣ) :
    (u : F) ∈ cycloClass α N i ↔ ∃ k : ℤ, u = α ^ ((i : ℤ) + (N : ℤ) * k) := by
  rw [mem_cycloClass_iff_exists_unit]
  constructor
  · rintro ⟨v, hv, w, hw, hvw⟩
    have huv : u = v := Units.ext hv.symm
    subst huv
    rcases Subgroup.mem_zpowers_iff.mp hw with ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    rw [hvw, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add]
  · rintro ⟨k, rfl⟩
    refine ⟨α ^ ((i : ℤ) + (N : ℤ) * k), rfl, (α ^ N) ^ k, Subgroup.zpow_mem_zpowers (α ^ N) k, ?_⟩
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add]

private lemma mem_cycloClass_iff_natPow {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : Fˣ} (hα : ∀ u : Fˣ, u ∈ Subgroup.zpowers α)
    {N : ℕ} (hNpos : 0 < N) (hNdvd : N ∣ Fintype.card F - 1) (i : ℕ) (x : F) :
    x ∈ cycloClass α N i ↔
      ∃ j < (Fintype.card F - 1) / N, x = ((α : F) ^ i) * (((α : F) ^ N) ^ j) := by
  have hord : orderOf α = Fintype.card F - 1 := orderOf_gen hα
  have hordN : orderOf (α ^ N) = (Fintype.card F - 1) / N := by
    rw [orderOf_pow' α hNpos.ne', hord, Nat.gcd_eq_right hNdvd]
  constructor
  · intro hx
    rcases (mem_cycloClass_iff_exists_unit α N i x).mp hx with ⟨u, rfl, w, hw, hwu⟩
    rcases Subgroup.mem_zpowers_iff.mp hw with ⟨k, rfl⟩
    have hnpos : 0 < (Fintype.card F - 1) / N := by
      have hpos : 0 < Fintype.card F - 1 := by
        rw [← hord]; exact orderOf_pos α
      exact Nat.div_pos (Nat.le_of_dvd hpos hNdvd) hNpos
    set n := (Fintype.card F - 1) / N
    set j := (k % (n : ℤ)).toNat
    have hj_lt : j < n := by
      have h1 : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hnpos.ne')
      have h2 : k % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos k (Int.natCast_pos.mpr hnpos)
      omega
    have hj_eq : (j : ℤ) = k % (n : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg k (Int.natCast_ne_zero.mpr hnpos.ne'))
    have hpow : (α ^ N) ^ k = (α ^ N) ^ j := by
      rw [← zpow_natCast (α ^ N) j, hj_eq, ← zpow_mod_orderOf, hordN]
    refine ⟨j, hj_lt, ?_⟩
    rw [hwu, hpow]
    simp [Units.val_mul, Units.val_pow_eq_pow_val]
  · rintro ⟨j, _, rfl⟩
    rw [mem_cycloClass_iff_exists_unit]
    refine ⟨α ^ i * (α ^ N) ^ j, by simp [Units.val_mul, Units.val_pow_eq_pow_val],
      (α ^ N) ^ j, Subgroup.npow_mem_zpowers (α ^ N) j, rfl⟩

private lemma card_cycloClass {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : Fˣ} (hα : ∀ u : Fˣ, u ∈ Subgroup.zpowers α)
    {N : ℕ} (hNpos : 0 < N) (hNdvd : N ∣ Fintype.card F - 1) (i : ℕ) :
    (cycloClass α N i).card = (Fintype.card F - 1) / N := by
  have hord : orderOf α = Fintype.card F - 1 := orderOf_gen hα
  have hordN : orderOf (α ^ N) = (Fintype.card F - 1) / N := by
    rw [orderOf_pow' α hNpos.ne', hord, Nat.gcd_eq_right hNdvd]
  set n := (Fintype.card F - 1) / N
  have himg : cycloClass α N i =
      (Finset.range n).image (fun j => ((α : F) ^ i) * (((α : F) ^ N) ^ j)) := by
    ext x
    rw [mem_cycloClass_iff_natPow hα hNpos hNdvd i x, Finset.mem_image]
    simp only [Finset.mem_range]
    exact ⟨fun ⟨j, hj, hx⟩ => ⟨j, hj, hx.symm⟩, fun ⟨j, hj, hx⟩ => ⟨j, hj, hx.symm⟩⟩
  rw [himg, Finset.card_image_of_injOn, Finset.card_range]
  intro j₁ hj₁ j₂ hj₂ heq
  simp only [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂
  have hne : ((α : F) ^ i) ≠ 0 := pow_ne_zero i α.ne_zero
  have heq' : ((α : F) ^ N) ^ j₁ = ((α : F) ^ N) ^ j₂ := mul_left_cancel₀ hne heq
  have hu : (α ^ N) ^ j₁ = (α ^ N) ^ j₂ := Units.ext (by simpa [Units.val_pow_eq_pow_val] using heq')
  exact pow_inj_lt_orderOf (hordN.symm ▸ hj₁) (hordN.symm ▸ hj₂) hu

private lemma cycloClass_zero_not_mem {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : Fˣ) (N i : ℕ) : (0 : F) ∉ cycloClass α N i := by
  intro h
  rcases (mem_cycloClass_iff_exists_unit α N i 0).mp h with ⟨u, hu, _⟩
  exact u.ne_zero hu

private lemma cycloClass_disjoint {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : Fˣ} (hα : ∀ u : Fˣ, u ∈ Subgroup.zpowers α)
    {N : ℕ} (hNdvd : N ∣ Fintype.card F - 1) {i₁ i₂ : ℕ}
    (h1 : i₁ < N) (h2 : i₂ < N) (hne : i₁ ≠ i₂) :
    Disjoint (cycloClass α N i₁) (cycloClass α N i₂) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rcases (mem_cycloClass_iff_exists_unit α N i₁ x).mp hx1 with ⟨u, rfl, _⟩
  rcases (mem_cycloClass_iff_zpow α N i₁ u).mp hx1 with ⟨k₁, h1eq⟩
  rcases (mem_cycloClass_iff_zpow α N i₂ u).mp hx2 with ⟨k₂, h2eq⟩
  have heq : α ^ ((i₁ : ℤ) + (N : ℤ) * k₁) = α ^ ((i₂ : ℤ) + (N : ℤ) * k₂) :=
    h1eq.symm.trans h2eq
  have hord : (orderOf α : ℤ) ∣ ((i₁ : ℤ) + (N : ℤ) * k₁) - ((i₂ : ℤ) + (N : ℤ) * k₂) :=
    (zpow_eq_zpow_iff_modEq.mp heq).symm.dvd
  rw [orderOf_gen hα] at hord
  have hNdvd' : (N : ℤ) ∣ (Fintype.card F - 1 : ℕ) := Int.ofNat_dvd.mpr hNdvd
  have hNdiv : (N : ℤ) ∣ ((i₁ : ℤ) + (N : ℤ) * k₁) - ((i₂ : ℤ) + (N : ℤ) * k₂) :=
    dvd_trans hNdvd' hord
  have hNdiff : (N : ℤ) ∣ (i₁ : ℤ) - (i₂ : ℤ) := by
    have hre : (i₁ : ℤ) - (i₂ : ℤ) =
        (((i₁ : ℤ) + (N : ℤ) * k₁) - ((i₂ : ℤ) + (N : ℤ) * k₂)) - (N : ℤ) * (k₁ - k₂) := by ring
    rw [hre]
    exact dvd_sub hNdiv (dvd_mul_right _ _)
  rcases hNdiff with ⟨t, ht⟩
  have ht0 : t = 0 := by
    have hlt1 : -(N : ℤ) < (i₁ : ℤ) - (i₂ : ℤ) := by omega
    have hlt2 : (i₁ : ℤ) - (i₂ : ℤ) < (N : ℤ) := by omega
    nlinarith
  have hsub0 : (i₁ : ℤ) - (i₂ : ℤ) = 0 := by rw [ht, ht0, mul_zero]
  exact hne (by omega)

private lemma biUnion_cycloClass {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : Fˣ} (hα : ∀ u : Fˣ, u ∈ Subgroup.zpowers α)
    {N : ℕ} (hNpos : 0 < N) :
    (Finset.range N).biUnion (cycloClass α N) = Finset.univ.erase (0 : F) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨i, _, hx⟩
    intro hx0
    rw [hx0] at hx
    exact cycloClass_zero_not_mem α N i hx
  · intro hx0
    set u : Fˣ := Units.mk0 x hx0
    rcases Subgroup.mem_zpowers_iff.mp (hα u) with ⟨m, hm⟩
    set r0 := (m % (N : ℤ)).toNat
    have hr0_lt : r0 < N := by
      have h1 : 0 ≤ m % (N : ℤ) := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hNpos.ne')
      have h2 : m % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos m (Int.natCast_pos.mpr hNpos)
      omega
    have hr0_eq : (r0 : ℤ) = m % (N : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg m (Int.natCast_ne_zero.mpr hNpos.ne'))
    refine ⟨r0, hr0_lt, ?_⟩
    have hu_eq : (u : F) = x := rfl
    rw [← hu_eq, mem_cycloClass_iff_zpow]
    refine ⟨m / (N : ℤ), ?_⟩
    rw [← hm, hr0_eq, add_comm, Int.mul_ediv_add_emod]

private lemma cycloClass_mul_bij {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : Fˣ) (N i j : ℕ) {a : F} (ha : a ∈ cycloClass α N i) :
    (cycloClass α N j).image (a * ·) = cycloClass α N (i + j) := by
  rcases (mem_cycloClass_iff_exists_unit α N i a).mp ha with ⟨ua, rfl, _⟩
  rcases (mem_cycloClass_iff_zpow α N i ua).mp ha with ⟨ka, hka⟩
  ext y
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases (mem_cycloClass_iff_exists_unit α N j x).mp hx with ⟨ux, rfl, _⟩
    rcases (mem_cycloClass_iff_zpow α N j ux).mp hx with ⟨kx, hkx⟩
    have hmul : ((ua * ux : Fˣ) : F) = (ua : F) * (ux : F) := rfl
    rw [← hmul, mem_cycloClass_iff_zpow]
    refine ⟨ka + kx, ?_⟩
    rw [hka, hkx, ← zpow_add]
    congr 1; push_cast; ring
  · intro hy
    rcases (mem_cycloClass_iff_exists_unit α N (i + j) y).mp hy with ⟨uy, rfl, _⟩
    rcases (mem_cycloClass_iff_zpow α N (i + j) uy).mp hy with ⟨ky, hky⟩
    refine ⟨((ua⁻¹ * uy : Fˣ) : F), ?_, by simp⟩
    rw [mem_cycloClass_iff_zpow]
    refine ⟨ky - ka, ?_⟩
    rw [hka, hky, ← zpow_neg, ← zpow_add]
    congr 1; push_cast; ring

private lemma gaussPeriod_mul_shift {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : Fˣ) (N k : ℕ) {a : F} (ha : a ∈ cycloClass α N k) :
    ∑ z ∈ cycloClass α N 0, canonAddChar F (a * z) = gaussPeriod α N k := by
  have ha0 : a ≠ 0 := fun h => cycloClass_zero_not_mem α N k (h ▸ ha)
  have himg : (cycloClass α N 0).image (a * ·) = cycloClass α N k := by
    simpa using cycloClass_mul_bij α N k 0 ha
  unfold gaussPeriod
  rw [← himg, Finset.sum_image]
  intro x _ y _ hxy
  exact mul_left_cancel₀ ha0 hxy

/-! Lemma 6 engine: image of Kˣ in Lˣ and multiset equality -/

private lemma algebraMap_units_eq_zpowers (K L : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Field L] [Fintype L] [DecidableEq L] [Algebra K L]
    {α : Lˣ} (hα : ∀ u : Lˣ, u ∈ Subgroup.zpowers α) :
    (Units.map (algebraMap K L).toMonoidHom).range =
      Subgroup.zpowers (α ^ ((Fintype.card L - 1) / (Fintype.card K - 1))) := by
  set q := Fintype.card K
  set r := Fintype.card L
  have hq_pos : 0 < q - 1 := by have := Fintype.one_lt_card (α := K); omega
  have hr_pos : 0 < r - 1 := by have := Fintype.one_lt_card (α := L); omega
  have hdvd : (q - 1) ∣ (r - 1) := by
    have hrm : r = q ^ Module.finrank K L := Module.card_eq_pow_finrank (K := K) (V := L)
    rw [hrm]; exact nat_sub_one_dvd_pow q (Module.finrank K L)
  have hdiv_pos : 0 < (r - 1) / (q - 1) := Nat.div_pos (Nat.le_of_dvd hr_pos hdvd) hq_pos
  have hord : orderOf α = r - 1 := orderOf_gen hα
  have hord_sub : orderOf (α ^ ((r - 1) / (q - 1))) = q - 1 := by
    rw [orderOf_pow' α hdiv_pos.ne', hord, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hdvd)]
    exact Nat.div_div_self hdvd hr_pos.ne'
  have hcard1 : Nat.card (Units.map (algebraMap K L).toMonoidHom).range = q - 1 := by
    have hinj : Function.Injective (Units.map (algebraMap K L).toMonoidHom) :=
      Units.map_injective (algebraMap K L).injective
    have heq : Nat.card (Units.map (algebraMap K L).toMonoidHom).range =
        Nat.card (Set.range (Units.map (algebraMap K L).toMonoidHom)) := rfl
    rw [heq, Nat.card_range_of_injective hinj, Nat.card_eq_fintype_card, card_units_eq]
  have hcard2 : Nat.card (Subgroup.zpowers (α ^ ((r - 1) / (q - 1)))) = q - 1 := by
    rw [Nat.card_zpowers, hord_sub]
  apply Subgroup.eq_of_le_of_card_ge
  · rintro u ⟨v, rfl⟩
    have hvpow : v ^ (q - 1) = 1 := by
      rw [← card_units_eq K]
      exact pow_card_eq_one
    have hupow : (Units.map (algebraMap K L).toMonoidHom v) ^ (q - 1) = 1 := by
      rw [← map_pow, hvpow, map_one]
    rcases Subgroup.mem_zpowers_iff.mp (hα (Units.map (algebraMap K L).toMonoidHom v)) with ⟨k, hk⟩
    rw [← hk, ← zpow_natCast, ← zpow_mul] at hupow
    have hdvd_ord : (orderOf α : ℤ) ∣ k * (q - 1 : ℕ) :=
      orderOf_dvd_iff_zpow_eq_one.mpr hupow
    rw [hord] at hdvd_ord
    have hmul_eq : ((r - 1 : ℕ) : ℤ) = (((r - 1) / (q - 1) : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_mul_cancel hdvd).symm
    rw [hmul_eq] at hdvd_ord
    have hdiv_k : (((r - 1) / (q - 1) : ℕ) : ℤ) ∣ k := by
      rcases hdvd_ord with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hqne : ((q - 1 : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hq_pos.ne'
      nlinarith
    rcases hdiv_k with ⟨t, rfl⟩
    rw [← hk]
    refine Subgroup.mem_zpowers_iff.mpr ⟨t, ?_⟩
    rw [← zpow_natCast, ← zpow_mul]
  · rw [hcard1, hcard2]

private lemma multiset_haw (K L : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Field L] [Fintype L] [DecidableEq L] [Algebra K L]
    {α : Lˣ} (hα : ∀ u : Lˣ, u ∈ Subgroup.zpowers α)
    {e₁ : ℕ} (he₁_pos : 0 < e₁) (he₁_dvd : e₁ ∣ Fintype.card L - 1) (i : ℕ) :
    let q := Fintype.card K
    let r := Fintype.card L
    let d := Nat.gcd ((r - 1) / (q - 1)) e₁
    ((Finset.univ.erase (0 : K) ×ˢ cycloClass α e₁ i).val.map
        (fun p => algebraMap K L p.1 * p.2)) =
      ((q - 1) * d / e₁) • (cycloClass α d i).val := by
  classical
  intro q r d
  have hq_pos : 0 < q - 1 := by have := Fintype.one_lt_card (α := K); omega
  have hr_pos : 0 < r - 1 := by have := Fintype.one_lt_card (α := L); omega
  have hdvd_qr : (q - 1) ∣ (r - 1) := by
    have hrm : r = q ^ Module.finrank K L := Module.card_eq_pow_finrank (K := K) (V := L)
    rw [hrm]; exact nat_sub_one_dvd_pow q (Module.finrank K L)
  set a := (r - 1) / (q - 1)
  have ha_pos : 0 < a := Nat.div_pos (Nat.le_of_dvd hr_pos hdvd_qr) hq_pos
  have ha_dvd : a ∣ r - 1 := Nat.div_dvd_of_dvd hdvd_qr
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right a he₁_pos
  have hd_dvd_a : d ∣ a := Nat.gcd_dvd_left a e₁
  have hd_dvd_e₁ : d ∣ e₁ := Nat.gcd_dvd_right a e₁
  have hd_dvd_r : d ∣ r - 1 := dvd_trans hd_dvd_e₁ he₁_dvd
  have hord : orderOf α = r - 1 := orderOf_gen hα
  have hord_a : orderOf (α ^ a) = q - 1 := by
    rw [orderOf_pow' α ha_pos.ne', hord, Nat.gcd_eq_right ha_dvd]
    exact Nat.div_div_self hdvd_qr hr_pos.ne'
  have hord_e₁ : orderOf (α ^ e₁) = (r - 1) / e₁ := by
    rw [orderOf_pow' α he₁_pos.ne', hord, Nat.gcd_eq_right he₁_dvd]
  have hord_d : orderOf (α ^ d) = (r - 1) / d := by
    rw [orderOf_pow' α hd_pos.ne', hord, Nat.gcd_eq_right hd_dvd_r]
  have himgK : (Units.map (algebraMap K L).toMonoidHom).range = Subgroup.zpowers (α ^ a) :=
    algebraMap_units_eq_zpowers K L hα
  set H₁ := Subgroup.zpowers (α ^ a)
  set H₂ := Subgroup.zpowers (α ^ e₁)
  set Hd := Subgroup.zpowers (α ^ d)
  have hH₁_le : H₁ ≤ Hd := by
    rw [Subgroup.zpowers_le]
    rcases hd_dvd_a with ⟨t, ht⟩
    rw [ht, pow_mul]
    exact Subgroup.npow_mem_zpowers (α ^ d) t
  have hH₂_le : H₂ ≤ Hd := by
    rw [Subgroup.zpowers_le]
    rcases hd_dvd_e₁ with ⟨t, ht⟩
    rw [ht, pow_mul]
    exact Subgroup.npow_mem_zpowers (α ^ d) t
  let φ : H₁ × H₂ →* Hd :=
    { toFun := fun p => ⟨p.1.1 * p.2.1, Hd.mul_mem (hH₁_le p.1.2) (hH₂_le p.2.2)⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp [mul_mul_mul_comm] }
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨w, hw⟩
    rcases Subgroup.mem_zpowers_iff.mp hw with ⟨m, rfl⟩
    have hbez : (d : ℤ) = (a : ℤ) * Nat.gcdA a e₁ + (e₁ : ℤ) * Nat.gcdB a e₁ :=
      Nat.gcd_eq_gcd_ab a e₁
    refine ⟨(⟨(α ^ a) ^ (m * Nat.gcdA a e₁), Subgroup.mem_zpowers_iff.mpr ⟨_, rfl⟩⟩,
             ⟨(α ^ e₁) ^ (m * Nat.gcdB a e₁), Subgroup.mem_zpowers_iff.mpr ⟨_, rfl⟩⟩), ?_⟩
    ext
    simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul]
    norm_cast
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_mul,
      ← zpow_add]
    congr 1; rw [hbez]; ring
  have hfiber_card : ∀ w : Hd, (Finset.univ.filter (fun p : H₁ × H₂ => φ p = w)).card =
      (q - 1) * d / e₁ := by
    have hcard_H₁ : Fintype.card H₁ = q - 1 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hord_a]
    have hcard_H₂ : Fintype.card H₂ = (r - 1) / e₁ := by
      rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hord_e₁]
    have hcard_Hd : Fintype.card Hd = (r - 1) / d := by
      rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hord_d]
    have hker_card : ∀ w : Hd, (Finset.univ.filter (fun p : H₁ × H₂ => φ p = w)).card =
        (Finset.univ.filter (fun p : H₁ × H₂ => φ p = 1)).card := by
      intro w
      obtain ⟨p₀, rfl⟩ := hφ_surj w
      refine Finset.card_bij (fun p _ => p₀⁻¹ * p) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [map_mul, map_inv, hp, inv_mul_cancel]
      · intro p₁ _ p₂ _ h
        exact mul_left_cancel h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨p₀ * p, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, hp, mul_one]
    have htotal : Fintype.card (H₁ × H₂) =
        Fintype.card Hd * (Finset.univ.filter (fun p : H₁ × H₂ => φ p = 1)).card := by
      have h1 : Fintype.card (H₁ × H₂) =
          ∑ w : Hd, (Finset.univ.filter (fun p : H₁ × H₂ => φ p = w)).card := by
        rw [← Finset.card_univ]
        exact Finset.card_eq_sum_card_fiberwise (f := φ) (s := Finset.univ) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)
      rw [h1]
      simp_rw [hker_card]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    intro w
    rw [hker_card w]
    have hprod : Fintype.card (H₁ × H₂) = (q - 1) * ((r - 1) / e₁) := by
      rw [Fintype.card_prod, hcard_H₁, hcard_H₂]
    rw [hprod, hcard_Hd] at htotal
    have hHd_pos : 0 < (r - 1) / d := Nat.div_pos (Nat.le_of_dvd hr_pos hd_dvd_r) hd_pos
    have hmuleq : ((r - 1) / d) * ((q - 1) * d / e₁) = (q - 1) * ((r - 1) / e₁) := by
      have hdiv_e1 : e₁ ∣ (q - 1) * d := by
        have h1 : e₁ ∣ (r - 1) := he₁_dvd
        have h2 : (r - 1) = (q - 1) * a := (Nat.mul_div_cancel' hdvd_qr).symm
        rw [h2] at h1
        have hcop : Nat.Coprime (e₁ / d) (a / d) := (Nat.coprime_div_gcd_div_gcd hd_pos).symm
        have h3 : (e₁ / d) ∣ (q - 1) * (a / d) := by
          have : e₁ = d * (e₁ / d) := (Nat.mul_div_cancel' hd_dvd_e₁).symm
          have ha' : a = d * (a / d) := (Nat.mul_div_cancel' hd_dvd_a).symm
          rw [this, ha', mul_left_comm] at h1
          exact (Nat.mul_dvd_mul_iff_left hd_pos).mp h1
        have h4 : (e₁ / d) ∣ (q - 1) := hcop.dvd_of_dvd_mul_right h3
        rcases h4 with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        calc (q - 1) * d = (e₁ / d) * t * d := by rw [ht]
          _ = (e₁ / d * d) * t := by ring
          _ = e₁ * t := by rw [Nat.div_mul_cancel hd_dvd_e₁]
      have hmul1 : e₁ * ((r - 1) / d * ((q - 1) * d / e₁)) =
          e₁ * ((q - 1) * ((r - 1) / e₁)) := by
        calc e₁ * ((r - 1) / d * ((q - 1) * d / e₁))
            = (r - 1) / d * (e₁ * ((q - 1) * d / e₁)) := by ring
          _ = (r - 1) / d * ((q - 1) * d) := by rw [Nat.mul_div_cancel' hdiv_e1]
          _ = ((r - 1) / d * d) * (q - 1) := by ring
          _ = (r - 1) * (q - 1) := by rw [Nat.div_mul_cancel hd_dvd_r]
          _ = (q - 1) * (e₁ * ((r - 1) / e₁)) := by rw [Nat.mul_div_cancel' he₁_dvd, mul_comm]
          _ = e₁ * ((q - 1) * ((r - 1) / e₁)) := by ring
      exact Nat.eq_of_mul_eq_mul_left he₁_pos hmul1
    have htotal' : ((r - 1) / d) * (Finset.univ.filter (fun p : H₁ × H₂ => φ p = 1)).card =
        ((r - 1) / d) * ((q - 1) * d / e₁) := by
      rw [← htotal, hmuleq]
    exact Nat.eq_of_mul_eq_mul_left hHd_pos htotal'
  ext z
  rw [Multiset.count_nsmul, Multiset.count_map]
  have hcount_rhs : Multiset.count z (cycloClass α d i).val = if z ∈ cycloClass α d i then 1 else 0 :=
    Multiset.count_eq_of_nodup (cycloClass α d i).nodup
  rw [hcount_rhs]
  by_cases hz : z ∈ cycloClass α d i
  · rw [if_pos hz, mul_one]
    rcases (mem_cycloClass_iff_exists_unit α d i z).mp hz with ⟨uz, rfl, wz, hwz, hαw⟩
    rw [← hfiber_card ⟨wz, hwz⟩]
    have hcard_lhs : (Multiset.filter (fun p : K × L => (uz : L) = algebraMap K L p.1 * p.2)
        (Finset.univ.erase (0 : K) ×ˢ cycloClass α e₁ i).val).card =
        ((Finset.univ.erase (0 : K) ×ˢ cycloClass α e₁ i).filter
          (fun p : K × L => algebraMap K L p.1 * p.2 = (uz : L))).card := by
      change ((Finset.univ.erase (0 : K) ×ˢ cycloClass α e₁ i).filter
        (fun p : K × L => (uz : L) = algebraMap K L p.1 * p.2)).card = _
      congr 1; ext p; simp [eq_comm]
    rw [hcard_lhs]
    refine Finset.card_bij
      (fun p hp =>
        let hp' := (Finset.mem_filter.mp hp).1
        let h1 := (Finset.mem_erase.mp (Finset.mem_product.mp hp').1).1
        let h2 := (Finset.mem_product.mp hp').2
        let u1 : Lˣ := Units.map (algebraMap K L).toMonoidHom (Units.mk0 p.1 h1)
        let u2 : Lˣ := Units.mk0 p.2 (fun h0 => cycloClass_zero_not_mem α e₁ i (h0 ▸ h2))
        (⟨u1, himgK ▸ ⟨Units.mk0 p.1 h1, rfl⟩⟩,
         ⟨(α ^ i)⁻¹ * u2, by
           rcases (mem_cycloClass_iff_exists_unit α e₁ i p.2).mp h2 with ⟨v, hv, w2, hw2, hvw2⟩
           have : u2 = v := Units.ext hv.symm
           rw [this, hvw2, inv_mul_cancel_left]; exact hw2⟩))
      ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply Subtype.ext
      apply Units.ext
      have hpeq := (Finset.mem_filter.mp hp).2
      simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul, Units.coe_map,
        MonoidHom.coe_coe, Units.val_mk0]
      have h1 : ((α ^ i : Lˣ) : L) * (((α ^ i)⁻¹ : Lˣ) : L) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have h2 : ((α ^ i : Lˣ) : L) * (wz : L) = (uz : L) := by
        rw [← Units.val_mul]; exact (congrArg Units.val hαw).symm
      apply mul_left_cancel₀ (α ^ i).ne_zero
      calc ((α ^ i : Lˣ) : L) * (algebraMap K L p.1 * ((((α ^ i)⁻¹ : Lˣ) : L) * p.2))
          = (((α ^ i : Lˣ) : L) * (((α ^ i)⁻¹ : Lˣ) : L)) * (algebraMap K L p.1 * p.2) := by ring
        _ = 1 * (uz : L) := by rw [h1, hpeq]
        _ = ((α ^ i : Lˣ) : L) * (wz : L) := by rw [one_mul, h2]
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1eq := congrArg (fun q : H₁ × H₂ => (q.1.1 : L)) heq
      have h2eq := congrArg (fun q : H₁ × H₂ => (q.2.1 : L)) heq
      simp only [Units.coe_map, MonoidHom.coe_coe, Units.val_mk0, Units.val_mul] at h1eq h2eq
      exact Prod.ext ((algebraMap K L).injective h1eq)
        (mul_left_cancel₀ ((α ^ i)⁻¹).ne_zero h2eq)
    · intro q_pair hq_pair
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq_pair
      have hq1_mem : q_pair.1.1 ∈ (Units.map (algebraMap K L).toMonoidHom).range :=
        himgK.symm ▸ q_pair.1.2
      rcases hq1_mem with ⟨k₁, hk₁⟩
      refine ⟨((k₁ : K), ((α ^ i * q_pair.2.1 : Lˣ) : L)), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase, Finset.mem_univ,
          and_true]
        refine ⟨⟨k₁.ne_zero, ?_⟩, ?_⟩
        · rw [mem_cycloClass_iff_exists_unit]
          exact ⟨α ^ i * q_pair.2.1, rfl, q_pair.2.1, q_pair.2.2, rfl⟩
        · have hphi : q_pair.1.1 * q_pair.2.1 = wz := congrArg Subtype.val hq_pair
          have hmul : algebraMap K L (k₁ : K) = (q_pair.1.1 : L) := by
            simpa using congrArg Units.val hk₁
          rw [hmul]
          calc (q_pair.1.1 : L) * ((α ^ i * q_pair.2.1 : Lˣ) : L)
              = ((α ^ i * (q_pair.1.1 * q_pair.2.1) : Lˣ) : L) := by
                  simp [Units.val_mul]; ring
            _ = ((α ^ i * wz : Lˣ) : L) := by rw [hphi]
            _ = (uz : L) := (congrArg Units.val hαw).symm
      · apply Prod.ext
        · apply Subtype.ext; apply Units.ext
          simpa using congrArg Units.val hk₁
        · apply Subtype.ext; apply Units.ext
          simp [Units.val_mul]
  · rw [if_neg hz, mul_zero]
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro p hp heq
    have h1 := (Finset.mem_erase.mp (Finset.mem_product.mp hp).1).1
    have h2 := (Finset.mem_product.mp hp).2
    rcases (mem_cycloClass_iff_exists_unit α e₁ i p.2).mp h2 with ⟨u2, hu2, w2, hw2, hvw2⟩
    set u1 : Lˣ := Units.map (algebraMap K L).toMonoidHom (Units.mk0 p.1 h1)
    have hu1 : u1 ∈ H₁ := himgK ▸ ⟨Units.mk0 p.1 h1, rfl⟩
    apply hz
    rw [heq, mem_cycloClass_iff_exists_unit]
    refine ⟨u1 * u2, ?_, u1 * w2, Hd.mul_mem (hH₁_le hu1) (hH₂_le hw2), ?_⟩
    · simp [u1, hu2]
    · rw [hvw2]; exact (mul_left_comm (α ^ i) u1 w2).symm

/-! Master weight formula (eqn-wtmain) -/

private lemma wt_formula_complex (K L : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Field L] [Fintype L] [DecidableEq L] [Algebra K L]
    {q r : ℕ} (hcardK : Fintype.card K = q) (hcardL : Fintype.card L = r)
    {α : Lˣ} (hα : ∀ u : Lˣ, u ∈ Subgroup.zpowers α)
    {N : ℕ} (hNpos : 0 < N) (hNdvd : N ∣ r - 1)
    {β : L} {k : ℕ} (hβ : β ∈ cycloClass α (Nat.gcd ((r - 1) / (q - 1)) N) k) :
    let N₁ := Nat.gcd ((r - 1) / (q - 1)) N
    ((q * N * hammingWt (irredCyclicMap K L α N β) : ℕ) : ℂ) =
      ((q - 1 : ℕ) : ℂ) * ((r - 1 : ℕ) - (N₁ : ℂ) * gaussPeriod α N₁ k) := by
  intro N₁
  subst hcardK; subst hcardL
  set q := Fintype.card K
  set r := Fintype.card L
  set n := (r - 1) / N
  have hq_pos : 0 < q - 1 := by have := Fintype.one_lt_card (α := K); omega
  have hr_pos : 0 < r - 1 := by have := Fintype.one_lt_card (α := L); omega
  have hdvd_qr : (q - 1) ∣ (r - 1) := by
    have hrm : r = q ^ Module.finrank K L := Module.card_eq_pow_finrank (K := K) (V := L)
    rw [hrm]; exact nat_sub_one_dvd_pow q (Module.finrank K L)
  have hN₁_pos : 0 < N₁ := Nat.gcd_pos_of_pos_right _ hNpos
  have hN₁_dvd_N : N₁ ∣ N := Nat.gcd_dvd_right _ N
  have hN₁_dvd_a : N₁ ∣ (r - 1) / (q - 1) := Nat.gcd_dvd_left _ N
  have hN_dvd_qN1 : N ∣ (q - 1) * N₁ := by
    have h1 : N ∣ (q - 1) * ((r - 1) / (q - 1)) := by
      rwa [Nat.mul_div_cancel' hdvd_qr]
    have hcop : Nat.Coprime (N / N₁) (((r - 1) / (q - 1)) / N₁) :=
      (Nat.coprime_div_gcd_div_gcd hN₁_pos).symm
    have h2 : (N / N₁) ∣ (q - 1) * (((r - 1) / (q - 1)) / N₁) := by
      have hN' : N = N₁ * (N / N₁) := (Nat.mul_div_cancel' hN₁_dvd_N).symm
      have ha' : (r - 1) / (q - 1) = N₁ * (((r - 1) / (q - 1)) / N₁) :=
        (Nat.mul_div_cancel' hN₁_dvd_a).symm
      rw [hN', ha', mul_left_comm] at h1
      exact (Nat.mul_dvd_mul_iff_left hN₁_pos).mp h1
    have h3 : (N / N₁) ∣ (q - 1) := hcop.dvd_of_dvd_mul_right h2
    rcases h3 with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    calc (q - 1) * N₁ = (N / N₁) * t * N₁ := by rw [ht]
      _ = (N / N₁ * N₁) * t := by ring
      _ = N * t := by rw [Nat.div_mul_cancel hN₁_dvd_N]
  set Z := (Finset.univ.filter (fun j : Fin n => irredCyclicMap K L α N β j = 0)).card
  have hwt_add_Z : hammingWt (irredCyclicMap K L α N β) + Z = n := by
    unfold hammingWt
    have hdisj : Disjoint
        (Finset.univ.filter (fun j : Fin n => irredCyclicMap K L α N β j ≠ 0))
        (Finset.univ.filter (fun j : Fin n => irredCyclicMap K L α N β j = 0)) := by
      rw [Finset.disjoint_filter]
      intro _ _ h1 h2; exact h1 h2
    have hunion :
        (Finset.univ.filter (fun j : Fin n => irredCyclicMap K L α N β j ≠ 0)) ∪
        (Finset.univ.filter (fun j : Fin n => irredCyclicMap K L α N β j = 0)) = Finset.univ := by
      ext j; by_cases h : irredCyclicMap K L α N β j = 0 <;> simp [h]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  have hZ_char : ((q * Z : ℕ) : ℂ) =
      ∑ j : Fin n, ∑ y : K, canonAddChar L (algebraMap K L y * (β * ((α : L) ^ N) ^ (j : ℕ))) := by
    have hinner : ∀ j : Fin n,
        ∑ y : K, canonAddChar L (algebraMap K L y * (β * ((α : L) ^ N) ^ (j : ℕ))) =
          if irredCyclicMap K L α N β j = 0 then (q : ℂ) else 0 := by
      intro j
      have htr : ∀ y : K,
          canonAddChar L (algebraMap K L y * (β * ((α : L) ^ N) ^ (j : ℕ))) =
            canonAddChar K (y * irredCyclicMap K L α N β j) := by
        intro y
        rw [← canonAddChar_trace_eq K L, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
        rfl
      simp_rw [htr]
      simpa using AddChar.sum_mulShift (ψ := canonAddChar K) (irredCyclicMap K L α N β j)
        (canonAddChar_isPrimitive K)
    simp_rw [hinner]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    push_cast [Z]; ring
  have hbij : ∑ j : Fin n, ∑ y : K, canonAddChar L (algebraMap K L y * (β * ((α : L) ^ N) ^ (j : ℕ))) =
      ∑ x ∈ cycloClass α N 0, ∑ y : K, canonAddChar L (algebraMap K L y * (β * x)) := by
    have hord : orderOf α = r - 1 := orderOf_gen hα
    have hordN : orderOf (α ^ N) = n := by
      rw [orderOf_pow' α hNpos.ne', hord, Nat.gcd_eq_right hNdvd]
    refine Finset.sum_bij (fun j _ => ((α : L) ^ N) ^ (j : ℕ)) ?_ ?_ ?_ ?_
    · intro j _
      rw [mem_cycloClass_iff_natPow hα hNpos hNdvd 0]
      exact ⟨j.1, j.2, by simp⟩
    · intro j₁ _ j₂ _ heq
      have hu : (α ^ N) ^ (j₁ : ℕ) = (α ^ N) ^ (j₂ : ℕ) :=
        Units.ext (by simpa [Units.val_pow_eq_pow_val] using heq)
      exact Fin.ext (pow_inj_lt_orderOf (hordN.symm ▸ j₁.2) (hordN.symm ▸ j₂.2) hu)
    · intro x hx
      rcases (mem_cycloClass_iff_natPow hα hNpos hNdvd 0 x).mp hx with ⟨j, hj, rfl⟩
      exact ⟨⟨j, hj⟩, Finset.mem_univ _, by simp⟩
    · intro j _; rfl
  have hsplit_y : ∑ x ∈ cycloClass α N 0, ∑ y : K, canonAddChar L (algebraMap K L y * (β * x)) =
      (n : ℂ) + ∑ p ∈ (Finset.univ.erase (0 : K) ×ˢ cycloClass α N 0),
        canonAddChar L (β * (algebraMap K L p.1 * p.2)) := by
    have hstep : ∀ x ∈ cycloClass α N 0,
        ∑ y : K, canonAddChar L (algebraMap K L y * (β * x)) =
          1 + ∑ y ∈ Finset.univ.erase (0 : K), canonAddChar L (β * (algebraMap K L y * x)) := by
      intro x _
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : K))]
      simp only [map_zero, zero_mul, AddChar.map_zero_eq_one]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1; ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_const,
      card_cycloClass hα hNpos hNdvd 0, nsmul_eq_mul, mul_one, Finset.sum_product_right]
  have hhaw := multiset_haw K L hα hNpos hNdvd 0
  have hsum_haw : ∑ p ∈ (Finset.univ.erase (0 : K) ×ˢ cycloClass α N 0),
      canonAddChar L (β * (algebraMap K L p.1 * p.2)) =
      (((q - 1) * N₁ / N : ℕ) : ℂ) * gaussPeriod α N₁ k := by
    have h1 : ∑ p ∈ (Finset.univ.erase (0 : K) ×ˢ cycloClass α N 0),
        canonAddChar L (β * (algebraMap K L p.1 * p.2)) =
        (((Finset.univ.erase (0 : K) ×ˢ cycloClass α N 0).val.map
          (fun p => algebraMap K L p.1 * p.2)).map (fun z => canonAddChar L (β * z))).sum := by
      rw [Multiset.map_map]; rfl
    rw [h1, hhaw, Multiset.map_nsmul, Multiset.sum_nsmul, nsmul_eq_mul]
    congr 1
    exact gaussPeriod_mul_shift α N₁ k hβ
  have hqZ : ((q * Z : ℕ) : ℂ) = (n : ℂ) + (((q - 1) * N₁ / N : ℕ) : ℂ) * gaussPeriod α N₁ k := by
    rw [hZ_char, hbij, hsplit_y, hsum_haw]
  have hNn : (N : ℂ) * (n : ℂ) = ((r - 1 : ℕ) : ℂ) := by
    exact_mod_cast Nat.mul_div_cancel' hNdvd
  have hNmult : (N : ℂ) * (((q - 1) * N₁ / N : ℕ) : ℂ) = ((q - 1 : ℕ) : ℂ) * (N₁ : ℂ) := by
    exact_mod_cast Nat.mul_div_cancel' hN_dvd_qN1
  have hwt_eq : ((hammingWt (irredCyclicMap K L α N β) : ℕ) : ℂ) = (n : ℂ) - (Z : ℂ) := by
    have : ((hammingWt (irredCyclicMap K L α N β) : ℕ) : ℂ) + (Z : ℂ) = (n : ℂ) := by
      exact_mod_cast hwt_add_Z
    linear_combination this
  have hq_sub : ((q : ℂ) - 1) = ((q - 1 : ℕ) : ℂ) := by
    have : 1 ≤ q := by omega
    rw [Nat.cast_sub this, Nat.cast_one]
  push_cast at hqZ ⊢
  calc (q : ℂ) * (N : ℂ) * (hammingWt (irredCyclicMap K L α N β) : ℂ)
      = (q : ℂ) * (N : ℂ) * ((n : ℂ) - (Z : ℂ)) := by rw [hwt_eq]
    _ = (q : ℂ) * ((N : ℂ) * (n : ℂ)) - (N : ℂ) * ((q : ℂ) * (Z : ℂ)) := by ring
    _ = (q : ℂ) * ((r - 1 : ℕ) : ℂ) -
          (N : ℂ) * ((n : ℂ) + (((q - 1) * N₁ / N : ℕ) : ℂ) * gaussPeriod α N₁ k) := by
            rw [hNn, hqZ]
    _ = (q : ℂ) * ((r - 1 : ℕ) : ℂ) - (N : ℂ) * (n : ℂ) -
          ((N : ℂ) * (((q - 1) * N₁ / N : ℕ) : ℂ)) * gaussPeriod α N₁ k := by ring
    _ = ((q : ℂ) - 1) * ((r - 1 : ℕ) : ℂ) -
          ((q - 1 : ℕ) : ℂ) * (N₁ : ℂ) * gaussPeriod α N₁ k := by rw [hNn, hNmult]; ring
    _ = ((q - 1 : ℕ) : ℂ) * (((r - 1 : ℕ) : ℂ) - (N₁ : ℂ) * gaussPeriod α N₁ k) := by
          rw [hq_sub]; ring

/-! Helper lemmas for DFT and Theorem 14 (i), (ii), (iii) -/

private lemma gaussSum_norm_eq_sqrt (F : Type*) [Field F] [Fintype F]
    {ψ : MulChar F ℂ} (hψ : ψ ≠ 1) :
    ‖gaussSum ψ (canonAddChar F)‖ = Real.sqrt (Fintype.card F : ℝ) := by
  have h1 : gaussSum ψ (canonAddChar F) * star (gaussSum ψ (canonAddChar F)) =
      (Fintype.card F : ℂ) := by
    rw [star_gaussSum_eq, gaussSum_mul_gaussSum_eq_card hψ (canonAddChar_isPrimitive F)]
  have h2 : (‖gaussSum ψ (canonAddChar F)‖ : ℝ) ^ 2 = (Fintype.card F : ℝ) := by
    have hnorm : (‖gaussSum ψ (canonAddChar F)‖ : ℂ) ^ 2 =
        gaussSum ψ (canonAddChar F) * star (gaussSum ψ (canonAddChar F)) := by
      rw [Complex.star_def, Complex.mul_conj']
    rw [h1] at hnorm
    exact_mod_cast hnorm
  rw [← Real.sqrt_sq (norm_nonneg _), h2]

private lemma exists_mulChar_of_order {F : Type*} [Field F] [Fintype F]
    {α : Fˣ} (hα : ∀ u : Fˣ, u ∈ Subgroup.zpowers α)
    {N : ℕ} (hNpos : 0 < N) (hNdvd : N ∣ Fintype.card F - 1) :
    ∃ ψ : MulChar F ℂ,
      (∀ k : ℤ, ψ ((α ^ k : Fˣ) : F) = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))) ∧
      orderOf ψ = N := by
  classical
  have hord : orderOf α = Fintype.card F - 1 := orderOf_gen hα
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
  have hζ_prim : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hNpos.ne'
  have hζ_pow : ζ ^ N = 1 := hζ_prim.pow_eq_one
  have hζ_ord : ζ ^ (orderOf α) = 1 := by
    rw [hord]
    rcases hNdvd with ⟨t, ht⟩
    rw [ht, pow_mul, hζ_pow, one_pow]
  have hwell : ∀ u : Fˣ, ∃ k : ℤ, α ^ k = u := fun u => Subgroup.mem_zpowers_iff.mp (hα u)
  let f : Fˣ →* ℂˣ :=
    { toFun := fun u => Units.mk0 (ζ ^ (hwell u).choose) (zpow_ne_zero _ hζ_ne)
      map_one' := by
        apply Units.ext
        simp only [Units.val_mk0, Units.val_one]
        have hk : (orderOf α : ℤ) ∣ (hwell 1).choose :=
          orderOf_dvd_iff_zpow_eq_one.mpr (hwell 1).choose_spec
        rcases hk with ⟨t, ht⟩
        rw [ht, zpow_mul, zpow_natCast, hζ_ord, one_zpow]
      map_mul' := fun u v => by
        apply Units.ext
        simp only [Units.val_mk0, Units.val_mul]
        rw [← zpow_add₀ hζ_ne]
        have heq : α ^ (hwell (u * v)).choose = α ^ ((hwell u).choose + (hwell v).choose) := by
          rw [zpow_add, (hwell (u * v)).choose_spec, (hwell u).choose_spec, (hwell v).choose_spec]
        have hdvd : (orderOf α : ℤ) ∣ (hwell (u * v)).choose - ((hwell u).choose + (hwell v).choose) :=
          (zpow_eq_zpow_iff_modEq.mp heq).symm.dvd
        rcases hdvd with ⟨t, ht⟩
        have hre : (hwell (u * v)).choose =
            ((hwell u).choose + (hwell v).choose) + (orderOf α : ℤ) * t := by linarith
        rw [hre, zpow_add₀ hζ_ne, zpow_mul, zpow_natCast, hζ_ord, one_zpow, mul_one] }
  let ψ : MulChar F ℂ := MulChar.ofUnitHom f
  have hψ_zpow : ∀ k : ℤ, ψ ((α ^ k : Fˣ) : F) = ζ ^ k := by
    intro k
    have hval : ψ ((α ^ k : Fˣ) : F) = ((f (α ^ k) : ℂˣ) : ℂ) := MulChar.ofUnitHom_coe f (α ^ k)
    rw [hval]
    simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0]
    have heq : α ^ (hwell (α ^ k)).choose = α ^ k := (hwell (α ^ k)).choose_spec
    have hdvd : (orderOf α : ℤ) ∣ (hwell (α ^ k)).choose - k :=
      (zpow_eq_zpow_iff_modEq.mp heq).symm.dvd
    rcases hdvd with ⟨t, ht⟩
    have hre : (hwell (α ^ k)).choose = k + (orderOf α : ℤ) * t := by linarith
    rw [hre, zpow_add₀ hζ_ne, zpow_mul, zpow_natCast, hζ_ord, one_zpow, mul_one]
  refine ⟨ψ, ?_, ?_⟩
  · intro k
    rw [hψ_zpow k]
    simp only [ζ]
    rw [← Complex.exp_int_mul]
    congr 1; ring
  · have hpowN : ψ ^ N = 1 := by
      ext u
      rcases hwell u with ⟨k, rfl⟩
      rw [MulChar.pow_apply' _ hNpos.ne', hψ_zpow k, ← zpow_natCast, ← zpow_mul,
        mul_comm, zpow_mul, zpow_natCast, hζ_pow, one_zpow,
        MulChar.one_apply (Units.isUnit _)]
    have hd1 : orderOf ψ ∣ N := orderOf_dvd_of_pow_eq_one hpowN
    have hord_pos : 0 < orderOf ψ := by
      have : IsOfFinOrder ψ := isOfFinOrder_iff_pow_eq_one.mpr ⟨N, hNpos, hpowN⟩
      exact this.orderOf_pos
    have hd2 : N ∣ orderOf ψ := by
      have hpow_ord : (ψ ^ orderOf ψ) ((α : Fˣ) : F) = (1 : MulChar F ℂ) ((α : Fˣ) : F) := by
        rw [pow_orderOf_eq_one]
      have h1 : ψ ((α : Fˣ) : F) = ζ := by simpa using hψ_zpow 1
      rw [MulChar.pow_apply' _ hord_pos.ne', h1, MulChar.one_apply α.isUnit] at hpow_ord
      exact hζ_prim.dvd_of_pow_eq_one (orderOf ψ) hpow_ord
    exact Nat.dvd_antisymm hd1 hd2

private lemma theorem14_intended_aux (K L : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Field L] [Fintype L] [DecidableEq L] [Algebra K L]
    {α : Lˣ} (hα : ∀ u : Lˣ, u ∈ Subgroup.zpowers α)
    {N : ℕ} (hNpos : 0 < N) (hNdvd : N ∣ Fintype.card L - 1) :
    let q := Fintype.card K
    let r := Fintype.card L
    let N₁ := Nat.gcd ((r - 1) / (q - 1)) N
    ∀ i < N₁,
      (∃ z : ℤ, gaussPeriod α N₁ i = (z : ℂ) ∧ (q : ℤ) ∣ (N₁ : ℤ) * z + 1) ∧
      ‖gaussPeriod α N₁ i + 1 / (N₁ : ℂ)‖ ≤
        ((N₁ - 1 : ℕ) : ℝ) * Real.sqrt (r : ℝ) / (N₁ : ℝ) := by
  intro q r N₁ i hi
  have hq_pos : 0 < q - 1 := by have := Fintype.one_lt_card (α := K); omega
  have hr_pos : 0 < r - 1 := by have := Fintype.one_lt_card (α := L); omega
  have hdvd_qr : (q - 1) ∣ (r - 1) := by
    have hrm : r = q ^ Module.finrank K L := Module.card_eq_pow_finrank (K := K) (V := L)
    rw [hrm]; exact nat_sub_one_dvd_pow q (Module.finrank K L)
  have hN₁_pos : 0 < N₁ := Nat.gcd_pos_of_pos_right _ hNpos
  have hN₁_dvd_a : N₁ ∣ (r - 1) / (q - 1) := Nat.gcd_dvd_left _ N
  have hN₁_dvd_r : N₁ ∣ r - 1 := dvd_trans hN₁_dvd_a (Nat.div_dvd_of_dvd hdvd_qr)
  have hgcd_N1 : Nat.gcd ((r - 1) / (q - 1)) N₁ = N₁ := Nat.gcd_eq_right hN₁_dvd_a
  constructor
  · set β : L := ((α ^ i : Lˣ) : L)
    have hβ : β ∈ cycloClass α N₁ i := by
      rw [mem_cycloClass_iff_zpow]
      exact ⟨0, by simp⟩
    have hβ' : β ∈ cycloClass α (Nat.gcd ((r - 1) / (q - 1)) N₁) i := by rwa [hgcd_N1]
    have hwt := wt_formula_complex K L rfl rfl hα hN₁_pos hN₁_dvd_r hβ'
    dsimp only at hwt
    rw [hgcd_N1] at hwt
    have hq1_dvd_wt : (q - 1) ∣ hammingWt (irredCyclicMap K L α N₁ β) := by
      set n₁ := (r - 1) / N₁
      set S := (cycloClass α N₁ 0).filter (fun x => Algebra.trace K L (β * x) ≠ 0)
      have hcard_S : S.card = hammingWt (irredCyclicMap K L α N₁ β) := by
        have hord : orderOf α = r - 1 := orderOf_gen hα
        have hordN1 : orderOf (α ^ N₁) = n₁ := by
          rw [orderOf_pow' α hN₁_pos.ne', hord, Nat.gcd_eq_right hN₁_dvd_r]
        unfold hammingWt
        refine Finset.card_bij (fun x hx =>
            ⟨((mem_cycloClass_iff_natPow hα hN₁_pos hN₁_dvd_r 0 x).mp
              (Finset.mem_filter.mp hx).1).choose,
             ((mem_cycloClass_iff_natPow hα hN₁_pos hN₁_dvd_r 0 x).mp
              (Finset.mem_filter.mp hx).1).choose_spec.1⟩) ?_ ?_ ?_
        · intro x hx
          have hmem := (Finset.mem_filter.mp hx).1
          have hne := (Finset.mem_filter.mp hx).2
          have hspec := ((mem_cycloClass_iff_natPow hα hN₁_pos hN₁_dvd_r 0 x).mp hmem).choose_spec
          have hx' : x = ((α : L) ^ N₁) ^
              ((mem_cycloClass_iff_natPow hα hN₁_pos hN₁_dvd_r 0 x).mp hmem).choose := by
            simpa [pow_zero, one_mul] using hspec.2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          change Algebra.trace K L (β * ((α : L) ^ N₁) ^
              ((mem_cycloClass_iff_natPow hα hN₁_pos hN₁_dvd_r 0 x).mp hmem).choose) ≠ 0
          rwa [← hx']
        · intro x₁ hx₁ x₂ hx₂ heq
          have h1 := ((mem_cycloClass_iff_natPow hα hN₁_pos hN₁_dvd_r 0 x₁).mp
            (Finset.mem_filter.mp hx₁).1).choose_spec.2
          have h2 := ((mem_cycloClass_iff_natPow hα hN₁_pos hN₁_dvd_r 0 x₂).mp
            (Finset.mem_filter.mp hx₂).1).choose_spec.2
          have hidx : ((mem_cycloClass_iff_natPow hα hN₁_pos hN₁_dvd_r 0 x₁).mp
              (Finset.mem_filter.mp hx₁).1).choose =
              ((mem_cycloClass_iff_natPow hα hN₁_pos hN₁_dvd_r 0 x₂).mp
              (Finset.mem_filter.mp hx₂).1).choose := congrArg Fin.val heq
          rw [h1, h2, hidx]
        · intro j hj
          have hjne : Algebra.trace K L (β * ((α : L) ^ N₁) ^ (j : ℕ)) ≠ 0 :=
            (Finset.mem_filter.mp hj).2
          set x := ((α : L) ^ N₁) ^ (j : ℕ)
          have hx_mem : x ∈ cycloClass α N₁ 0 :=
            (mem_cycloClass_iff_natPow hα hN₁_pos hN₁_dvd_r 0 x).mpr ⟨j.1, j.2, by simp [x]⟩
          refine ⟨x, Finset.mem_filter.mpr ⟨hx_mem, hjne⟩, ?_⟩
          apply Fin.ext
          have hspec := ((mem_cycloClass_iff_natPow hα hN₁_pos hN₁_dvd_r 0 x).mp hx_mem).choose_spec
          have hxj : ((α : L) ^ N₁) ^ ((mem_cycloClass_iff_natPow hα hN₁_pos hN₁_dvd_r 0 x).mp hx_mem).choose =
              ((α : L) ^ N₁) ^ (j : ℕ) := by
            simpa [pow_zero, one_mul] using hspec.2.symm
          have hu : (α ^ N₁) ^ ((mem_cycloClass_iff_natPow hα hN₁_pos hN₁_dvd_r 0 x).mp hx_mem).choose =
              (α ^ N₁) ^ (j : ℕ) :=
            Units.ext (by simpa [Units.val_pow_eq_pow_val] using hxj)
          exact pow_inj_lt_orderOf (hordN1.symm ▸ hspec.1) (hordN1.symm ▸ j.2) hu
      rw [← hcard_S]
      have hK_sub : ∀ c : Kˣ, (algebraMap K L (c : K)) ∈ cycloClass α N₁ 0 := by
        intro c
        have himg := algebraMap_units_eq_zpowers K L hα
        set uc : Lˣ := Units.map (algebraMap K L).toMonoidHom c
        have huc : uc ∈ Subgroup.zpowers (α ^ ((r - 1) / (q - 1))) := himg ▸ ⟨c, rfl⟩
        rcases Subgroup.mem_zpowers_iff.mp huc with ⟨t, ht⟩
        rcases hN₁_dvd_a with ⟨s, hs⟩
        have hval : (uc : L) = algebraMap K L (c : K) := rfl
        rw [← hval, mem_cycloClass_iff_zpow]
        refine ⟨(s : ℤ) * t, ?_⟩
        rw [← ht, hs, pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
        congr 1; push_cast; ring
      let act : Kˣ → L → L := fun c x => algebraMap K L (c : K) * x
      have hact_mem : ∀ (c : Kˣ) {x : L}, x ∈ S → act c x ∈ S := by
        intro c x hx
        have hmem := (Finset.mem_filter.mp hx).1
        have hne := (Finset.mem_filter.mp hx).2
        rw [Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · have := cycloClass_mul_bij α N₁ 0 0 (hK_sub c)
          rw [← this]
          exact Finset.mem_image_of_mem _ hmem
        · simp only [act]
          rw [mul_left_comm, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
          exact mul_ne_zero c.ne_zero hne
      have hact_inj : ∀ {x : L}, x ∈ S → Function.Injective (fun c : Kˣ => act c x) := by
        intro x hx c₁ c₂ heq
        have hx0 : x ≠ 0 := fun h0 => cycloClass_zero_not_mem α N₁ 0 (h0 ▸ (Finset.mem_filter.mp hx).1)
        exact Units.ext ((algebraMap K L).injective (mul_right_cancel₀ hx0 heq))
      let orb : L → Finset L := fun x => Finset.univ.image (fun c : Kˣ => act c x)
      have horb_card : ∀ x ∈ S, (orb x).card = q - 1 := by
        intro x hx
        rw [Finset.card_image_of_injective _ (hact_inj hx), Finset.card_univ, card_units_eq]
      have hpart : (S.image orb).biUnion id = S := by
        ext y
        simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩
          rcases Finset.mem_image.mp hy with ⟨c, _, rfl⟩
          exact hact_mem c hx
        · intro hy
          refine ⟨orb y, ⟨y, hy, rfl⟩, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, ?_⟩⟩
          simp [act]
      have hdisj : Set.PairwiseDisjoint (S.image orb : Set (Finset L)) id := by
        rintro O₁ hO₁ O₂ hO₂ hne
        simp only [Finset.mem_coe, Finset.mem_image] at hO₁ hO₂
        rcases hO₁ with ⟨x₁, _, rfl⟩
        rcases hO₂ with ⟨x₂, _, rfl⟩
        rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
        intro y hy₁ hy₂
        rcases Finset.mem_image.mp hy₁ with ⟨c₁, _, rfl⟩
        rcases Finset.mem_image.mp hy₂ with ⟨c₂, _, h12⟩
        apply hne
        ext z
        simp only [orb, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨c, rfl⟩
          refine ⟨c * c₁⁻¹ * c₂, ?_⟩
          simp only [act, Units.val_mul, map_mul] at h12 ⊢
          calc algebraMap K L (c : K) * algebraMap K L ((c₁⁻¹ : Kˣ) : K) *
                algebraMap K L (c₂ : K) * x₂
              = algebraMap K L (c : K) * algebraMap K L ((c₁⁻¹ : Kˣ) : K) *
                (algebraMap K L (c₂ : K) * x₂) := by ring
            _ = algebraMap K L (c : K) * algebraMap K L ((c₁⁻¹ : Kˣ) : K) *
                (algebraMap K L (c₁ : K) * x₁) := by rw [h12]
            _ = algebraMap K L (c : K) *
                (algebraMap K L (((c₁⁻¹ * c₁ : Kˣ) : K))) * x₁ := by
                  simp only [Units.val_mul, map_mul]; ring
            _ = algebraMap K L (c : K) * x₁ := by simp
        · rintro ⟨c, rfl⟩
          refine ⟨c * c₂⁻¹ * c₁, ?_⟩
          simp only [act, Units.val_mul, map_mul] at h12 ⊢
          calc algebraMap K L (c : K) * algebraMap K L ((c₂⁻¹ : Kˣ) : K) *
                algebraMap K L (c₁ : K) * x₁
              = algebraMap K L (c : K) * algebraMap K L ((c₂⁻¹ : Kˣ) : K) *
                (algebraMap K L (c₁ : K) * x₁) := by ring
            _ = algebraMap K L (c : K) * algebraMap K L ((c₂⁻¹ : Kˣ) : K) *
                (algebraMap K L (c₂ : K) * x₂) := by rw [← h12]
            _ = algebraMap K L (c : K) *
                (algebraMap K L (((c₂⁻¹ * c₂ : Kˣ) : K))) * x₂ := by
                  simp only [Units.val_mul, map_mul]; ring
            _ = algebraMap K L (c : K) * x₂ := by simp
      have hcard_eq : S.card = ∑ O ∈ S.image orb, O.card := by
        conv_lhs => rw [← hpart]
        exact Finset.card_biUnion hdisj
      rw [hcard_eq]
      have hconst : ∀ O ∈ S.image orb, O.card = q - 1 := by
        intro O hO
        rcases Finset.mem_image.mp hO with ⟨x, hx, rfl⟩
        exact horb_card x hx
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
      exact dvd_mul_left (q - 1) _
    rcases hq1_dvd_wt with ⟨w₀, hw₀⟩
    set m₁ := ((r - 1) / (q - 1)) / N₁
    have hm₁_eq : (r - 1 : ℕ) = (q - 1) * (N₁ * m₁) := by
      rw [Nat.mul_div_cancel' hN₁_dvd_a, Nat.mul_div_cancel' hdvd_qr]
    set z : ℤ := ((q - 1 : ℕ) : ℤ) * (m₁ : ℤ) - (q : ℤ) * (w₀ : ℤ)
    refine ⟨z, ?_, ?_⟩
    · have hq1ne : ((q - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
      have hN1ne : (N₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN₁_pos.ne'
      rw [hw₀] at hwt
      have hm₁c : ((r - 1 : ℕ) : ℂ) = ((q - 1 : ℕ) : ℂ) * ((N₁ : ℂ) * (m₁ : ℂ)) := by
        exact_mod_cast hm₁_eq
      have h1 : ((q - 1 : ℕ) : ℂ) * ((N₁ : ℂ) * ((q : ℂ) * (w₀ : ℂ))) =
          ((q - 1 : ℕ) : ℂ) * ((N₁ : ℂ) * (((q - 1 : ℕ) : ℂ) * (m₁ : ℂ) - gaussPeriod α N₁ i)) := by
        rw [hm₁c] at hwt
        push_cast at hwt ⊢
        linear_combination hwt
      have h2 := mul_left_cancel₀ hq1ne h1
      have h3 := mul_left_cancel₀ hN1ne h2
      push_cast [z]
      linear_combination h3
    · have hr_dvd : q ∣ r := by
        have hrm : r = q ^ Module.finrank K L := Module.card_eq_pow_finrank (K := K) (V := L)
        rw [hrm]
        exact dvd_pow_self q Module.finrank_pos.ne'
      rcases hr_dvd with ⟨k_r, hk_r⟩
      have hm₁z : (N₁ : ℤ) * z + 1 = (q : ℤ) * ((k_r : ℤ) - (N₁ : ℤ) * (w₀ : ℤ)) := by
        have hr1 : (r : ℤ) - 1 = ((q - 1 : ℕ) : ℤ) * ((N₁ : ℤ) * (m₁ : ℤ)) := by
          have hr_ge : 1 ≤ r := by omega
          have := congrArg (Nat.cast (R := ℤ)) hm₁_eq
          push_cast [Nat.cast_sub hr_ge] at this
          exact this
        have hkrz : (r : ℤ) = (q : ℤ) * (k_r : ℤ) := by exact_mod_cast hk_r
        simp only [z]
        linear_combination -hr1 + hkrz
      exact ⟨(k_r : ℤ) - (N₁ : ℤ) * (w₀ : ℤ), hm₁z⟩
  · -- Part (iii): DFT bound
    obtain ⟨ψ, hψ_val, hψ_ord⟩ := exists_mulChar_of_order hα hN₁_pos hN₁_dvd_r
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N₁ : ℂ))
    have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
    have hζ_prim : IsPrimitiveRoot ζ N₁ := Complex.isPrimitiveRoot_exp N₁ hN₁_pos.ne'
    have hψ_zpow : ∀ k : ℤ, ψ ((α ^ k : Lˣ) : L) = ζ ^ k := by
      intro k
      rw [hψ_val k]; simp only [ζ]; rw [← Complex.exp_int_mul]; congr 1; ring
    have hdft : ∑ j ∈ Finset.range N₁, ζ ^ (-(i * j : ℕ) : ℤ) * gaussSum (ψ ^ j) (canonAddChar L) =
        (N₁ : ℂ) * gaussPeriod α N₁ i := by
      simp_rw [gaussSum, Finset.mul_sum]
      rw [Finset.sum_comm]
      have h0 : ∑ j ∈ Finset.range N₁, ζ ^ (-(i * j : ℕ) : ℤ) * ((ψ ^ j) (0 : L) * canonAddChar L 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [MulChar.map_zero]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : L)), h0, zero_add]
      have hterm : ∀ x ∈ Finset.univ.erase (0 : L),
          ∑ j ∈ Finset.range N₁, ζ ^ (-(i * j : ℕ) : ℤ) * ((ψ ^ j) x * canonAddChar L x) =
            if x ∈ cycloClass α N₁ i then (N₁ : ℂ) * canonAddChar L x else 0 := by
        intro x hx
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
        set u : Lˣ := Units.mk0 x hx0
        rcases Subgroup.mem_zpowers_iff.mp (hα u) with ⟨k, hk⟩
        have hxu : x = ((α ^ k : Lˣ) : L) := by rw [hk]; rfl
        have hgeom : ∀ j ∈ Finset.range N₁,
            ζ ^ (-(i * j : ℕ) : ℤ) * ((ψ ^ j) x * canonAddChar L x) =
              (ζ ^ (k - (i : ℤ))) ^ j * canonAddChar L x := by
          intro j _
          have hpowx : (ψ ^ j) x = ζ ^ (k * (j : ℤ)) := by
            by_cases hj : j = 0
            · subst hj
              rw [pow_zero, MulChar.one_apply (hxu ▸ (α ^ k).isUnit)]; simp
            · rw [MulChar.pow_apply' _ hj, hxu, hψ_zpow k, ← zpow_natCast, ← zpow_mul]
          rw [hpowx, ← mul_assoc, ← zpow_add₀ hζ_ne, ← zpow_natCast, ← zpow_mul]
          congr 2; push_cast; ring
        rw [Finset.sum_congr rfl hgeom, ← Finset.sum_mul]
        by_cases hmem : x ∈ cycloClass α N₁ i
        · rw [if_pos hmem]
          have hdiv : (N₁ : ℤ) ∣ k - (i : ℤ) := by
            rw [hxu, mem_cycloClass_iff_zpow] at hmem
            rcases hmem with ⟨t, ht⟩
            have hord : (orderOf α : ℤ) ∣ k - ((i : ℤ) + (N₁ : ℤ) * t) :=
              (zpow_eq_zpow_iff_modEq.mp ht).symm.dvd
            rw [orderOf_gen hα] at hord
            have h1 : (N₁ : ℤ) ∣ k - ((i : ℤ) + (N₁ : ℤ) * t) :=
              dvd_trans (Int.ofNat_dvd.mpr hN₁_dvd_r) hord
            have hre : k - (i : ℤ) = (k - ((i : ℤ) + (N₁ : ℤ) * t)) + (N₁ : ℤ) * t := by ring
            rw [hre]; exact dvd_add h1 (dvd_mul_right _ _)
          rcases hdiv with ⟨t, ht⟩
          have hone : ζ ^ (k - (i : ℤ)) = 1 := by
            rw [ht, zpow_mul, zpow_natCast, hζ_prim.pow_eq_one, one_zpow]
          rw [hone]; simp
        · rw [if_neg hmem]
          have hne1 : ζ ^ (k - (i : ℤ)) ≠ 1 := by
            intro h1
            apply hmem
            rw [hxu, mem_cycloClass_iff_zpow]
            have hdiv : (N₁ : ℤ) ∣ k - (i : ℤ) := by
              have hm : (k - (i : ℤ)) % (N₁ : ℤ) = 0 := by
                set r0 := ((k - (i : ℤ)) % (N₁ : ℤ)).toNat
                have hr0_nonneg : 0 ≤ (k - (i : ℤ)) % (N₁ : ℤ) :=
                  Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hN₁_pos.ne')
                have hr0_lt : r0 < N₁ := by
                  have hlt := Int.emod_lt_of_pos (k - (i : ℤ)) (Int.natCast_pos.mpr hN₁_pos)
                  omega
                have hr0_eq : (r0 : ℤ) = (k - (i : ℤ)) % (N₁ : ℤ) := Int.toNat_of_nonneg hr0_nonneg
                have hpow0 : ζ ^ r0 = 1 := by
                  have hdecomp : k - (i : ℤ) = (N₁ : ℤ) * ((k - (i : ℤ)) / (N₁ : ℤ)) + (r0 : ℤ) := by
                    rw [hr0_eq, Int.mul_ediv_add_emod]
                  rw [hdecomp, zpow_add₀ hζ_ne, zpow_mul, zpow_natCast, hζ_prim.pow_eq_one,
                    one_zpow, one_mul, zpow_natCast] at h1
                  exact h1
                have hd := hζ_prim.dvd_of_pow_eq_one r0 hpow0
                have hr0_zero : r0 = 0 := Nat.eq_zero_of_dvd_of_lt hd hr0_lt
                omega
              exact Int.dvd_of_emod_eq_zero hm
            rcases hdiv with ⟨t, ht⟩
            exact ⟨t, by congr 1; linarith⟩
          have hgs := geom_sum_eq hne1 N₁
          have hpowN : (ζ ^ (k - (i : ℤ))) ^ N₁ = 1 := by
            rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
              hζ_prim.pow_eq_one, one_zpow]
          rw [hgs, hpowN, sub_self, zero_div, zero_mul]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hfilt : (Finset.univ.erase (0 : L)).filter (fun x => x ∈ cycloClass α N₁ i) =
          cycloClass α N₁ i := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => h.2, fun h => ⟨fun h0 => cycloClass_zero_not_mem α N₁ i (h0 ▸ h), h⟩⟩
      rw [hfilt, ← Finset.mul_sum]; rfl
    have hsplit : ∑ j ∈ Finset.range N₁, ζ ^ (-(i * j : ℕ) : ℤ) * gaussSum (ψ ^ j) (canonAddChar L) =
        -1 + ∑ j ∈ (Finset.range N₁).erase 0, ζ ^ (-(i * j : ℕ) : ℤ) * gaussSum (ψ ^ j) (canonAddChar L) := by
      rw [← Finset.add_sum_erase (Finset.range N₁) _ (Finset.mem_range.mpr hN₁_pos)]
      simp only [mul_zero, Nat.cast_zero, neg_zero, zpow_zero, one_mul, pow_zero,
        gaussSum_one_left (canonAddChar_ne_one L)]
    have hdiff : (N₁ : ℂ) * gaussPeriod α N₁ i + 1 =
        ∑ j ∈ (Finset.range N₁).erase 0, ζ ^ (-(i * j : ℕ) : ℤ) * gaussSum (ψ ^ j) (canonAddChar L) := by
      linear_combination -hdft + hsplit
    have hnorm_sum : ‖(N₁ : ℂ) * gaussPeriod α N₁ i + 1‖ ≤
        ((N₁ - 1 : ℕ) : ℝ) * Real.sqrt (r : ℝ) := by
      rw [hdiff]
      calc ‖∑ j ∈ (Finset.range N₁).erase 0,
              ζ ^ (-(i * j : ℕ) : ℤ) * gaussSum (ψ ^ j) (canonAddChar L)‖
          ≤ ∑ j ∈ (Finset.range N₁).erase 0,
              ‖ζ ^ (-(i * j : ℕ) : ℤ) * gaussSum (ψ ^ j) (canonAddChar L)‖ := norm_sum_le _ _
        _ = ∑ _j ∈ (Finset.range N₁).erase 0, Real.sqrt (r : ℝ) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
              have hjlt : j < N₁ := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
              have hψj_ne : ψ ^ j ≠ 1 := by
                intro h1
                have hd : orderOf ψ ∣ j := orderOf_dvd_of_pow_eq_one h1
                rw [hψ_ord] at hd
                exact hj0 (Nat.eq_zero_of_dvd_of_lt hd hjlt)
              rw [norm_mul, norm_zpow]
              have hζnorm : ‖ζ‖ = 1 := by
                simp only [ζ]
                have : 2 * Real.pi * Complex.I / (N₁ : ℂ) = ((2 * Real.pi / (N₁ : ℝ) : ℝ) : ℂ) * Complex.I := by
                  push_cast; ring
                rw [this, Complex.norm_exp_ofReal_mul_I]
              rw [hζnorm, one_zpow, one_mul]
              exact gaussSum_norm_eq_sqrt L hψj_ne
        _ = ((N₁ - 1 : ℕ) : ℝ) * Real.sqrt (r : ℝ) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.mpr hN₁_pos),
                Finset.card_range, nsmul_eq_mul]
    have hN1_pos_real : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr hN₁_pos
    have hN1_ne_c : (N₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN₁_pos.ne'
    have hrew : gaussPeriod α N₁ i + 1 / (N₁ : ℂ) =
        ((N₁ : ℂ) * gaussPeriod α N₁ i + 1) / (N₁ : ℂ) := by
      field_simp [hN1_ne_c]
    rw [hrew, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right hnorm_sum hN1_pos_real.le

/-! Helper lemmas for Gaussian periods sum and orthogonality -/

private lemma gaussPeriod_sum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : Fˣ} (hα : ∀ u : Fˣ, u ∈ Subgroup.zpowers α)
    {N : ℕ} (hNpos : 0 < N) (hNdvd : N ∣ Fintype.card F - 1) :
    ∑ i ∈ Finset.range N, gaussPeriod α N i = -1 := by
  unfold gaussPeriod
  rw [← Finset.sum_biUnion, biUnion_cycloClass hα hNpos, sum_canonAddChar_units]
  intro i₁ hi₁ i₂ hi₂ hne
  exact cycloClass_disjoint hα hNdvd (Finset.mem_range.mp hi₁) (Finset.mem_range.mp hi₂) hne

private lemma gaussPeriod_ortho {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : Fˣ} (hα : ∀ u : Fˣ, u ∈ Subgroup.zpowers α)
    {N : ℕ} (hNpos : 0 < N) (hNdvd : N ∣ Fintype.card F - 1) (k : ℕ) :
    ∑ i ∈ Finset.range N, gaussPeriod α N i * gaussPeriod α N (i + k) =
      (if (-1 : F) ∈ cycloClass α N k then (Fintype.card F : ℂ) else 0) -
        (((Fintype.card F - 1) / N : ℕ) : ℂ) := by
  have hterm : ∀ i ∈ Finset.range N,
      gaussPeriod α N i * gaussPeriod α N (i + k) =
        ∑ x ∈ cycloClass α N i, ∑ z ∈ cycloClass α N k, canonAddChar F (x * (1 + z)) := by
    intro i _
    unfold gaussPeriod
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx0 : x ≠ 0 := fun h0 => cycloClass_zero_not_mem α N i (h0 ▸ hx)
    have himg : (cycloClass α N k).image (x * ·) = cycloClass α N (i + k) :=
      cycloClass_mul_bij α N i k hx
    rw [Finset.mul_sum, ← himg, Finset.sum_image (fun a _ b _ h => mul_left_cancel₀ hx0 h)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [mul_add, mul_one, AddChar.map_add_eq_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_biUnion, biUnion_cycloClass hα hNpos, Finset.sum_comm]
  · simp_rw [sum_canonAddChar_mul_units]
    have hsplit : ∑ z ∈ cycloClass α N k,
        (if (1 + z : F) = 0 then (Fintype.card F : ℂ) - 1 else -1) =
        ∑ z ∈ cycloClass α N k,
          ((if z = -1 then (Fintype.card F : ℂ) else 0) - 1) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      have hiff : (1 + z : F) = 0 ↔ z = -1 := by
        constructor <;> intro h
        · exact eq_neg_of_add_eq_zero_right h
        · rw [h, add_neg_cancel]
      by_cases hz : z = -1
      · rw [if_pos (hiff.mpr hz), if_pos hz]
      · rw [if_neg (mt hiff.mp hz), if_neg hz, zero_sub]
    rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_const,
      card_cycloClass hα hNpos hNdvd k, nsmul_eq_mul, mul_one]
  · intro i₁ hi₁ i₂ hi₂ hne
    exact cycloClass_disjoint hα hNdvd (Finset.mem_range.mp hi₁) (Finset.mem_range.mp hi₂) hne

/-! Helper lemmas on weightEnum -/

private lemma card_filter_submodule {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}
    (C : Submodule K (Fin n → K)) :
    (Finset.univ.filter (fun v : Fin n → K => v ∈ C)).card =
      (Fintype.card K) ^ (Module.finrank K C) := by
  classical
  have h1 : (Finset.univ.filter (fun v : Fin n → K => v ∈ C)).card = Fintype.card C := by
    rw [Fintype.card_subtype]
  rw [h1]
  exact Module.card_eq_pow_finrank (K := K) (V := C)

private lemma weightEnum_eval_one {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}
    (C : Submodule K (Fin n → K)) :
    (weightEnum C).eval 1 = (Fintype.card K) ^ (Module.finrank K C) := by
  unfold weightEnum
  rw [← Polynomial.coe_evalRingHom, map_sum]
  simp [Polynomial.coe_evalRingHom, card_filter_submodule]

private lemma weightEnum_coeff_eq_zero_of_lt {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}
    (C : Submodule K (Fin n → K)) {w : ℕ} (hw : n < w) :
    (weightEnum C).coeff w = 0 := by
  unfold weightEnum
  rw [← Polynomial.lcoeff_apply, map_sum]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
  have hle : hammingWt v ≤ n := by
    unfold hammingWt
    calc (Finset.univ.filter (fun j : Fin n => v j ≠ 0)).card
        ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = n := Finset.card_fin n
  rw [if_neg (by omega)]

private lemma irredCyclicMap_injective_of_wt_pos (K L : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Field L] [Fintype L] [Algebra K L] (α : Lˣ) (N : ℕ)
    (hpos : ∀ β : L, β ≠ 0 → 0 < hammingWt (irredCyclicMap K L α N β)) :
    Function.Injective (irredCyclicMap K L α N) := by
  rw [injective_iff_map_eq_zero]
  intro β hβ
  by_contra hne
  have h1 := hpos β hne
  rw [hβ] at h1
  have h0 : hammingWt (0 : Fin ((Fintype.card L - 1) / N) → K) = 0 := by simp [hammingWt]
  omega

private lemma weightEnum_of_injective (K L : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Field L] [Fintype L] [Algebra K L] (α : Lˣ) (N : ℕ)
    (hinj : Function.Injective (irredCyclicMap K L α N)) :
    weightEnum (irredCyclicCode K L α N) =
      ∑ β : L, Polynomial.X ^ (hammingWt (irredCyclicMap K L α N β)) := by
  classical
  unfold weightEnum irredCyclicCode
  refine (Finset.sum_bij (fun β _ => irredCyclicMap K L α N β) ?_ ?_ ?_ ?_).symm
  · intro β _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, LinearMap.mem_range_self _ β⟩
  · intro β₁ _ β₂ _ heq
    exact hinj heq
  · intro v hv
    rcases LinearMap.mem_range.mp (Finset.mem_filter.mp hv).2 with ⟨β, rfl⟩
    exact ⟨β, Finset.mem_univ _, rfl⟩
  · intro β _; rfl

/-! ======================================================================= -/
/-! PROVED CLAIMS (Stage 1: Claims 5, 6, 15, 16, 17, 18, 25, 26)            -/
/-! ======================================================================= -/

/-- Lemma 5 (lem-CycloSum): Sum of cyclotomic numbers ∑_{u=0}^{N-1} (u, u+k)^{(N,r)}. -/
def claim_5 : Prop :=
  ∀ (p s m n N : ℕ) (_hp : p.Prime) (_hs : 0 < s) (_hm : 0 < m)
    (_hn : 1 < n) (_hN : 1 < N)
    (L : Type) [Field L] [Fintype L] [DecidableEq L]
    (_hcardL : Fintype.card L = (p ^ s) ^ m)
    (_hr : (p ^ s) ^ m - 1 = n * N)
    (α : Lˣ) (_hα : ∀ u : Lˣ, u ∈ Subgroup.zpowers α)
    (k : ℕ) (_hk : k < N),
    ∑ u ∈ Finset.range N, cycloNum α N u (u + k) = if k = 0 then n - 1 else n

theorem prove_claim_5 : claim_5 := by
  intro p s m n N hp hs hm hn hN L _ _ _ hcardL hr α hα k hk
  have hNpos : 0 < N := by omega
  have hNdvd : N ∣ Fintype.card L - 1 := by
    rw [hcardL, hr]; exact dvd_mul_left N n
  have hn_eq : (Fintype.card L - 1) / N = n := by
    rw [hcardL, hr, Nat.mul_div_cancel _ hNpos]
  have hstep : ∀ u ∈ Finset.range N,
      cycloNum α N u (u + k) = ((cycloClass α N u).filter (fun x => x + 1 ∈ cycloClass α N (u + k))).card := by
    intro u _
    unfold cycloNum
    refine Finset.card_bij (fun y _ => y - 1) ?_ ?_ ?_
    · intro y hy
      rcases Finset.mem_inter.mp hy with ⟨hy1, hy2⟩
      rcases Finset.mem_image.mp hy1 with ⟨x, hx, rfl⟩
      rw [add_sub_cancel_right]
      exact Finset.mem_filter.mpr ⟨hx, hy2⟩
    · intro y₁ _ y₂ _ h
      exact sub_left_inj.mp h
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hx1, hx2⟩
      refine ⟨x + 1, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hx1, hx2⟩, add_sub_cancel_right x 1⟩
  rw [Finset.sum_congr rfl hstep]
  have hbi : ∑ u ∈ Finset.range N,
        ((cycloClass α N u).filter (fun x => x + 1 ∈ cycloClass α N (u + k))).card =
      ((Finset.univ.erase (0 : L)).filter (fun x => x + 1 ≠ 0 ∧ (x + 1) * x⁻¹ ∈ cycloClass α N k)).card := by
    have hpart : ∀ u ∈ Finset.range N,
        (cycloClass α N u).filter (fun x => x + 1 ∈ cycloClass α N (u + k)) =
          (cycloClass α N u).filter (fun x => x + 1 ≠ 0 ∧ (x + 1) * x⁻¹ ∈ cycloClass α N k) := by
      intro u _
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hx, hx1⟩
        have hx10 : x + 1 ≠ 0 := fun h0 => cycloClass_zero_not_mem α N (u + k) (h0 ▸ hx1)
        refine ⟨hx, hx10, ?_⟩
        rcases (mem_cycloClass_iff_exists_unit α N u x).mp hx with ⟨ux, rfl, _⟩
        rcases (mem_cycloClass_iff_zpow α N u ux).mp hx with ⟨ku, hku⟩
        rcases (mem_cycloClass_iff_exists_unit α N (u + k) ((ux : L) + 1)).mp hx1 with ⟨uy, huy, _⟩
        have huy_mem : (uy : L) ∈ cycloClass α N (u + k) := huy.symm ▸ hx1
        rcases (mem_cycloClass_iff_zpow α N (u + k) uy).mp huy_mem with ⟨ky, hky⟩
        have hval : ((uy * ux⁻¹ : Lˣ) : L) = ((ux : L) + 1) * (ux : L)⁻¹ := by
          simp [Units.val_mul, huy]
        rw [← hval, mem_cycloClass_iff_zpow]
        refine ⟨ky - ku, ?_⟩
        rw [hky, hku, ← zpow_neg, ← zpow_add]
        congr 1; push_cast; ring
      · rintro ⟨hx, hx10, hrat⟩
        refine ⟨hx, ?_⟩
        rcases (mem_cycloClass_iff_exists_unit α N u x).mp hx with ⟨ux, rfl, _⟩
        rcases (mem_cycloClass_iff_zpow α N u ux).mp hx with ⟨ku, hku⟩
        set uy : Lˣ := Units.mk0 ((ux : L) + 1) hx10
        have hval : ((uy * ux⁻¹ : Lˣ) : L) = ((ux : L) + 1) * (ux : L)⁻¹ := by
          simp [uy, Units.val_mul]
        rw [← hval, mem_cycloClass_iff_zpow] at hrat
        rcases hrat with ⟨kr, hkr⟩
        have huy_val : (uy : L) = (ux : L) + 1 := rfl
        rw [← huy_val, mem_cycloClass_iff_zpow]
        refine ⟨ku + kr, ?_⟩
        have huy_eq : uy = (uy * ux⁻¹) * ux := by simp
        rw [huy_eq, hkr, hku, ← zpow_add]
        congr 1; push_cast; ring
    rw [Finset.sum_congr rfl (fun u hu => congrArg Finset.card (hpart u hu))]
    rw [← Finset.card_biUnion]
    · congr 1
      rw [← biUnion_cycloClass hα hNpos]
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨u, hu, hx, hcond⟩
        exact ⟨⟨u, hu, hx⟩, hcond⟩
      · rintro ⟨⟨u, hu, hx⟩, hcond⟩
        exact ⟨u, hu, hx, hcond⟩
    · intro u₁ hu₁ u₂ hu₂ hne
      exact Finset.disjoint_filter_filter
        (cycloClass_disjoint hα hNdvd (Finset.mem_range.mp hu₁) (Finset.mem_range.mp hu₂) hne)
  rw [hbi]
  have hcard_erase : ((Finset.univ.erase (0 : L)).filter
        (fun x => x + 1 ≠ 0 ∧ (x + 1) * x⁻¹ ∈ cycloClass α N k)).card =
      ((cycloClass α N k).erase 1).card := by
    refine Finset.card_bij (fun x _ => (x + 1) * x⁻¹) ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hx0, _, hmem⟩
      have hxne : x ≠ 0 := (Finset.mem_erase.mp hx0).1
      refine Finset.mem_erase.mpr ⟨?_, hmem⟩
      intro h1
      have : x + 1 = x := by
        have := congrArg (· * x) h1
        simpa [mul_assoc, inv_mul_cancel₀ hxne] using this
      have : (1 : L) = 0 := by linear_combination this
      exact one_ne_zero this
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1ne : x₁ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hx₁).1).1
      have h2ne : x₂ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hx₂).1).1
      have h1 : (x₁ + 1) * x₁⁻¹ = 1 + x₁⁻¹ := by rw [add_mul, mul_inv_cancel₀ h1ne, one_mul]
      have h2 : (x₂ + 1) * x₂⁻¹ = 1 + x₂⁻¹ := by rw [add_mul, mul_inv_cancel₀ h2ne, one_mul]
      rw [h1, h2] at heq
      exact inv_injective (add_left_cancel heq)
    · intro z hz
      rcases Finset.mem_erase.mp hz with ⟨hz1, hzk⟩
      have hz0 : z ≠ 0 := fun h0 => cycloClass_zero_not_mem α N k (h0 ▸ hzk)
      have hzsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
      refine ⟨(z - 1)⁻¹, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_erase]
        refine ⟨⟨inv_ne_zero hzsub, Finset.mem_univ _⟩, ?_, ?_⟩
        · intro h0
          have : (z - 1)⁻¹ * (z - 1) + 1 * (z - 1) = 0 := by
            rw [← add_mul, h0, zero_mul]
          rw [inv_mul_cancel₀ hzsub, one_mul] at this
          have : z = 0 := by linear_combination this
          exact hz0 this
        · have heq : ((z - 1)⁻¹ + 1) * ((z - 1)⁻¹)⁻¹ = z := by
            rw [inv_inv, add_mul, inv_mul_cancel₀ hzsub, one_mul]; ring
          rwa [heq]
      · rw [inv_inv, add_mul, inv_mul_cancel₀ hzsub, one_mul]; ring
  rw [hcard_erase]
  have h1_mem : (1 : L) ∈ cycloClass α N k ↔ k = 0 := by
    constructor
    · intro h1
      have h0 : (1 : L) ∈ cycloClass α N 0 := by
        have : ((1 : Lˣ) : L) = 1 := rfl
        rw [← this, mem_cycloClass_iff_zpow]
        exact ⟨0, by simp⟩
      by_contra hkne
      exact Finset.disjoint_left.mp (cycloClass_disjoint hα hNdvd hk hNpos hkne) h1 h0
    · rintro rfl
      have : ((1 : Lˣ) : L) = 1 := rfl
      rw [← this, mem_cycloClass_iff_zpow]
      exact ⟨0, by simp⟩
  by_cases hk0 : k = 0
  · rw [if_pos hk0, Finset.card_erase_of_mem (h1_mem.mpr hk0),
      card_cycloClass hα hNpos hNdvd k, hn_eq]
  · rw [if_neg hk0, Finset.erase_eq_of_notMem (mt h1_mem.mp hk0),
      card_cycloClass hα hNpos hNdvd k, hn_eq]

/-- Lemma 6 (lem-haw): Multiset equality for {x * y : y ∈ GF(q)*, x ∈ C_i^{(e₁, r)}}. -/
def claim_6 : Prop :=
  ∀ (p s m e₁ i : ℕ) (_hp : p.Prime) (_hs : 0 < s) (_hm : 0 < m)
    (_he₁_pos : 0 < e₁) (_he₁_dvd : e₁ ∣ (p ^ s) ^ m - 1) (_hi : i < e₁)
    (K L : Type) [Field K] [Fintype K] [DecidableEq K]
    [Field L] [Fintype L] [DecidableEq L] [Algebra K L]
    (_hcardK : Fintype.card K = p ^ s) (_hcardL : Fintype.card L = (p ^ s) ^ m)
    (α : Lˣ) (_hα : ∀ u : Lˣ, u ∈ Subgroup.zpowers α),
    let q := p ^ s
    let r := q ^ m
    let d := Nat.gcd ((r - 1) / (q - 1)) e₁
    ((Finset.univ.erase (0 : K) ×ˢ cycloClass α e₁ i).val.map
        (fun xy => algebraMap K L xy.1 * xy.2)) =
      ((q - 1) * d / e₁) • (cycloClass α d i).val

theorem prove_claim_6 : claim_6 := by
  intro p s m e₁ i hp hs hm he₁_pos he₁_dvd hi K L _ _ _ _ _ _ _ hcardK hcardL α hα
  dsimp only
  have h := multiset_haw K L hα he₁_pos (hcardL.symm ▸ he₁_dvd) i
  dsimp only at h
  rwa [hcardK, hcardL] at h

/-- Theorem 15 (thm-gaussianp, Main Theorem): Divisibility of all codeword Hamming weights. -/
def claim_15 : Prop :=
  ∀ (p s m N : ℕ) (_hp : p.Prime) (_hs : 0 < s) (_hm : 0 < m)
    (_hN : 1 < N) (_hNdvd : N ∣ (p ^ s) ^ m - 1)
    (K L : Type) [Field K] [Fintype K] [DecidableEq K]
    [Field L] [Fintype L] [DecidableEq L] [Algebra K L]
    (_hcardK : Fintype.card K = p ^ s) (_hcardL : Fintype.card L = (p ^ s) ^ m)
    (α : Lˣ) (_hα : ∀ u : Lˣ, u ∈ Subgroup.zpowers α),
    let q := p ^ s
    let r := q ^ m
    let N₁ := Nat.gcd ((r - 1) / (q - 1)) N
    ∀ c ∈ irredCyclicCode K L α N,
      ((q - 1) / Nat.gcd (q - 1) (N / N₁)) ∣ hammingWt c

theorem prove_claim_15 : claim_15 := by
  intro p s m N hp hs hm hN hNdvd K L _ _ _ _ _ _ _ hcardK hcardL α hα
  dsimp only
  set q := p ^ s
  set r := q ^ m
  set N₁ := Nat.gcd ((r - 1) / (q - 1)) N
  have hNpos : 0 < N := by omega
  have hN₁_pos : 0 < N₁ := Nat.gcd_pos_of_pos_right _ hNpos
  have hN₁_dvd_N : N₁ ∣ N := Nat.gcd_dvd_right _ N
  have hN₁_dvd_r1 : N₁ ∣ r - 1 := dvd_trans hN₁_dvd_N hNdvd
  intro c hc
  rcases LinearMap.mem_range.mp hc with ⟨β, rfl⟩
  by_cases hβ0 : β = 0
  · subst hβ0
    have : hammingWt (irredCyclicMap K L α N 0) = 0 := by simp [hammingWt]
    rw [this]; exact dvd_zero _
  · have hmem_u : β ∈ Finset.univ.erase (0 : L) :=
      Finset.mem_erase.mpr ⟨hβ0, Finset.mem_univ _⟩
    rw [← biUnion_cycloClass hα hN₁_pos] at hmem_u
    rcases Finset.mem_biUnion.mp hmem_u with ⟨k, hk_range, hβk⟩
    have hk : k < N₁ := Finset.mem_range.mp hk_range
    have hwt := wt_formula_complex K L hcardK hcardL hα hNpos hNdvd hβk
    dsimp only at hwt
    have h14 := theorem14_intended_aux K L hα hNpos (hcardL.symm ▸ hNdvd)
    dsimp only at h14
    rw [hcardK, hcardL] at h14
    rcases (h14 k hk).1 with ⟨z, hz_eq, hq_dvd⟩
    rw [hz_eq] at hwt
    set w := hammingWt (irredCyclicMap K L α N β)
    have hwt_int : (q : ℤ) * (N : ℤ) * (w : ℤ) =
        ((q - 1 : ℕ) : ℤ) * ((r : ℤ) - ((N₁ : ℤ) * z + 1)) := by
      have hr_ge : 1 ≤ r := by
        have : 1 < r := hcardL ▸ Fintype.one_lt_card
        omega
      have hcast : ((q * N * w : ℕ) : ℂ) =
          (((q - 1 : ℕ) : ℤ) * ((r : ℤ) - ((N₁ : ℤ) * z + 1)) : ℤ) := by
        rw [hwt]
        push_cast [Nat.cast_sub hr_ge]
        ring
      have hcast2 : (((q : ℤ) * (N : ℤ) * (w : ℤ) : ℤ) : ℂ) =
          ((((q - 1 : ℕ) : ℤ) * ((r : ℤ) - ((N₁ : ℤ) * z + 1)) : ℤ) : ℂ) := by
        simpa [Nat.cast_mul] using hcast
      exact Int.cast_injective hcast2
    have hq_dvd_r : (q : ℤ) ∣ (r : ℤ) := by exact_mod_cast dvd_pow_self q hm.ne'
    have hq_dvd_rhs : (q : ℤ) ∣ (r : ℤ) - ((N₁ : ℤ) * z + 1) := dvd_sub hq_dvd_r hq_dvd
    rcases hq_dvd_rhs with ⟨K₀, hK₀⟩
    have hN₁_dvd_rhs : (N₁ : ℤ) ∣ (r : ℤ) - ((N₁ : ℤ) * z + 1) := by
      have hr1 : (N₁ : ℤ) ∣ (r : ℤ) - 1 := by
        have hr_ge : 1 ≤ r := by
          have : 1 < r := hcardL ▸ Fintype.one_lt_card
          omega
        have := Int.ofNat_dvd.mpr hN₁_dvd_r1
        rwa [Nat.cast_sub hr_ge, Nat.cast_one] at this
      have hre : (r : ℤ) - ((N₁ : ℤ) * z + 1) = ((r : ℤ) - 1) - (N₁ : ℤ) * z := by ring
      rw [hre]
      exact dvd_sub hr1 (dvd_mul_right _ _)
    rw [hK₀] at hN₁_dvd_rhs
    have hcop_qN1 : Nat.Coprime q N₁ := by
      have h1 : Nat.Coprime q (r - 1) := by
        have hr1_cop : Nat.Coprime r (r - 1) := by
          have hr_ge : 1 ≤ r := by
            have : 1 < r := hcardL ▸ Fintype.one_lt_card
            omega
          have h1 : Nat.Coprime ((r - 1) + 1) (r - 1) := by
            rw [add_comm, Nat.coprime_add_self_left]
            exact Nat.coprime_one_left _
          rwa [Nat.sub_add_cancel hr_ge] at h1
        exact hr1_cop.coprime_dvd_left (dvd_pow_self q hm.ne')
      exact h1.coprime_dvd_right hN₁_dvd_r1
    have hN₁_dvd_K₀ : (N₁ : ℤ) ∣ K₀ :=
      (Nat.isCoprime_iff_coprime.mpr hcop_qN1.symm).dvd_of_dvd_mul_left hN₁_dvd_rhs
    rcases hN₁_dvd_K₀ with ⟨M, hM⟩
    have hqN1_eq : (q : ℤ) * (N₁ : ℤ) * ((N / N₁ : ℕ) : ℤ) * (w : ℤ) =
        (q : ℤ) * (N₁ : ℤ) * (((q - 1 : ℕ) : ℤ) * M) := by
      have hN_eq : (N : ℤ) = (N₁ : ℤ) * ((N / N₁ : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' hN₁_dvd_N).symm
      rw [hK₀, hM, hN_eq] at hwt_int
      linarith
    have hqN1_ne : (q : ℤ) * (N₁ : ℤ) ≠ 0 := by
      have hqpos : 0 < q := pow_pos hp.pos s
      positivity
    have hreduced : ((N / N₁ : ℕ) : ℤ) * (w : ℤ) = ((q - 1 : ℕ) : ℤ) * M :=
      mul_left_cancel₀ hqN1_ne (by linarith)
    set g := Nat.gcd (q - 1) (N / N₁)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by
      have : 1 < q := hcardK ▸ Fintype.one_lt_card
      omega)
    have hg_dvd_q1 : g ∣ q - 1 := Nat.gcd_dvd_left _ _
    have hg_dvd_NN1 : g ∣ N / N₁ := Nat.gcd_dvd_right _ _
    have hcop_red : Nat.Coprime ((q - 1) / g) ((N / N₁) / g) :=
      Nat.coprime_div_gcd_div_gcd hg_pos
    have hdiv_step : (((q - 1) / g : ℕ) : ℤ) ∣ (((N / N₁) / g : ℕ) : ℤ) * (w : ℤ) := by
      refine ⟨M, ?_⟩
      have h1 : ((N / N₁ : ℕ) : ℤ) = (g : ℤ) * (((N / N₁) / g : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' hg_dvd_NN1).symm
      have h2 : ((q - 1 : ℕ) : ℤ) = (g : ℤ) * (((q - 1) / g : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' hg_dvd_q1).symm
      rw [h1, h2] at hreduced
      exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hg_pos.ne') (by linarith)
    have hdiv_w : (((q - 1) / g : ℕ) : ℤ) ∣ (w : ℤ) :=
      (Nat.isCoprime_iff_coprime.mpr hcop_red).dvd_of_dvd_mul_left hdiv_step
    exact Int.ofNat_dvd.mp hdiv_w

/-- Theorem 16 (thm-2wt0): Constant-weight code when gcd((r-1)/(q-1), N) = 1. -/
def claim_16 : Prop :=
  ∀ (p s m N : ℕ) (_hp : p.Prime) (_hs : 0 < s) (_hm : 0 < m)
    (_hNpos : 0 < N) (_hNdvd : N ∣ (p ^ s) ^ m - 1)
    (_hgcd : Nat.gcd (((p ^ s) ^ m - 1) / (p ^ s - 1)) N = 1)
    (K L : Type) [Field K] [Fintype K] [DecidableEq K]
    [Field L] [Fintype L] [DecidableEq L] [Algebra K L]
    (_hcardK : Fintype.card K = p ^ s) (_hcardL : Fintype.card L = (p ^ s) ^ m)
    (α : Lˣ) (_hα : ∀ u : Lˣ, u ∈ Subgroup.zpowers α),
    let q := p ^ s
    let r := q ^ m
    let w := (q - 1) * q ^ (m - 1) / N
    Module.finrank K (irredCyclicCode K L α N) = m ∧
    isMinDist (irredCyclicCode K L α N) w ∧
    (∀ c ∈ irredCyclicCode K L α N, c ≠ 0 → hammingWt c = w) ∧
    weightEnum (irredCyclicCode K L α N) =
      1 + Polynomial.C (r - 1) * Polynomial.X ^ w

theorem prove_claim_16 : claim_16 := by
  intro p s m N hp hs hm hNpos hNdvd hgcd K L _ _ _ _ _ _ _ hcardK hcardL α hα
  dsimp only
  set q := p ^ s
  set r := q ^ m
  set w := (q - 1) * q ^ (m - 1) / N
  have hq_gt1 : 1 < q := hcardK ▸ Fintype.one_lt_card
  have hr_gt1 : 1 < r := hcardL ▸ Fintype.one_lt_card
  have hfinrank : Module.finrank K L = m := by
    have hcard : r = q ^ Module.finrank K L := by
      rw [← hcardK, ← hcardL]
      exact Module.card_eq_pow_finrank (K := K) (V := L)
    exact Nat.pow_right_injective hq_gt1 hcard.symm
  have hdvd_qr : (q - 1) ∣ (r - 1) := nat_sub_one_dvd_pow q m
  have hN_dvd_q1 : N ∣ q - 1 := by
    have h1 : N ∣ (q - 1) * ((r - 1) / (q - 1)) := by
      rwa [Nat.mul_div_cancel' hdvd_qr]
    exact (Nat.coprime_iff_gcd_eq_one.mpr hgcd).symm.dvd_of_dvd_mul_right h1
  have hN_dvd_num : N ∣ (q - 1) * q ^ (m - 1) := dvd_mul_of_dvd_left hN_dvd_q1 _
  have hw_pos : 0 < w := by
    have hnum_pos : 0 < (q - 1) * q ^ (m - 1) := mul_pos (by omega) (pow_pos (by omega) _)
    exact Nat.div_pos (Nat.le_of_dvd hnum_pos hN_dvd_num) hNpos
  have hwt_beta : ∀ β : L, β ≠ 0 → hammingWt (irredCyclicMap K L α N β) = w := by
    intro β hβ0
    have hmem : β ∈ cycloClass α (Nat.gcd ((r - 1) / (q - 1)) N) 0 := by
      rw [hgcd]
      have h1 : β ∈ Finset.univ.erase (0 : L) := Finset.mem_erase.mpr ⟨hβ0, Finset.mem_univ _⟩
      rw [← biUnion_cycloClass hα Nat.one_pos] at h1
      simpa using h1
    have hwt := wt_formula_complex K L hcardK hcardL hα hNpos hNdvd hmem
    dsimp only at hwt
    rw [hgcd] at hwt
    have heta : gaussPeriod α 1 0 = -1 := by
      have hsum := gaussPeriod_sum hα Nat.one_pos (one_dvd _)
      simpa using hsum
    rw [heta] at hwt
    have hmul_eq : q * N * hammingWt (irredCyclicMap K L α N β) = (q - 1) * r := by
      have hr1 : ((r - 1 : ℕ) : ℂ) + 1 = (r : ℂ) := by
        have : 1 ≤ r := by omega
        rw [Nat.cast_sub this, Nat.cast_one]; ring
      have h2 : ((q * N * hammingWt (irredCyclicMap K L α N β) : ℕ) : ℂ) =
          (((q - 1) * r : ℕ) : ℂ) := by
        rw [hwt]; push_cast
        linear_combination ((q - 1 : ℕ) : ℂ) * hr1
      exact Nat.cast_injective h2
    have hr_pow : r = q * q ^ (m - 1) := by
      have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
      conv_lhs => rw [show r = q ^ m from rfl, hm1, pow_succ, mul_comm]
    rw [hr_pow] at hmul_eq
    have hN_wt : N * hammingWt (irredCyclicMap K L α N β) = (q - 1) * q ^ (m - 1) :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) (by linarith)
    simp only [w]
    rw [← hN_wt, Nat.mul_div_cancel_left _ hNpos]
  have hinj : Function.Injective (irredCyclicMap K L α N) :=
    irredCyclicMap_injective_of_wt_pos K L α N (fun β hβ => by rw [hwt_beta β hβ]; exact hw_pos)
  have hdim : Module.finrank K (irredCyclicCode K L α N) = m := by
    rw [irredCyclicCode, LinearMap.finrank_range_of_inj hinj, hfinrank]
  have hcw : ∀ c ∈ irredCyclicCode K L α N, c ≠ 0 → hammingWt c = w := by
    intro c hc hc0
    rcases LinearMap.mem_range.mp hc with ⟨β, rfl⟩
    exact hwt_beta β (by intro h; apply hc0; simp [h])
  have hex : ∃ c ∈ irredCyclicCode K L α N, c ≠ 0 ∧ hammingWt c = w := by
    refine ⟨irredCyclicMap K L α N 1, LinearMap.mem_range_self _ 1, ?_, hwt_beta 1 one_ne_zero⟩
    intro h0; exact one_ne_zero (hinj (by simpa using h0))
  refine ⟨hdim, ⟨fun c hc hc0 => (hcw c hc hc0).ge, hex⟩, hcw, ?_⟩
  rw [weightEnum_of_injective K L α N hinj,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : L))]
  have h0 : hammingWt (irredCyclicMap K L α N 0) = 0 := by simp [hammingWt]
  rw [h0, pow_zero]
  have hconst : ∀ β ∈ Finset.univ.erase (0 : L),
      (Polynomial.X : Polynomial ℕ) ^ hammingWt (irredCyclicMap K L α N β) = Polynomial.X ^ w :=
    fun β hβ => by rw [hwt_beta β (Finset.mem_erase.mp hβ).1]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, hcardL, nsmul_eq_mul, poly_natCast_eq_C]

/-- Theorem 17 (thm-1wt2, Main Theorem): Complete characterization of constant-weight irreducible cyclic codes. -/
def claim_17 : Prop :=
  ∀ (p s m N : ℕ) (_hp : p.Prime) (_hs : 0 < s) (_hm : 0 < m)
    (_hNpos : 0 < N) (_hNdvd : N ∣ (p ^ s) ^ m - 1)
    (K L : Type) [Field K] [Fintype K] [DecidableEq K]
    [Field L] [Fintype L] [DecidableEq L] [Algebra K L]
    (_hcardK : Fintype.card K = p ^ s) (_hcardL : Fintype.card L = (p ^ s) ^ m)
    (α : Lˣ) (_hα : ∀ u : Lˣ, u ∈ Subgroup.zpowers α),
    let q := p ^ s
    let r := q ^ m
    (Module.finrank K (irredCyclicCode K L α N) = m ∧
      ∃ w : ℕ, ∀ c ∈ irredCyclicCode K L α N, c ≠ 0 → hammingWt c = w) ↔
    Nat.gcd ((r - 1) / (q - 1)) N = 1

theorem prove_claim_17 : claim_17 := by
  intro p s m N hp hs hm hNpos hNdvd K L _ _ _ _ _ _ _ hcardK hcardL α hα
  dsimp only
  set q := p ^ s
  set r := q ^ m
  have hq_gt1 : 1 < q := hcardK ▸ Fintype.one_lt_card
  have hr_gt1 : 1 < r := hcardL ▸ Fintype.one_lt_card
  have hfinrank : Module.finrank K L = m := by
    have hcard : r = q ^ Module.finrank K L := by
      rw [← hcardK, ← hcardL]
      exact Module.card_eq_pow_finrank (K := K) (V := L)
    exact Nat.pow_right_injective hq_gt1 hcard.symm
  constructor
  · rintro ⟨hdim, w, hcw⟩
    have hinj : Function.Injective (irredCyclicMap K L α N) := by
      have hker := LinearMap.finrank_range_add_finrank_ker (irredCyclicMap K L α N)
      rw [← irredCyclicCode, hdim, hfinrank] at hker
      have hker0 : Module.finrank K (LinearMap.ker (irredCyclicMap K L α N)) = 0 := by omega
      exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker0)
    set N₁ := Nat.gcd ((r - 1) / (q - 1)) N
    have hN₁_pos : 0 < N₁ := Nat.gcd_pos_of_pos_right _ hNpos
    have hdvd_qr : (q - 1) ∣ (r - 1) := nat_sub_one_dvd_pow q m
    have hN₁_dvd_a : N₁ ∣ (r - 1) / (q - 1) := Nat.gcd_dvd_left _ N
    have hN₁_dvd_r : N₁ ∣ r - 1 := dvd_trans hN₁_dvd_a (Nat.div_dvd_of_dvd hdvd_qr)
    set lam : ℂ := (r : ℂ) - ((q * N * w : ℕ) : ℂ) / ((q - 1 : ℕ) : ℂ)
    have hzeta : ∀ i < N₁, 1 + (N₁ : ℂ) * gaussPeriod α N₁ i = lam := by
      intro i _
      set β : L := ((α ^ i : Lˣ) : L)
      have hβ0 : β ≠ 0 := (α ^ i).ne_zero
      have hβmem : β ∈ cycloClass α N₁ i := by
        rw [mem_cycloClass_iff_zpow]; exact ⟨0, by simp⟩
      have hwt := wt_formula_complex K L hcardK hcardL hα hNpos hNdvd hβmem
      dsimp only at hwt
      have hcw_β : hammingWt (irredCyclicMap K L α N β) = w := by
        refine hcw _ (LinearMap.mem_range_self _ β) ?_
        intro h0; exact hβ0 (hinj (by simpa using h0))
      rw [hcw_β] at hwt
      have hq1ne : ((q - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hr1 : ((r - 1 : ℕ) : ℂ) = (r : ℂ) - 1 := by
        have : 1 ≤ r := by omega
        rw [Nat.cast_sub this, Nat.cast_one]
      rw [hr1] at hwt
      simp only [lam]
      push_cast at hwt ⊢
      field_simp [hq1ne] at hwt ⊢
      linear_combination hwt
    have hsum_zeta : ∑ i ∈ Finset.range N₁, (1 + (N₁ : ℂ) * gaussPeriod α N₁ i) = 0 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        ← Finset.mul_sum, gaussPeriod_sum hα hN₁_pos (hcardL.symm ▸ hN₁_dvd_r)]
      ring
    have hlam0 : lam = 0 := by
      have h1 : ∑ i ∈ Finset.range N₁, (1 + (N₁ : ℂ) * gaussPeriod α N₁ i) = (N₁ : ℂ) * lam := by
        rw [Finset.sum_congr rfl (fun i hi => hzeta i (Finset.mem_range.mp hi)),
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [h1] at hsum_zeta
      exact (mul_eq_zero.mp hsum_zeta).resolve_left (Nat.cast_ne_zero.mpr hN₁_pos.ne')
    have hneg1_mem : (-1 : L) ∈ cycloClass α N₁ 0 := by
      have himg := algebraMap_units_eq_zpowers K L hα
      set u : Lˣ := Units.map (algebraMap K L).toMonoidHom (-1 : Kˣ)
      have hu_val : (u : L) = -1 := by simp [u]
      have hu_mem : u ∈ Subgroup.zpowers (α ^ ((Fintype.card L - 1) / (Fintype.card K - 1))) :=
        himg ▸ ⟨(-1 : Kˣ), rfl⟩
      rcases Subgroup.mem_zpowers_iff.mp hu_mem with ⟨t, ht⟩
      rw [hcardK, hcardL] at ht
      rcases hN₁_dvd_a with ⟨d, hd⟩
      rw [← hu_val, mem_cycloClass_iff_zpow]
      refine ⟨(d : ℤ) * t, ?_⟩
      rw [← ht, hd, pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
      congr 1; push_cast; ring
    have hortho := gaussPeriod_ortho hα hN₁_pos (hcardL.symm ▸ hN₁_dvd_r) 0
    simp only [add_zero, if_pos hneg1_mem, hcardL] at hortho
    have hsq_zero : ∑ i ∈ Finset.range N₁, (1 + (N₁ : ℂ) * gaussPeriod α N₁ i) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [hzeta i (Finset.mem_range.mp hi), hlam0, zero_pow two_ne_zero]
    have hsq_expand : ∑ i ∈ Finset.range N₁, (1 + (N₁ : ℂ) * gaussPeriod α N₁ i) ^ 2 =
        (N₁ : ℂ) * ((N₁ : ℂ) - 1) * (r : ℂ) := by
      have hexp : ∀ i ∈ Finset.range N₁,
          (1 + (N₁ : ℂ) * gaussPeriod α N₁ i) ^ 2 =
            1 + 2 * (N₁ : ℂ) * gaussPeriod α N₁ i +
              (N₁ : ℂ) ^ 2 * (gaussPeriod α N₁ i * gaussPeriod α N₁ i) := fun i _ => by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        ← Finset.mul_sum, ← Finset.mul_sum,
        gaussPeriod_sum hα hN₁_pos (hcardL.symm ▸ hN₁_dvd_r), hortho]
      have hN1n1 : (N₁ : ℂ) * (((r - 1) / N₁ : ℕ) : ℂ) = (r : ℂ) - 1 := by
        have h1 : ((N₁ * ((r - 1) / N₁) : ℕ) : ℂ) = ((r - 1 : ℕ) : ℂ) := by
          exact_mod_cast Nat.mul_div_cancel' hN₁_dvd_r
        have h2 : ((r - 1 : ℕ) : ℂ) = (r : ℂ) - 1 := by
          have : 1 ≤ r := by omega
          rw [Nat.cast_sub this, Nat.cast_one]
        push_cast at h1
        rw [h1, h2]
      linear_combination -(N₁ : ℂ) * hN1n1
    rw [hsq_expand] at hsq_zero
    have hN1ne : (N₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN₁_pos.ne'
    have hrne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub0 : (N₁ : ℂ) - 1 = 0 := by
      rcases mul_eq_zero.mp hsq_zero with h1 | h2
      · exact (mul_eq_zero.mp h1).resolve_left hN1ne
      · exact absurd h2 hrne
    have hN1_eq1 : (N₁ : ℂ) = 1 := sub_eq_zero.mp hsub0
    exact_mod_cast hN1_eq1
  · intro hgcd
    have h16 := prove_claim_16 p s m N hp hs hm hNpos hNdvd hgcd K L hcardK hcardL α hα
    exact ⟨h16.1, (q - 1) * q ^ (m - 1) / N, h16.2.2.1⟩

/-- Theorem 18 (thm-2wt1): Two-weight code when gcd((r-1)/(q-1), N) = 2. -/
def claim_18 : Prop :=
  ∀ (p s m N : ℕ) (_hp : p.Prime) (_hs : 0 < s) (_hm : 0 < m)
    (_hNpos : 0 < N) (_hNdvd : N ∣ (p ^ s) ^ m - 1)
    (_hgcd : Nat.gcd (((p ^ s) ^ m - 1) / (p ^ s - 1)) N = 2)
    (K L : Type) [Field K] [Fintype K] [DecidableEq K]
    [Field L] [Fintype L] [DecidableEq L] [Algebra K L]
    (_hcardK : Fintype.card K = p ^ s) (_hcardL : Fintype.card L = (p ^ s) ^ m)
    (α : Lˣ) (_hα : ∀ u : Lˣ, u ∈ Subgroup.zpowers α),
    let q := p ^ s
    let r := q ^ m
    let w₁ := (q - 1) * (r - Nat.sqrt r) / (q * N)
    let w₂ := (q - 1) * (r + Nat.sqrt r) / (q * N)
    Module.finrank K (irredCyclicCode K L α N) = m ∧
    isMinDist (irredCyclicCode K L α N) w₁ ∧
    w₁ < w₂ ∧
    weightEnum (irredCyclicCode K L α N) =
      1 + Polynomial.C ((r - 1) / 2) * Polynomial.X ^ w₁ +
          Polynomial.C ((r - 1) / 2) * Polynomial.X ^ w₂

set_option maxHeartbeats 800000 in
theorem prove_claim_18 : claim_18 := by
  intro p s m N hp hs hm hNpos hNdvd hgcd K L _ _ _ _ _ _ _ hcardK hcardL α hα
  dsimp only
  set q := p ^ s
  set r := q ^ m
  have hq_gt1 : 1 < q := hcardK ▸ Fintype.one_lt_card
  have hr_gt1 : 1 < r := hcardL ▸ Fintype.one_lt_card
  have hfinrank : Module.finrank K L = m := by
    have hcard : r = q ^ Module.finrank K L := by
      rw [← hcardK, ← hcardL]
      exact Module.card_eq_pow_finrank (K := K) (V := L)
    exact Nat.pow_right_injective hq_gt1 hcard.symm
  have hdvd_qr : (q - 1) ∣ (r - 1) := nat_sub_one_dvd_pow q m
  have h2_dvd_a : 2 ∣ (r - 1) / (q - 1) := hgcd ▸ Nat.gcd_dvd_left _ N
  have h2_dvd_N : 2 ∣ N := hgcd ▸ Nat.gcd_dvd_right _ N
  have h2_dvd_r1 : 2 ∣ r - 1 := dvd_trans h2_dvd_N hNdvd
  have hq_odd : Odd q := by
    have hr_odd : Odd r := by
      rcases even_iff_two_dvd.mpr h2_dvd_r1 with ⟨t, ht⟩
      exact ⟨t, by omega⟩
    by_contra hq_not
    have hq_ev : Even q := Nat.not_odd_iff_even.mp hq_not
    exact Nat.not_even_iff_odd.mpr hr_odd (hq_ev.pow_of_ne_zero hm.ne')
  have hm_even : Even m := by
    have hgeom : (r - 1) / (q - 1) = ∑ j ∈ Finset.range m, q ^ j := by
      have hq1_pos : 0 < q - 1 := by omega
      apply Nat.eq_of_mul_eq_mul_left hq1_pos
      rw [Nat.mul_div_cancel' hdvd_qr]
      have h := geom_sum_mul_add (q - 1) m
      have hq1 : (q - 1) + 1 = q := Nat.sub_add_cancel (by omega)
      rw [hq1] at h
      have h1 : (q - 1) * ∑ j ∈ Finset.range m, q ^ j = q ^ m - 1 := by
        rw [mul_comm]; omega
      exact h1.symm
    have hmod : ∀ t : ℕ, (∑ j ∈ Finset.range t, q ^ j) % 2 = t % 2 := by
      intro t
      induction t with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Nat.add_mod, ih]
        have hqp : q ^ k % 2 = 1 := Nat.odd_iff.mp hq_odd.pow
        rw [hqp]; omega
    have h2m : m % 2 = 0 := by
      rw [← hmod m, ← hgeom]
      exact Nat.mod_eq_zero_of_dvd h2_dvd_a
    exact Nat.even_iff.mpr h2m
  rcases hm_even with ⟨k, hk⟩
  have hk_pos : 0 < k := by omega
  set sqr : ℕ := q ^ k
  have hsqr_sq : sqr * sqr = r := by simp only [sqr, r, hk, ← pow_add]
  have hnat_sqrt : Nat.sqrt r = sqr := by rw [← hsqr_sq, Nat.sqrt_eq]
  have hsqr_gt1 : 1 < sqr := one_lt_pow₀ hq_gt1 hk_pos.ne'
  have hcharL_ne2 : ringChar L ≠ 2 := by
    intro h2
    have hev : r % 2 = 0 := by
      have := FiniteField.even_card_of_char_two h2
      rwa [hcardL] at this
    exact Nat.not_even_iff_odd.mpr hq_odd.pow (Nat.even_iff.mpr hev)
  have hneg1_sq : IsSquare (-1 : L) := by
    have h4_dvd : 4 ∣ r - 1 := by
      rcases hq_odd.pow (n := k) with ⟨t, ht⟩
      refine ⟨t * (t + 1), ?_⟩
      have h1 : sqr = 2 * t + 1 := ht
      have h2 : r = 4 * (t * (t + 1)) + 1 := by nlinarith [hsqr_sq, h1]
      omega
    have hord : orderOf α = r - 1 := hcardL ▸ orderOf_gen hα
    set g := α ^ ((r - 1) / 4)
    refine ⟨(g : L), ?_⟩
    have hg2 : (g ^ 2) ^ 2 = 1 := by
      rw [← pow_mul, ← pow_mul]
      have hmul : (r - 1) / 4 * (2 * 2) = r - 1 := Nat.div_mul_cancel h4_dvd
      rw [hmul, ← hord, pow_orderOf_eq_one]
    have hg2_ne1 : g ^ 2 ≠ 1 := by
      intro h1
      have hd : orderOf α ∣ (r - 1) / 4 * 2 := by
        rw [← pow_mul] at h1
        exact orderOf_dvd_of_pow_eq_one h1
      rw [hord] at hd
      have hge4 : 4 ≤ r - 1 := Nat.le_of_dvd (by omega) h4_dvd
      have hpos : 0 < (r - 1) / 4 * 2 := by omega
      have hlt : (r - 1) / 4 * 2 < r - 1 := by omega
      exact not_le_of_gt hlt (Nat.le_of_dvd hpos hd)
    have hsq_val : ((g : L) * (g : L)) ^ 2 = 1 := by
      have hval := congrArg Units.val hg2
      simpa [sq, Units.val_mul] using hval
    have hval_ne1 : (g : L) * (g : L) ≠ 1 := by
      intro h; apply hg2_ne1; apply Units.ext; simpa [sq, Units.val_mul] using h
    exact ((sq_eq_one_iff.mp hsq_val).resolve_left hval_ne1).symm
  have hgs_sq : gaussSum (quadCharC L) (canonAddChar L) ^ 2 = (r : ℂ) := by
    have hne1 : quadCharC L ≠ 1 := by
      rw [quadCharC, MulChar.ringHomComp_ne_one_iff (Int.castRingHom ℂ).injective_int]
      exact quadraticChar_ne_one hcharL_ne2
    have hquad : (quadCharC L).IsQuadratic := (quadraticChar_isQuadratic L).comp _
    have hsq := gaussSum_sq hne1 hquad (canonAddChar_isPrimitive L)
    have hneg1 : quadCharC L (-1) = 1 := by
      have h1 : quadraticChar L (-1) = 1 :=
        (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr hneg1_sq
      simp [quadCharC, h1]
    rw [hneg1, one_mul, hcardL] at hsq
    exact hsq
  have hgs_pm : gaussSum (quadCharC L) (canonAddChar L) = (sqr : ℂ) ∨
      gaussSum (quadCharC L) (canonAddChar L) = -(sqr : ℂ) := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [hgs_sq, sq]
    exact_mod_cast hsqr_sq.symm
  have h01 : Finset.univ.erase (0 : L) = cycloClass α 2 0 ∪ cycloClass α 2 1 := by
    rw [← biUnion_cycloClass hα two_pos]
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
    constructor
    · rintro ⟨i, hi, hx⟩
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact Or.inl hx
      · exact Or.inr hx
    · rintro (hx | hx)
      · exact ⟨0, by omega, hx⟩
      · exact ⟨1, by omega, hx⟩
  have hdisj : Disjoint (cycloClass α 2 0) (cycloClass α 2 1) :=
    cycloClass_disjoint hα (hcardL.symm ▸ h2_dvd_r1) (by omega) (by omega) (by omega)
  have hgs_diff : gaussSum (quadCharC L) (canonAddChar L) =
      gaussPeriod α 2 0 - gaussPeriod α 2 1 := by
    have hC0_sq : ∀ x ∈ cycloClass α 2 0, quadCharC L x = 1 := by
      intro x hx
      rcases (mem_cycloClass_iff_exists_unit α 2 0 x).mp hx with ⟨ux, rfl, _⟩
      rcases (mem_cycloClass_iff_zpow α 2 0 ux).mp hx with ⟨t, ht⟩
      have hisSq : IsSquare (ux : L) := by
        refine ⟨((α ^ t : Lˣ) : L), ?_⟩
        rw [ht]
        have hpow : α ^ (((0 : ℕ) : ℤ) + ((2 : ℕ) : ℤ) * t) = α ^ t * α ^ t := by
          rw [← zpow_add]; congr 1; push_cast; ring
        rw [hpow, Units.val_mul]
      have h1 := (quadraticChar_one_iff_isSquare ux.ne_zero).mpr hisSq
      simp [quadCharC, h1]
    have hC1_nsq : ∀ x ∈ cycloClass α 2 1, quadCharC L x = -1 := by
      intro x hx
      rcases (mem_cycloClass_iff_exists_unit α 2 1 x).mp hx with ⟨ux, rfl, _⟩
      have hnot : ¬ IsSquare (ux : L) := by
        rintro ⟨y, hy⟩
        have hy0 : y ≠ 0 := by intro h; rw [h, mul_zero] at hy; exact ux.ne_zero hy
        set uy : Lˣ := Units.mk0 y hy0
        rcases Subgroup.mem_zpowers_iff.mp (hα uy) with ⟨t, ht⟩
        have hmem0 : (ux : L) ∈ cycloClass α 2 0 := by
          rw [mem_cycloClass_iff_zpow]
          refine ⟨t, ?_⟩
          have huy2 : ux = uy * uy := Units.ext (by simpa [uy] using hy)
          rw [huy2, ← ht, ← zpow_add]
          congr 1; ring
        exact Finset.disjoint_left.mp hdisj hmem0 hx
      have h1 := quadraticChar_neg_one_iff_not_isSquare.mpr hnot
      simp [quadCharC, h1]
    unfold gaussSum gaussPeriod
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : L))]
    simp only [MulChar.map_zero, zero_mul, zero_add]
    have hs0 : ∑ x ∈ cycloClass α 2 0, quadCharC L x * canonAddChar L x =
        ∑ x ∈ cycloClass α 2 0, canonAddChar L x :=
      Finset.sum_congr rfl (fun x hx => by rw [hC0_sq x hx, one_mul])
    have hs1 : ∑ x ∈ cycloClass α 2 1, quadCharC L x * canonAddChar L x =
        -∑ x ∈ cycloClass α 2 1, canonAddChar L x := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun x hx => by rw [hC1_nsq x hx, neg_one_mul])
    rw [h01, Finset.sum_union hdisj, hs0, hs1, sub_eq_add_neg]
  have hsum01 : gaussPeriod α 2 0 + gaussPeriod α 2 1 = -1 := by
    have h := gaussPeriod_sum hα two_pos (hcardL.symm ▸ h2_dvd_r1)
    rw [show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one] at h
    exact h
  set w₁ := (q - 1) * (r - sqr) / (q * N)
  set w₂ := (q - 1) * (r + sqr) / (q * N)
  have hwt_calc : ∀ i < 2, ∀ β ∈ cycloClass α 2 i,
      ((q * N * hammingWt (irredCyclicMap K L α N β) : ℕ) : ℂ) =
        ((q - 1 : ℕ) : ℂ) * ((r : ℂ) - (1 + 2 * gaussPeriod α 2 i)) := by
    intro i _ β hβ
    have hβ' : β ∈ cycloClass α (Nat.gcd ((r - 1) / (q - 1)) N) i := by rwa [hgcd]
    have hwt := wt_formula_complex K L hcardK hcardL hα hNpos hNdvd hβ'
    dsimp only at hwt
    rw [hgcd] at hwt
    have hr1 : ((r - 1 : ℕ) : ℂ) = (r : ℂ) - 1 := by
      have : 1 ≤ r := by omega
      rw [Nat.cast_sub this, Nat.cast_one]
    rw [hr1] at hwt
    push_cast at hwt ⊢
    linear_combination hwt
  have hqN_pos : 0 < q * N := mul_pos (by omega) hNpos
  have hsqr_le_r : sqr ≤ r := by rw [← hsqr_sq]; exact Nat.le_mul_of_pos_right sqr (by omega)
  have hcard0 : (cycloClass α 2 0).card = (r - 1) / 2 := by
    rw [card_cycloClass hα two_pos (hcardL.symm ▸ h2_dvd_r1) 0, hcardL]
  have hcard1 : (cycloClass α 2 1).card = (r - 1) / 2 := by
    rw [card_cycloClass hα two_pos (hcardL.symm ▸ h2_dvd_r1) 1, hcardL]
  have hpos_card : 0 < (r - 1) / 2 := Nat.div_pos (Nat.le_of_dvd (by omega) h2_dvd_r1) two_pos
  have hcases :
      ((∀ β ∈ cycloClass α 2 0, hammingWt (irredCyclicMap K L α N β) = w₁) ∧
       (∀ β ∈ cycloClass α 2 1, hammingWt (irredCyclicMap K L α N β) = w₂) ∧
       q * N * w₁ = (q - 1) * (r - sqr) ∧ q * N * w₂ = (q - 1) * (r + sqr)) ∨
      ((∀ β ∈ cycloClass α 2 0, hammingWt (irredCyclicMap K L α N β) = w₂) ∧
       (∀ β ∈ cycloClass α 2 1, hammingWt (irredCyclicMap K L α N β) = w₁) ∧
       q * N * w₁ = (q - 1) * (r - sqr) ∧ q * N * w₂ = (q - 1) * (r + sqr)) := by
    obtain ⟨β₀, hβ₀⟩ := Finset.card_pos.mp (by omega : 0 < (cycloClass α 2 0).card)
    obtain ⟨β₁, hβ₁⟩ := Finset.card_pos.mp (by omega : 0 < (cycloClass α 2 1).card)
    rcases hgs_pm with hpos_g | hneg_g
    · left
      have he0 : 1 + 2 * gaussPeriod α 2 0 = (sqr : ℂ) := by
        linear_combination hsum01 - hgs_diff + hpos_g
      have he1 : 1 + 2 * gaussPeriod α 2 1 = -(sqr : ℂ) := by
        linear_combination hsum01 + hgs_diff - hpos_g
      have h0 : ∀ β ∈ cycloClass α 2 0, q * N * hammingWt (irredCyclicMap K L α N β) = (q - 1) * (r - sqr) := by
        intro β hβ
        have hw := hwt_calc 0 (by omega) β hβ
        rw [he0] at hw
        have hcast : ((q * N * hammingWt (irredCyclicMap K L α N β) : ℕ) : ℂ) =
            (((q - 1) * (r - sqr) : ℕ) : ℂ) := by
          rw [hw, Nat.cast_mul, Nat.cast_sub hsqr_le_r]
        exact Nat.cast_injective hcast
      have h1 : ∀ β ∈ cycloClass α 2 1, q * N * hammingWt (irredCyclicMap K L α N β) = (q - 1) * (r + sqr) := by
        intro β hβ
        have hw := hwt_calc 1 (by omega) β hβ
        rw [he1] at hw
        have hcast : ((q * N * hammingWt (irredCyclicMap K L α N β) : ℕ) : ℂ) =
            (((q - 1) * (r + sqr) : ℕ) : ℂ) := by
          rw [hw, Nat.cast_mul, Nat.cast_add]; ring
        exact Nat.cast_injective hcast
      have hdvd1 : q * N ∣ (q - 1) * (r - sqr) := ⟨_, (h0 β₀ hβ₀).symm⟩
      have hdvd2 : q * N ∣ (q - 1) * (r + sqr) := ⟨_, (h1 β₁ hβ₁).symm⟩
      refine ⟨fun β hβ => by simp only [w₁]; rw [← h0 β hβ, Nat.mul_div_cancel_left _ hqN_pos],
        fun β hβ => by simp only [w₂]; rw [← h1 β hβ, Nat.mul_div_cancel_left _ hqN_pos],
        Nat.mul_div_cancel' hdvd1, Nat.mul_div_cancel' hdvd2⟩
    · right
      have he0 : 1 + 2 * gaussPeriod α 2 0 = -(sqr : ℂ) := by
        linear_combination hsum01 - hgs_diff + hneg_g
      have he1 : 1 + 2 * gaussPeriod α 2 1 = (sqr : ℂ) := by
        linear_combination hsum01 + hgs_diff - hneg_g
      have h0 : ∀ β ∈ cycloClass α 2 0, q * N * hammingWt (irredCyclicMap K L α N β) = (q - 1) * (r + sqr) := by
        intro β hβ
        have hw := hwt_calc 0 (by omega) β hβ
        rw [he0] at hw
        have hcast : ((q * N * hammingWt (irredCyclicMap K L α N β) : ℕ) : ℂ) =
            (((q - 1) * (r + sqr) : ℕ) : ℂ) := by
          rw [hw, Nat.cast_mul, Nat.cast_add]; ring
        exact Nat.cast_injective hcast
      have h1 : ∀ β ∈ cycloClass α 2 1, q * N * hammingWt (irredCyclicMap K L α N β) = (q - 1) * (r - sqr) := by
        intro β hβ
        have hw := hwt_calc 1 (by omega) β hβ
        rw [he1] at hw
        have hcast : ((q * N * hammingWt (irredCyclicMap K L α N β) : ℕ) : ℂ) =
            (((q - 1) * (r - sqr) : ℕ) : ℂ) := by
          rw [hw, Nat.cast_mul, Nat.cast_sub hsqr_le_r]
        exact Nat.cast_injective hcast
      have hdvd1 : q * N ∣ (q - 1) * (r - sqr) := ⟨_, (h1 β₁ hβ₁).symm⟩
      have hdvd2 : q * N ∣ (q - 1) * (r + sqr) := ⟨_, (h0 β₀ hβ₀).symm⟩
      refine ⟨fun β hβ => by simp only [w₂]; rw [← h0 β hβ, Nat.mul_div_cancel_left _ hqN_pos],
        fun β hβ => by simp only [w₁]; rw [← h1 β hβ, Nat.mul_div_cancel_left _ hqN_pos],
        Nat.mul_div_cancel' hdvd1, Nat.mul_div_cancel' hdvd2⟩
  have hmul_w : q * N * w₁ = (q - 1) * (r - sqr) ∧ q * N * w₂ = (q - 1) * (r + sqr) := by
    rcases hcases with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩ <;> exact ⟨h1, h2⟩
  have hsqr_lt_r : sqr < r := by rw [← hsqr_sq]; nlinarith
  have hw₁_pos : 0 < w₁ := by
    have hnum_pos : 0 < (q - 1) * (r - sqr) := mul_pos (by omega) (by omega)
    nlinarith [hmul_w.1]
  have hw₁_lt_w₂ : w₁ < w₂ := by
    have h1 : (q - 1) * (r - sqr) < (q - 1) * (r + sqr) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    nlinarith [hmul_w.1, hmul_w.2]
  have hwt_pos : ∀ β : L, β ≠ 0 → 0 < hammingWt (irredCyclicMap K L α N β) := by
    intro β hβ0
    have hmem : β ∈ cycloClass α 2 0 ∪ cycloClass α 2 1 := by
      rw [← h01]; exact Finset.mem_erase.mpr ⟨hβ0, Finset.mem_univ _⟩
    rcases Finset.mem_union.mp hmem with h0 | h1
    · rcases hcases with ⟨hc0, _, _, _⟩ | ⟨hc0, _, _, _⟩
      · rw [hc0 β h0]; exact hw₁_pos
      · rw [hc0 β h0]; omega
    · rcases hcases with ⟨_, hc1, _, _⟩ | ⟨_, hc1, _, _⟩
      · rw [hc1 β h1]; omega
      · rw [hc1 β h1]; exact hw₁_pos
  have hinj : Function.Injective (irredCyclicMap K L α N) :=
    irredCyclicMap_injective_of_wt_pos K L α N hwt_pos
  have hdim : Module.finrank K (irredCyclicCode K L α N) = m := by
    rw [irredCyclicCode, LinearMap.finrank_range_of_inj hinj, hfinrank]
  have hmin : isMinDist (irredCyclicCode K L α N) w₁ := by
    constructor
    · intro c hc hc0
      rcases LinearMap.mem_range.mp hc with ⟨β, rfl⟩
      have hβ0 : β ≠ 0 := by intro h; apply hc0; simp [h]
      have hmem : β ∈ cycloClass α 2 0 ∪ cycloClass α 2 1 := by
        rw [← h01]; exact Finset.mem_erase.mpr ⟨hβ0, Finset.mem_univ _⟩
      rcases Finset.mem_union.mp hmem with h0 | h1
      · rcases hcases with ⟨hc0, _, _, _⟩ | ⟨hc0, _, _, _⟩
        · rw [hc0 β h0]
        · rw [hc0 β h0]; omega
      · rcases hcases with ⟨_, hc1, _, _⟩ | ⟨_, hc1, _, _⟩
        · rw [hc1 β h1]; omega
        · rw [hc1 β h1]
    · rcases hcases with ⟨hc0, _, _, _⟩ | ⟨_, hc1, _, _⟩
      · obtain ⟨β, hβ⟩ := Finset.card_pos.mp (by omega : 0 < (cycloClass α 2 0).card)
        have hβ0 : β ≠ 0 := fun h0 => cycloClass_zero_not_mem α 2 0 (h0 ▸ hβ)
        refine ⟨irredCyclicMap K L α N β, LinearMap.mem_range_self _ β, ?_, hc0 β hβ⟩
        intro h0; exact hβ0 (hinj (by simpa using h0))
      · obtain ⟨β, hβ⟩ := Finset.card_pos.mp (by omega : 0 < (cycloClass α 2 1).card)
        have hβ0 : β ≠ 0 := fun h0 => cycloClass_zero_not_mem α 2 1 (h0 ▸ hβ)
        refine ⟨irredCyclicMap K L α N β, LinearMap.mem_range_self _ β, ?_, hc1 β hβ⟩
        intro h0; exact hβ0 (hinj (by simpa using h0))
  have henum : weightEnum (irredCyclicCode K L α N) =
      1 + Polynomial.C ((r - 1) / 2) * Polynomial.X ^ w₁ +
          Polynomial.C ((r - 1) / 2) * Polynomial.X ^ w₂ := by
    rw [weightEnum_of_injective K L α N hinj,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : L))]
    have h0 : hammingWt (irredCyclicMap K L α N 0) = 0 := by simp [hammingWt]
    rw [h0, pow_zero, h01, Finset.sum_union hdisj]
    rcases hcases with ⟨hc0, hc1, _, _⟩ | ⟨hc0, hc1, _, _⟩
    · have hs0 : ∑ β ∈ cycloClass α 2 0, (Polynomial.X : Polynomial ℕ) ^ hammingWt (irredCyclicMap K L α N β) =
          Polynomial.C ((r - 1) / 2) * Polynomial.X ^ w₁ := by
        rw [Finset.sum_congr rfl (fun β hβ => by rw [hc0 β hβ]), Finset.sum_const, hcard0,
          nsmul_eq_mul, poly_natCast_eq_C]
      have hs1 : ∑ β ∈ cycloClass α 2 1, (Polynomial.X : Polynomial ℕ) ^ hammingWt (irredCyclicMap K L α N β) =
          Polynomial.C ((r - 1) / 2) * Polynomial.X ^ w₂ := by
        rw [Finset.sum_congr rfl (fun β hβ => by rw [hc1 β hβ]), Finset.sum_const, hcard1,
          nsmul_eq_mul, poly_natCast_eq_C]
      rw [hs0, hs1, add_assoc]
    · have hs0 : ∑ β ∈ cycloClass α 2 0, (Polynomial.X : Polynomial ℕ) ^ hammingWt (irredCyclicMap K L α N β) =
          Polynomial.C ((r - 1) / 2) * Polynomial.X ^ w₂ := by
        rw [Finset.sum_congr rfl (fun β hβ => by rw [hc0 β hβ]), Finset.sum_const, hcard0,
          nsmul_eq_mul, poly_natCast_eq_C]
      have hs1 : ∑ β ∈ cycloClass α 2 1, (Polynomial.X : Polynomial ℕ) ^ hammingWt (irredCyclicMap K L α N β) =
          Polynomial.C ((r - 1) / 2) * Polynomial.X ^ w₁ := by
        rw [Finset.sum_congr rfl (fun β hβ => by rw [hc1 β hβ]), Finset.sum_const, hcard1,
          nsmul_eq_mul, poly_natCast_eq_C]
      rw [hs0, hs1]
      ring
  refine ⟨hdim, ?_, ?_, ?_⟩
  · simpa only [hnat_sqrt] using hmin
  · simpa only [hnat_sqrt] using hw₁_lt_w₂
  · simpa only [hnat_sqrt] using henum

/-- Example 2: q = 3, m = 4, N = 2 gives length 40, dim 4, weight enumerator 1 + 40 x^24 + 40 x^30,
    2 divides all nonzero weights, and gcd(24, 30) = 6. -/
def claim_25 : Prop :=
  ∀ (K L : Type) [Field K] [Fintype K] [DecidableEq K]
    [Field L] [Fintype L] [DecidableEq L] [Algebra K L]
    (_hcardK : Fintype.card K = 3) (_hcardL : Fintype.card L = 3 ^ 4)
    (α : Lˣ) (_hα : ∀ u : Lˣ, u ∈ Subgroup.zpowers α),
    (Fintype.card L - 1) / 2 = 40 ∧
    Module.finrank K (irredCyclicCode K L α 2) = 4 ∧
    weightEnum (irredCyclicCode K L α 2) =
      1 + Polynomial.C 40 * Polynomial.X ^ 24 + Polynomial.C 40 * Polynomial.X ^ 30 ∧
    (∀ c ∈ irredCyclicCode K L α 2, 2 ∣ hammingWt c) ∧
    Nat.gcd 24 30 = 6

theorem prove_claim_25 : claim_25 := by
  intro K L _ _ _ _ _ _ _ hcardK hcardL α hα
  have h18 := prove_claim_18 3 1 4 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) K L (by simpa using hcardK) (by simpa using hcardL) α hα
  have h15 := prove_claim_15 3 1 4 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) K L (by simpa using hcardK) (by simpa using hcardL) α hα
  dsimp only at h18 h15
  have hsqrt81 : Nat.sqrt ((3 ^ 1) ^ 4) = 9 := by
    rw [show (3 ^ 1) ^ 4 = 9 * 9 by norm_num, Nat.sqrt_eq]
  have hlen : (Fintype.card L - 1) / 2 = 40 := by rw [hcardL]; norm_num
  refine ⟨hlen, h18.1, ?_, ?_, by decide⟩
  · have hwe := h18.2.2.2
    rw [hsqrt81] at hwe
    norm_num at hwe
    exact hwe
  · intro c hc
    have hd := h15 c hc
    have hg : Nat.gcd (((3 ^ 1) ^ 4 - 1) / (3 ^ 1 - 1)) 2 = 2 := by decide
    rw [hg] at hd
    norm_num at hd
    exact hd

/-- Example 5: q = 3, m = 4, N = 2 gives [40, 4, 24] code over GF(3) with 1 + 40 x^24 + 40 x^30. -/
def claim_26 : Prop :=
  ∀ (K L : Type) [Field K] [Fintype K] [DecidableEq K]
    [Field L] [Fintype L] [DecidableEq L] [Algebra K L]
    (_hcardK : Fintype.card K = 3) (_hcardL : Fintype.card L = 3 ^ 4)
    (α : Lˣ) (_hα : ∀ u : Lˣ, u ∈ Subgroup.zpowers α),
    (Fintype.card L - 1) / 2 = 40 ∧
    Module.finrank K (irredCyclicCode K L α 2) = 4 ∧
    isMinDist (irredCyclicCode K L α 2) 24 ∧
    weightEnum (irredCyclicCode K L α 2) =
      1 + Polynomial.C 40 * Polynomial.X ^ 24 + Polynomial.C 40 * Polynomial.X ^ 30

theorem prove_claim_26 : claim_26 := by
  intro K L _ _ _ _ _ _ _ hcardK hcardL α hα
  have h18 := prove_claim_18 3 1 4 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) K L (by simpa using hcardK) (by simpa using hcardL) α hα
  dsimp only at h18
  have hsqrt81 : Nat.sqrt ((3 ^ 1) ^ 4) = 9 := by
    rw [show (3 ^ 1) ^ 4 = 9 * 9 by norm_num, Nat.sqrt_eq]
  have hlen : (Fintype.card L - 1) / 2 = 40 := by rw [hcardL]; norm_num
  refine ⟨hlen, h18.1, ?_, ?_⟩
  · have hm := h18.2.1
    rw [hsqrt81] at hm
    norm_num at hm
    exact hm
  · have hwe := h18.2.2.2
    rw [hsqrt81] at hwe
    norm_num at hwe
    exact hwe

/-! ======================================================================= -/
/-! REFUTED CLAIMS (12 claims: 1, 4, 7, 14, 20, 21, 22, 24, 27, 28, 29, 30) -/
/-! ======================================================================= -/

private lemma galoisField_card_eq (p n : ℕ) [Fact p.Prime] [Fintype (GaloisField p n)]
    (hn : n ≠ 0) :
    Fintype.card (GaloisField p n) = p ^ n := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card p n hn]

/-- Lemma 1 (lem-quadratic) as printed: RHS uses G(η) = G(η, χ₁) instead of G(η, χ). -/
def claim_1 : Prop :=
  ∀ (p s : ℕ) (_hp : p.Prime) (_hs : 0 < s)
    (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (_hcardK : Fintype.card K = p ^ s) (_hq_odd : Odd (p ^ s))
    (χ : AddChar K ℂ) (_hχ : χ ≠ 1)
    (a₂ a₁ a₀ : K) (_ha₂ : a₂ ≠ 0),
    ∑ c : K, χ (a₂ * c ^ 2 + a₁ * c + a₀) =
      χ (a₀ - a₁ ^ 2 * (4 * a₂)⁻¹) * quadCharC K a₂ * gaussSum (quadCharC K) (canonAddChar K)

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  set χ : AddChar (ZMod 3) ℂ := (canonAddChar (ZMod 3)).mulShift (2 : ZMod 3)
  have h2ne : (2 : ZMod 3) ≠ 0 := by
    intro h0
    have hv := congrArg ZMod.val h0
    have hv2 : (2 : ZMod 3).val = 2 := by rw [ZMod.val_ofNat]
    rw [hv2, ZMod.val_zero] at hv
    omega
  have hχ : χ ≠ 1 := canonAddChar_isPrimitive (ZMod 3) h2ne
  have hspec := h 3 1 (by norm_num) (by norm_num) (ZMod 3)
    (by simp [ZMod.card]) ⟨1, by norm_num⟩ χ hχ 1 0 0 one_ne_zero
  simp only [one_mul, zero_mul, add_zero, zero_pow two_ne_zero, sub_zero,
    AddChar.map_zero_eq_one, MulChar.map_one, mul_one] at hspec
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hcanon : ∀ x : ZMod 3, canonAddChar (ZMod 3) x = ζ ^ x.val := by
    intro x
    have hring : ringChar (ZMod 3) = 3 := ZMod.ringChar_zmod_n 3
    have h1 := canonAddChar_eq_of_ringChar (ZMod 3) hring x
    rw [h1]
    have halg : ZMod.algebra (ZMod 3) 3 = Algebra.id (ZMod 3) := Subsingleton.elim _ _
    have htr : @Algebra.trace (ZMod 3) (ZMod 3) _ _ (ZMod.algebra (ZMod 3) 3) x = x := by
      rw [halg]
      exact Algebra.trace_self_apply (R := ZMod 3) x
    rw [htr]
    simp [ζ]
  have hsum3 : ∀ f : ZMod 3 → ℂ, ∑ c : ZMod 3, f c = f 0 + f 1 + f 2 := fun f =>
    Fin.sum_univ_three f
  have hLHS : ∑ c : ZMod 3, χ (c ^ 2) = 1 + 2 * ζ ^ 2 := by
    rw [hsum3]
    simp only [χ, AddChar.mulShift_apply, hcanon]
    have h0 : (2 * (0 : ZMod 3) ^ 2).val = 0 := rfl
    have h1 : (2 * (1 : ZMod 3) ^ 2).val = 2 := rfl
    have h2 : (2 * (2 : ZMod 3) ^ 2).val = 2 := by
      rw [sq, ZMod.val_mul, ZMod.val_mul, show (2 : ZMod 3).val = 2 from rfl]
    rw [h0, h1, h2]
    ring
  have hRHS : gaussSum (quadCharC (ZMod 3)) (canonAddChar (ZMod 3)) = ζ - ζ ^ 2 := by
    unfold gaussSum
    rw [hsum3]
    simp only [hcanon]
    have hq0 : quadCharC (ZMod 3) 0 = 0 := MulChar.map_zero _
    have hq1 : quadCharC (ZMod 3) 1 = 1 := MulChar.map_one _
    have hq2 : quadCharC (ZMod 3) 2 = -1 := by
      have hnot : ¬ IsSquare (2 : ZMod 3) := by
        rintro ⟨y, hy⟩
        have hy' : y.val * y.val % 3 = 2 := by
          have hv := congrArg ZMod.val hy
          rw [ZMod.val_mul, show (2 : ZMod 3).val = 2 from rfl] at hv
          exact hv.symm
        have hlt : y.val < 3 := y.val_lt
        have hcases : y.val = 0 ∨ y.val = 1 ∨ y.val = 2 := by omega
        rcases hcases with h0 | h0 | h0 <;> simp [h0] at hy'
      have h1 := quadraticChar_neg_one_iff_not_isSquare.mpr hnot
      simp [quadCharC, h1]
    have hv1 : (1 : ZMod 3).val = 1 := rfl
    have hv2 : (2 : ZMod 3).val = 2 := rfl
    rw [hq0, hq1, hq2, hv1, hv2]
    ring
  rw [hLHS, hRHS] at hspec
  -- Compare imaginary parts: Im(ζ) = sin(2π/3) > 0, Im(ζ^2) = sin(4π/3) = -sin(2π/3) < 0
  have him_eq := congrArg Complex.im hspec
  have hζ_im : ζ.im = Real.sin (2 * Real.pi / 3) := by
    have hrew : 2 * Real.pi * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    simp only [ζ, hrew, Complex.exp_ofReal_mul_I_im]
  have hζ2_im : (ζ ^ 2).im = Real.sin (4 * Real.pi / 3) := by
    have hrew : ζ ^ 2 = Complex.exp (((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
      simp only [ζ, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hrew, Complex.exp_ofReal_mul_I_im]
  have hsin_pos : 0 < Real.sin (2 * Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsin_neg : Real.sin (4 * Real.pi / 3) = -Real.sin (2 * Real.pi / 3) := by
    have : 4 * Real.pi / 3 = 2 * Real.pi - 2 * Real.pi / 3 := by ring
    rw [this, Real.sin_two_pi_sub]
  simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.sub_im, hζ_im, hζ2_im, hsin_neg] at him_eq
  linarith

/-- Lemma 4 (lemma-index2) as printed: exponent λ - t instead of l^(λ - t) fails at t = λ. -/
def claim_4 : Prop :=
  ∀ (p l lam s : ℕ) (_hp : p.Prime) (_hl : l.Prime) (_hl_ne3 : l ≠ 3)
    (_hl_mod4 : l % 4 = 3) (_hlam : 0 < lam) (_hs : 0 < s),
    let N₁ := l ^ lam
    let f := orderOf (p : ZMod N₁)
    f = Nat.totient N₁ / 2 →
    ∀ (L : Type) [Field L] [Fintype L] [DecidableEq L]
      (_hcardL : Fintype.card L = p ^ (f * s))
      (ψ : MulChar L ℂ) (_hψ : orderOf ψ = N₁)
      (Kq : Type) [Field Kq] [NumberField Kq]
      (sq : Kq) (_hsq : sq ^ 2 = -(l : Kq)) (_hdeg : Module.finrank ℚ Kq = 2),
      let h := NumberField.classNumber Kq
      ∃ (a b : ℤ),
        a ^ 2 + (l : ℤ) * b ^ 2 = 4 * (p : ℤ) ^ h ∧
        a ≡ -2 * (p : ℤ) ^ ((l - 1 + 2 * h) / 4) [ZMOD (l : ℤ)] ∧
        ∀ t : ℕ, 1 ≤ t → t ≤ lam →
          gaussSum (ψ ^ (lam - t)) (canonAddChar L) =
            ((-1 : ℂ) ^ (s - 1)) *
              (((p : ℝ) ^ (((s : ℝ) * ((f : ℝ) - (h : ℝ) * (l : ℝ) ^ (lam - t))) / 2) : ℝ) : ℂ) *
              ((((a : ℂ) + (b : ℂ) * (Real.sqrt (l : ℝ) : ℂ) * Complex.I) / 2) ^ (s * l ^ (lam - t)))

theorem refute_claim_4 : ¬ claim_4 := by
  intro h
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Polynomial X^2 + 7 is irreducible over ℚ
  set poly : Polynomial ℚ := Polynomial.X ^ 2 + Polynomial.C (7 : ℚ)
  have hdeg_poly : poly.natDegree = 2 := by
    simp only [poly]
    compute_degree!
  have hmonic : poly.Monic := by
    simp only [poly]
    monicity!
  have hirr : Irreducible poly := by
    have hnot_root : ∀ x : ℚ, ¬ Polynomial.IsRoot poly x := by
      intro x hx
      simp only [Polynomial.IsRoot, poly, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C] at hx
      nlinarith
    exact Polynomial.irreducible_of_degree_le_three_of_not_isRoot
      (by rw [hdeg_poly]; decide) hnot_root
  haveI : Fact (Irreducible poly) := ⟨hirr⟩
  let Kq := AdjoinRoot poly
  let hpb : PowerBasis ℚ Kq := AdjoinRoot.powerBasis hmonic.ne_zero
  have hdeg_Kq : Module.finrank ℚ Kq = 2 := by
    rw [hpb.finrank, AdjoinRoot.powerBasis_dim, hdeg_poly]
  haveI : FiniteDimensional ℚ Kq := hpb.finite
  haveI : NumberField Kq := {}
  have hroot : (AdjoinRoot.root poly) ^ 2 = -(7 : Kq) := by
    have hr := AdjoinRoot.eval₂_root poly
    simp only [poly, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C] at hr
    have h7 : AdjoinRoot.of poly (7 : ℚ) = (7 : Kq) := map_ofNat (AdjoinRoot.of poly) 7
    rw [h7] at hr
    exact eq_neg_of_add_eq_zero_left hr
  -- Set up L = GaloisField 2 3 and multiplicative character ψ of order 7
  let L := GaloisField 2 3
  letI : Fintype L := Fintype.ofFinite L
  have hcardL : Fintype.card L = 2 ^ 3 := galoisField_card_eq 2 3 (by norm_num)
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := Lˣ)
  obtain ⟨ψ, _, hψ_ord⟩ := exists_mulChar_of_order hα (by norm_num : 0 < 7)
    (by rw [hcardL]; norm_num : 7 ∣ Fintype.card L - 1)
  have hord2 : orderOf ((2 : ℕ) : ZMod (7 ^ 1)) = 3 := by
    have hpow3 : ((2 : ℕ) : ZMod (7 ^ 1)) ^ 3 = 1 := by decide
    have hd : orderOf ((2 : ℕ) : ZMod (7 ^ 1)) ∣ 3 := orderOf_dvd_of_pow_eq_one hpow3
    have hne1 : orderOf ((2 : ℕ) : ZMod (7 ^ 1)) ≠ 1 := by
      intro h1
      have : ((2 : ℕ) : ZMod (7 ^ 1)) = 1 := orderOf_eq_one_iff.mp h1
      revert this; decide
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hd with h1 | h3
    · exact absurd h1 hne1
    · exact h3
  have htot : Nat.totient (7 ^ 1) / 2 = 3 := by
    have : Nat.totient 7 = 6 := Nat.totient_prime (by norm_num)
    simp [this]
  have hspec := h 2 7 1 1 Nat.prime_two (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [hord2, htot]) L
    (by rw [hcardL, hord2, mul_one]) ψ (by simpa using hψ_ord)
    Kq (AdjoinRoot.root poly) (by simpa using hroot) hdeg_Kq
  rcases hspec with ⟨a, b, hab, _, hG⟩
  have hG1 := hG 1 le_rfl le_rfl
  set hh := NumberField.classNumber Kq
  have hG1_clean : (-1 : ℂ) =
      (((2 : ℝ) ^ (((3 : ℝ) - (hh : ℝ)) / 2) : ℝ) : ℂ) *
        (((a : ℂ) + (b : ℂ) * (Real.sqrt 7 : ℂ) * Complex.I) / 2) := by
    rw [Nat.sub_self, pow_zero, gaussSum_one_left (canonAddChar_ne_one L)] at hG1
    rw [hord2] at hG1
    simpa only [pow_zero, pow_one, mul_one, one_mul, Nat.cast_one, Nat.cast_ofNat] using hG1
  have hnorm_eq := congrArg (fun z : ℂ => ‖z‖ ^ 2) hG1_clean
  have hlhs_norm : ‖(-1 : ℂ)‖ ^ 2 = 1 := by simp
  have hab_real : ((a : ℝ) ^ 2 + 7 * (b : ℝ) ^ 2) = 4 * (2 : ℝ) ^ hh := by
    exact_mod_cast hab
  have hfactor_norm :
      ‖((a : ℂ) + (b : ℂ) * (Real.sqrt 7 : ℂ) * Complex.I) / 2‖ ^ 2 = (2 : ℝ) ^ hh := by
    rw [norm_div, div_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hre : ((a : ℂ) + (b : ℂ) * (Real.sqrt 7 : ℂ) * Complex.I).re = (a : ℝ) := by simp
    have him : ((a : ℂ) + (b : ℂ) * (Real.sqrt 7 : ℂ) * Complex.I).im = (b : ℝ) * Real.sqrt 7 := by simp
    have hsq : ‖(a : ℂ) + (b : ℂ) * (Real.sqrt 7 : ℂ) * Complex.I‖ ^ 2 =
        (a : ℝ) ^ 2 + 7 * (b : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
      have h7 : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt (by norm_num)
      nlinarith
    rw [hsq, hab_real]
    ring
  have hrpow_norm :
      ‖(((2 : ℝ) ^ (((3 : ℝ) - (hh : ℝ)) / 2) : ℝ) : ℂ)‖ ^ 2 = (2 : ℝ) ^ ((3 : ℝ) - (hh : ℝ)) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by norm_num) _),
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  have hrhs_norm :
      ‖(((2 : ℝ) ^ (((3 : ℝ) - (hh : ℝ)) / 2) : ℝ) : ℂ) *
        (((a : ℂ) + (b : ℂ) * (Real.sqrt 7 : ℂ) * Complex.I) / 2)‖ ^ 2 = 8 := by
    rw [norm_mul, mul_pow, hrpow_norm, hfactor_norm, ← Real.rpow_natCast (2 : ℝ) hh,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hexp : ((3 : ℝ) - (hh : ℝ)) + (hh : ℝ) = (3 : ℝ) := by ring
    rw [hexp]
    norm_num
  simp only [hlhs_norm, one_mul, Nat.cast_ofNat] at hnorm_eq
  rw [hrhs_norm] at hnorm_eq
  norm_num at hnorm_eq

/-- Lemma 7 (lem-periodpro) as printed: piecewise θ_k fails in characteristic 2. -/
def claim_7 : Prop :=
  ∀ (p s m n N : ℕ) (_hp : p.Prime) (_hs : 0 < s) (_hm : 0 < m)
    (_hn : 1 < n) (_hN : 1 < N)
    (L : Type) [Field L] [Fintype L] [DecidableEq L]
    (_hcardL : Fintype.card L = (p ^ s) ^ m)
    (_hr : (p ^ s) ^ m - 1 = n * N)
    (α : Lˣ) (_hα : ∀ u : Lˣ, u ∈ Subgroup.zpowers α),
    (∑ i ∈ Finset.range N, gaussPeriod α N i = -1) ∧
    (∀ k < N,
      let θ : ℂ := if (Even n ∧ k = 0) ∨ (Odd n ∧ 2 * k = N) then 1 else 0
      (∑ i ∈ Finset.range N, gaussPeriod α N i * gaussPeriod α N (i + k) =
        ((p ^ s) ^ m : ℂ) * θ - (n : ℂ)) ∧
      (θ = 1 ↔ (-1 : L) ∈ cycloClass α N k))

theorem refute_claim_7 : ¬ claim_7 := by
  intro h
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let L := GaloisField 2 4
  letI : Fintype L := Fintype.ofFinite L
  have hcardL : Fintype.card L = (2 ^ 1) ^ 4 := by
    simpa using galoisField_card_eq 2 4 (by norm_num)
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := Lˣ)
  have hspec := (h 2 1 4 5 3 Nat.prime_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    L hcardL (by norm_num) α hα).2 0 (by norm_num)
  dsimp only at hspec
  have hneg_cond : ¬ ((Even 5 ∧ (0 : ℕ) = 0) ∨ (Odd 5 ∧ 2 * 0 = 3)) := by decide
  rw [if_neg hneg_cond] at hspec
  -- In characteristic 2, -1 = 1 ∈ cycloClass α 3 0
  have hneg1 : (-1 : L) = 1 := by
    have h2 : (2 : L) = 0 := by
      have h2z : ((2 : ℕ) : ZMod 2) = 0 := CharP.cast_eq_zero (ZMod 2) 2
      have h2L := congrArg (algebraMap (ZMod 2) L) h2z
      rw [map_natCast, map_zero, Nat.cast_ofNat] at h2L
      exact h2L
    linear_combination -h2
  have hmem : (-1 : L) ∈ cycloClass α 3 0 := by
    rw [hneg1]
    have : ((1 : Lˣ) : L) = 1 := rfl
    rw [← this, mem_cycloClass_iff_zpow]
    exact ⟨0, by simp⟩
  have h01 : (0 : ℂ) = 1 := hspec.2.mpr hmem
  exact zero_ne_one h01

/-- Theorem 14 (thm-wdivisibility) as printed: Part (iii) has outer floor ⌊(N₁-1)√r / N₁⌋. -/
def claim_14 : Prop :=
  ∀ (p s m N : ℕ) (_hp : p.Prime) (_hs : 0 < s) (_hm : 0 < m)
    (_hN : 1 < N) (_hNdvd : N ∣ (p ^ s) ^ m - 1)
    (K L : Type) [Field K] [Fintype K] [DecidableEq K]
    [Field L] [Fintype L] [DecidableEq L] [Algebra K L]
    (_hcardK : Fintype.card K = p ^ s) (_hcardL : Fintype.card L = (p ^ s) ^ m)
    (α : Lˣ) (_hα : ∀ u : Lˣ, u ∈ Subgroup.zpowers α),
    let q := p ^ s
    let r := q ^ m
    let N₁ := Nat.gcd ((r - 1) / (q - 1)) N
    ∀ i < N₁,
      (∃ z : ℤ, gaussPeriod α N₁ i = (z : ℂ) ∧ (q : ℤ) ∣ (N₁ : ℤ) * z + 1) ∧
      ‖gaussPeriod α N₁ i + 1 / (N₁ : ℂ)‖ ≤
        (⌊((N₁ - 1 : ℕ) : ℝ) * Real.sqrt (r : ℝ) / (N₁ : ℝ)⌋ : ℝ)

theorem refute_claim_14 : ¬ claim_14 := by
  intro h
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  let L := GaloisField 3 2
  letI : Fintype L := Fintype.ofFinite L
  have hcardK : Fintype.card (ZMod 3) = 3 ^ 1 := by simp [ZMod.card]
  have hcardL : Fintype.card L = (3 ^ 1) ^ 2 := by
    simpa using galoisField_card_eq 3 2 (by norm_num)
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := Lˣ)
  have hspec := h 3 1 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (ZMod 3) L hcardK hcardL α hα
  dsimp only at hspec
  have hN1 : Nat.gcd (((3 ^ 1) ^ 2 - 1) / (3 ^ 1 - 1)) 2 = 2 := by decide
  have h0 := hspec 0 (by rw [hN1]; norm_num)
  have h1 := hspec 1 (by rw [hN1]; norm_num)
  rw [hN1] at h0 h1
  rcases h0.1 with ⟨z₀, hz₀, _⟩
  rcases h1.1 with ⟨z₁, hz₁, _⟩
  have hfl : (⌊(((2 - 1 : ℕ) : ℝ) * Real.sqrt (((3 ^ 1) ^ 2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ))⌋ : ℝ) = 1 := by
    have hsqrt : Real.sqrt (((3 ^ 1) ^ 2 : ℕ) : ℝ) = 3 := by
      have : (((3 ^ 1) ^ 2 : ℕ) : ℝ) = 3 ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    norm_num
  have hb0 : |((z₀ : ℝ) + 1 / 2)| ≤ 1 := by
    have := h0.2
    rw [hz₀, hfl] at this
    have hcast : ((z₀ : ℂ) + 1 / ((2 : ℕ) : ℂ)) = (((z₀ : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs] at this
    exact this
  have hb1 : |((z₁ : ℝ) + 1 / 2)| ≤ 1 := by
    have := h1.2
    rw [hz₁, hfl] at this
    have hcast : ((z₁ : ℂ) + 1 / ((2 : ℕ) : ℂ)) = (((z₁ : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs] at this
    exact this
  have hrange2 : ∀ f : ℕ → ℂ, ∑ i ∈ Finset.range 2, f i = f 0 + f 1 := fun f => by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one]
  have hsum := gaussPeriod_sum hα two_pos (by rw [hcardL]; norm_num)
  rw [hrange2, hz₀, hz₁] at hsum
  have hsum_r : (z₀ : ℝ) + (z₁ : ℝ) = -1 := by
    have h1 : (((z₀ + z₁ : ℤ) : ℂ)) = ((-1 : ℤ) : ℂ) := by simpa using hsum
    have h2 : z₀ + z₁ = -1 := Int.cast_injective h1
    exact_mod_cast h2
  have hneg1_mem : (-1 : L) ∈ cycloClass α 2 0 := by
    have hord : orderOf α = 8 := by rw [orderOf_gen hα, hcardL]; norm_num
    have h4 : α ^ 4 = -1 := by
      have hsq : (α ^ 4) ^ 2 = 1 := by
        rw [← pow_mul, show (4 : ℕ) * 2 = 8 by norm_num, ← hord, pow_orderOf_eq_one]
      have hne1 : α ^ 4 ≠ 1 := by
        intro h1
        have hd : 8 ∣ 4 := hord ▸ orderOf_dvd_of_pow_eq_one h1
        omega
      have hval : ((α ^ 4 : Lˣ) : L) ^ 2 = 1 := by
        have := congrArg Units.val hsq
        simpa [sq, Units.val_mul] using this
      have hval_ne1 : ((α ^ 4 : Lˣ) : L) ≠ 1 := fun h => hne1 (Units.ext h)
      exact Units.ext ((sq_eq_one_iff.mp hval).resolve_left hval_ne1)
    have hval : ((-1 : Lˣ) : L) = -1 := rfl
    rw [← hval, mem_cycloClass_iff_zpow]
    exact ⟨2, by rw [← h4]; simp [zpow_ofNat]⟩
  have hortho := gaussPeriod_ortho hα two_pos (by rw [hcardL]; norm_num) 0
  rw [hrange2, add_zero, add_zero, hz₀, hz₁, if_pos hneg1_mem, hcardL] at hortho
  have hsq_r : (z₀ : ℝ) ^ 2 + (z₁ : ℝ) ^ 2 = 5 := by
    have h1 : (((z₀ * z₀ + z₁ * z₁ : ℤ) : ℂ)) = ((5 : ℤ) : ℂ) := by
      rw [show (5 : ℤ) = 9 - 4 by norm_num]
      push_cast at hortho ⊢
      norm_num at hortho ⊢
      exact hortho
    have h2 : z₀ * z₀ + z₁ * z₁ = 5 := Int.cast_injective h1
    have h3 : (z₀ : ℝ) * (z₀ : ℝ) + (z₁ : ℝ) * (z₁ : ℝ) = 5 := by exact_mod_cast h2
    linarith [sq (z₀ : ℝ), sq (z₁ : ℝ)]
  have hle0 : ((z₀ : ℝ) + 1 / 2) ^ 2 ≤ 1 := by
    have hsq1 : ((z₀ : ℝ) + 1 / 2) ^ 2 ≤ (1 : ℝ) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_one]; exact hb0)
    linarith
  have hle1 : ((z₁ : ℝ) + 1 / 2) ^ 2 ≤ 1 := by
    have hsq1 : ((z₁ : ℝ) + 1 / 2) ^ 2 ≤ (1 : ℝ) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_one]; exact hb1)
    linarith
  nlinarith

/-- Theorem 20 (thm-e137) as printed: omits r > 4, failing at q = 2, m = 2, N = 3 (n = 1, dim ≤ 1 < 2). -/
def claim_20 : Prop :=
  ∀ (p s m N : ℕ) (_hp : p.Prime) (_hs : 0 < s) (_hm : 0 < m)
    (_hN : 1 < N) (_hNdvd : N ∣ (p ^ s) ^ m - 1)
    (_hgcd : Nat.gcd (((p ^ s) ^ m - 1) / (p ^ s - 1)) N = 3)
    (_hpmod : p % 3 = 2)
    (K L : Type) [Field K] [Fintype K] [DecidableEq K]
    [Field L] [Fintype L] [DecidableEq L] [Algebra K L]
    (_hcardK : Fintype.card K = p ^ s) (_hcardL : Fintype.card L = (p ^ s) ^ m)
    (α : Lˣ) (_hα : ∀ u : Lˣ, u ∈ Subgroup.zpowers α),
    let q := p ^ s
    let r := q ^ m
    let sqr := Nat.sqrt r
    ((s * m) % 4 = 0 →
      let w₁ := (q - 1) * (r - sqr) / (N * q)
      let w₂ := (q - 1) * (r + 2 * sqr) / (N * q)
      Module.finrank K (irredCyclicCode K L α N) = m ∧
      isMinDist (irredCyclicCode K L α N) w₁ ∧
      weightEnum (irredCyclicCode K L α N) =
        1 + Polynomial.C (2 * (r - 1) / 3) * Polynomial.X ^ w₁ +
            Polynomial.C ((r - 1) / 3) * Polynomial.X ^ w₂) ∧
    ((s * m) % 4 = 2 →
      let w₁ := (q - 1) * (r - 2 * sqr) / (N * q)
      let w₂ := (q - 1) * (r + sqr) / (N * q)
      Module.finrank K (irredCyclicCode K L α N) = m ∧
      isMinDist (irredCyclicCode K L α N) w₁ ∧
      weightEnum (irredCyclicCode K L α N) =
        1 + Polynomial.C ((r - 1) / 3) * Polynomial.X ^ w₁ +
            Polynomial.C (2 * (r - 1) / 3) * Polynomial.X ^ w₂)

theorem refute_claim_20 : ¬ claim_20 := by
  intro h
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let L := GaloisField 2 2
  letI : Fintype L := Fintype.ofFinite L
  have hcardK : Fintype.card (ZMod 2) = 2 ^ 1 := by simp [ZMod.card]
  have hcardL : Fintype.card L = (2 ^ 1) ^ 2 := by
    simpa using galoisField_card_eq 2 2 (by norm_num)
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := Lˣ)
  have hspec := (h 2 1 2 3 Nat.prime_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by norm_num) (ZMod 2) L hcardK hcardL α hα).2 (by norm_num)
  have hdim : Module.finrank (ZMod 2) (irredCyclicCode (ZMod 2) L α 3) = 2 := hspec.1
  have hle : Module.finrank (ZMod 2) (irredCyclicCode (ZMod 2) L α 3) ≤
      (Fintype.card L - 1) / 3 := by
    simpa [Module.finrank_pi] using Submodule.finrank_le (irredCyclicCode (ZMod 2) L α 3)
  rw [hdim, hcardL] at hle
  norm_num at hle

/-- Theorem 21 (thm-ccc4) as printed: p ≡ 3 (mod 4) branch fails when sm ≡ 2 (mod 4). -/
def claim_21 : Prop :=
  ∀ (p s m N : ℕ) (_hp : p.Prime) (_hs : 0 < s) (_hm : 0 < m)
    (_hN : 1 < N) (_hNdvd : N ∣ (p ^ s) ^ m - 1)
    (_hgcd : Nat.gcd (((p ^ s) ^ m - 1) / (p ^ s - 1)) N = 4)
    (K L : Type) [Field K] [Fintype K] [DecidableEq K]
    [Field L] [Fintype L] [DecidableEq L] [Algebra K L]
    (_hcardK : Fintype.card K = p ^ s) (_hcardL : Fintype.card L = (p ^ s) ^ m)
    (α : Lˣ) (_hα : ∀ u : Lˣ, u ∈ Subgroup.zpowers α),
    let q := p ^ s
    let r := q ^ m
    let sqr := Nat.sqrt r
    (p % 4 = 1 →
      ∃ (u₁ v₁ : ℤ) (w₁ w₂ w₃ w₄ : ℕ),
        (q ^ (m / 2) : ℤ) = u₁ ^ 2 + 4 * v₁ ^ 2 ∧
        u₁ ≡ 1 [ZMOD 4] ∧ Int.gcd u₁ p = 1 ∧
        (w₁ : ℤ) * (N * q : ℤ) = ((q - 1 : ℕ) : ℤ) * ((r : ℤ) + (sqr : ℤ) + 2 * u₁ * (q ^ (m / 4) : ℤ)) ∧
        (w₂ : ℤ) * (N * q : ℤ) = ((q - 1 : ℕ) : ℤ) * ((r : ℤ) + (sqr : ℤ) - 2 * u₁ * (q ^ (m / 4) : ℤ)) ∧
        (w₃ : ℤ) * (N * q : ℤ) = ((q - 1 : ℕ) : ℤ) * ((r : ℤ) - (sqr : ℤ) + 4 * v₁ * (q ^ (m / 4) : ℤ)) ∧
        (w₄ : ℤ) * (N * q : ℤ) = ((q - 1 : ℕ) : ℤ) * ((r : ℤ) - (sqr : ℤ) - 4 * v₁ * (q ^ (m / 4) : ℤ)) ∧
        Module.finrank K (irredCyclicCode K L α N) = m ∧
        weightEnum (irredCyclicCode K L α N) =
          1 + Polynomial.C ((r - 1) / 4) * Polynomial.X ^ w₁ +
              Polynomial.C ((r - 1) / 4) * Polynomial.X ^ w₂ +
              Polynomial.C ((r - 1) / 4) * Polynomial.X ^ w₃ +
              Polynomial.C ((r - 1) / 4) * Polynomial.X ^ w₄) ∧
    (p % 4 = 3 →
      let w₁ := (q - 1) * (r - sqr) / (N * q)
      let w₂ := (q - 1) * (r + 3 * sqr) / (N * q)
      Module.finrank K (irredCyclicCode K L α N) = m ∧
      weightEnum (irredCyclicCode K L α N) =
        1 + Polynomial.C (3 * (r - 1) / 4) * Polynomial.X ^ w₁ +
            Polynomial.C ((r - 1) / 4) * Polynomial.X ^ w₂)

theorem refute_claim_21 : ¬ claim_21 := by
  intro h
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  let L := GaloisField 7 2
  letI : Fintype L := Fintype.ofFinite L
  have hcardK : Fintype.card (ZMod 7) = 7 ^ 1 := by simp [ZMod.card]
  have hcardL : Fintype.card L = (7 ^ 1) ^ 2 := by
    simpa using galoisField_card_eq 7 2 (by norm_num)
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := Lˣ)
  have hspec := (h 7 1 2 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (ZMod 7) L hcardK hcardL α hα).2 (by norm_num)
  have hwe := hspec.2
  have hsqrt49 : Nat.sqrt ((7 ^ 1) ^ 2) = 7 := by
    rw [show (7 ^ 1) ^ 2 = 7 * 7 by norm_num, Nat.sqrt_eq]
  rw [hsqrt49] at hwe
  norm_num at hwe
  have hcoeff0 : (weightEnum (irredCyclicCode (ZMod 7) L α 12)).coeff 5 = 0 :=
    weightEnum_coeff_eq_zero_of_lt _ (by rw [hcardL]; norm_num)
  rw [hwe] at hcoeff0
  simp [Polynomial.coeff_X_pow] at hcoeff0

/-- Theorem 23 (thm-nwt0) as printed: Case 2 (j > l - d) omits the (q - 1)^w factor. -/
def claim_22 : Prop :=
  ∀ (p s t l d j : ℕ) (_hp : p.Prime) (_hs : 0 < s) (_ht : t.Prime) (_ht_odd : Odd t)
    (_hl : 0 < l) (_hd : d < l) (_hj1 : 1 ≤ j) (_hjl : j ≤ l)
    (_hord : orderOf ((p ^ s : ℕ) : ZMod (t ^ l)) = t ^ d),
    let q := p ^ s
    let m := t ^ d
    let r := q ^ m
    let N := (r - 1) / (t ^ j)
    ∀ (K L : Type) [Field K] [Fintype K] [DecidableEq K]
      [Field L] [Fintype L] [DecidableEq L] [Algebra K L]
      (_hcardK : Fintype.card K = q) (_hcardL : Fintype.card L = r)
      (α : Lˣ) (_hα : ∀ u : Lˣ, u ∈ Subgroup.zpowers α),
      (j ≤ l - d →
        Module.finrank K (irredCyclicCode K L α N) = 1 ∧
        isMinDist (irredCyclicCode K L α N) (t ^ j) ∧
        weightEnum (irredCyclicCode K L α N) =
          1 + Polynomial.C (q - 1) * Polynomial.X ^ (t ^ j)) ∧
      (l - d < j →
        Module.finrank K (irredCyclicCode K L α N) = t ^ (j - (l - d)) ∧
        weightEnum (irredCyclicCode K L α N) =
          ∑ w ∈ Finset.range (t ^ (r - l + d) + 1),
            Polynomial.C (Nat.choose (t ^ (j - (l - d))) w) * Polynomial.X ^ (t ^ (l - d) * w))

theorem refute_claim_22 : ¬ claim_22 := by
  intro h
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  let L := GaloisField 7 3
  letI : Fintype L := Fintype.ofFinite L
  have hcardK : Fintype.card (ZMod 7) = 7 ^ 1 := by simp [ZMod.card]
  have hcardL : Fintype.card L = (7 ^ 1) ^ (3 ^ 1) := by
    simpa using galoisField_card_eq 7 3 (by norm_num)
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := Lˣ)
  have hord : orderOf ((7 ^ 1 : ℕ) : ZMod (3 ^ 2)) = 3 ^ 1 := by
    have hpow3 : ((7 ^ 1 : ℕ) : ZMod (3 ^ 2)) ^ 3 = 1 := by decide
    have hd : orderOf ((7 ^ 1 : ℕ) : ZMod (3 ^ 2)) ∣ 3 := orderOf_dvd_of_pow_eq_one hpow3
    have hne1 : orderOf ((7 ^ 1 : ℕ) : ZMod (3 ^ 2)) ≠ 1 := by
      intro h1
      have : ((7 ^ 1 : ℕ) : ZMod (3 ^ 2)) = 1 := orderOf_eq_one_iff.mp h1
      revert this; decide
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hd with h1 | h3
    · exact absurd h1 hne1
    · simpa using h3
  have hspec := (h 7 1 3 2 1 2 (by norm_num) (by norm_num) (by norm_num) ⟨1, by norm_num⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hord (ZMod 7) L hcardK hcardL α hα).2
    (by norm_num)
  have hdim := hspec.1
  have hwe := hspec.2
  have heval1 := congrArg (Polynomial.eval 1) hwe
  rw [weightEnum_eval_one, hcardK, hdim] at heval1
  rw [← Polynomial.coe_evalRingHom, map_sum] at heval1
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one] at heval1
  -- All terms w ≥ 4 have Nat.choose 3 w = 0
  have hsub : Finset.range 4 ⊆ Finset.range (3 ^ ((7 ^ 1) ^ (3 ^ 1) - 2 + 1) + 1) := by
    intro w hw
    rw [Finset.mem_range] at hw ⊢
    have hle : 4 ≤ 3 ^ ((7 ^ 1) ^ (3 ^ 1) - 2 + 1) := by
      calc 4 ≤ 3 ^ 2 := by norm_num
        _ ≤ 3 ^ ((7 ^ 1) ^ (3 ^ 1) - 2 + 1) := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    omega
  have hsum_eq : ∑ w ∈ Finset.range (3 ^ ((7 ^ 1) ^ (3 ^ 1) - 2 + 1) + 1),
      Nat.choose (3 ^ (2 - (2 - 1))) w = ∑ w ∈ Finset.range 4, Nat.choose 3 w := by
    symm
    refine Finset.sum_subset hsub ?_
    intro w _ hw
    rw [Finset.mem_range] at hw
    have hgt : 3 ^ (2 - (2 - 1)) < w := by norm_num; omega
    exact Nat.choose_eq_zero_of_lt hgt
  rw [hsum_eq] at heval1
  norm_num [Finset.sum_range_succ, Nat.choose] at heval1

/-- Theorem 25 (thm-bounds, Main Theorem) as printed: factor (q - 1) sits outside ceil/floor. -/
def claim_24 : Prop :=
  ∀ (p s m N : ℕ) (_hp : p.Prime) (_hs : 0 < s) (_hm : 0 < m)
    (_hNpos : 0 < N) (_hNdvd : N ∣ (p ^ s) ^ m - 1)
    (K L : Type) [Field K] [Fintype K] [DecidableEq K]
    [Field L] [Fintype L] [DecidableEq L] [Algebra K L]
    (_hcardK : Fintype.card K = p ^ s) (_hcardL : Fintype.card L = (p ^ s) ^ m)
    (α : Lˣ) (_hα : ∀ u : Lˣ, u ∈ Subgroup.zpowers α),
    let q := p ^ s
    let r := q ^ m
    let n := (r - 1) / N
    let N₁ := Nat.gcd ((r - 1) / (q - 1)) N
    let m₀ := orderOf (q : ZMod n)
    Module.finrank K (irredCyclicCode K L α N) = m₀ ∧
    (∀ c ∈ irredCyclicCode K L α N, c ≠ 0 →
      (((q - 1 : ℕ) : ℤ) * ⌈((r : ℝ) - (⌊((N₁ - 1 : ℕ) : ℝ) * Real.sqrt (r : ℝ)⌋ : ℝ)) /
          ((q * N : ℕ) : ℝ)⌉ ≤ (hammingWt c : ℤ)) ∧
      ((hammingWt c : ℤ) ≤
        ((q - 1 : ℕ) : ℤ) * ⌊((r : ℝ) + (⌊((N₁ - 1 : ℕ) : ℝ) * Real.sqrt (r : ℝ)⌋ : ℝ)) /
          ((q * N : ℕ) : ℝ)⌋)) ∧
    (N₁ * (N₁ - 1) < r → m₀ = m)

theorem refute_claim_24 : ¬ claim_24 := by
  intro h
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  let L := GaloisField 3 3
  letI : Fintype L := Fintype.ofFinite L
  have hcardK : Fintype.card (ZMod 3) = 3 ^ 1 := by simp [ZMod.card]
  have hcardL : Fintype.card L = (3 ^ 1) ^ 3 := by
    simpa using galoisField_card_eq 3 3 (by norm_num)
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := Lˣ)
  have hspec := h 3 1 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (ZMod 3) L hcardK hcardL α hα
  dsimp only at hspec
  have hN1 : Nat.gcd (((3 ^ 1) ^ 3 - 1) / (3 ^ 1 - 1)) 2 = 1 := by decide
  have hm0 : orderOf ((3 ^ 1 : ℕ) : ZMod (((3 ^ 1) ^ 3 - 1) / 2)) = 3 :=
    hspec.2.2 (by rw [hN1]; norm_num)
  have hdim : Module.finrank (ZMod 3) (irredCyclicCode (ZMod 3) L α 2) = 3 := by
    rw [hspec.1, hm0]
  have hne_bot : irredCyclicCode (ZMod 3) L α 2 ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hb := hspec.2.1 c hc_mem hc_ne
  rw [hN1] at hb
  simp only [Nat.sub_self, Nat.cast_zero, zero_mul, Int.floor_zero, Int.cast_zero,
    sub_zero, add_zero] at hb
  have hceil : ⌈((((3 ^ 1) ^ 3 : ℕ) : ℝ) / (((3 ^ 1) * 2 : ℕ) : ℝ))⌉ = 5 := by
    rw [Int.ceil_eq_iff]; norm_num
  have hfloor : ⌊((((3 ^ 1) ^ 3 : ℕ) : ℝ) / (((3 ^ 1) * 2 : ℕ) : ℝ))⌋ = 4 := by
    rw [Int.floor_eq_iff]; norm_num
  rw [hceil, hfloor] at hb
  norm_num at hb
  omega

/-- Example 8 (Lead #4): q = 7, m = 3, N = 18 claims weight 27 > length 19. -/
def claim_27 : Prop :=
  ∀ (K L : Type) [Field K] [Fintype K] [DecidableEq K]
    [Field L] [Fintype L] [DecidableEq L] [Algebra K L]
    (_hcardK : Fintype.card K = 7) (_hcardL : Fintype.card L = 7 ^ 3)
    (α : Lˣ) (_hα : ∀ u : Lˣ, u ∈ Subgroup.zpowers α),
    (Fintype.card L - 1) / 18 = 19 ∧
    Module.finrank K (irredCyclicCode K L α 18) = 3 ∧
    isMinDist (irredCyclicCode K L α 18) 15 ∧
    weightEnum (irredCyclicCode K L α 18) =
      1 + Polynomial.C 114 * Polynomial.X ^ 15 +
          Polynomial.C 114 * Polynomial.X ^ 16 +
          Polynomial.C 114 * Polynomial.X ^ 27

theorem refute_claim_27 : ¬ claim_27 := by
  intro h
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  let L := GaloisField 7 3
  letI : Fintype L := Fintype.ofFinite L
  have hcardK : Fintype.card (ZMod 7) = 7 := by simp [ZMod.card]
  have hcardL : Fintype.card L = 7 ^ 3 := galoisField_card_eq 7 3 (by norm_num)
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := Lˣ)
  have hwe := (h (ZMod 7) L hcardK hcardL α hα).2.2.2
  have h0 : (weightEnum (irredCyclicCode (ZMod 7) L α 18)).coeff 27 = 0 :=
    weightEnum_coeff_eq_zero_of_lt _ (by rw [hcardL]; norm_num)
  rw [hwe] at h0
  simp [Polynomial.coeff_X_pow] at h0

/-- Example 3: q = 9, m = 2, N = 8 gives a [10, 2, 8] code over GF(9) with weight distribution 1 + 40x^8 + 40x^10. -/
def claim_28 : Prop :=
  ∀ (K L : Type) [Field K] [Fintype K] [DecidableEq K]
    [Field L] [Fintype L] [DecidableEq L] [Algebra K L]
    (_hcardK : Fintype.card K = 9) (_hcardL : Fintype.card L = 9 ^ 2)
    (α : Lˣ) (_hα : ∀ u : Lˣ, u ∈ Subgroup.zpowers α),
    (Fintype.card L - 1) / 8 = 10 ∧
    Module.finrank K (irredCyclicCode K L α 8) = 2 ∧
    isMinDist (irredCyclicCode K L α 8) 8 ∧
    weightEnum (irredCyclicCode K L α 8) =
      1 + Polynomial.C 40 * Polynomial.X ^ 8 + Polynomial.C 40 * Polynomial.X ^ 10

theorem prove_claim_28 : claim_28 := by
  intro K L _ _ _ _ _ _ _ hcardK hcardL α hα
  have h18 := prove_claim_18 3 2 2 8 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) K L
    (by rw [hcardK]; norm_num) (by rw [hcardL]; norm_num) α hα
  dsimp only at h18
  have hsqrt81 : Nat.sqrt ((3 ^ 2) ^ 2) = 9 := by
    rw [show (3 ^ 2) ^ 2 = 9 * 9 by norm_num, Nat.sqrt_eq]
  have hlen : (Fintype.card L - 1) / 8 = 10 := by rw [hcardL]; norm_num
  refine ⟨hlen, h18.1, ?_, ?_⟩
  · have hm := h18.2.1
    rw [hsqrt81] at hm
    norm_num at hm
    exact hm
  · have hwe := h18.2.2.2
    rw [hsqrt81] at hwe
    norm_num at hwe
    exact hwe

/-- Example 15 (Lead #1): q = 2, m = 42, N = 49 omits the coset size factor n on nonzero coefficients. -/
def claim_29 : Prop :=
  ∀ (K L : Type) [Field K] [Fintype K] [DecidableEq K]
    [Field L] [Fintype L] [DecidableEq L] [Algebra K L]
    (_hcardK : Fintype.card K = 2) (_hcardL : Fintype.card L = 2 ^ 42)
    (α : Lˣ) (_hα : ∀ u : Lˣ, u ∈ Subgroup.zpowers α),
    (Fintype.card L - 1) / 49 = 89756051247 ∧
    Module.finrank K (irredCyclicCode K L α 49) = 42 ∧
    isMinDist (irredCyclicCode K L α 49) 44877307904 ∧
    weightEnum (irredCyclicCode K L α 49) =
      1 + Polynomial.X ^ 44877307904 +
          Polynomial.C 3 * Polynomial.X ^ 44877832192 +
          Polynomial.C 21 * Polynomial.X ^ 44877979648 +
          Polynomial.C 21 * Polynomial.X ^ 44878086144 +
          Polynomial.C 3 * Polynomial.X ^ 44878356480

theorem refute_claim_29 : ¬ claim_29 := by
  intro h
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let L := GaloisField 2 42
  letI : Fintype L := Fintype.ofFinite L
  have hcardK : Fintype.card (ZMod 2) = 2 := by simp [ZMod.card]
  have hcardL : Fintype.card L = 2 ^ 42 := galoisField_card_eq 2 42 (by norm_num)
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := Lˣ)
  have hspec := h (ZMod 2) L hcardK hcardL α hα
  have hdim := hspec.2.1
  have heval := congrArg (Polynomial.eval 1) hspec.2.2.2
  rw [weightEnum_eval_one, hcardK, hdim] at heval
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, eval_one_X_pow, mul_one] at heval
  norm_num at heval

/-- Example 16 (Lead #1): q = 3, m = 55, N = 121 omits the coset size factor n on nonzero coefficients. -/
def claim_30 : Prop :=
  ∀ (K L : Type) [Field K] [Fintype K] [DecidableEq K]
    [Field L] [Fintype L] [DecidableEq L] [Algebra K L]
    (_hcardK : Fintype.card K = 3) (_hcardL : Fintype.card L = 3 ^ 55)
    (α : Lˣ) (_hα : ∀ u : Lˣ, u ∈ Subgroup.zpowers α),
    (Fintype.card L - 1) / 121 = 1441729016604299000588186 ∧
    Module.finrank K (irredCyclicCode K L α 121) = 55 ∧
    isMinDist (irredCyclicCode K L α 121) 961152677733830625644778 ∧
    weightEnum (irredCyclicCode K L α 121) =
      1 + Polynomial.C 6 * Polynomial.X ^ 961152677733830625644778 +
          Polynomial.C 55 * Polynomial.X ^ 961152677735964537698190 +
          Polynomial.C 55 * Polynomial.X ^ 961152677736445713945528 +
          Polynomial.C 5 * Polynomial.X ^ 961152677738914357301436

theorem refute_claim_30 : ¬ claim_30 := by
  intro h
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  let L := GaloisField 3 55
  letI : Fintype L := Fintype.ofFinite L
  have hcardK : Fintype.card (ZMod 3) = 3 := by simp [ZMod.card]
  have hcardL : Fintype.card L = 3 ^ 55 := galoisField_card_eq 3 55 (by norm_num)
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := Lˣ)
  have hspec := h (ZMod 3) L hcardK hcardL α hα
  have hdim := hspec.2.1
  have heval := congrArg (Polynomial.eval 1) hspec.2.2.2
  rw [weightEnum_eval_one, hcardK, hdim] at heval
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, eval_one_X_pow, mul_one] at heval
  norm_num at heval

/-! ======================================================================= -/
/-! OPEN CLAIMS (10 claims: 2, 3, 8, 9, 10, 11, 12, 13, 19, 23)             -/
/-! ======================================================================= -/

/-- Lemma 2 (lemma1-semi): Semi-primitive Gauss sum of order N. -/
def claim_2 : Prop :=
  ∀ (p N j γ : ℕ) (_hp : p.Prime) (_hN1 : 1 < N) (_hN2 : N ≠ 2)
    (_hj : 0 < j) (_hcong : N ∣ p ^ j + 1)
    (_hmin : ∀ j' : ℕ, 0 < j' → N ∣ p ^ j' + 1 → j ≤ j')
    (_hγ : 0 < γ)
    (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (_hcardK : Fintype.card K = p ^ (2 * j * γ))
    (ψ : MulChar K ℂ) (_hψ : orderOf ψ = N),
    gaussSum ψ (canonAddChar K) =
      if p = 2 then
        ((-1 : ℂ) ^ (γ - 1)) * (Real.sqrt (Fintype.card K : ℝ) : ℂ)
      else
        ((-1 : ℂ) ^ (γ - 1 + γ * ((p ^ j + 1) / N))) * (Real.sqrt (Fintype.card K : ℝ) : ℂ)

/-- Lemma 3 (lemma2-semi): Semi-primitive Gauss sums G(ψ^i) for 1 ≤ i ≤ N - 1. -/
def claim_3 : Prop :=
  ∀ (p N j γ : ℕ) (_hp : p.Prime) (_hN1 : 1 < N) (_hN2 : N ≠ 2)
    (_hj : 0 < j) (_hcong : N ∣ p ^ j + 1)
    (_hmin : ∀ j' : ℕ, 0 < j' → N ∣ p ^ j' + 1 → j ≤ j')
    (_hγ : 0 < γ)
    (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (_hcardK : Fintype.card K = p ^ (2 * j * γ))
    (ψ : MulChar K ℂ) (_hψ : orderOf ψ = N)
    (i : ℕ) (_hi1 : 1 ≤ i) (_hi2 : i ≤ N - 1),
    gaussSum (ψ ^ i) (canonAddChar K) =
      if Even N ∧ Odd p ∧ Odd γ ∧ Odd ((p ^ j + 1) / N) then
        ((-1 : ℂ) ^ i) * (Real.sqrt (Fintype.card K : ℝ) : ℂ)
      else
        ((-1 : ℂ) ^ (γ - 1)) * (Real.sqrt (Fintype.card K : ℝ) : ℂ)

/-- Lemma 8 (lem-period1): Cubic period polynomial ψ_{(3, r)}(X). -/
def claim_8 : Prop :=
  ∀ (p s m : ℕ) (_hp : p.Prime) (_hs : 0 < s) (_hm : 0 < m)
    (_h3dvd : 3 ∣ (p ^ s) ^ m - 1)
    (L : Type) [Field L] [Fintype L] [DecidableEq L]
    (_hcardL : Fintype.card L = (p ^ s) ^ m)
    (α : Lˣ) (_hα : ∀ u : Lˣ, u ∈ Subgroup.zpowers α),
    let r := (p ^ s) ^ m
    (∃! c : ℤ, (∃ d : ℤ, 4 * (r : ℤ) = c ^ 2 + 27 * d ^ 2) ∧
      c ≡ 1 [ZMOD 3] ∧ (p % 3 = 1 → Int.gcd c p = 1)) ∧
    (∀ c d : ℤ,
      4 * (r : ℤ) = c ^ 2 + 27 * d ^ 2 →
      c ≡ 1 [ZMOD 3] → (p % 3 = 1 → Int.gcd c p = 1) →
      (∀ d' : ℤ, 4 * (r : ℤ) = c ^ 2 + 27 * d' ^ 2 → d' = d ∨ d' = -d) ∧
      periodPoly α 3 =
        Polynomial.X ^ 3 + Polynomial.X ^ 2 -
          Polynomial.C (((r : ℂ) - 1) / 3) * Polynomial.X -
          Polynomial.C ((((c : ℂ) + 3) * (r : ℂ) - 1) / 27))

/-- Lemma 9 (lem-period2): Factorization of the cubic period polynomial ψ_{(3, r)}(X). -/
def claim_9 : Prop :=
  ∀ (p s m : ℕ) (_hp : p.Prime) (_hs : 0 < s) (_hm : 0 < m)
    (_h3dvd : 3 ∣ (p ^ s) ^ m - 1)
    (L : Type) [Field L] [Fintype L] [DecidableEq L]
    (_hcardL : Fintype.card L = (p ^ s) ^ m)
    (α : Lˣ) (_hα : ∀ u : Lˣ, u ∈ Subgroup.zpowers α),
    let r := (p ^ s) ^ m
    (p % 3 = 2 →
      Even (s * m) ∧
      periodPoly α 3 =
        if Even (s * m / 2) then
          Polynomial.C ((1 : ℂ) / 27) *
            (3 * Polynomial.X + 1 + Polynomial.C (2 * (Real.sqrt (r : ℝ) : ℂ))) *
            (3 * Polynomial.X + 1 - Polynomial.C (Real.sqrt (r : ℝ) : ℂ)) ^ 2
        else
          Polynomial.C ((1 : ℂ) / 27) *
            (3 * Polynomial.X + 1 - Polynomial.C (2 * (Real.sqrt (r : ℝ) : ℂ))) *
            (3 * Polynomial.X + 1 + Polynomial.C (Real.sqrt (r : ℝ) : ℂ)) ^ 2) ∧
    (p % 3 = 1 → (s * m) % 3 ≠ 0 →
      ∃ f : Polynomial ℚ, f.map (algebraMap ℚ ℂ) = periodPoly α 3 ∧ Irreducible f) ∧
    (p % 3 = 1 → (s * m) % 3 = 0 →
      ∃ c₁ d₁ : ℤ,
        4 * ((p ^ (s * m / 3) : ℕ) : ℤ) = c₁ ^ 2 + 27 * d₁ ^ 2 ∧
        c₁ ≡ 1 [ZMOD 3] ∧ Int.gcd c₁ p = 1 ∧
        let rt : ℂ := ((p ^ (s * m / 3) : ℕ) : ℂ)
        periodPoly α 3 =
          Polynomial.C ((1 : ℂ) / 27) *
            (3 * Polynomial.X + 1 - Polynomial.C ((c₁ : ℂ) * rt)) *
            (3 * Polynomial.X + 1 + Polynomial.C (((c₁ : ℂ) + 9 * (d₁ : ℂ)) / 2 * rt)) *
            (3 * Polynomial.X + 1 + Polynomial.C (((c₁ : ℂ) - 9 * (d₁ : ℂ)) / 2 * rt)))

/-- Lemma 10 (lem-period3): Quartic period polynomial ψ_{(4, r)}(X). -/
def claim_10 : Prop :=
  ∀ (p s m : ℕ) (_hp : p.Prime) (_hs : 0 < s) (_hm : 0 < m)
    (_h4dvd : 4 ∣ (p ^ s) ^ m - 1)
    (L : Type) [Field L] [Fintype L] [DecidableEq L]
    (_hcardL : Fintype.card L = (p ^ s) ^ m)
    (α : Lˣ) (_hα : ∀ u : Lˣ, u ∈ Subgroup.zpowers α),
    let r := (p ^ s) ^ m
    let n := (r - 1) / 4
    (∃! u : ℤ, (∃ v : ℤ, (r : ℤ) = u ^ 2 + 4 * v ^ 2) ∧
      u ≡ 1 [ZMOD 4] ∧ (p % 4 = 1 → Int.gcd u p = 1)) ∧
    (∀ u v : ℤ,
      (r : ℤ) = u ^ 2 + 4 * v ^ 2 →
      u ≡ 1 [ZMOD 4] → (p % 4 = 1 → Int.gcd u p = 1) →
      (∀ v' : ℤ, (r : ℤ) = u ^ 2 + 4 * v' ^ 2 → v' = v ∨ v' = -v) ∧
      (Even n →
        periodPoly α 4 =
          Polynomial.X ^ 4 + Polynomial.X ^ 3 -
            Polynomial.C ((3 * (r : ℂ) - 3) / 8) * Polynomial.X ^ 2 +
            Polynomial.C (((2 * (u : ℂ) - 3) * (r : ℂ) + 1) / 16) * Polynomial.X +
            Polynomial.C (((r : ℂ) ^ 2 - (4 * (u : ℂ) ^ 2 - 8 * (u : ℂ) + 6) * (r : ℂ) + 1) / 256)) ∧
      (Odd n →
        periodPoly α 4 =
          Polynomial.X ^ 4 + Polynomial.X ^ 3 +
            Polynomial.C (((r : ℂ) + 3) / 8) * Polynomial.X ^ 2 +
            Polynomial.C (((2 * (u : ℂ) + 1) * (r : ℂ) + 1) / 16) * Polynomial.X +
            Polynomial.C ((9 * (r : ℂ) ^ 2 - (4 * (u : ℂ) ^ 2 - 8 * (u : ℂ) - 2) * (r : ℂ) + 1) / 256)))

/-- Lemma 11 (lem-period4): Factorization of the quartic period polynomial ψ_{(4, r)}(X). -/
def claim_11 : Prop :=
  ∀ (p s m : ℕ) (_hp : p.Prime) (_hs : 0 < s) (_hm : 0 < m)
    (_h4dvd : 4 ∣ (p ^ s) ^ m - 1)
    (L : Type) [Field L] [Fintype L] [DecidableEq L]
    (_hcardL : Fintype.card L = (p ^ s) ^ m)
    (α : Lˣ) (_hα : ∀ u : Lˣ, u ∈ Subgroup.zpowers α),
    let r := (p ^ s) ^ m
    (p % 4 = 3 →
      Even (s * m) ∧
      periodPoly α 4 =
        if Even (s * m / 2) then
          Polynomial.C ((1 : ℂ) / 256) *
            (4 * Polynomial.X + 1 + Polynomial.C (3 * (Real.sqrt (r : ℝ) : ℂ))) *
            (4 * Polynomial.X + 1 - Polynomial.C (Real.sqrt (r : ℝ) : ℂ)) ^ 3
        else
          Polynomial.C ((1 : ℂ) / 256) *
            (4 * Polynomial.X + 1 - Polynomial.C (3 * (Real.sqrt (r : ℝ) : ℂ))) *
            (4 * Polynomial.X + 1 + Polynomial.C (Real.sqrt (r : ℝ) : ℂ)) ^ 3) ∧
    (p % 4 = 1 → Odd (s * m) →
      ∃ f : Polynomial ℚ, f.map (algebraMap ℚ ℂ) = periodPoly α 4 ∧ Irreducible f) ∧
    (p % 4 = 1 → (s * m) % 4 = 2 →
      ∃ u v : ℤ, (r : ℤ) = u ^ 2 + 4 * v ^ 2 ∧ u ≡ 1 [ZMOD 4] ∧ Int.gcd u p = 1 ∧
        let sr : ℚ := ((p ^ (s * m / 2) : ℕ) : ℚ)
        let q₁ : Polynomial ℚ :=
          (4 * Polynomial.X + 1) ^ 2 + Polynomial.C (2 * sr) * (4 * Polynomial.X + 1) -
            Polynomial.C (r : ℚ) - Polynomial.C (2 * sr * (u : ℚ))
        let q₂ : Polynomial ℚ :=
          (4 * Polynomial.X + 1) ^ 2 - Polynomial.C (2 * sr) * (4 * Polynomial.X + 1) -
            Polynomial.C (r : ℚ) + Polynomial.C (2 * sr * (u : ℚ))
        Irreducible q₁ ∧ Irreducible q₂ ∧
        periodPoly α 4 =
          Polynomial.C ((1 : ℂ) / 256) * (q₁.map (algebraMap ℚ ℂ)) * (q₂.map (algebraMap ℚ ℂ))) ∧
    (p % 4 = 1 → (s * m) % 4 = 0 →
      ∃ u₁ v₁ : ℤ,
        ((p ^ (s * m / 2) : ℕ) : ℤ) = u₁ ^ 2 + 4 * v₁ ^ 2 ∧
        u₁ ≡ 1 [ZMOD 4] ∧ Int.gcd u₁ p = 1 ∧
        let sr : ℂ := ((p ^ (s * m / 2) : ℕ) : ℂ)
        let qr : ℂ := ((p ^ (s * m / 4) : ℕ) : ℂ)
        periodPoly α 4 =
          Polynomial.C ((1 : ℂ) / 256) *
            (4 * Polynomial.X + 1 + Polynomial.C sr + Polynomial.C (2 * qr * (u₁ : ℂ))) *
            (4 * Polynomial.X + 1 + Polynomial.C sr - Polynomial.C (2 * qr * (u₁ : ℂ))) *
            (4 * Polynomial.X + 1 - Polynomial.C sr + Polynomial.C (4 * qr * (v₁ : ℂ))) *
            (4 * Polynomial.X + 1 - Polynomial.C sr - Polynomial.C (4 * qr * (v₁ : ℂ))))

/-- Lemma 12 (lem-degree2): Quadratic Gaussian periods (N = 2). -/
def claim_12 : Prop :=
  ∀ (p s m : ℕ) (_hp : p.Prime) (_hs : 0 < s) (_hm : 0 < m)
    (_h2dvd : 2 ∣ (p ^ s) ^ m - 1)
    (L : Type) [Field L] [Fintype L] [DecidableEq L]
    (_hcardL : Fintype.card L = (p ^ s) ^ m)
    (α : Lˣ) (_hα : ∀ u : Lˣ, u ∈ Subgroup.zpowers α),
    let r := (p ^ s) ^ m
    gaussPeriod α 2 0 =
      (if p % 4 = 1 then
        (-1 + ((-1 : ℂ) ^ (s * m - 1)) * (Real.sqrt (r : ℝ) : ℂ)) / 2
      else
        (-1 + ((-1 : ℂ) ^ (s * m - 1)) * (Complex.I ^ (s * m)) * (Real.sqrt (r : ℝ) : ℂ)) / 2) ∧
    gaussPeriod α 2 1 = -1 - gaussPeriod α 2 0

/-- Lemma 13 (lem-semip): Semi-primitive Gaussian periods. -/
def claim_13 : Prop :=
  ∀ (p N j γ : ℕ) (_hp : p.Prime) (_hN : 2 < N)
    (_hj : 0 < j) (_hcong : N ∣ p ^ j + 1)
    (_hmin : ∀ j' : ℕ, 0 < j' → N ∣ p ^ j' + 1 → j ≤ j')
    (_hγ : 0 < γ)
    (L : Type) [Field L] [Fintype L] [DecidableEq L]
    (_hcardL : Fintype.card L = p ^ (2 * j * γ))
    (α : Lˣ) (_hα : ∀ u : Lˣ, u ∈ Subgroup.zpowers α),
    let r := p ^ (2 * j * γ)
    (Odd γ ∧ Odd p ∧ Odd ((p ^ j + 1) / N) →
      gaussPeriod α N (N / 2) = (((N - 1 : ℕ) : ℂ) * (Real.sqrt (r : ℝ) : ℂ) - 1) / (N : ℂ) ∧
      ∀ k < N, k ≠ N / 2 →
        gaussPeriod α N k = -((Real.sqrt (r : ℝ) : ℂ) + 1) / (N : ℂ)) ∧
    (¬ (Odd γ ∧ Odd p ∧ Odd ((p ^ j + 1) / N)) →
      gaussPeriod α N 0 =
        (((-1 : ℂ) ^ (γ + 1)) * ((N - 1 : ℕ) : ℂ) * (Real.sqrt (r : ℝ) : ℂ) - 1) / (N : ℂ) ∧
      ∀ k < N, k ≠ 0 →
        gaussPeriod α N k = (((-1 : ℂ) ^ γ) * (Real.sqrt (r : ℝ) : ℂ) - 1) / (N : ℂ))

/-- Theorem 19 (thm-2wt1111): Weight distribution when gcd((r-1)/(q-1), N) = 3 and p ≡ 1 (mod 3). -/
def claim_19 : Prop :=
  ∀ (p s m N : ℕ) (_hp : p.Prime) (_hs : 0 < s) (_hm : 0 < m)
    (_hN : 1 < N) (_hNdvd : N ∣ (p ^ s) ^ m - 1)
    (_hgcd : Nat.gcd (((p ^ s) ^ m - 1) / (p ^ s - 1)) N = 3)
    (_hpmod : p % 3 = 1)
    (K L : Type) [Field K] [Fintype K] [DecidableEq K]
    [Field L] [Fintype L] [DecidableEq L] [Algebra K L]
    (_hcardK : Fintype.card K = p ^ s) (_hcardL : Fintype.card L = (p ^ s) ^ m)
    (α : Lˣ) (_hα : ∀ u : Lˣ, u ∈ Subgroup.zpowers α),
    let q := p ^ s
    let r := q ^ m
    ∃ (c₁ d₁ : ℤ) (w₁ w₂ w₃ : ℕ),
      4 * ((q ^ (m / 3) : ℕ) : ℤ) = c₁ ^ 2 + 27 * d₁ ^ 2 ∧
      c₁ ≡ 1 [ZMOD 3] ∧ Int.gcd c₁ p = 1 ∧
      (w₁ : ℤ) * (N * q : ℤ) = ((q - 1 : ℕ) : ℤ) * ((r : ℤ) - c₁ * ((q ^ (m / 3) : ℕ) : ℤ)) ∧
      2 * (w₂ : ℤ) * (N * q : ℤ) =
        ((q - 1 : ℕ) : ℤ) * (2 * (r : ℤ) + (c₁ + 9 * d₁) * ((q ^ (m / 3) : ℕ) : ℤ)) ∧
      2 * (w₃ : ℤ) * (N * q : ℤ) =
        ((q - 1 : ℕ) : ℤ) * (2 * (r : ℤ) + (c₁ - 9 * d₁) * ((q ^ (m / 3) : ℕ) : ℤ)) ∧
      Module.finrank K (irredCyclicCode K L α N) = m ∧
      weightEnum (irredCyclicCode K L α N) =
        1 + Polynomial.C ((r - 1) / 3) * Polynomial.X ^ w₁ +
            Polynomial.C ((r - 1) / 3) * Polynomial.X ^ w₂ +
            Polynomial.C ((r - 1) / 3) * Polynomial.X ^ w₃

/-- Theorem 24 (thm-semipri): Weight distribution in the semi-primitive and related cases. -/
def claim_23 : Prop :=
  ∀ (p s m N j : ℕ) (_hp : p.Prime) (_hs : 0 < s) (_hm : 0 < m)
    (_hsm_even : Even (s * m))
    (_hNpos : 0 < N) (_hNdvd : N ∣ (p ^ s) ^ m - 1),
    let q := p ^ s
    let r := q ^ m
    let N₁ := Nat.gcd ((r - 1) / (q - 1)) N
    2 < N₁ →
    0 < j →
    N₁ ∣ p ^ j + 1 →
    (∀ j' : ℕ, 0 < j' → N₁ ∣ p ^ j' + 1 → j ≤ j') →
    ∀ (K L : Type) [Field K] [Fintype K] [DecidableEq K]
      [Field L] [Fintype L] [DecidableEq L] [Algebra K L]
      (_hcardK : Fintype.card K = q) (_hcardL : Fintype.card L = r)
      (α : Lˣ) (_hα : ∀ u : Lˣ, u ∈ Subgroup.zpowers α),
      let γ := (s * m) / (2 * j)
      let sqr := Nat.sqrt r
      (Odd γ ∧ Odd p ∧ Odd ((p ^ j + 1) / N₁) → N₁ < sqr + 1 →
        let w₁ := (q - 1) * (r - (N₁ - 1) * sqr) / (q * N)
        let w₂ := (q - 1) * (r + sqr) / (q * N)
        Module.finrank K (irredCyclicCode K L α N) = m ∧
        weightEnum (irredCyclicCode K L α N) =
          1 + Polynomial.C ((r - 1) / N₁) * Polynomial.X ^ w₁ +
              Polynomial.C ((r - 1) * (N₁ - 1) / N₁) * Polynomial.X ^ w₂) ∧
      (¬ (Odd γ ∧ Odd p ∧ Odd ((p ^ j + 1) / N₁)) →
        (0 : ℤ) < (sqr : ℤ) + ((-1 : ℤ) ^ γ) * ((N₁ : ℤ) - 1) →
        ∃ w₁ w₂ : ℕ,
          (w₁ : ℤ) * (q * N : ℤ) =
            ((q - 1 : ℕ) : ℤ) * ((r : ℤ) + ((-1 : ℤ) ^ γ) * ((N₁ : ℤ) - 1) * (sqr : ℤ)) ∧
          (w₂ : ℤ) * (q * N : ℤ) =
            ((q - 1 : ℕ) : ℤ) * ((r : ℤ) - ((-1 : ℤ) ^ γ) * (sqr : ℤ)) ∧
          Module.finrank K (irredCyclicCode K L α N) = m ∧
          weightEnum (irredCyclicCode K L α N) =
            1 + Polynomial.C ((r - 1) / N₁) * Polynomial.X ^ w₁ +
                Polynomial.C ((r - 1) * (N₁ - 1) / N₁) * Polynomial.X ^ w₂)

end Audit.A3246
