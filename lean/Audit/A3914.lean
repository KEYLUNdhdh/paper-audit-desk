import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3914

open Finset Module Matrix

open scoped Classical

abbrev FTwo := ZMod 2
abbrev Ambient (K : Type) (n : ℕ) := Fin n → K
abbrev Space (K : Type) [Field K] (n : ℕ) := Submodule K (Ambient K n)
abbrev Bin (n : ℕ) := Ambient FTwo n

variable {K : Type} [Field K] {n : ℕ} {G : Type} [AddCommGroup G]

noncomputable def dimS (X : Space K n) : ℕ := finrank K X

noncomputable def ds (X Y : Space K n) : ℕ :=
  dimS X + dimS Y - 2 * dimS (X ⊓ Y)

structure LinCode (K : Type) [Field K] (n : ℕ) (G : Type) [AddCommGroup G] where
  word : G → Space K n
  inj : Function.Injective word
  zero : word 0 = ⊥
  two : ∀ x : G, x + x = 0
  shift : ∀ x y z : G, ds (word x) (word y) = ds (word (x + z)) (word (y + z))

theorem d_bot : dimS (⊥ : Space K n) = 0 := by simp [dimS]
theorem d_top : dimS (⊤ : Space K n) = n := by simp [dimS]
theorem d_zero (X : Space K n) : dimS X = 0 ↔ X = ⊥ := Submodule.finrank_eq_zero
theorem d_mono {X Y : Space K n} (h : X ≤ Y) : dimS X ≤ dimS Y :=
  Submodule.finrank_mono h
theorem d_sup (X Y : Space K n) :
    dimS (X ⊔ Y) + dimS (X ⊓ Y) = dimS X + dimS Y :=
  Submodule.finrank_sup_add_finrank_inf_eq X Y

theorem d_compat (X Y : Space K n) :
    ds X Y + 2 * dimS (X ⊓ Y) = dimS X + dimS Y :=
  Nat.sub_add_cancel (by
    have := d_mono (inf_le_left : X ⊓ Y ≤ X)
    have := d_mono (inf_le_right : X ⊓ Y ≤ Y)
    omega)

theorem ds_self (X : Space K n) : ds X X = 0 := by
  simp only [ds, inf_idem]
  omega

theorem ds_bot (X : Space K n) : ds X ⊥ = dimS X := by
  simp [ds, d_bot]

theorem ds_comm (X Y : Space K n) : ds X Y = ds Y X := by
  rw [ds, ds, inf_comm, add_comm (dimS X)]

theorem ds_eq_zero (X Y : Space K n) : ds X Y = 0 ↔ X = Y := by
  refine ⟨fun h => ?_, fun h => h ▸ ds_self Y⟩
  have a := d_compat X Y
  have b := d_mono (inf_le_left : X ⊓ Y ≤ X)
  have c := d_mono (inf_le_right : X ⊓ Y ≤ Y)
  have hx : X ⊓ Y = X := Submodule.eq_of_le_of_finrank_eq inf_le_left
    (show dimS (X ⊓ Y) = dimS X by omega)
  have hy : X ⊓ Y = Y := Submodule.eq_of_le_of_finrank_eq inf_le_right
    (show dimS (X ⊓ Y) = dimS Y by omega)
  exact hx.symm.trans hy

theorem ds_triangle (X Y Z : Space K n) : ds X Z ≤ ds X Y + ds Y Z := by
  have a := d_compat X Y
  have b := d_compat Y Z
  have c := d_compat X Z
  have d := d_sup (X ⊓ Y) (Y ⊓ Z)
  have e := d_mono (show (X ⊓ Y) ⊔ (Y ⊓ Z) ≤ Y from sup_le inf_le_right inf_le_left)
  have f := d_mono (show (X ⊓ Y) ⊓ (Y ⊓ Z) ≤ X ⊓ Z from
    inf_le_inf inf_le_left inf_le_right)
  omega

def claim_1 : Prop :=
  ∀ (L : Type) [Field L] [Fintype L] (m : ℕ), 0 < m →
    finrank L (Ambient L m) = m ∧
    ∀ X Y : Space L m,
      dimS (X ⊔ Y) = dimS X + dimS Y - dimS (X ⊓ Y) ∧
      ds X Y = dimS (X ⊔ Y) - dimS (X ⊓ Y) ∧
      ds X Y = dimS X + dimS Y - 2 * dimS (X ⊓ Y) ∧
      (ds X Y = 0 ↔ X = Y) ∧ ds X Y = ds Y X ∧
      ∀ Z : Space L m, ds X Z ≤ ds X Y + ds Y Z

theorem prove_claim_1 : claim_1 := by
  intro L inst ft m hm
  refine ⟨by simp [Ambient], fun X Y => ?_⟩
  have a := d_sup X Y
  have b := d_compat X Y
  exact ⟨by omega, by omega, rfl, ds_eq_zero X Y, ds_comm X Y, ds_triangle X Y⟩

def claim_2 : Prop :=
  ∀ (L : Type) [Field L] [Fintype L] (m : ℕ), 0 < m →
    ∀ (A : Type) [AddCommGroup A] [Fintype A] (_ : LinCode L m A),
    ∃ _ : Module FTwo A, (∀ a : A, (0 : FTwo) • a = 0 ∧ (1 : FTwo) • a = a) ∧
      Fintype.card A = 2 ^ finrank FTwo A

theorem prove_claim_2 : claim_2 := by
  intro L _ _ m hm A _ _ C
  let := AddCommGroup.zmodModule (n := 2) (G := A) (fun x => by rw [two_smul, C.two])
  refine ⟨inferInstance, fun a => ⟨zero_smul _ _, one_smul _ _⟩, ?_⟩
  rw [Module.card_eq_pow_finrank (K := FTwo) (V := A), ZMod.card]

theorem dim_sum_code (C : LinCode K n G) (x y : G) :
    dimS (C.word (x + y)) = ds (C.word x) (C.word y) := by
  rw [C.shift x y y, C.two, C.zero, ds_bot]

def claim_3 : Prop :=
  ∀ (L : Type) [Field L] [Fintype L] (m : ℕ), 0 < m →
    ∀ (A : Type) [AddCommGroup A] [Fintype A] (C : LinCode L m A) (x y : A),
      dimS (C.word (x + y)) = ds (C.word x) (C.word y)

theorem prove_claim_3 : claim_3 := by
  intro L _ _ m hm A _ _ C x y
  exact dim_sum_code C x y

theorem bin_count (m : ℕ) : Fintype.card (Bin m) = 2 ^ m := by
  simp [Bin, Ambient, FTwo, ZMod.card]

theorem space_size (X : Space FTwo n) : Fintype.card X = 2 ^ dimS X := by
  rw [Module.card_eq_pow_finrank (K := FTwo) (V := X), ZMod.card]
  rfl

noncomputable def indic (X : Space FTwo n) : Bin n → ℝ := fun v => if v ∈ X then 1 else 0

theorem sum_ind (X : Space FTwo n) : ∑ v, indic X v = (2 : ℝ) ^ dimS X := by
  unfold indic
  rw [Finset.sum_boole, ← Fintype.card_subtype]
  exact_mod_cast space_size X

theorem inner_ind (X Y : Space FTwo n) :
    indic X ⬝ᵥ indic Y = (2 : ℝ) ^ dimS (X ⊓ Y) := by
  rw [← sum_ind, dotProduct]
  refine sum_congr rfl fun v _ => ?_
  by_cases hx : v ∈ X <;> by_cases hy : v ∈ Y <;> simp [indic, hx, hy]

def claim_4 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ X Y : Space FTwo m,
    Fintype.card X = 2 ^ dimS X ∧
    indic X ⬝ᵥ indic Y = (Fintype.card ↥(X ⊓ Y) : ℝ) ∧
    indic X ⬝ᵥ indic Y = (2 : ℝ) ^ dimS (X ⊓ Y) ∧
    indic X ⬝ᵥ indic X = (2 : ℝ) ^ dimS X

theorem prove_claim_4 : claim_4 := by
  intro m hm X Y
  exact ⟨space_size X, by rw [inner_ind, space_size]; norm_cast, inner_ind X Y,
    by rw [inner_ind, inf_idem]⟩

noncomputable def weight (k : ℕ) : ℝ := ((Real.sqrt 2) ^ k)⁻¹
noncomputable def uvec (X : Space FTwo n) := weight (dimS X) • indic X

theorem wt_pos (k : ℕ) : 0 < weight k := by unfold weight; positivity
theorem wt_add (k l : ℕ) : weight (k+l) = weight k * weight l := by
  simp [weight, pow_add, mul_comm]
theorem wt_even (k : ℕ) : weight (2*k) = ((2 : ℝ)^k)⁻¹ := by
  rw [weight, pow_mul, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem inner_u (X Y : Space FTwo n) :
    uvec X ⬝ᵥ uvec Y = weight (ds X Y) := by
  rw [uvec, uvec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    inner_ind, ← mul_assoc, ← wt_add, ← d_compat, wt_add, wt_even, mul_assoc,
    inv_mul_cancel₀ (by positivity), mul_one]

def claim_5 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ X Y : Space FTwo m,
    uvec X = weight (dimS X) • indic X ∧ uvec X ⬝ᵥ uvec X = 1 ∧
    uvec X ⬝ᵥ uvec Y = weight (dimS X + dimS Y) * (indic X ⬝ᵥ indic Y) ∧
    uvec X ⬝ᵥ uvec Y = weight (dimS X + dimS Y) * 2 ^ dimS (X ⊓ Y) ∧
    uvec X ⬝ᵥ uvec Y = weight (ds X Y)

theorem prove_claim_5 : claim_5 := by
  intro m hm X Y
  have h : uvec X ⬝ᵥ uvec Y = weight (dimS X + dimS Y) * (indic X ⬝ᵥ indic Y) := by
    rw [uvec, uvec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      wt_add, mul_assoc]
  exact ⟨rfl, by simp [inner_u, ds_self, weight], h, by rw [h, inner_ind], inner_u X Y⟩

noncomputable def columnsU (C : LinCode FTwo n G) : Matrix (Bin n) G ℝ :=
  Matrix.of fun v x => uvec (C.word x) v

noncomputable def gramS (C : LinCode FTwo n G) : Matrix G G ℝ :=
  Matrix.of fun x y => weight (ds (C.word x) (C.word y))

theorem gram_eq (C : LinCode FTwo n G) :
    gramS C = (columnsU C)ᴴ * columnsU C := by
  ext x y
  simp only [gramS, columnsU, Matrix.mul_apply, Matrix.of_apply, conjTranspose_apply, star_trivial]
  exact (inner_u (C.word x) (C.word y)).symm

theorem gram_add (C : LinCode FTwo n G) (x y : G) :
    gramS C x y = weight (dimS (C.word (x+y))) := by rw [dim_sum_code]; rfl

variable [Fintype G]

omit [Fintype G] in
theorem gram_psd (C : LinCode FTwo n G) : (gramS C).PosSemidef := by
  rw [gram_eq]
  exact posSemidef_conjTranspose_mul_self _

theorem gram_li (C : LinCode FTwo n G) :
    IsUnit (gramS C) ↔ LinearIndependent ℝ (fun x => uvec (C.word x)) := by
  change IsUnit (gramS C) ↔ LinearIndependent ℝ (columnsU C).col
  rw [← mulVec_injective_iff_isUnit, ← mulVec_injective_iff, gram_eq]
  change Function.Injective (((columnsU C)ᴴ * columnsU C).mulVecLin) ↔
    Function.Injective ((columnsU C).mulVecLin)
  rw [← LinearMap.ker_eq_bot, ← LinearMap.ker_eq_bot, ker_mulVecLin_conjTranspose_mul_self]

theorem basic_li (C : LinCode FTwo n G) (h : IsUnit (gramS C)) :
    LinearIndependent ℝ (fun x => indic (C.word x)) := by
  have hi := (gram_li C).mp h
  let c : G → ℝˣ := fun x => (Units.mk0 _ (wt_pos (dimS (C.word x))).ne')⁻¹
  have hn := hi.units_smul c
  have ht : c • (fun x => uvec (C.word x)) = fun x => indic (C.word x) := by
    ext x v
    change (weight (dimS (C.word x)))⁻¹ * (weight (dimS (C.word x)) *
      indic (C.word x) v) = _
    rw [inv_mul_cancel_left₀ (wt_pos _).ne']
  rwa [ht] at hn

theorem gram_bound (C : LinCode FTwo n G) (h : IsUnit (gramS C)) :
    Fintype.card G ≤ 2^n := by
  have hb := (basic_li C h).fintype_card_le_finrank
  rwa [finrank_pi, bin_count] at hb

def claim_6 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (A : Type) [AddCommGroup A] [Fintype A] (C : LinCode FTwo m A),
    gramS C = (columnsU C)ᴴ * columnsU C ∧ (gramS C).PosSemidef ∧
    (IsUnit (gramS C) ↔ LinearIndependent ℝ (fun x => uvec (C.word x))) ∧
    ((gramS C).PosDef ↔ IsUnit (gramS C)) ∧
    ∀ x y : A, gramS C x x = 1 ∧ gramS C x y = weight (ds (C.word x) (C.word y)) ∧
      gramS C x y = weight (dimS (C.word (x+y)))

theorem prove_claim_6 : claim_6 := by
  intro m hm A _ _ C
  exact ⟨gram_eq C, gram_psd C, gram_li C, (gram_psd C).posDef_iff_isUnit, fun x y =>
    ⟨by simp [gramS, ds_self, weight], rfl, gram_add C x y⟩⟩

def claim_7 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (A : Type) [AddCommGroup A] [Fintype A] (C : LinCode FTwo m A),
    IsUnit (gramS C) → Fintype.card A ≤ 2^m

theorem prove_claim_7 : claim_7 := by
  intro m hm A _ _ C h
  exact gram_bound C h

def FormsBasis {ι : Type} {V : Type} [AddCommGroup V] [Module ℝ V] (v : ι → V) : Prop :=
  ∃ b : Basis ι ℝ V, (b : ι → V) = v

theorem basis_cr {ι : Type} {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Fintype ι] [Nonempty ι] {v : ι → V}
    (hi : LinearIndependent ℝ v) :
    FormsBasis v ↔ Fintype.card ι = finrank ℝ V := by
  refine ⟨?_, fun h => ⟨basisOfLinearIndependentOfCardEqFinrank hi h,
    coe_basisOfLinearIndependentOfCardEqFinrank hi h⟩⟩
  rintro ⟨b, _⟩
  exact (finrank_eq_card_basis b).symm

noncomputable def cv (χ : AddChar G ℂ) (x : G) : ℝ := (χ x).re

omit [Fintype G] in
theorem cv_zero (χ : AddChar G ℂ) : cv χ 0 = 1 := by simp [cv]

omit [Fintype G] in
theorem cv_ne (χ : AddChar G ℂ) : cv χ ≠ 0 := by
  intro h
  have hz := cv_zero χ
  simp [h] at hz

omit [Fintype G] in
theorem chi_sign (ht : ∀ x : G, x + x = 0) (χ : AddChar G ℂ) (x : G) :
    χ x = 1 ∨ χ x = -1 := by
  rw [← sq_eq_one_iff, sq, ← AddChar.map_add_eq_mul, ht, AddChar.map_zero_eq_one]

omit [Fintype G] in
theorem cv_sign (ht : ∀ x : G, x + x = 0) (χ : AddChar G ℂ) (x : G) :
    cv χ x = 1 ∨ cv χ x = -1 := by
  rcases chi_sign ht χ x with h|h <;> simp [cv, h]

omit [Fintype G] in
theorem coe_cv (ht : ∀ x : G, x + x = 0) (χ : AddChar G ℂ) (x : G) :
    (cv χ x : ℂ) = χ x := by
  rcases chi_sign ht χ x with h|h <;> simp [cv, h]

omit [Fintype G] in
theorem cv_add (ht : ∀ x : G, x + x = 0) (χ : AddChar G ℂ) (x y : G) :
    cv χ (x+y) = cv χ x * cv χ y := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, coe_cv ht, coe_cv ht, coe_cv ht, AddChar.map_add_eq_mul]

theorem cv_ortho (ht : ∀ x : G, x + x = 0) (χ ψ : AddChar G ℂ) :
    cv χ ⬝ᵥ cv ψ = if χ = ψ then (Fintype.card G : ℝ) else 0 := by
  by_cases h : χ = ψ
  · subst ψ
    simp only [ite_true, dotProduct, ← sq, fun x => sq_eq_one_iff.mpr (cv_sign ht χ x)]
    simp
  simp only [h, ↓reduceIte]
  have hmul : χ * ψ ≠ 1 := by
    intro h1
    apply h
    apply AddChar.ext
    intro x
    have he := congrArg (fun f : AddChar G ℂ => f x) h1
    change χ x * ψ x = 1 at he
    calc
      χ x = χ x * (ψ x * ψ x) := by rw [← AddChar.map_add_eq_mul, ht, AddChar.map_zero_eq_one, mul_one]
      _ = ψ x := by rw [← mul_assoc, he, one_mul]
  apply Complex.ofReal_injective
  simpa only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, coe_cv ht,
    Complex.ofReal_zero, mul_apply] using AddChar.sum_eq_zero_of_ne_one hmul

theorem cv_li (ht : ∀ x : G, x + x = 0) :
    LinearIndependent ℝ (cv (G := G)) := by
  rw [Fintype.linearIndependent_iff]
  intro a h χ
  have e := congrArg (fun z : G → ℝ => z ⬝ᵥ cv χ) h
  simp [sum_dotProduct, smul_dotProduct, cv_ortho ht, mul_ite] at e
  exact e

theorem cv_basis (ht : ∀ x : G, x + x = 0) : FormsBasis (cv (G := G)) :=
  (basis_cr (cv_li ht)).mpr (by rw [finrank_pi, AddChar.card_eq])

def claim_8 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A], (∀ x : A, x+x = 0) →
    ∀ (χ : AddChar A ℂ) (x : A),
      (χ x)^2 = 1 ∧ (χ x = 1 ∨ χ x = -1) ∧ (cv χ x : ℂ) = χ x

theorem prove_claim_8 : claim_8 := by
  intro A _ _ ht χ x
  exact ⟨sq_eq_one_iff.mpr (chi_sign ht χ x), chi_sign ht χ x, coe_cv ht χ x⟩

def claim_9 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A], (∀ x : A, x+x = 0) →
    Fintype.card (AddChar A ℂ) = Fintype.card A ∧
    (∀ χ ψ : AddChar A ℂ,
      ∑ g, cv χ g * cv ψ g = if χ = ψ then (Fintype.card A : ℝ) else 0) ∧
    FormsBasis (cv (G := A))

theorem prove_claim_9 : claim_9 := by
  intro A _ _ ht
  exact ⟨AddChar.card_eq, cv_ortho ht, cv_basis ht⟩

noncomputable def eigenS (C : LinCode FTwo n G) (χ : AddChar G ℂ) : ℝ :=
  ∑ z, weight (dimS (C.word z)) * cv χ z

theorem eig_eq (C : LinCode FTwo n G) (χ : AddChar G ℂ) :
    gramS C *ᵥ cv χ = eigenS C χ • cv χ := by
  funext x
  rw [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, eigenS, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y => ?_
  simp only [gram_add, Equiv.coe_addLeft, cv_add C.two]
  have hs : cv χ x * cv χ x = 1 := by rw [← cv_add C.two, C.two, cv_zero]
  calc
    _ = weight (dimS (C.word (x+y))) * cv χ y * (cv χ x * cv χ x) := by rw [hs, mul_one]
    _ = _ := by ring

theorem eig_triv (C : LinCode FTwo n G) : 0 < eigenS C 1 := by
  simp only [eigenS, cv, one_apply, Complex.one_re, mul_one]
  exact Finset.sum_pos (fun _ _ => wt_pos _) univ_nonempty

theorem eig_iff (C : LinCode FTwo n G) :
    IsUnit (gramS C) ↔ ∀ χ : AddChar G ℂ, eigenS C χ ≠ 0 := by
  rw [← mulVec_injective_iff_isUnit]
  constructor
  · intro h χ he
    exact cv_ne χ (h (by rw [eig_eq, he, zero_smul, mulVec_zero]))
  · intro h x y he
    obtain ⟨b, hb⟩ := cv_basis C.two
    have bχ (χ) : b χ = cv χ := congrFun hb χ
    have hexp (z : G → ℝ) : gramS C *ᵥ z =
        ∑ χ, (b.repr z χ * eigenS C χ) • cv χ := by
      calc
        _ = gramS C *ᵥ (∑ χ, b.repr z χ • b χ) := by rw [b.sum_repr]
        _ = _ := by simp only [mulVec_sum, mulVec_smul, bχ, eig_eq, mul_smul]
    rw [hexp, hexp] at he
    have hs : ∑ χ, (b.repr x χ * eigenS C χ - b.repr y χ * eigenS C χ) • cv χ = 0 := by
      simp only [sub_smul, sum_sub_distrib, he, sub_self]
    apply b.ext_elem
    intro χ
    exact mul_right_cancel₀ (h χ)
      (sub_eq_zero.mp (Fintype.linearIndependent_iff.mp (cv_li C.two) _ hs χ))

def claim_10 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (A : Type) [AddCommGroup A] [Fintype A] (C : LinCode FTwo m A),
    (∀ χ : AddChar A ℂ, cv χ ≠ 0 ∧
      gramS C *ᵥ cv χ = (∑ z, weight (dimS (C.word z)) * cv χ z) • cv χ) ∧
    FormsBasis (cv (G := A)) ∧
    (IsUnit (gramS C) ↔ ∀ χ : AddChar A ℂ, eigenS C χ ≠ 0) ∧ 0 < eigenS C 1

theorem prove_claim_10 : claim_10 := by
  intro m hm A _ _ C
  exact ⟨fun χ => ⟨cv_ne χ, eig_eq C χ⟩, cv_basis C.two, eig_iff C, eig_triv C⟩

noncomputable def relationS (C : LinCode FTwo n G) (χ : AddChar G ℂ) :=
  ∑ x, cv χ x • uvec (C.word x)

theorem relation_eq (C : LinCode FTwo n G) (χ : AddChar G ℂ) :
    relationS C χ = columnsU C *ᵥ cv χ := by
  ext v
  simp only [relationS, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
    columnsU, of_apply, mul_comm]

theorem rel_zero (C : LinCode FTwo n G) (χ : AddChar G ℂ) :
    relationS C χ = 0 ↔ eigenS C χ = 0 := by
  rw [relation_eq, ← conjTranspose_mul_self_mulVec_eq_zero, ← gram_eq, eig_eq,
    smul_eq_zero, or_iff_left (cv_ne χ)]

theorem singular_rel (C : LinCode FTwo n G) (h : ¬IsUnit (gramS C)) :
    ∃ χ : AddChar G ℂ, χ ≠ 1 ∧ relationS C χ = 0 := by
  rw [eig_iff] at h
  push Not at h
  obtain ⟨χ, hχ⟩ := h
  exact ⟨χ, fun he => (eig_triv C).ne' (he ▸ hχ), (rel_zero C χ).mpr hχ⟩

def claim_11 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (A : Type) [AddCommGroup A] [Fintype A] (C : LinCode FTwo m A),
    ¬ IsUnit (gramS C) → ∃ χ : AddChar A ℂ, χ ≠ 1 ∧
      ∑ x, cv χ x • (weight (dimS (C.word x)) • indic (C.word x)) = 0

theorem prove_claim_11 : claim_11 := by
  intro m hm A _ _ C h
  exact singular_rel C h

theorem wt_split (k : ℕ) :
    weight k = if Even k then (↑(((2:ℚ)^(k/2))⁻¹) : ℝ)
      else (↑(((2:ℚ)^((k+1)/2))⁻¹) : ℝ) * Real.sqrt 2 := by
  by_cases hk : Even k
  · simp only [hk, ↓reduceIte]
    conv => lhs; rw [← Nat.two_mul_div_two_of_even hk, wt_even]
    push_cast
    rfl
  simp only [hk, ↓reduceIte]
  have h1 : 2 * ((k+1)/2) = k+1 := Nat.two_mul_div_two_of_even
    (by rw [Nat.even_iff] at *; omega)
  push_cast
  rw [← wt_even, h1, wt_add]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  simp [weight, h2]

theorem split_zero (a b : ℚ) (h : (a:ℝ) + b * Real.sqrt 2 = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst b
    simp_all
  have hr : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  exfalso
  apply irrational_sqrt_two.ne_rat (-a / b)
  push_cast
  rw [eq_div_iff hr]
  linarith

def claim_12 : Prop :=
  (∀ k : ℕ, weight k =
    if Even k then (↑(((2:ℚ)^(k/2))⁻¹) : ℝ)
    else (↑(((2:ℚ)^((k+1)/2))⁻¹) : ℝ) * Real.sqrt 2) ∧
  (∀ a b : ℚ, (a:ℝ) + b * Real.sqrt 2 = 0 → a = 0 ∧ b = 0)

theorem prove_claim_12 : claim_12 := ⟨wt_split, split_zero⟩

noncomputable def intSign (χ : AddChar G ℂ) (x : G) : ℤ := if cv χ x = 1 then 1 else -1
omit [Fintype G] in
theorem intSign_coe (ht : ∀ x : G, x+x = 0) (χ : AddChar G ℂ) (x : G) :
    (intSign χ x : ℝ) = cv χ x := by
  rcases cv_sign ht χ x with h|h <;> norm_num [intSign, h]

noncomputable def evenWords (C : LinCode FTwo n G) :=
  univ.filter (fun x => Even (dimS (C.word x)))

noncomputable def component (C : LinCode FTwo n G) (χ : AddChar G ℂ) (v : Bin n) :=
  ∑ x ∈ evenWords C, cv χ x * weight (dimS (C.word x)) * indic (C.word x) v

theorem rel_coord (C : LinCode FTwo n G) (χ : AddChar G ℂ) (v : Bin n) :
    relationS C χ v = ∑ x : G with v ∈ C.word x, cv χ x * weight (dimS (C.word x)) := by
  simp only [relationS, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, uvec, sum_filter, indic]
  refine Finset.sum_congr rfl fun x _ => ?_
  split <;> simp

theorem comp_eq (C : LinCode FTwo n G) (χ : AddChar G ℂ) (v : Bin n) :
    component C χ v =
    ∑ x ∈ evenWords C with v ∈ C.word x, cv χ x * weight (dimS (C.word x)) := by
  simp [component, sum_filter, indic, mul_ite]

theorem comp_split (C : LinCode FTwo n G) (χ : AddChar G ℂ) (v : Bin n) :
    ∃ a b : ℚ, component C χ v = a ∧ relationS C χ v = a + b * Real.sqrt 2 := by
  let e (x : G) := if Even (dimS (C.word x)) then
    (intSign χ x : ℚ) * ((2:ℚ)^(dimS (C.word x) / 2))⁻¹ else 0
  let o (x : G) := if Even (dimS (C.word x)) then 0 else
    (intSign χ x : ℚ) * ((2:ℚ)^((dimS (C.word x)+1)/2))⁻¹
  let s := univ.filter (fun x => v ∈ C.word x)
  refine ⟨∑ x ∈ s, e x, ∑ x ∈ s, o x, ?_, ?_⟩
  · rw [comp_eq, evenWords, filter_filter, Rat.cast_sum, sum_filter]
    unfold s
    rw [sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : Even (dimS (C.word x)) <;> by_cases hx : v ∈ C.word x <;>
      simp [e, h, hx, wt_split, intSign_coe C.two]
  · rw [rel_coord, Rat.cast_sum, Rat.cast_sum, Finset.sum_mul, ← sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : Even (dimS (C.word x)) <;>
      simp [e, o, h, wt_split, intSign_coe C.two, mul_assoc]

theorem comp_vanish (C : LinCode FTwo n G) (χ : AddChar G ℂ) (v : Bin n)
    (h : relationS C χ v = 0) : component C χ v = 0 := by
  obtain ⟨a,b,hc,hr⟩ := comp_split C χ v
  rw [hc, (split_zero a b (hr.symm.trans h)).1, Rat.cast_zero]

def claim_13 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (A : Type) [AddCommGroup A] [Fintype A] (C : LinCode FTwo m A)
    (χ : AddChar A ℂ) (v : Bin m),
    relationS C χ v = (∑ x : A with v ∈ C.word x, cv χ x * weight (dimS (C.word x))) ∧
    component C χ v =
      (∑ x ∈ evenWords C with v ∈ C.word x, cv χ x * weight (dimS (C.word x))) ∧
    (∃ a b : ℚ, component C χ v = a ∧ relationS C χ v = a + b * Real.sqrt 2) ∧
    (relationS C χ v = 0 → component C χ v = 0)

theorem prove_claim_13 : claim_13 := by
  intro m _ A _ _ C χ v
  exact ⟨rel_coord C χ v, comp_eq C χ v, comp_split C χ v, comp_vanish C χ v⟩

noncomputable def ep (C : LinCode FTwo n G) := (evenWords C).erase (0:G)

theorem mem_ep (C : LinCode FTwo n G) (x : G) :
    x ∈ ep C ↔ x ≠ 0 ∧ Even (dimS (C.word x)) := by simp [ep, evenWords]

theorem mem_even_zero (C : LinCode FTwo n G) : (0:G) ∈ evenWords C := by
  simp [evenWords, C.zero, d_bot]

theorem comp_at_zero (C : LinCode FTwo n G) (χ : AddChar G ℂ) :
    component C χ 0 = 1 + ∑ x ∈ ep C, cv χ x * weight (dimS (C.word x)) := by
  rw [comp_eq]
  simp only [Submodule.zero_mem, filter_true]
  rw [← add_sum_erase _ _ (mem_even_zero C)]
  simp [ep, cv_zero, C.zero, d_bot, weight]

theorem nz_count (X : Space FTwo n) :
    ∑ v ∈ univ.erase (0 : Bin n), indic X v = (2 : ℝ)^dimS X - 1 := by
  have h := sum_erase_add univ (indic X) (mem_univ (0:Bin n))
  rw [sum_ind] at h
  have hz : indic X 0 = 1 := by simp [indic]
  rw [hz] at h
  exact eq_sub_of_add_eq h

theorem comp_at_nonzero (C : LinCode FTwo n G) (χ : AddChar G ℂ) :
    ∑ v ∈ univ.erase (0:Bin n), component C χ v =
      ∑ x ∈ ep C, ((2:ℝ)^dimS (C.word x) - 1) * cv χ x * weight (dimS (C.word x)) := by
  unfold component
  rw [sum_comm, ← add_sum_erase _ _ (mem_even_zero C)]
  simp only [← Finset.mul_sum, nz_count, C.zero, d_bot, pow_zero, sub_self, mul_zero, zero_add]
  apply Finset.sum_congr rfl
  intro x hx
  ring

theorem mult_wt_even {k : ℕ} (hk : Even k) :
    (2:ℝ)^k * weight k = 2^(k/2) := by
  conv => lhs; rw [← Nat.two_mul_div_two_of_even hk, wt_even, pow_mul, ← pow_mul, mul_comm 2, pow_mul]
  rw [sq, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

theorem comp_total (C : LinCode FTwo n G) (χ : AddChar G ℂ) :
    ∑ v, component C χ v =
     1 + ∑ x ∈ ep C, cv χ x * (2:ℝ)^(dimS (C.word x)/2) := by
  rw [← add_sum_erase _ _ (mem_univ (0:Bin n)), comp_at_zero, comp_at_nonzero,
    add_assoc, ← sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  rw [← mult_wt_even ((mem_ep C x).mp hx).2]
  ring

theorem parity_total (C : LinCode FTwo n G) (χ : AddChar G ℂ) :
    ∃ z : ℤ, Even z ∧ (∑ v, component C χ v) = 1 + (z:ℝ) := by
  refine ⟨∑ x ∈ ep C, intSign χ x * (2:ℤ)^(dimS (C.word x)/2), ?_, ?_⟩
  · apply Finset.even_sum
    intro x hx
    obtain ⟨h0,he⟩ := (mem_ep C x).mp hx
    have hd : dimS (C.word x) ≠ 0 := by
      intro h
      exact h0 (C.inj (((d_zero _).mp h).trans C.zero.symm))
    have hp : dimS (C.word x)/2 ≠ 0 := by rw [Nat.even_iff] at he; omega
    exact (even_two.pow_of_ne_zero hp).mul_left _
  · rw [comp_total]
    simp [intSign_coe C.two]

theorem char_no_relation (C : LinCode FTwo n G) (χ : AddChar G ℂ) :
    relationS C χ ≠ 0 := by
  intro h
  have hv (v : Bin n) := comp_vanish C χ v (congrFun h v)
  obtain ⟨z,hz,he⟩ := parity_total C χ
  simp only [hv, sum_const_zero] at he
  have hi : (0:ℤ) = 1 + z := by exact_mod_cast he
  rw [Int.even_iff] at hz
  omega

theorem gram_unit (C : LinCode FTwo n G) : IsUnit (gramS C) := by
  by_contra h
  obtain ⟨χ,_,he⟩ := singular_rel C h
  exact char_no_relation C χ he

def claim_14 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (A : Type) [AddCommGroup A] [Fintype A] (C : LinCode FTwo m A)
    (χ : AddChar A ℂ),
    component C χ 0 = 1 + (∑ x ∈ ep C, cv χ x * weight (dimS (C.word x))) ∧
    (∑ v ∈ univ.erase (0:Bin m), component C χ v) =
      (∑ x ∈ ep C, ((2:ℝ)^dimS (C.word x) - 1) * cv χ x * weight (dimS (C.word x))) ∧
    (∑ v, component C χ v) = 1 + (∑ x ∈ ep C, cv χ x * (2:ℝ)^(dimS (C.word x)/2)) ∧
    (∃ z : ℤ, Even z ∧ (∑ v, component C χ v) = 1 + (z:ℝ)) ∧
    (relationS C χ = 0 →
      1 + (∑ x ∈ ep C, cv χ x * weight (dimS (C.word x))) = 0 ∧
      (∑ x ∈ ep C, ((2:ℝ)^dimS (C.word x) - 1) * cv χ x * weight (dimS (C.word x))) = 0 ∧
      1 + (∑ x ∈ ep C, cv χ x * (2:ℝ)^(dimS (C.word x)/2)) = 0)

theorem prove_claim_14 : claim_14 := by
  intro m hm A _ _ C χ
  refine ⟨comp_at_zero C χ, comp_at_nonzero C χ, comp_total C χ, parity_total C χ, ?_⟩
  intro h
  have hv (v : Bin m) := comp_vanish C χ v (congrFun h v)
  rw [← comp_at_zero, ← comp_at_nonzero, ← comp_total]
  simp [hv]

def claim_15 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (A : Type) [AddCommGroup A] [Fintype A] (C : LinCode FTwo m A),
    (∀ χ : AddChar A ℂ, relationS C χ ≠ 0 ∧ eigenS C χ ≠ 0) ∧
    IsUnit (gramS C) ∧ (gramS C).PosDef ∧
    LinearIndependent ℝ (fun x => uvec (C.word x)) ∧
    LinearIndependent ℝ (fun x => indic (C.word x))

theorem prove_claim_15 : claim_15 := by
  intro m _ A _ _ C
  have h := gram_unit C
  exact ⟨fun χ => ⟨char_no_relation C χ, (eig_iff C).mp h χ⟩, h,
    (gram_psd C).posDef_iff_isUnit.mpr h, (gram_li C).mp h, basic_li C h⟩

def claim_16 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (A : Type) [AddCommGroup A] [Fintype A] (_ : LinCode FTwo m A),
    Fintype.card A ≤ 2^m

theorem prove_claim_16 : claim_16 := by
  intro m _ A _ _ C
  exact gram_bound C (gram_unit C)

theorem equality_ind (C : LinCode FTwo n G) :
    Fintype.card G = 2^n ↔ FormsBasis (fun x => indic (C.word x)) := by
  rw [basis_cr (basic_li C (gram_unit C)), finrank_pi, bin_count]

def claim_17 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (A : Type) [AddCommGroup A] [Fintype A] (C : LinCode FTwo m A),
    (Fintype.card A = 2^m ↔ FormsBasis (fun x => uvec (C.word x))) ∧
    (Fintype.card A = 2^m ↔ FormsBasis (fun x => indic (C.word x)))

theorem prove_claim_17 : claim_17 := by
  intro m hm A _ _ C
  refine ⟨?_, equality_ind C⟩
  rw [basis_cr ((gram_li C).mp (gram_unit C)), finrank_pi, bin_count]

abbrev BinBasis (m : ℕ) := Basis (Fin m) FTwo (Bin m)

theorem two_cases (a : FTwo) : a = 0 ∨ a = 1 := by
  revert a
  decide +kernel

def bits (s : Finset (Fin n)) : Bin n := fun i => if i ∈ s then 1 else 0
def suppS (x : Bin n) : Finset (Fin n) := univ.filter fun i => x i ≠ 0

theorem supp_bits (s : Finset (Fin n)) : suppS (bits s) = s := by
  ext i
  simp [suppS, bits]

theorem bits_supp (x : Bin n) : bits (suppS x) = x := by
  ext i
  rcases two_cases (x i) with h|h <;> simp [bits, suppS, h]

theorem bits_add (s t : Finset (Fin n)) : bits (symmDiff s t) = bits s + bits t := by
  funext i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
    simp [Finset.mem_symmDiff, bits, hs, ht, CharTwo.add_self_eq_zero]

theorem supp_add (x y : Bin n) : suppS (x+y) = symmDiff (suppS x) (suppS y) := by
  rw [← supp_bits (symmDiff _ _), bits_add, bits_supp, bits_supp]

theorem bin_two (x : Bin n) : x + x = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero _

noncomputable def coordSpan (b : BinBasis n) (s : Finset (Fin n)) : Space FTwo n :=
  Submodule.span FTwo (b '' (s : Set (Fin n)))

theorem coord_card (b : BinBasis n) (s : Finset (Fin n)) :
    dimS (coordSpan b s) = s.card := by
  rw [dimS, coordSpan, finrank_span_set_eq_ncard ((b.linearIndepOn _).id_image),
    Set.ncard_image_of_injective _ b.injective, Set.ncard_coe_finset]

theorem coord_inj (b : BinBasis n) : Function.Injective (coordSpan b) := by
  intro s t h
  ext i
  have hh : b i ∈ coordSpan b s ↔ b i ∈ coordSpan b t := by rw [h]
  simpa only [coordSpan, b.self_mem_span_image, Finset.mem_coe] using hh

theorem coord_inf (b : BinBasis n) (s t : Finset (Fin n)) :
    coordSpan b s ⊓ coordSpan b t = coordSpan b (s ∩ t) := by
  ext v
  simp only [coordSpan, Submodule.mem_inf, b.mem_span_image, Finset.coe_inter, Set.subset_inter_iff]

theorem coord_dist (b : BinBasis n) (s t : Finset (Fin n)) :
    ds (coordSpan b s) (coordSpan b t) = (symmDiff s t).card := by
  rw [ds, coord_inf, coord_card, coord_card, coord_card, symmDiff_eq_sup_sdiff_inf]
  change s.card + t.card - 2 * (s ∩ t).card = ((s ∪ t) \ (s ∩ t)).card
  rw [card_sdiff_of_subset inter_subset_union]
  have := card_union_add_card_inter s t
  omega

theorem two_shift {A : Type} [AddCommGroup A] (ht : ∀ x : A, x+x = 0) (x y z : A) :
    (x+z)+(y+z) = x+y := by rw [add_add_add_comm, ht, add_zero]

noncomputable def basisCode (b : BinBasis n) : LinCode FTwo n (Bin n) where
  word x := coordSpan b (suppS x)
  inj := (coord_inj b).comp (Function.LeftInverse.injective bits_supp)
  zero := by simp [suppS, coordSpan]
  two := bin_two
  shift x y z := by rw [coord_dist, coord_dist, ← supp_add, ← supp_add, two_shift bin_two]

theorem word_bits (b : BinBasis n) (s : Finset (Fin n)) :
    (basisCode b).word (bits s) = coordSpan b s := by simp [basisCode, supp_bits]

def FromBasis (C : LinCode FTwo n G) : Prop :=
  ∃ (b : BinBasis n) (e : Bin n ≃+ G), ∀ s : Finset (Fin n),
    C.word (e (bits s)) = coordSpan b s

def hasFull (C : LinCode FTwo n G) : Prop := ∃ x, C.word x = ⊤

omit [Fintype G] in
theorem derived_full (C : LinCode FTwo n G) (h : FromBasis C) : hasFull C := by
  obtain ⟨b,e,he⟩ := h
  refine ⟨e (bits univ), ?_⟩
  rw [he, coordSpan, Finset.coe_univ, Set.image_univ, b.span_eq]

def claim_18 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ b : BinBasis m,
    ∃ C : LinCode FTwo m (Bin m), Function.Bijective (bits (n := m)) ∧
      (∀ s : Finset (Fin m), C.word (bits s) = coordSpan b s) ∧
      (∀ s t : Finset (Fin m), bits (symmDiff s t) = bits s + bits t) ∧
      Fintype.card (Bin m) = 2^m ∧ hasFull C ∧
      ∀ i : Fin m, C.word (bits {i}) = Submodule.span FTwo {b i} ∧
        dimS (C.word (bits {i})) = 1

theorem prove_claim_18 : claim_18 := by
  intro m _ b
  refine ⟨basisCode b, ⟨Function.LeftInverse.injective supp_bits,
    Function.RightInverse.surjective bits_supp⟩, word_bits b, bits_add, bin_count m,
    derived_full _ ⟨b, AddEquiv.refl _, word_bits b⟩, ?_⟩
  intro i
  rw [word_bits, coord_card, card_singleton]
  simp [coordSpan]

abbrev Dual3 := Module.Dual FTwo (Bin 3)
noncomputable instance dual3ft : Fintype Dual3 :=
  Fintype.ofInjective (fun f : Dual3 => (fun x => f x)) (fun _ _ h => LinearMap.ext (congrFun h))

theorem dual3_size : Fintype.card Dual3 = 8 := by
  rw [Module.card_eq_pow_finrank (K := FTwo) (V := Dual3), ZMod.card]
  change 2 ^ finrank FTwo ((Bin 3) →ₗ[FTwo] FTwo) = 8
  rw [Module.finrank_linearMap, finrank_self, mul_one]
  simp [Bin, Ambient]

theorem dual3_two (f : Dual3) : f + f = 0 := by
  apply LinearMap.ext
  intro v
  exact CharTwo.add_self_eq_zero (f v)

theorem dual3_kernel {f : Dual3} (hf : f ≠ 0) : dimS (LinearMap.ker f) = 2 := by
  have nn : LinearMap.range f ≠ ⊥ := fun h => hf (LinearMap.range_eq_bot.mp h)
  have hm := (LinearMap.range f).finrank_le
  rw [finrank_self] at hm
  have hp : finrank FTwo (LinearMap.range f) ≠ 0 := fun h =>
    nn (Submodule.finrank_eq_zero.mp h)
  have hr := f.finrank_range_add_finrank_ker
  have h3 : finrank FTwo (Bin 3) = 3 := by simp [Bin, Ambient]
  have hh : finrank FTwo (LinearMap.range f) = 1 := by omega
  rw [h3, hh] at hr
  exact show finrank FTwo (LinearMap.ker f) = 2 by omega

theorem dual3_inj {f g : Dual3} (h : LinearMap.ker f = LinearMap.ker g) : f = g := by
  apply LinearMap.ext
  intro v
  have hz : f v = 0 ↔ g v = 0 := by
    change v ∈ LinearMap.ker f ↔ v ∈ LinearMap.ker g
    rw [h]
  rcases two_cases (f v) with a|a <;> rcases two_cases (g v) with b|b <;> simp_all

theorem all_planes (X : Space FTwo 3) (hx : dimS X = 2) :
    ∃! f : Dual3, f ≠ 0 ∧ LinearMap.ker f = X := by
  have h : X ≠ ⊤ := by intro he; rw [he, d_top] at hx; contradiction
  obtain ⟨f,hf,hk⟩ := X.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr h)
  have he : X = LinearMap.ker f :=
    Submodule.eq_of_le_of_finrank_eq hk (hx.trans (dual3_kernel hf).symm)
  exact ⟨f, ⟨hf, he.symm⟩, fun g hg => dual3_inj (hg.2.trans he)⟩

theorem planes_pair {f g : Dual3} (hf : f ≠ 0) (hg : g ≠ 0) (hne : f ≠ g) :
    LinearIndependent FTwo ![f,g] ∧ Function.Surjective (fun v => (f v, g v)) ∧
    dimS (LinearMap.ker f ⊓ LinearMap.ker g) = 1 := by
  have hi : LinearIndependent FTwo ![f,g] := by
    rw [linearIndependent_fin2]
    refine ⟨hg, ?_⟩
    intro a
    change a • g ≠ f
    rcases two_cases a with h|h
    · rw [h, zero_smul]; exact Ne.symm hf
    · rw [h, one_smul]; exact Ne.symm hne
  have a := dual3_kernel hf
  have b := dual3_kernel hg
  have hlt : LinearMap.ker f ⊓ LinearMap.ker g < LinearMap.ker f := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro h
    have hh := inf_eq_left.mp h
    exact hne (dual3_inj (Submodule.eq_of_le_of_finrank_eq hh (a.trans b.symm)))
  have h1 : dimS (LinearMap.ker f ⊓ LinearMap.ker g) < dimS (LinearMap.ker f) :=
    Submodule.finrank_lt_finrank_of_lt hlt
  have h2 := d_sup (LinearMap.ker f) (LinearMap.ker g)
  have h3 := d_mono (le_top : LinearMap.ker f ⊔ LinearMap.ker g ≤ ⊤)
  rw [d_top] at h3
  have hi1 : dimS (LinearMap.ker f ⊓ LinearMap.ker g) = 1 := by omega
  refine ⟨hi, ?_, hi1⟩
  change Function.Surjective ⇑(f.prod g)
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  have hr := (f.prod g).finrank_range_add_finrank_ker
  rw [LinearMap.ker_prod, show finrank FTwo (Bin 3) = 3 by simp [Bin, Ambient]] at hr
  rw [Module.finrank_prod, finrank_self]
  rw [show finrank FTwo ↥(LinearMap.ker f ⊓ LinearMap.ker g) = 1 from hi1] at hr
  omega

noncomputable def planeWord (f : Dual3) : Space FTwo 3 :=
  if f = 0 then ⊥ else LinearMap.ker f

theorem plane_dim {f : Dual3} (hf : f ≠ 0) : dimS (planeWord f) = 2 := by
  simp [planeWord, hf, dual3_kernel hf]

theorem plane_dist {f g : Dual3} (h : f ≠ g) : ds (planeWord f) (planeWord g) = 2 := by
  have hz : planeWord 0 = ⊥ := by simp [planeWord]
  by_cases hf : f = 0
  · subst f
    rw [hz, ds_comm, ds_bot, plane_dim (Ne.symm h)]
  by_cases hg : g = 0
  · subst g
    rw [hz, ds_bot, plane_dim h]
  rw [ds, plane_dim hf, plane_dim hg]
  simp [planeWord, hf, hg, (planes_pair hf hg h).2.2]

def equidist (C : LinCode K n G) (d : ℕ) : Prop :=
  ∀ x y : G, x ≠ y → ds (C.word x) (C.word y) = d

noncomputable def makeEqui (W : G → Space K n) (d : ℕ)
    (hd : 0 < d) (hz : W 0 = ⊥) (ht : ∀ x : G, x+x = 0)
    (he : ∀ x y, x ≠ y → ds (W x) (W y) = d) : LinCode K n G where
  word := W
  inj := by
    intro x y h
    by_contra hne
    have h1 := he x y hne
    rw [h, ds_self] at h1
    omega
  zero := hz
  two := ht
  shift x y z := by
    by_cases h : x = y
    · subst y; rw [ds_self, ds_self]
    rw [he x y h, he _ _ (fun hh => h (add_right_cancel hh))]

noncomputable def fanoCode : LinCode FTwo 3 Dual3 :=
  makeEqui planeWord 2 (by norm_num) (by simp [planeWord]) dual3_two
    (fun _ _ h => plane_dist h)

theorem fano_range (X : Space FTwo 3) :
    X ∈ Set.range fanoCode.word ↔ X = ⊥ ∨ dimS X = 2 := by
  constructor
  · rintro ⟨f,rfl⟩
    by_cases h : f = 0
    · exact Or.inl (h ▸ fanoCode.zero)
    exact Or.inr (plane_dim h)
  · rintro (rfl | h)
    · exact ⟨0, fanoCode.zero⟩
    obtain ⟨f,⟨hf,hk⟩,_⟩ := all_planes X h
    exact ⟨f, by change planeWord f = X; simp [planeWord, hf, hk]⟩

theorem fano_nonfull : ¬ hasFull fanoCode := by
  rintro ⟨f,h⟩
  have hm := (fano_range ⊤).mp ⟨f,h⟩
  rcases hm with hm|hm
  · have ht := congrArg dimS hm
    rw [d_top, d_bot] at ht
    contradiction
  rw [d_top] at hm
  contradiction

def claim_19 : Prop :=
  (∀ f : Dual3, f ≠ 0 → dimS (LinearMap.ker f) = 2) ∧
  (∀ f g : Dual3, f ≠ 0 → g ≠ 0 → LinearMap.ker f = LinearMap.ker g → f = g) ∧
  (∀ X : Space FTwo 3, dimS X = 2 → ∃! f : Dual3, f ≠ 0 ∧ LinearMap.ker f = X) ∧
  (univ.erase (0 : Dual3)).card = 7 ∧
  (∀ f g : Dual3, f ≠ 0 → g ≠ 0 → f ≠ g →
    LinearIndependent FTwo ![f,g] ∧ Function.Surjective (fun v => (f v, g v)) ∧
    dimS (LinearMap.ker f ⊓ LinearMap.ker g) = 1 ∧
    ds (LinearMap.ker f) (LinearMap.ker g) = 2)

theorem prove_claim_19 : claim_19 := by
  refine ⟨fun _ hf => dual3_kernel hf, fun _ _ _ _ h => dual3_inj h, all_planes, ?_, ?_⟩
  · rw [card_erase_of_mem (mem_univ _), card_univ, dual3_size]
  intro f g hf hg h
  obtain ⟨a,b,c⟩ := planes_pair hf hg h
  exact ⟨a,b,c,by rw [ds,dual3_kernel hf,dual3_kernel hg,c]⟩

def claim_20 : Prop :=
  (∀ f : Dual3, fanoCode.word f = if f = 0 then ⊥ else LinearMap.ker f) ∧
  Function.Bijective (Set.rangeFactorization fanoCode.word) ∧
  (∀ f : Dual3, fanoCode.word (0 + f) = fanoCode.word f) ∧
  (∀ f g : Dual3, f ≠ 0 → g ≠ 0 → f ≠ g → fanoCode.word (f+g) = LinearMap.ker (f+g)) ∧
  (∀ f : Dual3, f ≠ 0 → ds ⊥ (fanoCode.word f) = 2) ∧
  equidist fanoCode 2 ∧ Fintype.card Dual3 = 8 ∧ Fintype.card Dual3 = 2^3 ∧
  (∀ f : Dual3, dimS (fanoCode.word f) ≠ 1) ∧ ¬ hasFull fanoCode ∧ ¬ FromBasis fanoCode

theorem prove_claim_20 : claim_20 := by
  refine ⟨fun f => rfl, ⟨fun f g h => fanoCode.inj (congrArg Subtype.val h),
    Set.rangeFactorization_surjective⟩, fun f => by rw [zero_add], ?_, ?_,
    fun _ _ h => plane_dist h, dual3_size, dual3_size, ?_, fano_nonfull,
    fun h => fano_nonfull (derived_full _ h)⟩
  · intro f g hf hg h
    have hn : f+g ≠ 0 := fun hh => h (add_right_cancel (hh.trans (dual3_two g).symm))
    change planeWord (f+g) = _
    simp [planeWord, hn]
  · intro f hf
    rw [ds_comm, ds_bot]
    exact plane_dim hf
  · intro f
    by_cases h : f = 0
    · rw [h, fanoCode.zero, d_bot]; decide
    change dimS (planeWord f) ≠ 1
    rw [plane_dim h]
    decide

def claim_21 : Prop := ∀ f : Dual3, addOrderOf f = 2

theorem refute_claim_21 : ¬ claim_21 := by
  intro h
  have ht := h 0
  rw [addOrderOf_zero] at ht
  contradiction

theorem fanoNonzeroOrder (f : Dual3) (hf : f ≠ 0) : addOrderOf f = 2 := by
  exact addOrderOf_eq_prime (by rw [two_smul, dual3_two]) hf

noncomputable abbrev FanoPt := Set.range fanoCode.word

noncomputable def fanoEquiv : Dual3 ≃ FanoPt :=
  Equiv.ofBijective (Set.rangeFactorization fanoCode.word) prove_claim_20.2.1

noncomputable def fanoAdd (x y : FanoPt) : FanoPt :=
  fanoEquiv (fanoEquiv.symm x + fanoEquiv.symm y)

def claim_22 : Prop :=
    Function.Bijective fanoEquiv ∧ Nat.card FanoPt = 8 ∧ (fanoEquiv 0).val = ⊥ ∧
    (∀ f g : Dual3, fanoAdd (fanoEquiv f) (fanoEquiv g) = fanoEquiv (f+g)) ∧
    (∀ x : FanoPt, fanoAdd (fanoEquiv 0) x = x ∧ fanoAdd x x = fanoEquiv 0) ∧
    (∀ x y : FanoPt, fanoAdd x y = fanoAdd y x) ∧
    (∀ x y z : FanoPt, fanoAdd (fanoAdd x y) z = fanoAdd x (fanoAdd y z))

theorem prove_claim_22 : claim_22 := by
  refine ⟨fanoEquiv.bijective,?_,fanoCode.zero,?_,?_,?_,?_⟩
  · rw [← Nat.card_congr fanoEquiv,Nat.card_eq_fintype_card,dual3_size]
  · intro f g
    simp [fanoAdd]
  · intro x
    simp [fanoAdd,dual3_two]
  · intro x y
    rw [fanoAdd,fanoAdd,add_comm]
  intro x y z
  simp [fanoAdd,add_assoc]

omit [Fintype G] in
theorem equi_dim {C : LinCode K n G} {d : ℕ} (he : equidist C d) {x : G} (hx : x ≠ 0) :
    dimS (C.word x) = d := by
  simpa only [C.zero, ds_bot] using he x 0 hx

omit [Fintype G] in
theorem equi_overlap {C : LinCode K n G} {d : ℕ} (he : equidist C d)
    {x y : G} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    2 * dimS (C.word x ⊓ C.word y) = d := by
  have a := d_compat (C.word x) (C.word y)
  rw [he x y hxy, equi_dim he hx, equi_dim he hy] at a
  omega

theorem equi_data {C : LinCode K n G} {d : ℕ} (he : equidist C d)
    (hc : 2 < Fintype.card G) : 0 < d ∧ Even d := by
  obtain ⟨x,hx⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card G) 0
  have hn : 1 < (univ.erase (0:G)).card := by
    rw [card_erase_of_mem (mem_univ _), card_univ]
    omega
  obtain ⟨y,hy,hyx⟩ := Finset.exists_mem_ne hn x
  have hd := equi_overlap he (mem_erase.mp hy).1 hx hyx
  have hx' := equi_dim he hx
  constructor
  · by_contra! hz
    exact hx (C.inj (((d_zero _).mp (hx'.trans (by omega))).trans C.zero.symm))
  · rw [Nat.even_iff]; omega

theorem dot_ind_total (X : Space FTwo n) :
    (fun _ : Bin n => (1:ℝ)) ⬝ᵥ indic X = 2^dimS X := by
  simpa only [dotProduct, one_mul] using sum_ind X

theorem dot_ind_bot (X : Space FTwo n) :
    indic (⊥ : Space FTwo n) ⬝ᵥ indic X = 1 := by
  simp [inner_ind, d_bot]

theorem all_ind_zero (C : LinCode FTwo n G) (hc : Fintype.card G = 2^n)
    (u : Bin n → ℝ) (hu : ∀ x, u ⬝ᵥ indic (C.word x) = 0) : u = 0 := by
  obtain ⟨b,hb⟩ := (equality_ind C).mp hc
  have ht (x) : u ⬝ᵥ b x = 0 := by rw [congrFun hb x, hu]
  apply dotProduct_self_eq_zero.mp
  conv => rhs; rw [← Finset.sum_const_zero (s := (univ : Finset G)) (M := ℝ)]
  conv => lhs; arg 2; rw [← b.sum_repr u]
  simp only [dotProduct_sum, dotProduct_smul, ht, smul_zero]

noncomputable def countInd (C : LinCode FTwo n G) : Bin n → ℝ :=
  ∑ x, indic (C.word x)

theorem mass_ind {C : LinCode FTwo n G} {d : ℕ} (he : equidist C d) :
    ∑ v, countInd C v = 1 + ((Fintype.card G:ℝ)-1) * 2^d := by
  simp only [countInd, Finset.sum_apply]
  rw [sum_comm, ← add_sum_erase _ _ (mem_univ (0:G)), C.zero, sum_ind, d_bot, pow_zero]
  congr 1
  calc
    _ = ∑ _x ∈ univ.erase (0:G), (2:ℝ)^d := by
      apply sum_congr rfl
      intro x hx
      rw [sum_ind, equi_dim he (mem_erase.mp hx).1]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ,
        Nat.cast_sub (Fintype.card_pos_iff.mpr inferInstance), Nat.cast_one]

theorem incidence_zero (C : LinCode FTwo n G) :
    countInd C ⬝ᵥ indic (C.word 0) = Fintype.card G := by
  simp [countInd, C.zero, sum_dotProduct, inner_ind, d_bot]

theorem incidence_nonzero {C : LinCode FTwo n G} {d : ℕ} (he : equidist C d)
    {x : G} (hx : x ≠ 0) :
    countInd C ⬝ᵥ indic (C.word x) =
      1 + 2^d + ((Fintype.card G : ℝ) - 2) * 2^(d/2) := by
  have hmem : x ∈ univ.erase (0:G) := mem_erase.mpr ⟨hx, mem_univ _⟩
  rw [countInd, sum_dotProduct, ← add_sum_erase _ _ (mem_univ (0:G)), C.zero, dot_ind_bot,
    ← add_sum_erase _ _ hmem, inner_ind, inf_idem, equi_dim he hx, add_assoc]
  congr 2
  calc
    _ = ∑ _y ∈ (univ.erase (0:G)).erase x, (2:ℝ)^(d/2) := by
      apply sum_congr rfl
      intro y hy
      obtain ⟨hyx,hy0⟩ := mem_erase.mp hy
      have hi := equi_overlap he (mem_erase.mp hy0).1 hx hyx
      rw [inner_ind, show dimS (C.word y ⊓ C.word x) = d/2 by omega]
    _ = _ := by
      have hc : 0 < (univ.erase (0:G)).card := card_pos.mpr ⟨x,hmem⟩
      rw [card_erase_of_mem (mem_univ _), card_univ] at hc
      rw [sum_const, nsmul_eq_mul, card_erase_of_mem hmem, card_erase_of_mem (mem_univ _),
        card_univ, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring

theorem equi_mass_law {C : LinCode FTwo n G} {d : ℕ} (he : equidist C d)
    (hc : Fintype.card G = 2^n) (hn : 2 ≤ n) :
    (2:ℝ)^n + (2^d - 1:ℝ)^2 = 1 + 2^d + ((2:ℝ)^n - 2) * 2^(d/2) := by
  have ht : 2 < Fintype.card G := by
    rw [hc]; have := Nat.pow_le_pow_right (by decide : 0 < 2) hn; omega
  have hd := (equi_data he ht).1
  let B : ℝ := 1 + 2^d + ((2:ℝ)^n - 2) * 2^(d/2)
  let r : ℝ := (B - 2^n) / (2^d - 1)
  let u : Bin n → ℝ := (fun _ => (1:ℝ))
  let w : Bin n → ℝ := r • u + ((2:ℝ)^n - r) • indic (⊥ : Space FTwo n)
  have hr : r * (2^d - 1) = B - (2:ℝ)^n :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) hd.ne').ne')
  have hF : countInd C = w := by
    apply sub_eq_zero.mp
    apply all_ind_zero C hc
    intro y
    rw [sub_dotProduct, sub_eq_zero]
    unfold w u
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, dot_ind_total, dot_ind_bot,
      smul_eq_mul, smul_eq_mul]
    by_cases hy : y = 0
    · subst y
      rw [incidence_zero, hc, C.zero, d_bot]
      push_cast
      ring
    rw [incidence_nonzero he hy, hc, equi_dim he hy]
    push_cast
    unfold B at hr
    linarith
  have hw : ∑ v, w v = r * (2:ℝ)^n + ((2:ℝ)^n - r) := by
    simp only [w, u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, sum_add_distrib,
      sum_const, card_univ, bin_count, nsmul_eq_mul, ← Finset.mul_sum, sum_ind, d_bot, pow_zero]
    push_cast
    ring
  have hm := mass_ind he
  rw [hF, hw, hc] at hm
  push_cast at hm
  have hp : 1 < (2:ℝ)^n := one_lt_pow₀ (by norm_num) (by omega)
  have heq : r = 2^d - 1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hp.ne')
    linarith
  rw [heq] at hr
  change _ = B
  linarith

theorem equi_parameters {C : LinCode FTwo n G} {d : ℕ} (he : equidist C d)
    (hc : Fintype.card G = 2^n) (hn : 2 ≤ n) : n = 3 ∧ d = 2 := by
  have ht : 2 < Fintype.card G := by
    rw [hc]; have := Nat.pow_le_pow_right (by decide : 0 < 2) hn; omega
  obtain ⟨hd,hde⟩ := equi_data he ht
  have hp : d/2 ≠ 0 := by rw [Nat.even_iff] at hde; omega
  let a : ℕ := 2^(d/2)
  have ha : 1 < a := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hp
  have ha' : (1:ℝ) < a := by exact_mod_cast ha
  have ha2 : (2:ℝ)^d = (a:ℝ)^2 := by
    unfold a
    push_cast
    rw [← pow_mul, mul_comm (d/2), Nat.two_mul_div_two_of_even hde]
  have h1 := equi_mass_law he hc hn
  rw [ha2, show (2:ℝ)^(d/2) = a by simp [a]] at h1
  have h2 : (2:ℝ)^n = (a:ℝ) * (a+2) * ((a:ℝ)-1) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr ha'.ne')
    linarith
  have h3 : 2^n = a*(a+2)*(a-1) := by
    have hr : (2:ℝ)^n = (a:ℝ) * (a+2) * ((↑(a-1:ℕ)):ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; exact h2
    exact_mod_cast hr
  have heven : Even a := Nat.even_pow.mpr ⟨even_two,hp⟩
  have hodd : Odd (a-1) := by rw [Nat.even_iff] at heven; rw [Nat.odd_iff]; omega
  have dvd : a-1 ∣ 2^n := by rw [h3]; exact dvd_mul_left _ _
  have h4 := ((Nat.coprime_two_right.mpr hodd).pow_right n).eq_one_of_dvd dvd
  have heq : a = 2 := by omega
  have h5 : d/2 = 1 := Nat.pow_right_injective (by decide : 2 ≤ 2) (by simpa [a] using heq)
  rw [heq] at h3
  exact ⟨Nat.pow_right_injective (by decide : 2 ≤ 2) h3, by rw [Nat.even_iff] at hde; omega⟩

def claim_23 : Prop :=
  (∀ m : ℕ, 2 ≤ m → ∀ (A : Type) [AddCommGroup A] [Fintype A]
      (C : LinCode FTwo m A) (d : ℕ), equidist C d → Fintype.card A = 2^m →
      m = 3 ∧ d = 2) ∧
  (∀ (A : Type) [AddCommGroup A] [Fintype A] (C : LinCode FTwo 3 A) (d : ℕ),
    equidist C d → Fintype.card A = 2^3 → Set.range C.word = Set.range fanoCode.word)

theorem prove_claim_23 : claim_23 := by
  refine ⟨fun _ hn _ _ _ _ _ he hc => equi_parameters he hc hn, ?_⟩
  intro A _ _ C d he hc
  have hd := (equi_parameters he hc (by decide)).2
  apply Set.eq_of_subset_of_ncard_le _ _ (Set.finite_range _)
  · rintro X ⟨x,rfl⟩
    apply (fano_range _).mpr
    by_cases hx : x = 0
    · rw [hx,C.zero]; exact Or.inl rfl
    exact Or.inr ((equi_dim he hx).trans hd)
  · rw [Set.ncard_range_of_injective C.inj, Set.ncard_range_of_injective fanoCode.inj,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, dual3_size, hc]
    decide

omit [Fintype G] in
theorem complement_pair {C : LinCode K n G} {t : G} (ht : C.word t = ⊤) (x : G) :
    IsCompl (C.word x) (C.word (x+t)) ∧
    dimS (C.word x) + dimS (C.word (x+t)) = n := by
  have ht1 := dim_sum_code C x t
  rw [ht, ds, d_top, inf_top_eq] at ht1
  have hl := d_mono (le_top : C.word x ≤ ⊤)
  rw [d_top] at hl
  have he : dimS (C.word x) + dimS (C.word (x+t)) = n := by omega
  have hd : ds (C.word x) (C.word (x+t)) = n := by
    rw [← dim_sum_code, ← add_assoc, C.two, zero_add, ht, d_top]
  have ha := d_compat (C.word x) (C.word (x+t))
  have hi : dimS (C.word x ⊓ C.word (x+t)) = 0 := by omega
  have hs := d_sup (C.word x) (C.word (x+t))
  have htop : C.word x ⊔ C.word (x+t) = ⊤ :=
    Submodule.eq_of_le_of_finrank_eq le_top
      (show dimS (C.word x ⊔ C.word (x+t)) = dimS ⊤ by rw [d_top]; omega)
  exact ⟨⟨disjoint_iff.mpr ((d_zero _).mp hi), codisjoint_iff.mpr htop⟩, he⟩

omit [Fintype G] in
theorem split_word {C : LinCode K n G} {t : G} (ht : C.word t = ⊤) (x y : G) :
    (C.word y ⊓ C.word x) ⊔ (C.word y ⊓ C.word (x+t)) = C.word y := by
  have he := (complement_pair ht x).2
  have hf := (complement_pair ht (y+x)).2
  rw [dim_sum_code C y x, add_assoc y x, dim_sum_code C y (x+t)] at hf
  have h0 := d_compat (C.word y) (C.word x)
  have h1 := d_compat (C.word y) (C.word (x+t))
  have hs := d_sup (C.word y ⊓ C.word x) (C.word y ⊓ C.word (x+t))
  have hbot : (C.word y ⊓ C.word x) ⊓ (C.word y ⊓ C.word (x+t)) = ⊥ :=
    le_bot_iff.mp (le_trans (inf_le_inf inf_le_right inf_le_right)
      ((complement_pair ht x).1.inf_eq_bot.le))
  rw [hbot, d_bot] at hs
  apply Submodule.eq_of_le_of_finrank_eq (sup_le inf_le_left inf_le_left)
  change dimS ((C.word y ⊓ C.word x) ⊔ (C.word y ⊓ C.word (x+t))) = dimS (C.word y)
  omega

omit [Fintype G] in
theorem split_mem {C : LinCode K n G} {t x : G} (ht : C.word t = ⊤) {a b : Ambient K n}
    (ha : a ∈ C.word x) (hb : b ∈ C.word (x+t)) (y : G) (h : a+b ∈ C.word y) :
    a ∈ C.word y ∧ b ∈ C.word y := by
  rw [← split_word ht x y] at h
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp h
  have hdiff : a-u = v-b := by rw [sub_eq_sub_iff_add_eq_add, add_comm v u, he]
  have hz : a-u = 0 := (Submodule.disjoint_def.mp (complement_pair ht x).1.disjoint)
    _ ((C.word x).sub_mem ha hu.2) (by rw [hdiff]; exact (C.word (x+t)).sub_mem hv.2 hb)
  have h1 : a = u := sub_eq_zero.mp hz
  have h2 : v = b := sub_eq_zero.mp (hdiff.symm.trans hz)
  exact ⟨h1.symm ▸ hu.1, h2 ▸ hv.1⟩

def simultaneous (C : LinCode FTwo n G) (t : G) (s : Finset G) : Set (Bin n) :=
  {v | ∀ x ∈ s, v ∈ C.word x ∨ v ∈ C.word (x+t)}

omit [Fintype G] in
theorem all_span {C : LinCode FTwo n G} {t : G} (ht : C.word t = ⊤) (s : Finset G) :
    Submodule.span FTwo (simultaneous C t s) = ⊤ := by
  induction s using Finset.induction_on with
  | empty => simp [simultaneous]
  | @insert x s hx ih =>
    apply top_unique
    rw [← ih]
    apply Submodule.span_le.mpr
    intro v hv
    have hU : v ∈ C.word x ⊔ C.word (x+t) := by
      rw [(complement_pair ht x).1.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hU
    apply Submodule.add_mem
    · apply Submodule.subset_span
      intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact Or.inl ha
      rcases hv y hy with h|h
      · exact Or.inl (split_mem ht ha hb y h).1
      · exact Or.inr (split_mem ht ha hb (y+t) h).1
    · apply Submodule.subset_span
      intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact Or.inr hb
      rcases hv y hy with h|h
      · exact Or.inl (split_mem ht ha hb y h).2
      · exact Or.inr (split_mem ht ha hb (y+t) h).2

theorem simultaneous_basis {C : LinCode FTwo n G} {t : G} (ht : C.word t = ⊤) :
    ∃ b : BinBasis n, ∀ (i : Fin n) (x : G), b i ∈ C.word x ∨ b i ∈ C.word (x+t) := by
  obtain ⟨s,hs,hs',hli⟩ := exists_linearIndependent FTwo (simultaneous C t univ)
  rw [all_span ht] at hs'
  have hspan : ⊤ ≤ Submodule.span FTwo (Set.range (Subtype.val : s → Bin n)) := by
    simpa only [Subtype.range_coe] using hs'.ge
  let b0 := Basis.mk hli hspan
  have hcard : Fintype.card s = n := by
    rw [← finrank_eq_card_basis b0]
    simp [Bin, Ambient]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨b0.reindex e, fun i x => ?_⟩
  rw [Basis.reindex_apply]
  change b0 (e.symm i) ∈ C.word x ∨ b0 (e.symm i) ∈ C.word (x+t)
  simp only [b0, Basis.mk_apply]
  exact hs (e.symm i).property x (mem_univ x)

omit [Fintype G] in
theorem disjoint_add_word (C : LinCode K n G) {x y : G} (h : C.word x ⊓ C.word y = ⊥) :
    C.word (x+y) = C.word x ⊔ C.word y := by
  have hxy : dimS (C.word (x+y)) = dimS (C.word x) + dimS (C.word y) := by
    rw [dim_sum_code, ds, h, d_bot]
    simp
  have hsub : ∀ u v : G, dimS (C.word (u+v)) = dimS (C.word u) + dimS (C.word v) →
      C.word u ≤ C.word (u+v) := by
    intro u v hv
    have hd := d_compat (C.word u) (C.word (u+v))
    rw [← dim_sum_code, ← add_assoc, C.two, zero_add] at hd
    apply inf_eq_left.mp
    exact Submodule.eq_of_le_of_finrank_eq inf_le_left
      (show dimS (C.word u ⊓ C.word (u+v)) = dimS (C.word u) by omega)
  have a := hsub x y hxy
  have b : C.word y ≤ C.word (x+y) := by
    rw [add_comm x y]
    apply hsub
    rw [add_comm y x, hxy, add_comm]
  have hs := d_sup (C.word x) (C.word y)
  rw [h, d_bot] at hs
  symm
  exact Submodule.eq_of_le_of_finrank_eq (sup_le a b)
    (show dimS (C.word x ⊔ C.word y) = dimS (C.word (x+y)) by omega)

theorem simultaneous_coords {C : LinCode FTwo n G} {t : G} (ht : C.word t = ⊤) :
    ∃ (b : BinBasis n) (f : G → Finset (Fin n)), ∀ x, C.word x = coordSpan b (f x) := by
  obtain ⟨b,hb⟩ := simultaneous_basis ht
  let f : G → Finset (Fin n) := fun x => univ.filter (fun i => b i ∈ C.word x)
  have hle (x) : coordSpan b (f x) ≤ C.word x := by
    apply Submodule.span_le.mpr
    rintro v ⟨i,hi,rfl⟩
    exact (mem_filter.mp hi).2
  refine ⟨b,f,fun x => ?_⟩
  have hun : f x ∪ f (x+t) = univ := by
    ext i
    simp [f, hb i x]
  have hcard := card_union_add_card_inter (f x) (f (x+t))
  rw [hun, card_univ, Fintype.card_fin] at hcard
  have a := d_mono (hle x)
  have d := d_mono (hle (x+t))
  rw [coord_card] at a d
  have hc := (complement_pair ht x).2
  symm
  exact Submodule.eq_of_le_of_finrank_eq (hle x)
    (show dimS (coordSpan b (f x)) = dimS (C.word x) by rw [coord_card]; omega)

omit [Fintype G] in
theorem additive_coords {C : LinCode FTwo n G} {b : BinBasis n} (g : Finset (Fin n) → G)
    (hg : ∀ s, C.word (g s) = coordSpan b s) (s t : Finset (Fin n)) :
    g (symmDiff s t) = g s + g t := by
  have hex (u : Finset (Fin n)) : g u = ∑ i ∈ u, g {i} := by
    induction u using Finset.induction_on with
    | empty =>
      apply C.inj
      rw [hg, sum_empty, C.zero]
      simp [coordSpan]
    | @insert i u hi ih =>
      rw [sum_insert hi, ← ih]
      have hd : C.word (g {i}) ⊓ C.word (g u) = ⊥ := by
        rw [hg, hg, coord_inf, show ({i} : Finset (Fin n)) ∩ u = ∅ by
          ext j; simp; rintro rfl; exact hi]
        simp [coordSpan]
      apply C.inj
      rw [disjoint_add_word C hd, hg, hg, hg, Finset.insert_eq]
      simp only [coordSpan, coe_union, Set.image_union, Submodule.span_union]
  rw [hex (symmDiff s t), hex s, hex t, ← sum_union_inter, symmDiff_eq_sup_sdiff_inf]
  change ∑ i ∈ ((s ∪ t) \ (s ∩ t)), g {i} = _
  rw [sum_sdiff_eq_sub inter_subset_union, sub_eq_add_neg,
    neg_eq_of_add_eq_zero_left (C.two _)]

theorem derived_at_equality (C : LinCode FTwo n G) (ht : hasFull C)
    (hc : Fintype.card G = 2^n) : FromBasis C := by
  obtain ⟨t,ht⟩ := ht
  obtain ⟨b,f,hf⟩ := simultaneous_coords ht
  have hfi : Function.Injective f := by
    intro x y he
    apply C.inj
    rw [hf, hf, he]
  have hfb : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfi, by simp [hc]⟩
  let g := (Equiv.ofBijective f hfb).symm
  have hg (s : Finset (Fin n)) : C.word (g s) = coordSpan b s := by
    rw [hf, show f (g s) = s from (Equiv.ofBijective f hfb).apply_symm_apply s]
  let ef : Bin n ≃ Finset (Fin n) := ⟨suppS,bits,bits_supp,supp_bits⟩
  let e : Bin n ≃+ G := {
    toEquiv := ef.trans g
    map_add' := by
      intro x y
      change g (suppS (x+y)) = g (suppS x) + g (suppS y)
      rw [supp_add, additive_coords g hg] }
  refine ⟨b,e,fun s => ?_⟩
  change C.word (g (suppS (bits s))) = _
  rw [supp_bits, hg]

def claim_24 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (A : Type) [AddCommGroup A] [Fintype A] (C : LinCode FTwo m A),
    (∀ t : A, C.word t = ⊤ → ∀ x : A,
      IsCompl (C.word x) (C.word (x+t)) ∧ dimS (C.word x) + dimS (C.word (x+t)) = m) ∧
    (hasFull C → Fintype.card A = 2^m → FromBasis C)

theorem prove_claim_24 : claim_24 := by
  intro m _ A _ _ C
  exact ⟨fun _ ht => complement_pair ht, derived_at_equality C⟩

noncomputable def pairEmbed (a : Ambient K 6) : K × K →ₗ[K] Ambient K 8 where
  toFun p := Fin.cons p.1 (Fin.cons p.2 (fun i => p.2 * a i))
  map_add' p q := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · simp
    · simp
    · simp [add_mul]
  map_smul' c p := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · simp
    · simp
    · simp [mul_assoc]

theorem pair_left (a : Ambient K 6) (p : K × K) : pairEmbed a p 0 = p.1 := by
  simp [pairEmbed]

theorem pair_right (a : Ambient K 6) (p : K × K) :
    pairEmbed a p (Fin.succ (0 : Fin 7)) = p.2 := by simp [pairEmbed]

theorem pair_other (a : Ambient K 6) (p : K × K) (i : Fin 6) :
    pairEmbed a p i.succ.succ = p.2 * a i := by simp [pairEmbed]

theorem pair_inj (a : Ambient K 6) : Function.Injective (pairEmbed a) := by
  intro p q h
  exact Prod.ext (by rw [← pair_left a, ← pair_left a q, h])
    (by rw [← pair_right a, ← pair_right a q, h])

noncomputable def pencil (a : Ambient K 6) := LinearMap.range (pairEmbed a)
theorem pencil_dim (a : Ambient K 6) : dimS (pencil a) = 2 := by
  rw [dimS, pencil, LinearMap.finrank_range_of_inj (pair_inj a), Module.finrank_prod, finrank_self]

theorem pencil_ne {a b : Ambient K 6} (h : a ≠ b) : pencil a ≠ pencil b := by
  intro he
  have hm : pairEmbed a (0,1) ∈ pencil b := by
    rw [← he]
    exact ⟨_,rfl⟩
  obtain ⟨p,hp⟩ := hm
  have hr : p.2 = 1 := by rw [← pair_right b, hp, pair_right]
  apply h
  funext i
  have eq := congrFun hp i.succ.succ
  simpa only [pair_other, hr, one_mul] using eq.symm

theorem pencil_inter {a b : Ambient K 6} (h : a ≠ b) : dimS (pencil a ⊓ pencil b) = 1 := by
  have hle := d_mono (inf_le_left : pencil a ⊓ pencil b ≤ pencil a)
  rw [pencil_dim] at hle
  have h2 : dimS (pencil a ⊓ pencil b) ≠ 2 := by
    intro hh
    have ha : pencil a ⊓ pencil b = pencil a :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (hh.trans (pencil_dim _).symm)
    have hb : pencil a ⊓ pencil b = pencil b :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right (hh.trans (pencil_dim _).symm)
    exact pencil_ne h (ha.symm.trans hb)
  have h0 : dimS (pencil a ⊓ pencil b) ≠ 0 := by
    intro hh
    have hm : pairEmbed a (1,0) ∈ pencil a ⊓ pencil b := by
      refine ⟨⟨_,rfl⟩, ⟨(1,0), ?_⟩⟩
      simp [pairEmbed]
    rw [(d_zero _).mp hh, Submodule.mem_bot] at hm
    have e := congrFun hm 0
    rw [pair_left, Pi.zero_apply] at e
    exact one_ne_zero e
  omega

noncomputable def pencilWord (f : Bin 9 ↪ Ambient K 6) (x : Bin 9) : Space K 8 :=
  if x = 0 then ⊥ else pencil (f x)

theorem pencil_dist (f : Bin 9 ↪ Ambient K 6) (x y : Bin 9) (h : x ≠ y) :
    ds (pencilWord f x) (pencilWord f y) = 2 := by
  by_cases hx : x = 0
  · subst x
    rw [ds_comm]
    simp [pencilWord, Ne.symm h, ds_bot, pencil_dim]
  by_cases hy : y = 0
  · subst y
    simp [pencilWord, h, ds_bot, pencil_dim]
  simp [pencilWord, hx, hy, ds, pencil_dim, pencil_inter (f.injective.ne h)]

def claim_25 : Prop :=
  ∀ (L : Type) [Field L] [Fintype L], 2 < Fintype.card L →
    ∃ m : ℕ, 0 < m ∧ ∃ (A : Type) (_ : AddCommGroup A) (_ : Fintype A)
      (C : LinCode L m A), (∃ d : ℕ, equidist C d) ∧ 2^m < Fintype.card A

theorem prove_claim_25 : claim_25 := by
  intro L _ _ hL
  have h : Fintype.card (Bin 9) ≤ Fintype.card (Ambient L 6) := by
    rw [bin_count, Fintype.card_fun, Fintype.card_fin]
    exact le_trans (by decide : 2^9 ≤ (3:ℕ)^6) (Nat.pow_le_pow_left hL _)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨8, by decide, Bin 9, inferInstance, inferInstance,
    makeEqui (pencilWord f) 2 (by decide) (by simp [pencilWord]) bin_two (pencil_dist f),
    ⟨2,pencil_dist f⟩, by rw [bin_count]; decide⟩

noncomputable def baseChange (e : FTwo ≃+* K) (m : ℕ) : Bin m ≃ Ambient K m where
  toFun v i := e (v i)
  invFun v i := e.symm (v i)
  left_inv v := by ext; simp
  right_inv v := by ext; simp

noncomputable def baseMap (e : FTwo ≃+* K) (m : ℕ) : Bin m →ₛₗ[e.toRingHom] Ambient K m where
  toFun := baseChange e m
  map_add' v w := by ext; simp [baseChange]
  map_smul' c v := by ext; simp [baseChange]

theorem binary_universal [Fintype K] (hk : Fintype.card K = 2)
    (hn : 0 < n) (C : LinCode K n G) : Fintype.card G ≤ 2^n := by
  let e := ZMod.ringEquivOfPrime K Nat.prime_two hk
  let E := baseChange e n
  let f := baseMap e n
  let _ : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  have hdim (X : Space K n) : dimS (Submodule.comap f X) = dimS X := by
    let u : ↥(Submodule.comap f X) ≃ ↥X :=
      E.subtypeEquiv (p := fun v => v ∈ Submodule.comap f X)
        (q := fun v => v ∈ X) (fun _ => Iff.rfl)
    have hs := Fintype.card_congr u
    rw [space_size, Module.card_eq_pow_finrank (K := K) (V := X), hk] at hs
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) hs
  have hdist (X Y : Space K n) : ds (Submodule.comap f X) (Submodule.comap f Y) = ds X Y := by
    rw [ds, ← Submodule.comap_inf, hdim, hdim, hdim, ds]
  have hf : Function.Injective (Submodule.comap f) :=
    Submodule.comap_injective_of_surjective (f := f) E.surjective
  let D : LinCode FTwo n G := {
    word := fun x => Submodule.comap f (C.word x)
    inj := hf.comp C.inj
    zero := by rw [C.zero, Submodule.comap_bot, LinearMap.ker_eq_bot]; exact E.injective
    two := C.two
    shift := fun x y z => by rw [hdist, hdist, C.shift x y z] }
  exact prove_claim_16 n hn G D

def claim_26 : Prop :=
  ∀ (L : Type) [Field L] [Fintype L],
    (∀ m : ℕ, 0 < m → ∀ (A : Type) [AddCommGroup A] [Fintype A] (_ : LinCode L m A),
      Fintype.card A ≤ 2^m) ↔ Fintype.card L = 2

theorem prove_claim_26 : claim_26 := by
  intro L _ _
  constructor
  · intro h
    by_contra hs
    have ht : 2 < Fintype.card L := by have := Fintype.one_lt_card (α := L); omega
    obtain ⟨m,hm,A,ag,ft,C,_,hc⟩ := prove_claim_25 L ht
    exact (not_le_of_gt hc) (h m hm A C)
  intro hk m hm A _ _ C
  exact binary_universal hk hm C

def claim_27 : Prop :=
  ∀ (ι : Type) [Fintype ι] (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (v : ι → V), (gram ℝ v).PosSemidef ∧ (IsUnit (gram ℝ v) ↔ LinearIndependent ℝ v)

theorem prove_claim_27 : claim_27 := by
  intro ι _ V _ _ v
  exact ⟨posSemidef_gram ℝ v,
    (posSemidef_gram ℝ v).posDef_iff_isUnit.symm.trans posDef_gram_iff_linearIndependent⟩

def claim_28 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (A : Type) [AddCommGroup A] [Fintype A] (C : LinCode FTwo m A),
    spectrum ℝ (gramS C) = Set.range (eigenS C) ∧
    (∀ χ : AddChar A ℂ, relationS C χ ⬝ᵥ relationS C χ =
      eigenS C χ * ∑ x, (cv χ x)^2)

theorem prove_claim_28 : claim_28 := by
  intro m _ A _ _ C
  constructor
  · rw [← Matrix.spectrum_toLin']
    ext r
    rw [← Module.End.hasEigenvalue_iff_mem_spectrum]
    constructor
    · intro h
      obtain ⟨v,hv⟩ := h.exists_hasEigenvector
      have ht : (gramS C)ᵀ = gramS C := by ext i j; simp [gramS, ds_comm]
      have hmv := hv.apply_eq_smul
      rw [Matrix.toLin'_apply] at hmv
      obtain ⟨b,hb⟩ := cv_basis C.two
      by_contra he
      have ho (χ : AddChar A ℂ) : cv χ ⬝ᵥ v = 0 := by
        have hn : eigenS C χ ≠ r := fun e => he ⟨χ,e⟩
        have hh := dotProduct_mulVec (cv χ) (gramS C) v
        rw [hmv, ← mulVec_transpose, ht, eig_eq, dotProduct_smul, smul_dotProduct,
          smul_eq_mul, smul_eq_mul] at hh
        exact (mul_eq_zero.mp (show (eigenS C χ - r) * (cv χ ⬝ᵥ v) = 0 by
          rw [sub_mul, hh, sub_self])).resolve_left (sub_ne_zero.mpr hn)
      apply hv.2
      apply dotProduct_self_eq_zero.mp
      conv => lhs; arg 1; rw [← b.sum_repr v]
      have hb' (i) : b i = cv i := congrFun hb i
      simp [sum_dotProduct, smul_dotProduct, hb', ho]
    · rintro ⟨χ,rfl⟩
      exact Module.End.hasEigenvalue_of_hasEigenvector
        (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr
          (by rw [Matrix.toLin'_apply, eig_eq]), cv_ne χ⟩)
  · intro χ
    have h2 : cv χ ⬝ᵥ gramS C *ᵥ cv χ = eigenS C χ * ∑ x, (cv χ x)^2 := by
      rw [eig_eq, dotProduct_smul, smul_eq_mul]
      simp only [dotProduct, sq]
    rw [← h2, gram_eq, ← mulVec_mulVec, relation_eq, dotProduct_mulVec (cv χ)]
    simp only [conjTranspose_eq_transpose_of_trivial, vecMul_transpose]

theorem quad_rep (z : ℝ) (hz : z ∈ IntermediateField.adjoin ℚ ({Real.sqrt 2} : Set ℝ)) :
    ∃ a b : ℚ, z = a + b * Real.sqrt 2 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  induction hz using IntermediateField.adjoin_induction with
  | mem x h => exact ⟨0,1, by simpa using h⟩
  | algebraMap x => exact ⟨x,0,by simp⟩
  | add x y _ _ ih jh =>
    obtain ⟨a,b,rfl⟩ := ih
    obtain ⟨c,d,rfl⟩ := jh
    exact ⟨a+c,b+d,by push_cast; ring⟩
  | mul x y _ _ ih jh =>
    obtain ⟨a,b,rfl⟩ := ih
    obtain ⟨c,d,rfl⟩ := jh
    refine ⟨a*c+2*b*d,a*d+b*c,?_⟩
    push_cast
    linear_combination (b:ℝ) * d * hs
  | inv x _ ih =>
    obtain ⟨a,b,rfl⟩ := ih
    by_cases hz : (a:ℝ) + b * Real.sqrt 2 = 0
    · exact ⟨0,0,by simp [hz]⟩
    have hn : (a:ℝ) - b * Real.sqrt 2 ≠ 0 := by
      intro h
      obtain ⟨ha,hb⟩ := split_zero a (-b) (by push_cast; linarith)
      simp at hb
      simp [ha,hb] at hz
    have hden : (a:ℝ)^2 - 2 * (b:ℝ)^2 ≠ 0 := by
      rw [show (a:ℝ)^2 - 2 * (b:ℝ)^2 =
        ((a:ℝ) + b * Real.sqrt 2) * ((a:ℝ) - b * Real.sqrt 2) by
          linear_combination (b:ℝ)^2 * hs]
      exact mul_ne_zero hz hn
    refine ⟨a / (a^2 - 2*b^2), -b / (a^2 - 2*b^2), ?_⟩
    push_cast
    rw [div_mul_eq_mul_div, ← add_div, eq_div_iff hden]
    apply mul_left_cancel₀ hz
    rw [← mul_assoc, mul_inv_cancel₀ hz, one_mul]
    linear_combination (b:ℝ)^2 * hs

def claim_29 : Prop :=
  ∀ z : ℝ, z ∈ IntermediateField.adjoin ℚ ({Real.sqrt 2} : Set ℝ) ↔
    ∃! p : ℚ × ℚ, z = p.1 + p.2 * Real.sqrt 2

theorem prove_claim_29 : claim_29 := by
  intro z
  constructor
  · intro h
    obtain ⟨a,b,hz⟩ := quad_rep z h
    refine ⟨(a,b),hz,?_⟩
    rintro ⟨c,d⟩ hcd
    change z = c + d * Real.sqrt 2 at hcd
    obtain ⟨h1,h2⟩ := split_zero (c-a) (d-b) (by push_cast; linarith)
    exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
  · rintro ⟨⟨a,b⟩,h,_⟩
    let E := IntermediateField.adjoin ℚ ({Real.sqrt 2} : Set ℝ)
    have hrat (u : ℚ) : (u:ℝ) ∈ E := by simp
    rw [h]
    exact E.add_mem (hrat a) (E.mul_mem (hrat b)
      (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)))

def minSubDist (C : LinCode K n G) (d : ℕ) : Prop :=
  IsLeast {r | ∃ x y, x ≠ y ∧ ds (C.word x) (C.word y) = r} d

def maxDimS (C : LinCode K n G) (l : ℕ) : Prop :=
  IsGreatest (Set.range fun x => dimS (C.word x)) l

theorem normDist_characterization :
  ∀ (L : Type) [Field L] [Fintype L] (m : ℕ), 0 < m →
    ∀ (A : Type) [AddCommGroup A] [Fintype A] (C : LinCode L m A) (d l : ℕ),
      minSubDist C d → maxDimS C l →
      0 < l ∧ (d:ℝ) / (2*l) ≤ 1 / 2 ∧ ((d:ℝ) / (2*l) = 1 / 2 ↔ equidist C d) := by
  intro L _ _ m _ A _ _ C d l hmin hmax
  obtain ⟨x,y,hxy,h⟩ := hmin.1
  have hd : 0 < d := by
    by_contra! hd
    exact hxy (C.inj ((ds_eq_zero _ _).mp (h.trans (by omega))))
  have hall (z : A) (hz : z ≠ 0) : d ≤ dimS (C.word z) ∧ dimS (C.word z) ≤ l := by
    exact ⟨hmin.2 ⟨z,0,hz,by rw [C.zero,ds_bot]⟩, hmax.2 ⟨z,rfl⟩⟩
  have hdl : d ≤ l := by
    rw [← h, ← dim_sum_code]
    exact hmax.2 ⟨x+y,rfl⟩
  have hl : 0 < l := by omega
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hdl' : (d:ℝ) ≤ l := by exact_mod_cast hdl
  refine ⟨hl, (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith), ?_⟩
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  constructor
  · intro hr u v huv
    have hne : u+v ≠ 0 := fun hh => huv (add_right_cancel (hh.trans (C.two v).symm))
    have hdl'' : d = l := by exact_mod_cast (show (d:ℝ) = l by linarith)
    rw [← dim_sum_code]
    have := hall (u+v) hne
    omega
  intro he
  obtain ⟨z,hz⟩ := hmax.1
  change dimS (C.word z) = l at hz
  have hz0 : z ≠ 0 := by intro e; rw [e, C.zero, d_bot] at hz; omega
  have hld : l = d := hz.symm.trans (equi_dim he hz0)
  rw [hld]
  ring

def hasNormMinDist (C : LinCode K n G) (q : ℝ) : Prop :=
  ∃ d l : ℕ, minSubDist C d ∧ maxDimS C l ∧ 0 < l ∧ q = (d:ℝ)/(2*l)

def attainableDist (q : ℝ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Fintype L) (m : ℕ) (_ : 0 < m) (A : Type)
    (_ : AddCommGroup A) (_ : Fintype A) (D : LinCode L m A), hasNormMinDist D q

def overAllSpaces : Prop :=
  ∀ (L : Type) [Field L] [Fintype L] (m : ℕ), 0 < m →
    ∀ (A : Type) [AddCommGroup A] [Fintype A] [Nontrivial A] (C : LinCode L m A),
      (∃ d : ℕ, equidist C d) →
      ∃ q : ℝ, hasNormMinDist C q ∧ IsGreatest {r | attainableDist r} q

theorem prove_overAllSpaces : overAllSpaces := by
  intro L f fi m hm A ag fa _ C he
  obtain ⟨d,hd⟩ := he
  obtain ⟨x,hx⟩ := exists_ne (0 : A)
  have hmin : minSubDist C d := by
    refine ⟨⟨x,0,hx,hd x 0 hx⟩,?_⟩
    rintro r ⟨y,z,hzy,rfl⟩
    exact (hd y z hzy).ge
  have hmax : maxDimS C d := by
    refine ⟨⟨x,equi_dim hd hx⟩,?_⟩
    rintro r ⟨y,rfl⟩
    by_cases hy : y = 0
    · simp [hy,C.zero,d_bot]
    exact (equi_dim hd hy).le
  obtain ⟨hpos,_,heq⟩ := normDist_characterization L m hm A C d d hmin hmax
  have hq : hasNormMinDist C (1/2) := ⟨d,d,hmin,hmax,hpos,(heq.mpr hd).symm⟩
  refine ⟨_,hq,⟨⟨L,f,fi,m,hm,A,ag,fa,C,hq⟩,?_⟩⟩
  rintro r ⟨F,fF,fiF,t,ht,B,bB,fiB,D,d',l',hmin',hmax',_,rfl⟩
  exact (normDist_characterization F t ht B D d' l' hmin' hmax').2.1

def basuValuesInSpace (L : Type) [Field L] [Fintype L] (m : ℕ) : Set ℝ :=
  {r | ∃ (A : Type) (_ : AddCommGroup A) (_ : Fintype A) (D : LinCode L m A),
    hasNormMinDist D r}

def reading_30 : Prop :=
  ∀ (L : Type) [Field L] [Fintype L] (m : ℕ), 0 < m →
    ∀ (A : Type) [AddCommGroup A] [Fintype A] [Nontrivial A] (C : LinCode L m A),
      (∃ d : ℕ, equidist C d) →
      ∃ q : ℝ, hasNormMinDist C q ∧ IsGreatest (basuValuesInSpace L m) q

theorem prove_reading_30 : reading_30 := by
  intro L f fi m hm A ag fa _ C h
  obtain ⟨q,hq,hmax⟩ := prove_overAllSpaces L m hm A C h
  refine ⟨q,hq,⟨A,ag,fa,C,hq⟩,?_⟩
  rintro r ⟨B,bg,fb,D,hD⟩
  exact hmax.2 ⟨L,f,fi,m,hm,B,bg,fb,D,hD⟩

def claim_31 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (A : Type) [AddCommGroup A] [Fintype A] (C : LinCode FTwo m A),
    ∀ t : A, C.word t = ⊤ → ∀ k : ℕ, k ≤ m →
    Set.BijOn (fun x => x+t) {x | dimS (C.word x) = k} {x | dimS (C.word x) = m-k}

theorem prove_claim_31 : claim_31 := by
  intro m _ A _ _ C t ht k hk
  refine ⟨?_, fun _ _ _ _ h => add_right_cancel h, ?_⟩
  · intro x hx
    change dimS (C.word x) = k at hx
    change dimS (C.word (x+t)) = m-k
    have := (complement_pair ht x).2
    omega
  intro y hy
  change dimS (C.word y) = m-k at hy
  refine ⟨y+t, ?_, by change y+t+t = y; rw [add_assoc, C.two, add_zero]⟩
  change dimS (C.word (y+t)) = k
  have := (complement_pair ht y).2
  omega

end Audit.A3914
