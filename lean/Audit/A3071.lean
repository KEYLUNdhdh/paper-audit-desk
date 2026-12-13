import Mathlib

set_option autoImplicit false

namespace Audit.A3071

open Finset

-- ============================================================================
-- Core definitions: Left Brace, lambda-maps, socle, quotient, morphisms
-- ============================================================================

private lemma eq_one_of_pow_prime_and_pred {G : Type} [Group G] {g : G} {p : ℕ}
    (hp : 1 ≤ p) (h1 : g ^ p = 1) (h2 : g ^ (p - 1) = 1) : g = 1 := by
  rw [← Nat.sub_add_cancel hp, pow_succ, h2, one_mul] at h1
  exact h1

private def mkGroup {G : Type} (mul : G → G → G) (one : G) (inv : G → G)
    (mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (one_mul : ∀ a, mul one a = a)
    (inv_mul : ∀ a, mul (inv a) a = one) : Group G :=
  @Group.ofLeftAxioms G ⟨mul⟩ ⟨inv⟩ ⟨one⟩ mul_assoc one_mul inv_mul

structure LeftBrace (B : Type) where
  addInst : AddCommGroup B
  mulInst : Group B
  brace_prop : ∀ a b c : B,
    addInst.add (mulInst.mul a (addInst.add b c)) a =
    addInst.add (mulInst.mul a b) (mulInst.mul a c)

structure AddGroupOf {A : Type} (B : LeftBrace A) where
  val : A

structure MulGroupOf {A : Type} (B : LeftBrace A) where
  val : A

private lemma addGroupOf_ext {A : Type} {B : LeftBrace A} {x y : AddGroupOf B}
    (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private lemma mulGroupOf_ext {A : Type} {B : LeftBrace A} {x y : MulGroupOf B}
    (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance instAddCommGroupOf {A : Type} (B : LeftBrace A) : AddCommGroup (AddGroupOf B) :=
  letI : AddCommGroup A := B.addInst
  { add := fun x y => ⟨x.val + y.val⟩
    zero := ⟨0⟩
    neg := fun x => ⟨-x.val⟩
    sub := fun x y => ⟨x.val - y.val⟩
    nsmul := fun n x => ⟨n • x.val⟩
    zsmul := fun n x => ⟨n • x.val⟩
    add_assoc := fun x y z => congrArg AddGroupOf.mk (add_assoc x.val y.val z.val)
    zero_add := fun x => congrArg AddGroupOf.mk (zero_add x.val)
    add_zero := fun x => congrArg AddGroupOf.mk (add_zero x.val)
    nsmul_zero := fun x => congrArg AddGroupOf.mk (zero_nsmul x.val)
    nsmul_succ := fun n x => congrArg AddGroupOf.mk (succ_nsmul x.val n)
    zsmul_zero' := fun x => congrArg AddGroupOf.mk (zero_zsmul x.val)
    zsmul_succ' := fun n x => congrArg AddGroupOf.mk (by
      show (Int.ofNat n.succ : ℤ) • x.val = (Int.ofNat n : ℤ) • x.val + x.val
      simp only [Int.ofNat_eq_natCast, natCast_zsmul, succ_nsmul])
    zsmul_neg' := fun n x => congrArg AddGroupOf.mk (by
      show (Int.negSucc n : ℤ) • x.val = -((Int.ofNat n.succ : ℤ) • x.val)
      simp only [Int.ofNat_eq_natCast, natCast_zsmul, negSucc_zsmul])
    neg_add_cancel := fun x => congrArg AddGroupOf.mk (neg_add_cancel x.val)
    add_comm := fun x y => congrArg AddGroupOf.mk (add_comm x.val y.val)
    sub_eq_add_neg := fun x y => congrArg AddGroupOf.mk (sub_eq_add_neg x.val y.val) }

instance instGroupOf {A : Type} (B : LeftBrace A) : Group (MulGroupOf B) :=
  letI : Group A := B.mulInst
  { mul := fun x y => ⟨x.val * y.val⟩
    one := ⟨1⟩
    inv := fun x => ⟨x.val⁻¹⟩
    div := fun x y => ⟨x.val / y.val⟩
    npow := fun n x => ⟨x.val ^ n⟩
    zpow := fun n x => ⟨x.val ^ n⟩
    mul_assoc := fun x y z => congrArg MulGroupOf.mk (mul_assoc x.val y.val z.val)
    one_mul := fun x => congrArg MulGroupOf.mk (one_mul x.val)
    mul_one := fun x => congrArg MulGroupOf.mk (mul_one x.val)
    npow_zero := fun x => congrArg MulGroupOf.mk (pow_zero x.val)
    npow_succ := fun n x => congrArg MulGroupOf.mk (pow_succ x.val n)
    zpow_zero' := fun x => congrArg MulGroupOf.mk (zpow_zero x.val)
    zpow_succ' := fun n x => congrArg MulGroupOf.mk (by
      show x.val ^ (Int.ofNat n.succ : ℤ) = x.val ^ (Int.ofNat n : ℤ) * x.val
      simp only [Int.ofNat_eq_natCast, zpow_natCast, pow_succ])
    zpow_neg' := fun n x => congrArg MulGroupOf.mk (by
      show x.val ^ (Int.negSucc n : ℤ) = (x.val ^ (Int.ofNat n.succ : ℤ))⁻¹
      simp only [Int.ofNat_eq_natCast, zpow_natCast, zpow_negSucc])
    div_eq_mul_inv := fun x y => congrArg MulGroupOf.mk (div_eq_mul_inv x.val y.val)
    inv_mul_cancel := fun x => congrArg MulGroupOf.mk (inv_mul_cancel x.val) }

noncomputable instance instFintypeAddGroupOf {A : Type} [Fintype A] (B : LeftBrace A) :
    Fintype (AddGroupOf B) :=
  Fintype.ofEquiv A
    { toFun := AddGroupOf.mk
      invFun := AddGroupOf.val
      left_inv := fun _ => rfl
      right_inv := fun ⟨_⟩ => rfl }

noncomputable instance instFintypeMulGroupOf {A : Type} [Fintype A] (B : LeftBrace A) :
    Fintype (MulGroupOf B) :=
  Fintype.ofEquiv A
    { toFun := MulGroupOf.mk
      invFun := MulGroupOf.val
      left_inv := fun _ => rfl
      right_inv := fun ⟨_⟩ => rfl }

structure BraceHom {A₁ A₂ : Type} (B₁ : LeftBrace A₁) (B₂ : LeftBrace A₂) where
  toFun : A₁ → A₂
  map_add' : ∀ x y, toFun (B₁.addInst.add x y) = B₂.addInst.add (toFun x) (toFun y)
  map_mul' : ∀ x y, toFun (B₁.mulInst.mul x y) = B₂.mulInst.mul (toFun x) (toFun y)

structure BraceEquiv {A₁ A₂ : Type} (B₁ : LeftBrace A₁) (B₂ : LeftBrace A₂) where
  toEquiv : A₁ ≃ A₂
  map_add' : ∀ x y, toEquiv (B₁.addInst.add x y) = B₂.addInst.add (toEquiv x) (toEquiv y)
  map_mul' : ∀ x y, toEquiv (B₁.mulInst.mul x y) = B₂.mulInst.mul (toEquiv x) (toEquiv y)

private lemma bOne_eq_bZero {A : Type} (B : LeftBrace A) :
    B.mulInst.one = B.addInst.zero := by
  letI : AddCommGroup A := B.addInst
  letI : Group A := B.mulInst
  have h1 : (1 : A) * ((0 : A) + 0) + 1 = 1 * 0 + 1 * 0 := B.brace_prop 1 0 0
  simp only [add_zero, one_mul] at h1
  have h2 : (1 : A) = 0 := by
    have := add_left_cancel (a := (0 : A)) (by simpa [add_comm] using h1)
    exact this
  exact h2

private lemma brace_mul_zero {A : Type} (B : LeftBrace A) (a : A) :
    B.mulInst.mul a B.addInst.zero = a := by
  rw [← bOne_eq_bZero B]
  exact B.mulInst.mul_one a

private lemma brace_zero_mul {A : Type} (B : LeftBrace A) (a : A) :
    B.mulInst.mul B.addInst.zero a = a := by
  rw [← bOne_eq_bZero B]
  exact B.mulInst.one_mul a

private lemma lambda_add_aux {A : Type} (B : LeftBrace A) (a b c : A) :
    letI : AddCommGroup A := B.addInst
    letI : Group A := B.mulInst
    a * (b + c) - a = (a * b - a) + (a * c - a) := by
  letI : AddCommGroup A := B.addInst
  letI : Group A := B.mulInst
  have h := B.brace_prop a b c
  have h1 : a * (b + c) = a * b + a * c - a := eq_sub_of_add_eq h
  rw [h1]
  abel

private lemma lambda_mul_aux {A : Type} (B : LeftBrace A) (a b c : A) :
    letI : AddCommGroup A := B.addInst
    letI : Group A := B.mulInst
    (a * b) * c - (a * b) = a * (b * c - b) - a := by
  letI : AddCommGroup A := B.addInst
  letI : Group A := B.mulInst
  have h1 : a * (b + (b * c - b)) + a = a * b + a * (b * c - b) :=
    B.brace_prop a b (b * c - b)
  have h2 : b + (b * c - b) = b * c := add_sub_cancel _ _
  rw [h2, ← mul_assoc] at h1
  have h3 : (a * b) * c = a * b + a * (b * c - b) - a := eq_sub_of_add_eq h1
  rw [h3]
  abel

def lambdaAddAut {A : Type} (B : LeftBrace A) (a : A) : AddAut (AddGroupOf B) :=
  letI : AddCommGroup A := B.addInst
  letI : Group A := B.mulInst
  have h10 : (1 : A) = 0 := bOne_eq_bZero B
  { toFun := fun x => ⟨a * x.val - a⟩
    invFun := fun x => ⟨a⁻¹ * x.val - a⁻¹⟩
    left_inv := fun ⟨x⟩ => by
      apply addGroupOf_ext
      have h := lambda_mul_aux B a⁻¹ a x
      change (a⁻¹ * a) * x - a⁻¹ * a = a⁻¹ * (a * x - a) - a⁻¹ at h
      rw [inv_mul_cancel, one_mul, h10, sub_zero] at h
      exact h.symm
    right_inv := fun ⟨x⟩ => by
      apply addGroupOf_ext
      have h := lambda_mul_aux B a a⁻¹ x
      change (a * a⁻¹) * x - a * a⁻¹ = a * (a⁻¹ * x - a⁻¹) - a at h
      rw [mul_inv_cancel, one_mul, h10, sub_zero] at h
      exact h.symm
    map_add' := fun ⟨x⟩ ⟨y⟩ => addGroupOf_ext (lambda_add_aux B a x y) }

def lambdaHom {A : Type} (B : LeftBrace A) : MulGroupOf B →* Multiplicative (AddAut (AddGroupOf B)) where
  toFun a := Multiplicative.ofAdd (lambdaAddAut B a.val)
  map_one' := by
    letI : AddCommGroup A := B.addInst
    letI : Group A := B.mulInst
    have h10 : (1 : A) = 0 := bOne_eq_bZero B
    apply Multiplicative.toAdd.injective
    ext ⟨x⟩
    apply addGroupOf_ext
    change (1 : A) * x - 1 = x
    rw [one_mul, h10, sub_zero]
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    ext ⟨x⟩
    apply addGroupOf_ext
    exact lambda_mul_aux B a.val b.val x

private lemma lambdaAddAut_one {A : Type} (B : LeftBrace A) :
    lambdaAddAut B B.mulInst.one = 0 :=
  congrArg Multiplicative.toAdd (lambdaHom B).map_one

private lemma lambdaAddAut_mul {A : Type} (B : LeftBrace A) (a b : A) :
    lambdaAddAut B (B.mulInst.mul a b) = lambdaAddAut B a + lambdaAddAut B b :=
  congrArg Multiplicative.toAdd ((lambdaHom B).map_mul ⟨a⟩ ⟨b⟩)

private lemma lambdaAddAut_inv {A : Type} (B : LeftBrace A) (a : A) :
    lambdaAddAut B (B.mulInst.inv a) = -(lambdaAddAut B a) :=
  congrArg Multiplicative.toAdd ((lambdaHom B).map_inv ⟨a⟩)

def socleSubgroup {A : Type} (B : LeftBrace A) : AddSubgroup (AddGroupOf B) where
  carrier := {a : AddGroupOf B | lambdaAddAut B a.val = 0}
  zero_mem' := by
    change lambdaAddAut B B.addInst.zero = 0
    rw [← bOne_eq_bZero B]
    exact lambdaAddAut_one B
  add_mem' := by
    intro a b ha hb
    change lambdaAddAut B a.val = 0 at ha
    change lambdaAddAut B b.val = 0 at hb
    have hab_eq : B.mulInst.mul a.val b.val = B.addInst.add a.val b.val := by
      letI : AddCommGroup A := B.addInst
      have h := congrArg (fun f : AddAut (AddGroupOf B) => (f b).val) ha
      change B.mulInst.mul a.val b.val - a.val = b.val at h
      have h' := eq_add_of_sub_eq h
      rwa [add_comm] at h'
    change lambdaAddAut B (B.addInst.add a.val b.val) = 0
    rw [← hab_eq, lambdaAddAut_mul, ha, hb, add_zero]
  neg_mem' := by
    intro a ha
    change lambdaAddAut B a.val = 0 at ha
    have hinv_eq : B.mulInst.inv a.val = B.addInst.neg a.val := by
      letI : AddCommGroup A := B.addInst
      letI : Group A := B.mulInst
      have h10 : (1 : A) = 0 := bOne_eq_bZero B
      have h := congrArg (fun f : AddAut (AddGroupOf B) => (f ⟨a.val⁻¹⟩).val) ha
      change a.val * a.val⁻¹ - a.val = a.val⁻¹ at h
      rw [mul_inv_cancel, h10, zero_sub] at h
      exact h.symm
    change lambdaAddAut B (B.addInst.neg a.val) = 0
    rw [← hinv_eq, lambdaAddAut_inv, ha, neg_zero]

private lemma mem_socle_iff_mul_eq_add {A : Type} (B : LeftBrace A) (a : A) :
    (⟨a⟩ : AddGroupOf B) ∈ socleSubgroup B ↔
    ∀ b : A, B.mulInst.mul a b = B.addInst.add a b := by
  letI : AddCommGroup A := B.addInst
  constructor
  · intro ha b
    have h := congrArg (fun f : AddAut (AddGroupOf B) => (f ⟨b⟩).val) ha
    change B.mulInst.mul a b - a = b at h
    have h' := eq_add_of_sub_eq h
    rwa [add_comm] at h'
  · intro h
    change lambdaAddAut B a = 0
    ext ⟨b⟩
    apply addGroupOf_ext
    change B.mulInst.mul a b - a = b
    rw [show B.mulInst.mul a b = a + b from h b, add_sub_cancel_left]

private lemma socle_lambda_mem {A : Type} (B : LeftBrace A) (x s : A)
    (hs : (⟨s⟩ : AddGroupOf B) ∈ socleSubgroup B) :
    lambdaAddAut B x ⟨s⟩ ∈ socleSubgroup B := by
  letI : AddCommGroup A := B.addInst
  letI : Group A := B.mulInst
  have h10 : (1 : A) = 0 := bOne_eq_bZero B
  -- Show x * s * x⁻¹ = λ_x(s)
  have hconj : x * s * x⁻¹ = x * s - x := by
    have hs_mul : ∀ b, s * b = s + b := (mem_socle_iff_mul_eq_add B s).mp hs
    have hl : (x * s) * x⁻¹ - (x * s) = x * (s * x⁻¹ - s) - x := lambda_mul_aux B x s x⁻¹
    rw [hs_mul x⁻¹, add_sub_cancel_left] at hl
    have hxx : x * x⁻¹ - x = -x := by rw [mul_inv_cancel, h10, zero_sub]
    rw [hxx] at hl
    have := eq_add_of_sub_eq hl
    rw [this]; abel
  change lambdaAddAut B (x * s - x) = 0
  rw [← hconj]
  have hs0 : lambdaAddAut B s = 0 := hs
  change lambdaAddAut B (B.mulInst.mul (B.mulInst.mul x s) (B.mulInst.inv x)) = 0
  rw [lambdaAddAut_mul, lambdaAddAut_mul, lambdaAddAut_inv, hs0, add_zero, add_neg_cancel]

private lemma socle_add_eq_mul_coset {A : Type} (B : LeftBrace A) (x s : A)
    (hs : (⟨s⟩ : AddGroupOf B) ∈ socleSubgroup B) :
    ∃ t : A, (⟨t⟩ : AddGroupOf B) ∈ socleSubgroup B ∧
      B.addInst.add x s = B.mulInst.mul x t := by
  letI : AddCommGroup A := B.addInst
  letI : Group A := B.mulInst
  let t : A := (lambdaAddAut B x⁻¹ ⟨s⟩).val
  have ht : (⟨t⟩ : AddGroupOf B) ∈ socleSubgroup B := socle_lambda_mem B x⁻¹ s hs
  refine ⟨t, ht, ?_⟩
  have h := (lambdaAddAut B x).apply_symm_apply ⟨s⟩
  have hv := congrArg AddGroupOf.val h
  change x * t - x = s at hv
  have := eq_add_of_sub_eq hv
  rw [add_comm] at this
  exact this.symm

def quotSocle {A : Type} (B : LeftBrace A) :
    LeftBrace (AddGroupOf B ⧸ socleSubgroup B) := by
  letI : AddCommGroup A := B.addInst
  letI : Group A := B.mulInst
  let Q := AddGroupOf B ⧸ socleSubgroup B
  have hmul_wd : ∀ a₁ a₂ b₁ b₂ : AddGroupOf B,
      a₁ - a₂ ∈ socleSubgroup B → b₁ - b₂ ∈ socleSubgroup B →
      (⟨a₁.val * b₁.val⟩ : AddGroupOf B) - ⟨a₂.val * b₂.val⟩ ∈ socleSubgroup B := by
    intro a₁ a₂ b₁ b₂ ha hb
    -- Write a₁ = a₂ + s₁ = a₂ * t₁ and b₁ = b₂ + s₂ = b₂ * t₂ with t₁, t₂ in socle
    obtain ⟨t₁, ht₁, ha_eq⟩ := socle_add_eq_mul_coset B a₂.val (a₁.val - a₂.val) ha
    obtain ⟨t₂, ht₂, hb_eq⟩ := socle_add_eq_mul_coset B b₂.val (b₁.val - b₂.val) hb
    have ha1 : a₁.val = a₂.val * t₁ := by
      have hsub : a₁.val = a₂.val + (a₁.val - a₂.val) := by abel
      exact hsub.trans ha_eq
    have hb1 : b₁.val = b₂.val * t₂ := by
      have hsub : b₁.val = b₂.val + (b₁.val - b₂.val) := by abel
      exact hsub.trans hb_eq
    -- a₁ * b₁ = (a₂ * b₂) * ((b₂⁻¹ * t₁ * b₂) * t₂)
    let u : A := (b₂.val⁻¹ * t₁ * b₂.val) * t₂
    have hu_soc : (⟨u⟩ : AddGroupOf B) ∈ socleSubgroup B := by
      have hconj : lambdaAddAut B (b₂.val⁻¹ * t₁ * b₂.val) = 0 := by
        have ht1' : lambdaAddAut B t₁ = 0 := ht₁
        change lambdaAddAut B (B.mulInst.mul (B.mulInst.mul (B.mulInst.inv b₂.val) t₁) b₂.val) = 0
        rw [lambdaAddAut_mul, lambdaAddAut_mul, lambdaAddAut_inv, ht1', add_zero, neg_add_cancel]
      have ht2' : lambdaAddAut B t₂ = 0 := ht₂
      change lambdaAddAut B (B.mulInst.mul (b₂.val⁻¹ * t₁ * b₂.val) t₂) = 0
      rw [lambdaAddAut_mul, hconj, ht2', zero_add]
    have hprod : a₁.val * b₁.val = (a₂.val * b₂.val) * u := by
      rw [ha1, hb1]; dsimp only [u]; group
    have hdiff : (⟨a₁.val * b₁.val⟩ : AddGroupOf B) - ⟨a₂.val * b₂.val⟩ =
        lambdaAddAut B (a₂.val * b₂.val) ⟨u⟩ := by
      apply congrArg AddGroupOf.mk
      change a₁.val * b₁.val - a₂.val * b₂.val = (a₂.val * b₂.val) * u - a₂.val * b₂.val
      rw [hprod]
    rw [hdiff]
    exact socle_lambda_mem B (a₂.val * b₂.val) u hu_soc
  have hinv_wd : ∀ a₁ a₂ : AddGroupOf B,
      a₁ - a₂ ∈ socleSubgroup B →
      (⟨a₁.val⁻¹⟩ : AddGroupOf B) - ⟨a₂.val⁻¹⟩ ∈ socleSubgroup B := by
    intro a₁ a₂ ha
    obtain ⟨t, ht, ha_eq⟩ := socle_add_eq_mul_coset B a₂.val (a₁.val - a₂.val) ha
    have ha1 : a₁.val = a₂.val * t := by
      have hsub : a₁.val = a₂.val + (a₁.val - a₂.val) := by abel
      exact hsub.trans ha_eq
    have hinv : a₁.val⁻¹ = a₂.val⁻¹ * (a₂.val * t⁻¹ * a₂.val⁻¹) := by
      rw [ha1]; group
    have hu_soc : (⟨a₂.val * t⁻¹ * a₂.val⁻¹⟩ : AddGroupOf B) ∈ socleSubgroup B := by
      have ht' : lambdaAddAut B t = 0 := ht
      change lambdaAddAut B (B.mulInst.mul (B.mulInst.mul a₂.val (B.mulInst.inv t)) (B.mulInst.inv a₂.val)) = 0
      rw [lambdaAddAut_mul, lambdaAddAut_mul, lambdaAddAut_inv, lambdaAddAut_inv, ht', neg_zero, add_zero, add_neg_cancel]
    have hdiff : (⟨a₁.val⁻¹⟩ : AddGroupOf B) - ⟨a₂.val⁻¹⟩ =
        lambdaAddAut B a₂.val⁻¹ ⟨a₂.val * t⁻¹ * a₂.val⁻¹⟩ := by
      apply congrArg AddGroupOf.mk
      change a₁.val⁻¹ - a₂.val⁻¹ = a₂.val⁻¹ * (a₂.val * t⁻¹ * a₂.val⁻¹) - a₂.val⁻¹
      rw [hinv]
    rw [hdiff]
    exact socle_lambda_mem B a₂.val⁻¹ _ hu_soc
  let qmul : Q → Q → Q :=
    Quotient.lift₂ (fun a b : AddGroupOf B => QuotientAddGroup.mk ⟨a.val * b.val⟩)
      (fun a₁ b₁ a₂ b₂ ha hb => by
        rw [QuotientAddGroup.eq]
        have ha' : a₁ - a₂ ∈ socleSubgroup B := by
          have := (QuotientAddGroup.leftRel_apply).mp ha
          have hneg := (socleSubgroup B).neg_mem this
          simpa [neg_add_rev, sub_eq_add_neg, add_comm] using hneg
        have hb' : b₁ - b₂ ∈ socleSubgroup B := by
          have := (QuotientAddGroup.leftRel_apply).mp hb
          have hneg := (socleSubgroup B).neg_mem this
          simpa [neg_add_rev, sub_eq_add_neg, add_comm] using hneg
        have h := hmul_wd a₁ a₂ b₁ b₂ ha' hb'
        have hneg := (socleSubgroup B).neg_mem h
        simpa [neg_add_rev, sub_eq_add_neg, add_comm] using hneg)
  let qinv : Q → Q :=
    Quotient.lift (fun a : AddGroupOf B => QuotientAddGroup.mk ⟨a.val⁻¹⟩)
      (fun a₁ a₂ ha => by
        rw [QuotientAddGroup.eq]
        have ha' : a₁ - a₂ ∈ socleSubgroup B := by
          have := (QuotientAddGroup.leftRel_apply).mp ha
          have hneg := (socleSubgroup B).neg_mem this
          simpa [neg_add_rev, sub_eq_add_neg, add_comm] using hneg
        have h := hinv_wd a₁ a₂ ha'
        have hneg := (socleSubgroup B).neg_mem h
        simpa [neg_add_rev, sub_eq_add_neg, add_comm] using hneg)
  let qone : Q := QuotientAddGroup.mk ⟨1⟩
  let qGrp : Group Q :=
    mkGroup qmul qone qinv
      (fun x y z =>
        Quotient.inductionOn₃' x y z (fun a b c => by
          show QuotientAddGroup.mk (⟨a.val * b.val * c.val⟩ : AddGroupOf B) =
            QuotientAddGroup.mk (⟨a.val * (b.val * c.val)⟩ : AddGroupOf B)
          rw [mul_assoc]))
      (fun x =>
        Quotient.inductionOn' x (fun a => by
          show QuotientAddGroup.mk (⟨1 * a.val⟩ : AddGroupOf B) = QuotientAddGroup.mk a
          rw [one_mul]))
      (fun x =>
        Quotient.inductionOn' x (fun a => by
          show QuotientAddGroup.mk (⟨a.val⁻¹ * a.val⟩ : AddGroupOf B) =
            QuotientAddGroup.mk (⟨1⟩ : AddGroupOf B)
          rw [inv_mul_cancel]))
  exact
    { addInst := inferInstance
      mulInst := qGrp
      brace_prop := fun x y z =>
        Quotient.inductionOn₃' x y z (fun a b c =>
          congrArg (fun t => QuotientAddGroup.mk (⟨t⟩ : AddGroupOf B)) (B.brace_prop a.val b.val c.val)) }

-- ============================================================================
-- Theorem 2.1 (Ben David extension construction)
-- ============================================================================

def braceOfExt {H A : Type} [AddCommGroup H] {B : LeftBrace A}
    (σ : MulGroupOf B →* Multiplicative (AddAut H)) (h : H →+ AddGroupOf B)
    (hcompat : ∀ (g : A) (m : H), h (Multiplicative.toAdd (σ ⟨g⟩) m) = lambdaAddAut B g (h m)) :
    LeftBrace H := by
  letI : AddCommGroup A := B.addInst
  letI : Group A := B.mulInst
  have hmul_h : ∀ u v : H, h (u + Multiplicative.toAdd (σ ⟨(h u).val⟩) v) = ⟨(h u).val * (h v).val⟩ := fun u v => by
    rw [map_add, hcompat (h u).val v]
    apply congrArg AddGroupOf.mk
    change (h u).val + ((h u).val * (h v).val - (h u).val) = (h u).val * (h v).val
    abel
  let mGrp : Group H :=
    mkGroup
      (fun x y => x + Multiplicative.toAdd (σ ⟨(h x).val⟩) y)
      0
      (fun u => -(Multiplicative.toAdd (σ ⟨(h u).val⁻¹⟩) u))
      (fun u v w => by
        rw [hmul_h u v]
        have hσm : σ ⟨(h u).val * (h v).val⟩ = σ ⟨(h u).val⟩ * σ ⟨(h v).val⟩ :=
          σ.map_mul ⟨(h u).val⟩ ⟨(h v).val⟩
        rw [hσm, map_add, add_assoc]
        rfl)
      (fun u => by
        have h0 : (h 0).val = 1 := by
          rw [map_zero]; exact (bOne_eq_bZero B).symm
        rw [h0, zero_add]
        have h1 : σ ⟨1⟩ = 1 := σ.map_one
        rw [h1]; rfl)
      (fun u => by
        have hneg : h (-(Multiplicative.toAdd (σ ⟨(h u).val⁻¹⟩) u)) = ⟨(h u).val⁻¹⟩ := by
          rw [map_neg, hcompat (h u).val⁻¹ u]
          apply congrArg AddGroupOf.mk
          change -((h u).val⁻¹ * (h u).val - (h u).val⁻¹) = (h u).val⁻¹
          have h10 : (1 : A) = 0 := bOne_eq_bZero B
          rw [inv_mul_cancel, h10]
          abel
        rw [hneg, neg_add_cancel])
  exact
    { addInst := inferInstance
      mulInst := mGrp
      brace_prop := fun u v w => by
        change u + Multiplicative.toAdd (σ ⟨(h u).val⟩) (v + w) + u =
          (u + Multiplicative.toAdd (σ ⟨(h u).val⟩) v) + (u + Multiplicative.toAdd (σ ⟨(h u).val⟩) w)
        rw [map_add]
        abel }

/-- Theorem 2.1 -/
def claim_1 : Prop :=
  -- Part 1: Extension construction
  (∀ (H A : Type) [AddCommGroup H] (B : LeftBrace A)
    (σ : MulGroupOf B →* Multiplicative (AddAut H)) (h : H →+ AddGroupOf B)
    (_hσ : Function.Injective σ) (_hh : Function.Surjective h)
    (hcompat : ∀ (g : A) (m : H), h (Multiplicative.toAdd (σ ⟨g⟩) m) = lambdaAddAut B g (h m)),
    let E := braceOfExt σ h hcompat
    (∀ x y : H, (h (E.mulInst.mul x y)).val = B.mulInst.mul (h x).val (h y).val) ∧
    (∀ m : H, (⟨m⟩ : AddGroupOf E) ∈ socleSubgroup E ↔ h m = 0) ∧
    Nonempty (BraceEquiv (quotSocle E) B)) ∧
  -- Part 2: Isomorphism criterion
  (∀ (H A : Type) [AddCommGroup H] (B : LeftBrace A)
    (σ σ' : MulGroupOf B →* Multiplicative (AddAut H)) (h h' : H →+ AddGroupOf B)
    (_hσ : Function.Injective σ) (_hh : Function.Surjective h)
    (_hσ' : Function.Injective σ') (_hh' : Function.Surjective h')
    (hcompat : ∀ (g : A) (m : H), h (Multiplicative.toAdd (σ ⟨g⟩) m) = lambdaAddAut B g (h m))
    (hcompat' : ∀ (g : A) (m : H), h' (Multiplicative.toAdd (σ' ⟨g⟩) m) = lambdaAddAut B g (h' m)),
    Nonempty (BraceEquiv (braceOfExt σ h hcompat) (braceOfExt σ' h' hcompat')) ↔
      ∃ F : Multiplicative (AddAut H), ∀ m : H,
        σ' ⟨(h' m).val⟩ = F⁻¹ * σ ⟨(h (Multiplicative.toAdd F m)).val⟩ * F) ∧
  -- Part 3: Converse for any left brace G
  (∀ (C : Type) (G : LeftBrace C),
    let Q := quotSocle G
    ∃ (σ : MulGroupOf Q →* Multiplicative (AddAut (AddGroupOf G))) (h : AddGroupOf G →+ AddGroupOf Q),
      Function.Injective σ ∧
      Function.Surjective h ∧
      (∀ (g : AddGroupOf G ⧸ socleSubgroup G) (m : AddGroupOf G),
        h (Multiplicative.toAdd (σ ⟨g⟩) m) = lambdaAddAut Q g (h m)) ∧
      (∀ (x y : AddGroupOf G),
        (x + Multiplicative.toAdd (σ ⟨(h x).val⟩) y).val = G.mulInst.mul x.val y.val))

-- ============================================================================
-- Proposition 2.4: Complete classification of braces of order p and p^2
-- ============================================================================

def brace_p_i (p : ℕ) : LeftBrace (ZMod p) where
  addInst := inferInstance
  mulInst := mkGroup (fun x y => x + y) 0 (fun x => -x)
    add_assoc zero_add neg_add_cancel
  brace_prop := fun a b c => by change a + (b + c) + a = (a + b) + (a + c); ring

def brace_p2_ii (p : ℕ) : LeftBrace (ZMod (p ^ 2)) where
  addInst := inferInstance
  mulInst := mkGroup (fun x y => x + y) 0 (fun x => -x)
    add_assoc zero_add neg_add_cancel
  brace_prop := fun a b c => by change a + (b + c) + a = (a + b) + (a + c); ring

def brace_p2_iii (p : ℕ) : LeftBrace (ZMod (p ^ 2)) := by
  have hp2 : ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) = 0 := by
    have : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = ((p ^ 2 : ℕ) : ZMod (p ^ 2)) := by
      push_cast; ring
    rw [this, ZMod.natCast_self]
  exact
    { addInst := inferInstance
      mulInst := mkGroup
        (fun x y => x + y + (p : ZMod (p ^ 2)) * x * y)
        0
        (fun x => -x + (p : ZMod (p ^ 2)) * x * x)
        (fun x y z => by
          calc x + y + (p : ZMod (p ^ 2)) * x * y + z +
                (p : ZMod (p ^ 2)) * (x + y + (p : ZMod (p ^ 2)) * x * y) * z
              = x + y + z + (p : ZMod (p ^ 2)) * (x * y + x * z + y * z) +
                ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * (x * y * z) := by ring
            _ = x + y + z + (p : ZMod (p ^ 2)) * (x * y + x * z + y * z) := by rw [hp2]; ring
            _ = x + (y + z + (p : ZMod (p ^ 2)) * y * z) +
                (p : ZMod (p ^ 2)) * x * (y + z + (p : ZMod (p ^ 2)) * y * z) -
                ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * (x * y * z) := by ring
            _ = x + (y + z + (p : ZMod (p ^ 2)) * y * z) +
                (p : ZMod (p ^ 2)) * x * (y + z + (p : ZMod (p ^ 2)) * y * z) := by rw [hp2]; ring)
        (fun x => by ring)
        (fun x => by
          calc -x + (p : ZMod (p ^ 2)) * x * x + x +
                (p : ZMod (p ^ 2)) * (-x + (p : ZMod (p ^ 2)) * x * x) * x
              = ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * (x * x * x) := by ring
            _ = 0 := by rw [hp2]; ring)
      brace_prop := fun a b c => by
        change a + (b + c) + (p : ZMod (p ^ 2)) * a * (b + c) + a =
          (a + b + (p : ZMod (p ^ 2)) * a * b) + (a + c + (p : ZMod (p ^ 2)) * a * c)
        ring }

def brace_p2_iv (p : ℕ) : LeftBrace (ZMod p × ZMod p) where
  addInst := inferInstance
  mulInst := mkGroup
    (fun u v => (u.1 + v.1, u.2 + v.2))
    (0, 0)
    (fun u => (-u.1, -u.2))
    (fun u v w => Prod.ext (add_assoc _ _ _) (add_assoc _ _ _))
    (fun u => Prod.ext (zero_add _) (zero_add _))
    (fun u => Prod.ext (neg_add_cancel _) (neg_add_cancel _))
  brace_prop := fun a b c => Prod.ext
    (by change a.1 + (b.1 + c.1) + a.1 = (a.1 + b.1) + (a.1 + c.1); ring)
    (by change a.2 + (b.2 + c.2) + a.2 = (a.2 + b.2) + (a.2 + c.2); ring)

def brace_p2_v (p : ℕ) : LeftBrace (ZMod p × ZMod p) where
  addInst := inferInstance
  mulInst := mkGroup
    (fun u v => (u.1 + v.1 + u.2 * v.2, u.2 + v.2))
    (0, 0)
    (fun u => (-u.1 + u.2 * u.2, -u.2))
    (fun u v w => Prod.ext (by ring) (by ring))
    (fun u => Prod.ext (by ring) (by ring))
    (fun u => Prod.ext (by ring) (by ring))
  brace_prop := fun a b c => Prod.ext
    (by change a.1 + (b.1 + c.1) + a.2 * (b.2 + c.2) + a.1 =
          (a.1 + b.1 + a.2 * b.2) + (a.1 + c.1 + a.2 * c.2); ring)
    (by change a.2 + (b.2 + c.2) + a.2 = (a.2 + b.2) + (a.2 + c.2); ring)

/-- Proposition 2.4 -/
def claim_2 : Prop :=
  ∀ (p : ℕ), Nat.Prime p →
    -- Order p
    (∀ (A : Type) [Fintype A] (G : LeftBrace A), Fintype.card A = p →
      Nonempty (BraceEquiv G (brace_p_i p))) ∧
    Nonempty (MulGroupOf (brace_p_i p) ≃* Multiplicative (ZMod p)) ∧
    -- Order p^2: complete classification by additive group
    (∀ (A : Type) [Fintype A] (G : LeftBrace A), Fintype.card A = p ^ 2 →
      (Nonempty (AddGroupOf G ≃+ ZMod (p ^ 2)) ∧
        (Nonempty (BraceEquiv G (brace_p2_ii p)) ∨ Nonempty (BraceEquiv G (brace_p2_iii p)))) ∨
      (Nonempty (AddGroupOf G ≃+ (ZMod p × ZMod p)) ∧
        (Nonempty (BraceEquiv G (brace_p2_iv p)) ∨ Nonempty (BraceEquiv G (brace_p2_v p))))) ∧
    -- Pairwise non-isomorphism of the four braces of order p^2
    ¬ Nonempty (BraceEquiv (brace_p2_ii p) (brace_p2_iii p)) ∧
    ¬ Nonempty (BraceEquiv (brace_p2_ii p) (brace_p2_iv p)) ∧
    ¬ Nonempty (BraceEquiv (brace_p2_ii p) (brace_p2_v p)) ∧
    ¬ Nonempty (BraceEquiv (brace_p2_iii p) (brace_p2_iv p)) ∧
    ¬ Nonempty (BraceEquiv (brace_p2_iii p) (brace_p2_v p)) ∧
    ¬ Nonempty (BraceEquiv (brace_p2_iv p) (brace_p2_v p)) ∧
    -- Multiplicative group structures
    Nonempty (MulGroupOf (brace_p2_ii p) ≃* Multiplicative (ZMod (p ^ 2))) ∧
    (if p = 2 then Nonempty (MulGroupOf (brace_p2_iii p) ≃* Multiplicative (ZMod 2 × ZMod 2))
      else Nonempty (MulGroupOf (brace_p2_iii p) ≃* Multiplicative (ZMod (p ^ 2)))) ∧
    Nonempty (MulGroupOf (brace_p2_iv p) ≃* Multiplicative (ZMod p × ZMod p)) ∧
    (if p = 2 then Nonempty (MulGroupOf (brace_p2_v p) ≃* Multiplicative (ZMod 4))
      else Nonempty (MulGroupOf (brace_p2_v p) ≃* Multiplicative (ZMod p × ZMod p)))

-- ============================================================================
-- Proposition 2.5 (as printed) and Theorem 3.2 (as printed)
-- ============================================================================

def D4_rels : Set (FreeGroup (Fin 2)) :=
  let x := FreeGroup.of (0 : Fin 2)
  let y := FreeGroup.of (1 : Fin 2)
  {x ^ 2, y ^ 4, y * x * (x * y ^ 3)⁻¹}

def D4_group : Type := PresentedGroup D4_rels

instance : Group D4_group := inferInstanceAs (Group (PresentedGroup D4_rels))

def Q_rels : Set (FreeGroup (Fin 2)) :=
  let x := FreeGroup.of (0 : Fin 2)
  let y := FreeGroup.of (1 : Fin 2)
  {x ^ 2 * (y ^ 2)⁻¹, x ^ 4, y ^ 4, y⁻¹ * x * y * x}

def Q_group : Type := PresentedGroup Q_rels

instance : Group Q_group := inferInstanceAs (Group (PresentedGroup Q_rels))

-- Printed presentation of M(p): [x,z] = [x,y] = 1, [x,y] = z
def M_printed_rels (p : ℕ) : Set (FreeGroup (Fin 3)) :=
  let x := FreeGroup.of (0 : Fin 3)
  let y := FreeGroup.of (1 : Fin 3)
  let z := FreeGroup.of (2 : Fin 3)
  {x ^ p, y ^ p, z ^ p,
   x * z * x⁻¹ * z⁻¹,
   x * y * x⁻¹ * y⁻¹,
   x * y * x⁻¹ * y⁻¹ * z⁻¹}

def M_printed (p : ℕ) : Type := PresentedGroup (M_printed_rels p)

instance (p : ℕ) : Group (M_printed p) := inferInstanceAs (Group (PresentedGroup (M_printed_rels p)))

-- Intended Heisenberg presentation of M(p) (used in Theorem 3.2 so refutation is independent of Prop 2.5 typo)
def M_heis_rels (p : ℕ) : Set (FreeGroup (Fin 3)) :=
  let x := FreeGroup.of (0 : Fin 3)
  let y := FreeGroup.of (1 : Fin 3)
  let z := FreeGroup.of (2 : Fin 3)
  {x ^ p, y ^ p, z ^ p,
   x * z * x⁻¹ * z⁻¹,
   y * z * y⁻¹ * z⁻¹,
   x * y * x⁻¹ * y⁻¹ * z⁻¹}

def M_heis (p : ℕ) : Type := PresentedGroup (M_heis_rels p)

instance (p : ℕ) : Group (M_heis p) := inferInstanceAs (Group (PresentedGroup (M_heis_rels p)))

def M3_rels (p : ℕ) : Set (FreeGroup (Fin 2)) :=
  let x := FreeGroup.of (0 : Fin 2)
  let y := FreeGroup.of (1 : Fin 2)
  {x ^ (p ^ 2), y ^ p, y⁻¹ * x * y * (x ^ (1 + p))⁻¹}

def M3_group (p : ℕ) : Type := PresentedGroup (M3_rels p)

instance (p : ℕ) : Group (M3_group p) := inferInstanceAs (Group (PresentedGroup (M3_rels p)))

/-- Proposition 2.5 (as printed) -/
def claim_3 : Prop :=
  ∀ (p : ℕ), Nat.Prime p →
    ∀ (G : Type) [Group G] [Fintype G],
      Fintype.card G = p ^ 3 →
      ¬ (∀ a b : G, a * b = b * a) →
      (p = 2 → Nonempty (G ≃* D4_group) ∨ Nonempty (G ≃* Q_group)) ∧
      (p ≠ 2 → Nonempty (G ≃* M_printed p) ∨ Nonempty (G ≃* M3_group p))

-- Helper for Theorem 3.2 entries
def isBraceEntry {A : Type} [inst : AddCommGroup A]
    (mul : A → A → A) (socCard : ℕ) (H : Type) [Group H] : Prop :=
  ∃ (B : LeftBrace A),
    B.addInst = inst ∧
    (∀ x y : A, B.mulInst.mul x y = mul x y) ∧
    Nat.card (socleSubgroup B) = socCard ∧
    Nonempty (MulGroupOf B ≃* H)

-- ============================================================================
-- Theorem 3.2 (Case p ≠ 2: complete list of left braces of order p^3, as printed)
-- ============================================================================

def thm32_zp3_mul (p : ℕ) : Fin 3 → ZMod (p ^ 3) → ZMod (p ^ 3) → ZMod (p ^ 3)
  | ⟨0, _⟩ => fun x₁ x₂ => x₁ + x₂ + (p : ZMod (p ^ 3)) * x₁ * x₂
  | ⟨1, _⟩ => fun x₁ x₂ => x₁ + x₂ + (p ^ 2 : ZMod (p ^ 3)) * x₁ * x₂
  | ⟨2, _⟩ => fun x₁ x₂ => x₁ + x₂

def isListedThm32 (p : ℕ) (ε : ZMod p) {A : Type} (G : LeftBrace A) : Prop :=
  -- (1) Z/(p^3)
  (∃ (i : Fin 3) (B : LeftBrace (ZMod (p ^ 3))),
    B.addInst = (inferInstance : AddCommGroup (ZMod (p ^ 3))) ∧
    (∀ x y, B.mulInst.mul x y = thm32_zp3_mul p i x y) ∧ Nonempty (BraceEquiv G B)) ∨
  -- (2) Z/(p) × Z/(p^2)
  (∃ (B : LeftBrace (ZMod p × ZMod (p ^ 2))),
    B.addInst = (inferInstance : AddCommGroup (ZMod p × ZMod (p ^ 2))) ∧
    Nonempty (BraceEquiv G B) ∧
    ((∃ lam : ℕ, lam ≤ (p - 1) / 2 ∧ ∀ u v, B.mulInst.mul u v =
        (u.1 + v.1, u.2 + v.2 + (p : ZMod (p ^ 2)) * ((ε.val : ZMod (p ^ 2)) * (u.1.val : ZMod (p ^ 2)) +
          (lam : ZMod (p ^ 2)) * u.2) * (v.1.val : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * u.2 * v.2)) ∨
     (∃ lam : ℕ, lam ≤ (p - 1) / 2 ∧ ∀ u v, B.mulInst.mul u v =
        (u.1 + v.1, u.2 + v.2 + (p : ZMod (p ^ 2)) * ((u.1.val : ZMod (p ^ 2)) +
          (lam : ZMod (p ^ 2)) * u.2) * (v.1.val : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * u.2 * v.2)) ∨
     (∃ lam : ℕ, 1 ≤ lam ∧ lam ≤ p - 1 ∧ ∀ u v, B.mulInst.mul u v =
        (u.1 + v.1, u.2 + v.2 + (p : ZMod (p ^ 2)) * (lam : ZMod (p ^ 2)) * u.2 * (v.1.val : ZMod (p ^ 2)) +
          (p : ZMod (p ^ 2)) * (u.1.val : ZMod (p ^ 2)) * v.2)) ∨
     (∀ u v, B.mulInst.mul u v =
        (u.1 + v.1, u.2 + v.2 - (p : ZMod (p ^ 2)) * u.2 * (v.1.val : ZMod (p ^ 2)) +
          (p : ZMod (p ^ 2)) * ((u.1.val : ZMod (p ^ 2)) + u.2) * v.2)) ∨
     (∃ a : ZMod p, ∀ u v, B.mulInst.mul u v =
        (u.1 + v.1 + (u.2.val : ZMod p) * (v.2.val : ZMod p),
          u.2 + v.2 + (p : ZMod (p ^ 2)) * (a.val : ZMod (p ^ 2)) * u.2 * (v.1.val : ZMod (p ^ 2)) +
            (p : ZMod (p ^ 2)) * (u.1.val : ZMod (p ^ 2)) * v.2 +
            (p : ZMod (p ^ 2)) * ((a.val : ZMod (p ^ 2)) - 1) * (Nat.choose u.2.val 2 : ZMod (p ^ 2)) * v.2)) ∨
     (∃ a : ZMod p, ∀ u v, B.mulInst.mul u v =
        (u.1 + v.1 + (u.2.val : ZMod p) * (v.2.val : ZMod p),
          u.2 + v.2 + (p : ZMod (p ^ 2)) * (a.val : ZMod (p ^ 2)) * u.2 * (v.1.val : ZMod (p ^ 2)) +
            (p : ZMod (p ^ 2)) * (ε.val : ZMod (p ^ 2)) * (u.1.val : ZMod (p ^ 2)) * v.2 +
            (p : ZMod (p ^ 2)) * ((a.val : ZMod (p ^ 2)) - (ε.val : ZMod (p ^ 2))) *
              (Nat.choose u.2.val 2 : ZMod (p ^ 2)) * v.2)) ∨
     (∀ u v, B.mulInst.mul u v = (u.1 + v.1, u.2 + v.2 + (p : ZMod (p ^ 2)) * (u.1.val : ZMod (p ^ 2)) * v.2)) ∨
     (∀ u v, B.mulInst.mul u v = (u.1 + v.1, u.2 + v.2 + (p : ZMod (p ^ 2)) * u.2 * v.2)) ∨
     (∀ u v, B.mulInst.mul u v = (u.1 + v.1, u.2 + v.2 + (p : ZMod (p ^ 2)) * u.2 * (v.1.val : ZMod (p ^ 2)))) ∨
     (∀ u v, B.mulInst.mul u v = (u.1 + v.1, u.2 + v.2 + (p : ZMod (p ^ 2)) * (u.1.val : ZMod (p ^ 2)) * (v.1.val : ZMod (p ^ 2)))) ∨
     (∀ u v, B.mulInst.mul u v = (u.1 + v.1, u.2 + v.2 + (p : ZMod (p ^ 2)) * ((u.1.val : ZMod (p ^ 2)) + u.2) * (v.1.val : ZMod (p ^ 2)))) ∨
     (∀ u v, B.mulInst.mul u v = (u.1 + v.1 + (u.2.val : ZMod p) * (v.2.val : ZMod p), u.2 + v.2)) ∨
     (∀ u v, B.mulInst.mul u v = (u.1 + v.1 + (u.2.val : ZMod p) * (v.2.val : ZMod p),
        u.2 + v.2 + (p : ZMod (p ^ 2)) * u.2 * (v.1.val : ZMod (p ^ 2)) +
          (p : ZMod (p ^ 2)) * (Nat.choose u.2.val 2 : ZMod (p ^ 2)) * v.2)) ∨
     (∀ u v, B.mulInst.mul u v = (u.1 + v.1 + (u.2.val : ZMod p) * (v.2.val : ZMod p),
        u.2 + v.2 + (p : ZMod (p ^ 2)) * (ε.val : ZMod (p ^ 2)) * u.2 * (v.1.val : ZMod (p ^ 2)) +
          (p : ZMod (p ^ 2)) * (ε.val : ZMod (p ^ 2)) * (Nat.choose u.2.val 2 : ZMod (p ^ 2)) * v.2)) ∨
     (∀ u v, B.mulInst.mul u v = (u.1 + v.1, u.2 + v.2)))) ∨
  -- (3) (Z/(p))^3
  (∃ (B : LeftBrace (ZMod p × ZMod p × ZMod p)),
    B.addInst = (inferInstance : AddCommGroup (ZMod p × ZMod p × ZMod p)) ∧
    Nonempty (BraceEquiv G B) ∧
    ((∀ u v, B.mulInst.mul u v = (u.1 + v.1 - u.2.2 * v.2.1 + u.2.1 * v.2.2, u.2.1 + v.2.1, u.2.2 + v.2.2)) ∨
     (∃ lam : ℕ, lam ≤ (p - 1) / 2 ∧ ∀ u v, B.mulInst.mul u v =
        (u.1 + v.1 + (u.2.1 + (lam : ZMod p) * u.2.2) * v.2.1 + u.2.2 * v.2.2, u.2.1 + v.2.1, u.2.2 + v.2.2)) ∨
     (∃ lam : ℕ, lam ≤ (p - 1) / 2 ∧ ∀ u v, B.mulInst.mul u v =
        (u.1 + v.1 + (ε * u.2.1 + (lam : ZMod p) * u.2.2) * v.2.1 + u.2.2 * v.2.2, u.2.1 + v.2.1, u.2.2 + v.2.2)) ∨
     (∃ c : ZMod p, ∀ u v, B.mulInst.mul u v =
        (u.1 + v.1 + c * u.2.2 * v.2.1 + u.2.1 * v.2.2 + (c - 1) * (Nat.choose u.2.2.val 2 : ZMod p) * v.2.2,
          u.2.1 + v.2.1 + u.2.2 * v.2.2, u.2.2 + v.2.2)) ∨
     (∀ u v, B.mulInst.mul u v = (u.1 + v.1 + u.2.1 * v.2.1, u.2.1 + v.2.1, u.2.2 + v.2.2)) ∨
     (∀ u v, B.mulInst.mul u v = (u.1 + v.1 + u.2.2 * v.2.1, u.2.1 + v.2.1, u.2.2 + v.2.2)) ∨
     (∀ u v, B.mulInst.mul u v = (u.1 + v.1 + u.2.2 * v.2.1 + (Nat.choose u.2.2.val 2 : ZMod p) * v.2.2,
        u.2.1 + v.2.1 + u.2.2 * v.2.2, u.2.2 + v.2.2)) ∨
     (∀ u v, B.mulInst.mul u v = (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2))))

/-- Theorem 3.2 (Case p ≠ 2, as printed) -/
def claim_4 : Prop :=
  ∀ (p : ℕ), Nat.Prime p → p ≠ 2 → ∀ (ε : ZMod p), ¬ IsSquare ε →
    -- (1) Additive group Z/(p^3)
    isBraceEntry (A := ZMod (p ^ 3))
      (fun x₁ x₂ => x₁ + x₂ + (p : ZMod (p ^ 3)) * x₁ * x₂) p (Multiplicative (ZMod (p ^ 3))) ∧
    isBraceEntry (A := ZMod (p ^ 3))
      (fun x₁ x₂ => x₁ + x₂ + (p ^ 2 : ZMod (p ^ 3)) * x₁ * x₂) (p ^ 2) (Multiplicative (ZMod (p ^ 3))) ∧
    isBraceEntry (A := ZMod (p ^ 3))
      (fun x₁ x₂ => x₁ + x₂) (p ^ 3) (Multiplicative (ZMod (p ^ 3))) ∧
    -- (2) Additive group Z/(p) × Z/(p^2)
    -- Socle of order p
    (∀ lam : ℕ, lam ≤ (p - 1) / 2 →
      let mul : ZMod p × ZMod (p ^ 2) → ZMod p × ZMod (p ^ 2) → ZMod p × ZMod (p ^ 2) :=
        fun u v => (u.1 + v.1,
          u.2 + v.2 + (p : ZMod (p ^ 2)) * ((ε.val : ZMod (p ^ 2)) * (u.1.val : ZMod (p ^ 2)) +
            (lam : ZMod (p ^ 2)) * u.2) * (v.1.val : ZMod (p ^ 2)) +
            (p : ZMod (p ^ 2)) * u.2 * v.2)
      if lam = 0 then isBraceEntry mul p (Multiplicative (ZMod p × ZMod (p ^ 2)))
      else isBraceEntry mul p (M3_group p)) ∧
    (∀ lam : ℕ, lam ≤ (p - 1) / 2 →
      let mul : ZMod p × ZMod (p ^ 2) → ZMod p × ZMod (p ^ 2) → ZMod p × ZMod (p ^ 2) :=
        fun u v => (u.1 + v.1,
          u.2 + v.2 + (p : ZMod (p ^ 2)) * ((u.1.val : ZMod (p ^ 2)) +
            (lam : ZMod (p ^ 2)) * u.2) * (v.1.val : ZMod (p ^ 2)) +
            (p : ZMod (p ^ 2)) * u.2 * v.2)
      if lam = 0 then isBraceEntry mul p (Multiplicative (ZMod p × ZMod (p ^ 2)))
      else isBraceEntry mul p (M3_group p)) ∧
    (∀ lam : ℕ, 1 ≤ lam → lam ≤ p - 1 →
      let mul : ZMod p × ZMod (p ^ 2) → ZMod p × ZMod (p ^ 2) → ZMod p × ZMod (p ^ 2) :=
        fun u v => (u.1 + v.1,
          u.2 + v.2 + (p : ZMod (p ^ 2)) * (lam : ZMod (p ^ 2)) * u.2 * (v.1.val : ZMod (p ^ 2)) +
            (p : ZMod (p ^ 2)) * (u.1.val : ZMod (p ^ 2)) * v.2)
      if lam = 1 then isBraceEntry mul p (Multiplicative (ZMod p × ZMod (p ^ 2)))
      else isBraceEntry mul p (M3_group p)) ∧
    isBraceEntry (A := ZMod p × ZMod (p ^ 2))
      (fun u v => (u.1 + v.1,
        u.2 + v.2 - (p : ZMod (p ^ 2)) * u.2 * (v.1.val : ZMod (p ^ 2)) +
          (p : ZMod (p ^ 2)) * ((u.1.val : ZMod (p ^ 2)) + u.2) * v.2))
      p (M3_group p) ∧
    (∀ a : ZMod p,
      let mul : ZMod p × ZMod (p ^ 2) → ZMod p × ZMod (p ^ 2) → ZMod p × ZMod (p ^ 2) :=
        fun u v => (u.1 + v.1 + (u.2.val : ZMod p) * (v.2.val : ZMod p),
          u.2 + v.2 + (p : ZMod (p ^ 2)) * (a.val : ZMod (p ^ 2)) * u.2 * (v.1.val : ZMod (p ^ 2)) +
            (p : ZMod (p ^ 2)) * (u.1.val : ZMod (p ^ 2)) * v.2 +
            (p : ZMod (p ^ 2)) * ((a.val : ZMod (p ^ 2)) - 1) * (Nat.choose u.2.val 2 : ZMod (p ^ 2)) * v.2)
      if p = 3 then
        (if a = 1 then isBraceEntry mul p (Multiplicative (ZMod p × ZMod (p ^ 2)))
         else if a = -1 then isBraceEntry mul p (M_heis p)
         else isBraceEntry mul p (M3_group p))
      else
        (if a = 1 then isBraceEntry mul p (Multiplicative (ZMod p × ZMod (p ^ 2)))
         else isBraceEntry mul p (M3_group p))) ∧
    (∀ a : ZMod p,
      let mul : ZMod p × ZMod (p ^ 2) → ZMod p × ZMod (p ^ 2) → ZMod p × ZMod (p ^ 2) :=
        fun u v => (u.1 + v.1 + (u.2.val : ZMod p) * (v.2.val : ZMod p),
          u.2 + v.2 + (p : ZMod (p ^ 2)) * (a.val : ZMod (p ^ 2)) * u.2 * (v.1.val : ZMod (p ^ 2)) +
            (p : ZMod (p ^ 2)) * (ε.val : ZMod (p ^ 2)) * (u.1.val : ZMod (p ^ 2)) * v.2 +
            (p : ZMod (p ^ 2)) * ((a.val : ZMod (p ^ 2)) - (ε.val : ZMod (p ^ 2))) *
              (Nat.choose u.2.val 2 : ZMod (p ^ 2)) * v.2)
      if p = 3 then
        (if a = -1 then isBraceEntry mul p (Multiplicative (ZMod p × ZMod p × ZMod p))
         else isBraceEntry mul p (M3_group p))
      else
        (if a = ε then isBraceEntry mul p (Multiplicative (ZMod p × ZMod (p ^ 2)))
         else isBraceEntry mul p (M3_group p))) ∧
    -- Socle of order p^2
    isBraceEntry (A := ZMod p × ZMod (p ^ 2))
      (fun u v => (u.1 + v.1, u.2 + v.2 + (p : ZMod (p ^ 2)) * (u.1.val : ZMod (p ^ 2)) * v.2))
      (p ^ 2) (M3_group p) ∧
    isBraceEntry (A := ZMod p × ZMod (p ^ 2))
      (fun u v => (u.1 + v.1, u.2 + v.2 + (p : ZMod (p ^ 2)) * u.2 * v.2))
      (p ^ 2) (Multiplicative (ZMod p × ZMod (p ^ 2))) ∧
    isBraceEntry (A := ZMod p × ZMod (p ^ 2))
      (fun u v => (u.1 + v.1, u.2 + v.2 + (p : ZMod (p ^ 2)) * u.2 * (v.1.val : ZMod (p ^ 2))))
      (p ^ 2) (M3_group p) ∧
    isBraceEntry (A := ZMod p × ZMod (p ^ 2))
      (fun u v => (u.1 + v.1, u.2 + v.2 + (p : ZMod (p ^ 2)) * (u.1.val : ZMod (p ^ 2)) * (v.1.val : ZMod (p ^ 2))))
      (p ^ 2) (Multiplicative (ZMod p × ZMod (p ^ 2))) ∧
    isBraceEntry (A := ZMod p × ZMod (p ^ 2))
      (fun u v => (u.1 + v.1,
        u.2 + v.2 + (p : ZMod (p ^ 2)) * ((u.1.val : ZMod (p ^ 2)) + u.2) * (v.1.val : ZMod (p ^ 2))))
      (p ^ 2) (M3_group p) ∧
    isBraceEntry (A := ZMod p × ZMod (p ^ 2))
      (fun u v => (u.1 + v.1 + (u.2.val : ZMod p) * (v.2.val : ZMod p), u.2 + v.2))
      (p ^ 2) (Multiplicative (ZMod p × ZMod (p ^ 2))) ∧
    isBraceEntry (A := ZMod p × ZMod (p ^ 2))
      (fun u v => (u.1 + v.1 + (u.2.val : ZMod p) * (v.2.val : ZMod p),
        u.2 + v.2 + (p : ZMod (p ^ 2)) * u.2 * (v.1.val : ZMod (p ^ 2)) +
          (p : ZMod (p ^ 2)) * (Nat.choose u.2.val 2 : ZMod (p ^ 2)) * v.2))
      (p ^ 2) (M3_group p) ∧
    isBraceEntry (A := ZMod p × ZMod (p ^ 2))
      (fun u v => (u.1 + v.1 + (u.2.val : ZMod p) * (v.2.val : ZMod p),
        u.2 + v.2 + (p : ZMod (p ^ 2)) * (ε.val : ZMod (p ^ 2)) * u.2 * (v.1.val : ZMod (p ^ 2)) +
          (p : ZMod (p ^ 2)) * (ε.val : ZMod (p ^ 2)) * (Nat.choose u.2.val 2 : ZMod (p ^ 2)) * v.2))
      (p ^ 2) (M3_group p) ∧
    -- Socle of order p^3 (printed as (G, ·) ≅ M_3(p)!)
    isBraceEntry (A := ZMod p × ZMod (p ^ 2))
      (fun u v => (u.1 + v.1, u.2 + v.2))
      (p ^ 3) (M3_group p) ∧
    -- (3) Additive group (Z/(p))^3
    -- Socle of order p
    isBraceEntry (A := ZMod p × ZMod p × ZMod p)
      (fun u v => (u.1 + v.1 - u.2.2 * v.2.1 + u.2.1 * v.2.2, u.2.1 + v.2.1, u.2.2 + v.2.2))
      p (M_heis p) ∧
    (∀ lam : ℕ, lam ≤ (p - 1) / 2 →
      let mul : ZMod p × ZMod p × ZMod p → ZMod p × ZMod p × ZMod p → ZMod p × ZMod p × ZMod p :=
        fun u v => (u.1 + v.1 + (u.2.1 + (lam : ZMod p) * u.2.2) * v.2.1 + u.2.2 * v.2.2,
          u.2.1 + v.2.1, u.2.2 + v.2.2)
      if lam = 0 then isBraceEntry mul p (Multiplicative (ZMod p × ZMod p × ZMod p))
      else isBraceEntry mul p (M_heis p)) ∧
    (∀ lam : ℕ, lam ≤ (p - 1) / 2 →
      let mul : ZMod p × ZMod p × ZMod p → ZMod p × ZMod p × ZMod p → ZMod p × ZMod p × ZMod p :=
        fun u v => (u.1 + v.1 + (ε * u.2.1 + (lam : ZMod p) * u.2.2) * v.2.1 + u.2.2 * v.2.2,
          u.2.1 + v.2.1, u.2.2 + v.2.2)
      if lam = 0 then isBraceEntry mul p (Multiplicative (ZMod p × ZMod p × ZMod p))
      else isBraceEntry mul p (M_heis p)) ∧
    (∀ c : ZMod p,
      let mul : ZMod p × ZMod p × ZMod p → ZMod p × ZMod p × ZMod p → ZMod p × ZMod p × ZMod p :=
        fun u v => (u.1 + v.1 + c * u.2.2 * v.2.1 + u.2.1 * v.2.2 +
          (c - 1) * (Nat.choose u.2.2.val 2 : ZMod p) * v.2.2,
          u.2.1 + v.2.1 + u.2.2 * v.2.2, u.2.2 + v.2.2)
      if p = 3 then
        (if c = 0 then isBraceEntry mul p (M_heis p)
         else if c = 1 then isBraceEntry mul p (Multiplicative (ZMod p × ZMod (p ^ 2)))
         else isBraceEntry mul p (M3_group p))
      else
        (if c = 1 then isBraceEntry mul p (Multiplicative (ZMod p × ZMod p × ZMod p))
         else isBraceEntry mul p (M_heis p))) ∧
    -- Socle of order p^2
    isBraceEntry (A := ZMod p × ZMod p × ZMod p)
      (fun u v => (u.1 + v.1 + u.2.1 * v.2.1, u.2.1 + v.2.1, u.2.2 + v.2.2))
      (p ^ 2) (Multiplicative (ZMod p × ZMod p × ZMod p)) ∧
    isBraceEntry (A := ZMod p × ZMod p × ZMod p)
      (fun u v => (u.1 + v.1 + u.2.2 * v.2.1, u.2.1 + v.2.1, u.2.2 + v.2.2))
      (p ^ 2) (M_heis p) ∧
    (if p = 3 then
      isBraceEntry (A := ZMod p × ZMod p × ZMod p)
        (fun u v => (u.1 + v.1 + u.2.2 * v.2.1 + (Nat.choose u.2.2.val 2 : ZMod p) * v.2.2,
          u.2.1 + v.2.1 + u.2.2 * v.2.2, u.2.2 + v.2.2))
        (p ^ 2) (M3_group p)
     else
      isBraceEntry (A := ZMod p × ZMod p × ZMod p)
        (fun u v => (u.1 + v.1 + u.2.2 * v.2.1 + (Nat.choose u.2.2.val 2 : ZMod p) * v.2.2,
          u.2.1 + v.2.1 + u.2.2 * v.2.2, u.2.2 + v.2.2))
        (p ^ 2) (M_heis p)) ∧
    -- Socle of order p^3
    isBraceEntry (A := ZMod p × ZMod p × ZMod p)
      (fun u v => (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2))
      (p ^ 3) (Multiplicative (ZMod p × ZMod p × ZMod p)) ∧
    -- Completeness: every left brace of order p^3 is isomorphic to one of the listed braces
    (∀ (A : Type) [Fintype A] (G : LeftBrace A), Fintype.card A = p ^ 3 → isListedThm32 p ε G)

-- ============================================================================
-- Theorem 3.1 (Case p = 2: complete list of 27 left braces of order 8)
-- ============================================================================

def thm31_z8_mul : Fin 5 → ZMod 8 → ZMod 8 → ZMod 8
  | ⟨0, _⟩ => fun x₁ x₂ => x₁ + x₂ + 2 * x₁ * x₂
  | ⟨1, _⟩ => fun x₁ x₂ => x₁ + (1 + 2 * 1) ^ x₁.val * x₂
  | ⟨2, _⟩ => fun x₁ x₂ => x₁ + (1 + 2 * 2) ^ x₁.val * x₂
  | ⟨3, _⟩ => fun x₁ x₂ => x₁ + (1 + 2 * 3) ^ x₁.val * x₂
  | ⟨4, _⟩ => fun x₁ x₂ => x₁ + x₂

def thm31_z24_mul : Fin 14 → ZMod 2 × ZMod 4 → ZMod 2 × ZMod 4 → ZMod 2 × ZMod 4
  | ⟨0, _⟩ => fun u v =>
      -- (y, z + 2x) coordinates: y = u.1, z = u.2.val % 2, x = u.2.val / 2
      let y₁ := u.1; let z₁ := u.2.val % 2; let x₁ := u.2.val / 2
      let y₂ := v.1; let z₂ := v.2.val % 2
      (y₁ + y₂ + ((x₁ : ZMod 2) + y₁ + (z₁ : ZMod 2) + y₁ * (z₁ : ZMod 2)) * (z₂ : ZMod 2),
       u.2 + v.2 + 2 * (z₁ : ZMod 4) * (y₂.val : ZMod 4) +
         2 * ((y₁.val : ZMod 4) + (x₁ : ZMod 4) * (z₁ : ZMod 4)) * (z₂ : ZMod 4))
  | ⟨1, _⟩ => fun u v =>
      (u.1 + v.1, u.2 + v.2 + 2 * (u.1.val : ZMod 4) * (v.1.val : ZMod 4) + 2 * u.2 * v.2)
  | ⟨2, _⟩ => fun u v =>
      (u.1 + v.1, u.2 + v.2 + 2 * ((u.1.val : ZMod 4) + u.2) * (v.1.val : ZMod 4) + 2 * u.2 * v.2)
  | ⟨3, _⟩ => fun u v =>
      (u.1 + v.1, u.2 + v.2 + 2 * u.2 * (v.1.val : ZMod 4) + 2 * (u.1.val : ZMod 4) * v.2)
  | ⟨4, _⟩ => fun u v =>
      (u.1 + v.1, u.2 + v.2 + 2 * u.2 * (v.1.val : ZMod 4) + 2 * ((u.1.val : ZMod 4) + u.2) * v.2)
  | ⟨5, _⟩ => fun u v =>
      (u.1 + v.1 + (u.2.val : ZMod 2) * (v.2.val : ZMod 2),
       u.2 + v.2 + 2 * u.2 * (v.1.val : ZMod 4) + 2 * (u.1.val : ZMod 4) * v.2)
  | ⟨6, _⟩ => fun u v =>
      (u.1 + v.1 + (v.2.val : ZMod 2) * ((∑ i ∈ Finset.Ico 1 u.2.val, i : ℕ) : ZMod 2),
       u.2 + v.2 + 2 * u.2 * v.2)
  | ⟨7, _⟩ => fun u v => (u.1 + v.1, u.2 + v.2 + 2 * (u.1.val : ZMod 4) * v.2)
  | ⟨8, _⟩ => fun u v => (u.1 + v.1, u.2 + v.2 + 2 * u.2 * v.2)
  | ⟨9, _⟩ => fun u v => (u.1 + v.1, u.2 + v.2 + 2 * u.2 * (v.1.val : ZMod 4))
  | ⟨10, _⟩ => fun u v => (u.1 + v.1, u.2 + v.2 + 2 * (u.1.val : ZMod 4) * (v.1.val : ZMod 4))
  | ⟨11, _⟩ => fun u v => (u.1 + v.1, u.2 + v.2 + 2 * ((u.1.val : ZMod 4) + u.2) * (v.1.val : ZMod 4))
  | ⟨12, _⟩ => fun u v => (u.1 + v.1 + (u.2.val : ZMod 2) * (v.2.val : ZMod 2), u.2 + v.2)
  | ⟨13, _⟩ => fun u v => (u.1 + v.1, u.2 + v.2)

def thm31_z23_mul : Fin 8 → ZMod 2 × ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 × ZMod 2
  | ⟨0, _⟩ => fun u v =>
      (u.1 + v.1 + u.2.2 * v.2.1 + u.1 * v.2.2 + u.2.1 * v.2.2 + u.1 * u.2.2 * v.2.2,
       u.2.1 + v.2.1 + u.2.2 * v.2.2 + u.1 * v.2.2 + u.2.1 * u.2.2 * v.2.2,
       u.2.2 + v.2.2)
  | ⟨1, _⟩ => fun u v => (u.1 + v.1 + u.2.2 * v.2.1 + u.2.1 * v.2.2, u.2.1 + v.2.1, u.2.2 + v.2.2)
  | ⟨2, _⟩ => fun u v => (u.1 + v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2, u.2.1 + v.2.1, u.2.2 + v.2.2)
  | ⟨3, _⟩ => fun u v => (u.1 + v.1 + (u.2.1 + u.2.2) * v.2.1 + u.2.2 * v.2.2, u.2.1 + v.2.1, u.2.2 + v.2.2)
  | ⟨4, _⟩ => fun u v => (u.1 + v.1 + u.2.2 * v.2.1 + u.2.1 * v.2.2, u.2.1 + v.2.1 + u.2.2 * v.2.2, u.2.2 + v.2.2)
  | ⟨5, _⟩ => fun u v => (u.1 + v.1 + u.2.1 * v.2.1, u.2.1 + v.2.1, u.2.2 + v.2.2)
  | ⟨6, _⟩ => fun u v => (u.1 + v.1 + u.2.2 * v.2.1, u.2.1 + v.2.1, u.2.2 + v.2.2)
  | ⟨7, _⟩ => fun u v => (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)

/-- Theorem 3.1 (Case p = 2) -/
def claim_5 : Prop :=
  -- (1) All 5 listed braces on ZMod 8 with stated socle orders and multiplicative groups
  isBraceEntry (thm31_z8_mul 0) 2 (Multiplicative (ZMod 2 × ZMod 4)) ∧
  isBraceEntry (thm31_z8_mul 1) 4 Q_group ∧
  isBraceEntry (thm31_z8_mul 2) 4 (Multiplicative (ZMod 8)) ∧
  isBraceEntry (thm31_z8_mul 3) 4 D4_group ∧
  isBraceEntry (thm31_z8_mul 4) 8 (Multiplicative (ZMod 8)) ∧
  -- (2) All 14 listed braces on ZMod 2 × ZMod 4 with stated socle orders and multiplicative groups
  isBraceEntry (thm31_z24_mul 0) 1 D4_group ∧
  isBraceEntry (thm31_z24_mul 1) 2 (Multiplicative (ZMod 2 × ZMod 4)) ∧
  isBraceEntry (thm31_z24_mul 2) 2 D4_group ∧
  isBraceEntry (thm31_z24_mul 3) 2 (Multiplicative (ZMod 2 × ZMod 4)) ∧
  isBraceEntry (thm31_z24_mul 4) 2 (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) ∧
  isBraceEntry (thm31_z24_mul 5) 2 (Multiplicative (ZMod 2 × ZMod 4)) ∧
  isBraceEntry (thm31_z24_mul 6) 2 D4_group ∧
  isBraceEntry (thm31_z24_mul 7) 4 D4_group ∧
  isBraceEntry (thm31_z24_mul 8) 4 (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) ∧
  isBraceEntry (thm31_z24_mul 9) 4 D4_group ∧
  isBraceEntry (thm31_z24_mul 10) 4 (Multiplicative (ZMod 2 × ZMod 4)) ∧
  isBraceEntry (thm31_z24_mul 11) 4 Q_group ∧
  isBraceEntry (thm31_z24_mul 12) 4 (Multiplicative (ZMod 2 × ZMod 4)) ∧
  isBraceEntry (thm31_z24_mul 13) 8 (Multiplicative (ZMod 2 × ZMod 4)) ∧
  -- (3) All 8 listed braces on (ZMod 2)^3 with stated socle orders and multiplicative groups
  isBraceEntry (thm31_z23_mul 0) 1 D4_group ∧
  isBraceEntry (thm31_z23_mul 1) 2 (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) ∧
  isBraceEntry (thm31_z23_mul 2) 2 (Multiplicative (ZMod 2 × ZMod 4)) ∧
  isBraceEntry (thm31_z23_mul 3) 2 Q_group ∧
  isBraceEntry (thm31_z23_mul 4) 2 (Multiplicative (ZMod 2 × ZMod 4)) ∧
  isBraceEntry (thm31_z23_mul 5) 4 (Multiplicative (ZMod 2 × ZMod 4)) ∧
  isBraceEntry (thm31_z23_mul 6) 4 D4_group ∧
  isBraceEntry (thm31_z23_mul 7) 8 (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) ∧
  -- (4) Pairwise non-isomorphism within each additive group (distinct additive groups are already non-isomorphic)
  (∀ (i j : Fin 5) (B₁ B₂ : LeftBrace (ZMod 8)),
    B₁.addInst = (inferInstance : AddCommGroup (ZMod 8)) →
    B₂.addInst = (inferInstance : AddCommGroup (ZMod 8)) →
    (∀ x y, B₁.mulInst.mul x y = thm31_z8_mul i x y) →
    (∀ x y, B₂.mulInst.mul x y = thm31_z8_mul j x y) →
    Nonempty (BraceEquiv B₁ B₂) → i = j) ∧
  (∀ (i j : Fin 14) (B₁ B₂ : LeftBrace (ZMod 2 × ZMod 4)),
    B₁.addInst = (inferInstance : AddCommGroup (ZMod 2 × ZMod 4)) →
    B₂.addInst = (inferInstance : AddCommGroup (ZMod 2 × ZMod 4)) →
    (∀ x y, B₁.mulInst.mul x y = thm31_z24_mul i x y) →
    (∀ x y, B₂.mulInst.mul x y = thm31_z24_mul j x y) →
    Nonempty (BraceEquiv B₁ B₂) → i = j) ∧
  (∀ (i j : Fin 8) (B₁ B₂ : LeftBrace (ZMod 2 × ZMod 2 × ZMod 2)),
    B₁.addInst = (inferInstance : AddCommGroup (ZMod 2 × ZMod 2 × ZMod 2)) →
    B₂.addInst = (inferInstance : AddCommGroup (ZMod 2 × ZMod 2 × ZMod 2)) →
    (∀ x y, B₁.mulInst.mul x y = thm31_z23_mul i x y) →
    (∀ x y, B₂.mulInst.mul x y = thm31_z23_mul j x y) →
    Nonempty (BraceEquiv B₁ B₂) → i = j) ∧
  -- (5) Completeness: every left brace of order 8 is isomorphic to one of the 27 listed braces
  (∀ (A : Type) [Fintype A] (G : LeftBrace A), Fintype.card A = 8 →
    (∃ (i : Fin 5) (B : LeftBrace (ZMod 8)),
      B.addInst = (inferInstance : AddCommGroup (ZMod 8)) ∧
      (∀ x y, B.mulInst.mul x y = thm31_z8_mul i x y) ∧ Nonempty (BraceEquiv G B)) ∨
    (∃ (i : Fin 14) (B : LeftBrace (ZMod 2 × ZMod 4)),
      B.addInst = (inferInstance : AddCommGroup (ZMod 2 × ZMod 4)) ∧
      (∀ x y, B.mulInst.mul x y = thm31_z24_mul i x y) ∧ Nonempty (BraceEquiv G B)) ∨
    (∃ (i : Fin 8) (B : LeftBrace (ZMod 2 × ZMod 2 × ZMod 2)),
      B.addInst = (inferInstance : AddCommGroup (ZMod 2 × ZMod 2 × ZMod 2)) ∧
      (∀ x y, B.mulInst.mul x y = thm31_z23_mul i x y) ∧ Nonempty (BraceEquiv G B)))

-- ============================================================================
-- Proof of claim_1 (Theorem 2.1)
-- ============================================================================

theorem prove_claim_1 : claim_1 := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Extension construction
    intro H A _ B σ h hσ hh hcompat E
    have hmul : ∀ x y : H, (h (E.mulInst.mul x y)).val = B.mulInst.mul (h x).val (h y).val := by
      intro x y
      change (h (x + Multiplicative.toAdd (σ ⟨(h x).val⟩) y)).val = B.mulInst.mul (h x).val (h y).val
      rw [map_add, hcompat (h x).val y]
      letI : AddCommGroup A := B.addInst
      change (h x).val + (B.mulInst.mul (h x).val (h y).val - (h x).val) =
        B.mulInst.mul (h x).val (h y).val
      abel
    have hsoc : ∀ m : H, (⟨m⟩ : AddGroupOf E) ∈ socleSubgroup E ↔ h m = 0 := by
      intro m
      rw [mem_socle_iff_mul_eq_add]
      constructor
      · intro hm
        have hσm : σ ⟨(h m).val⟩ = 1 := by
          apply Multiplicative.toAdd.injective
          ext y
          have hmy := hm y
          change m + Multiplicative.toAdd (σ ⟨(h m).val⟩) y = m + y at hmy
          exact add_left_cancel hmy
        have h1 : (⟨(h m).val⟩ : MulGroupOf B) = 1 := hσ (hσm.trans σ.map_one.symm)
        have hval : (h m).val = B.mulInst.one := congrArg MulGroupOf.val h1
        rw [bOne_eq_bZero B] at hval
        exact congrArg AddGroupOf.mk hval
      · intro hm y
        have hval : (h m).val = B.mulInst.one := by
          rw [hm, bOne_eq_bZero B]; rfl
        change m + Multiplicative.toAdd (σ ⟨(h m).val⟩) y = m + y
        rw [hval]
        have h1 : σ ⟨B.mulInst.one⟩ = 1 := σ.map_one
        rw [h1]; rfl
    refine ⟨hmul, hsoc, ?_⟩
    -- Build BraceEquiv (quotSocle E) B via QuotientAddGroup.quotientKerEquivOfSurjective
    let h' : AddGroupOf E →+ AddGroupOf B :=
      { toFun := fun x => h x.val
        map_zero' := h.map_zero
        map_add' := fun x y => h.map_add x.val y.val }
    have hker : h'.ker = socleSubgroup E := by
      ext ⟨m⟩
      exact (hsoc m).symm
    have hsurj' : Function.Surjective h' := fun b =>
      let ⟨m, hm⟩ := hh b
      ⟨⟨m⟩, hm⟩
    let eKer : (AddGroupOf E ⧸ socleSubgroup E) ≃+ (AddGroupOf E ⧸ h'.ker) :=
      QuotientAddGroup.quotientAddEquivOfEq hker.symm
    let eAdd : (AddGroupOf E ⧸ socleSubgroup E) ≃+ AddGroupOf B :=
      eKer.trans (QuotientAddGroup.quotientKerEquivOfSurjective h' hsurj')
    let eVal : (AddGroupOf E ⧸ socleSubgroup E) ≃ A :=
      eAdd.toEquiv.trans
        { toFun := AddGroupOf.val
          invFun := AddGroupOf.mk
          left_inv := fun ⟨_⟩ => rfl
          right_inv := fun _ => rfl }
    have heVal_mk : ∀ m : H, eVal (QuotientAddGroup.mk ⟨m⟩) = (h m).val := fun m => rfl
    refine ⟨{ toEquiv := eVal
              map_add' := fun x y => by
                exact Quotient.inductionOn₂' x y (fun ⟨a⟩ ⟨b⟩ => by
                  show (h (a + b)).val = B.addInst.add (h a).val (h b).val
                  exact congrArg AddGroupOf.val (h.map_add a b))
              map_mul' := fun x y => by
                exact Quotient.inductionOn₂' x y (fun ⟨a⟩ ⟨b⟩ => by
                  show (h (E.mulInst.mul a b)).val = B.mulInst.mul (h a).val (h b).val
                  exact hmul a b) }⟩
  · -- Part 2: Isomorphism criterion
    intro H A _ B σ σ' h h' _ _ _ _ hcompat hcompat'
    constructor
    · rintro ⟨e⟩
      let F0 : AddAut H :=
        { toEquiv := e.toEquiv.symm
          map_add' := fun x y => by
            apply e.toEquiv.injective
            change e.toEquiv (e.toEquiv.symm (x + y)) =
              e.toEquiv (e.toEquiv.symm x + e.toEquiv.symm y)
            have hadd := e.map_add' (e.toEquiv.symm x) (e.toEquiv.symm y)
            change e.toEquiv (e.toEquiv.symm x + e.toEquiv.symm y) =
              e.toEquiv (e.toEquiv.symm x) + e.toEquiv (e.toEquiv.symm y) at hadd
            rw [hadd, e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply,
              e.toEquiv.apply_symm_apply] }
      refine ⟨Multiplicative.ofAdd F0, fun m => ?_⟩
      apply Multiplicative.toAdd.injective
      ext y
      have hmul := e.map_mul' (F0 m) (F0 y)
      change e.toEquiv (F0 m + Multiplicative.toAdd (σ ⟨(h (F0 m)).val⟩) (F0 y)) =
        e.toEquiv (F0 m) + Multiplicative.toAdd (σ' ⟨(h' (e.toEquiv (F0 m))).val⟩) (e.toEquiv (F0 y)) at hmul
      have hFm : e.toEquiv (F0 m) = m := e.toEquiv.apply_symm_apply m
      have hFy : e.toEquiv (F0 y) = y := e.toEquiv.apply_symm_apply y
      have hadd := e.map_add' (F0 m) (Multiplicative.toAdd (σ ⟨(h (F0 m)).val⟩) (F0 y))
      change e.toEquiv (F0 m + Multiplicative.toAdd (σ ⟨(h (F0 m)).val⟩) (F0 y)) =
        e.toEquiv (F0 m) + e.toEquiv (Multiplicative.toAdd (σ ⟨(h (F0 m)).val⟩) (F0 y)) at hadd
      rw [hadd, hFm, hFy] at hmul
      have hcancel : e.toEquiv (Multiplicative.toAdd (σ ⟨(h (F0 m)).val⟩) (F0 y)) =
          Multiplicative.toAdd (σ' ⟨(h' m).val⟩) y :=
        add_left_cancel hmul
      change Multiplicative.toAdd (σ' ⟨(h' m).val⟩) y =
        F0.symm (Multiplicative.toAdd (σ ⟨(h (F0 m)).val⟩) (F0 y))
      exact hcancel.symm
    · rintro ⟨F, hF⟩
      let F0 : AddAut H := Multiplicative.toAdd F
      refine ⟨{ toEquiv := F0.symm.toEquiv
                map_add' := fun x y => F0.symm.map_add x y
                map_mul' := fun x y => by
                  change F0.symm (x + Multiplicative.toAdd (σ ⟨(h x).val⟩) y) =
                    F0.symm x + Multiplicative.toAdd (σ' ⟨(h' (F0.symm x)).val⟩) (F0.symm y)
                  rw [F0.symm.map_add]
                  congr 1
                  have h1 := congrArg (fun f : Multiplicative (AddAut H) =>
                    Multiplicative.toAdd f (F0.symm y)) (hF (F0.symm x))
                  change Multiplicative.toAdd (σ' ⟨(h' (F0.symm x)).val⟩) (F0.symm y) =
                    F0.symm (Multiplicative.toAdd (σ ⟨(h (F0 (F0.symm x))).val⟩) (F0 (F0.symm y))) at h1
                  rw [F0.apply_symm_apply, F0.apply_symm_apply] at h1
                  exact h1.symm }⟩
  · -- Part 3: Converse for any left brace G
    intro C G Q
    letI : AddCommGroup C := G.addInst
    letI : Group C := G.mulInst
    let h : AddGroupOf G →+ AddGroupOf Q :=
      { toFun := fun x => ⟨QuotientAddGroup.mk x⟩
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hσ_wd : ∀ a₁ a₂ : AddGroupOf G,
        QuotientAddGroup.leftRel (socleSubgroup G) a₁ a₂ →
        Multiplicative.ofAdd (lambdaAddAut G a₁.val) = Multiplicative.ofAdd (lambdaAddAut G a₂.val) := by
      intro a₁ a₂ ha
      have ha' : a₁ - a₂ ∈ socleSubgroup G := by
        have := (QuotientAddGroup.leftRel_apply).mp ha
        have hneg := (socleSubgroup G).neg_mem this
        simpa [neg_add_rev, sub_eq_add_neg, add_comm] using hneg
      obtain ⟨t, ht, ha_eq⟩ := socle_add_eq_mul_coset G a₂.val (a₁.val - a₂.val) ha'
      have ha1 : a₁.val = a₂.val * t := by
        have hsub : a₁.val = a₂.val + (a₁.val - a₂.val) := by abel
        exact hsub.trans ha_eq
      rw [ha1]
      apply congrArg Multiplicative.ofAdd
      have ht0 : lambdaAddAut G t = 0 := ht
      change lambdaAddAut G (G.mulInst.mul a₂.val t) = lambdaAddAut G a₂.val
      rw [lambdaAddAut_mul, ht0, add_zero]
    let σ : MulGroupOf Q →* Multiplicative (AddAut (AddGroupOf G)) :=
      { toFun := fun q => Quotient.lift (fun a : AddGroupOf G => Multiplicative.ofAdd (lambdaAddAut G a.val)) hσ_wd q.val
        map_one' := by
          change Multiplicative.ofAdd (lambdaAddAut G 1) = 1
          exact (lambdaHom G).map_one
        map_mul' := fun x y => by
          rcases x with ⟨qx⟩; rcases y with ⟨qy⟩
          exact Quotient.inductionOn₂' qx qy (fun a b => (lambdaHom G).map_mul ⟨a.val⟩ ⟨b.val⟩) }
    have hσ_inj : Function.Injective σ := by
      rintro ⟨qx⟩ ⟨qy⟩ hxy
      congr 1
      refine Quotient.inductionOn₂' qx qy (fun a b h => ?_) hxy
      have h' : lambdaAddAut G a.val = lambdaAddAut G b.val :=
        Multiplicative.ofAdd.injective h
      rw [QuotientAddGroup.eq]
      have hinv : lambdaAddAut G (a.val⁻¹ * b.val) = 0 := by
        change lambdaAddAut G (G.mulInst.mul (G.mulInst.inv a.val) b.val) = 0
        rw [lambdaAddAut_mul, lambdaAddAut_inv, h', neg_add_cancel]
      have hsoc_prod : (⟨a.val⁻¹ * b.val⟩ : AddGroupOf G) ∈ socleSubgroup G := hinv
      have hlam := socle_lambda_mem G a.val (a.val⁻¹ * b.val) hsoc_prod
      have heq : (lambdaAddAut G a.val ⟨a.val⁻¹ * b.val⟩).val = -a.val + b.val := by
        change a.val * (a.val⁻¹ * b.val) - a.val = -a.val + b.val
        rw [← mul_assoc, mul_inv_cancel, one_mul]; abel
      have hmem : (⟨-a.val + b.val⟩ : AddGroupOf G) ∈ socleSubgroup G := by
        rw [← heq]; exact hlam
      exact hmem
    have hh_surj : Function.Surjective h := fun ⟨q⟩ =>
      Quotient.inductionOn' q (fun a => ⟨a, rfl⟩)
    refine ⟨σ, h, hσ_inj, hh_surj, ?_, ?_⟩
    · intro g m
      refine Quotient.inductionOn' g (fun a => ?_)
      apply congrArg AddGroupOf.mk
      show QuotientAddGroup.mk (⟨a.val * m.val - a.val⟩ : AddGroupOf G) =
        QuotientAddGroup.mk (⟨a.val * m.val⟩ : AddGroupOf G) - QuotientAddGroup.mk a
      rfl
    · intro x y
      change x.val + (x.val * y.val - x.val) = x.val * y.val
      abel

-- ============================================================================
-- Proof of claim_2 (Proposition 2.4)
-- ============================================================================

private lemma addCommGroup_prime_equiv_zmod {A : Type} [AddCommGroup A] [Fintype A]
    {p : ℕ} (hp : Nat.Prime p) (hcard : Fintype.card A = p) :
    Nonempty (A ≃+ ZMod p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hnt : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by rw [hcard]; exact hp.one_lt)
  obtain ⟨g, hg0⟩ := exists_ne (0 : A)
  have hord_dvd : addOrderOf g ∣ p := by
    rw [← hcard]; exact addOrderOf_dvd_card
  have hord_ne1 : addOrderOf g ≠ 1 := by
    intro h
    have h1 := addOrderOf_nsmul_eq_zero (x := g)
    rw [h, one_nsmul] at h1
    exact hg0 h1
  have hord : addOrderOf g = p := (hp.eq_one_or_self_of_dvd _ hord_dvd).resolve_left hord_ne1
  let φ : ZMod p →+ A := ZMod.lift p ⟨zmultiplesHom A g, by
    change (p : ℤ) • g = 0
    rw [← hord, natCast_zsmul, addOrderOf_nsmul_eq_zero]⟩
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hval : x.val • g = 0 := by
      have h1 : φ ((x.val : ℤ) : ZMod p) = 0 := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]; exact hx
      have h2 : φ ((x.val : ℤ) : ZMod p) = x.val • g :=
        (ZMod.lift_coe (n := p) ⟨zmultiplesHom A g, by
          change (p : ℤ) • g = 0
          rw [← hord, natCast_zsmul, addOrderOf_nsmul_eq_zero]⟩ (x.val : ℤ)).trans
          (natCast_zsmul g x.val)
      rw [← h2]; exact h1
    have hord_dvd' : addOrderOf g ∣ x.val := addOrderOf_dvd_of_nsmul_eq_zero hval
    let n : ℕ := x.val
    have hdvd : p ∣ n := by
      change addOrderOf g ∣ n at hord_dvd'
      rwa [hord] at hord_dvd'
    have hlt : n < p := x.val_lt
    have hx0 : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    exact (ZMod.val_eq_zero x).mp hx0
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, by rw [ZMod.card, hcard]⟩
  exact ⟨(AddEquiv.ofBijective φ hbij).symm⟩

private lemma addCommGroup_prime_sq_classify {A : Type} [AddCommGroup A] [Fintype A]
    {p : ℕ} (hp : Nat.Prime p) (hcard : Fintype.card A = p ^ 2) :
    Nonempty (A ≃+ ZMod (p ^ 2)) ∨ Nonempty (A ≃+ (ZMod p × ZMod p)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  by_cases hex : ∃ g : A, addOrderOf g = p ^ 2
  · left
    obtain ⟨g, hg⟩ := hex
    let φ : ZMod (p ^ 2) →+ A := ZMod.lift (p ^ 2) ⟨zmultiplesHom A g, by
      change ((p ^ 2 : ℕ) : ℤ) • g = 0
      rw [← hg, natCast_zsmul, addOrderOf_nsmul_eq_zero]⟩
    have hinj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have hval : x.val • g = 0 := by
        have h1 : φ ((x.val : ℤ) : ZMod (p ^ 2)) = 0 := by
          rw [Int.cast_natCast, ZMod.natCast_zmod_val]; exact hx
        have h2 : φ ((x.val : ℤ) : ZMod (p ^ 2)) = x.val • g :=
          (ZMod.lift_coe (n := p ^ 2) ⟨zmultiplesHom A g, by
            change ((p ^ 2 : ℕ) : ℤ) • g = 0
            rw [← hg, natCast_zsmul, addOrderOf_nsmul_eq_zero]⟩ (x.val : ℤ)).trans
            (natCast_zsmul g x.val)
        rw [← h2]; exact h1
      have hord_dvd' : addOrderOf g ∣ x.val := addOrderOf_dvd_of_nsmul_eq_zero hval
      let n : ℕ := x.val
      have hdvd : p ^ 2 ∣ n := by
        change addOrderOf g ∣ n at hord_dvd'
        rwa [hg] at hord_dvd'
      have hlt : n < p ^ 2 := x.val_lt
      have hx0 : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      exact (ZMod.val_eq_zero x).mp hx0
    have hbij : Function.Bijective φ :=
      (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, by rw [ZMod.card, hcard]⟩
    exact ⟨(AddEquiv.ofBijective φ hbij).symm⟩
  · right
    push Not at hex
    have hp_smul : ∀ x : A, p • x = 0 := by
      intro x
      have hdvd : addOrderOf x ∣ p ^ 2 := hcard ▸ addOrderOf_dvd_card
      rw [Nat.dvd_prime_pow hp] at hdvd
      obtain ⟨k, hk_le, hk_eq⟩ := hdvd
      have hk_ne2 : k ≠ 2 := fun h => hex x (by rw [hk_eq, h])
      have hk_le1 : k ≤ 1 := by omega
      have hord_dvd_p : addOrderOf x ∣ p := by
        rw [hk_eq]; simpa using pow_dvd_pow p hk_le1
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hord_dvd_p
    -- Make A a ZMod p vector space
    letI : Module (ZMod p) A :=
      { smul := fun c x => c.val • x
        one_smul := fun x => by
          show (1 : ZMod p).val • x = x
          rw [ZMod.val_one, one_nsmul]
        mul_smul := fun c d x => by
          show (c * d).val • x = c.val • (d.val • x)
          rw [ZMod.val_mul, ← mul_nsmul, mul_comm d.val c.val]
          have hdiv := (Nat.div_add_mod (c.val * d.val) p).symm
          conv_rhs => rw [hdiv, add_nsmul, mul_comm p _, mul_nsmul, hp_smul, zero_add]
        smul_zero := fun c => nsmul_zero _
        smul_add := fun c x y => nsmul_add x y _
        add_smul := fun c d x => by
          show (c + d).val • x = c.val • x + d.val • x
          rw [ZMod.val_add, ← add_nsmul]
          have hdiv := (Nat.div_add_mod (c.val + d.val) p).symm
          conv_rhs => rw [hdiv, add_nsmul, mul_comm p _, mul_nsmul, hp_smul, zero_add]
        zero_smul := fun x => by
          show (0 : ZMod p).val • x = 0
          rw [ZMod.val_zero, zero_nsmul] }
    have hfinrank : Module.finrank (ZMod p) A = 2 := by
      have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := A)
      rw [ZMod.card, hcard] at hc
      exact (Nat.pow_right_injective hp.two_le hc).symm
    let b := Module.finBasisOfFinrankEq (ZMod p) A hfinrank
    let e : A ≃+ (ZMod p × ZMod p) :=
      b.equivFun.toAddEquiv.trans
        { toFun := fun f => (f 0, f 1)
          invFun := fun u i => if i = 0 then u.1 else u.2
          left_inv := fun f => by ext i; fin_cases i <;> rfl
          right_inv := fun ⟨_, _⟩ => rfl
          map_add' := fun _ _ => rfl }
    exact ⟨e⟩

-- Helper: transport a LeftBrace along an additive equivalence
private def transportBrace {A B : Type} [AddCommGroup B] (G : LeftBrace A)
    (e : AddGroupOf G ≃+ B) : LeftBrace B :=
  letI : Group A := G.mulInst
  let f : A ≃ B :=
    { toFun := fun a => e ⟨a⟩
      invFun := fun b => (e.symm b).val
      left_inv := fun a => congrArg AddGroupOf.val (e.symm_apply_apply ⟨a⟩)
      right_inv := fun b => e.apply_symm_apply b }
  { addInst := inferInstance
    mulInst := mkGroup
      (fun x y => f (f.symm x * f.symm y))
      (f 1)
      (fun x => f (f.symm x)⁻¹)
      (fun x y z => by simp [mul_assoc])
      (fun x => by simp)
      (fun x => by simp)
    brace_prop := fun a b c => by
      change f (f.symm a * f.symm (b + c)) + a = f (f.symm a * f.symm b) + f (f.symm a * f.symm c)
      have hadd : f.symm (b + c) = G.addInst.add (f.symm b) (f.symm c) :=
        congrArg AddGroupOf.val (e.symm.map_add b c)
      have hadd2 : ∀ x y : A, f (G.addInst.add x y) = f x + f y :=
        fun x y => e.map_add ⟨x⟩ ⟨y⟩
      have hfa : f (f.symm a) = a := f.apply_symm_apply a
      have hlhs : f (f.symm a * f.symm (b + c)) + a =
          f (G.addInst.add (f.symm a * f.symm (b + c)) (f.symm a)) := by
        rw [hadd2, hfa]
      rw [hlhs, hadd]
      exact (congrArg f (G.brace_prop (f.symm a) (f.symm b) (f.symm c))).trans (hadd2 _ _) }

private def transportBraceEquiv {A B : Type} [AddCommGroup B] (G : LeftBrace A)
    (e : AddGroupOf G ≃+ B) : BraceEquiv G (transportBrace G e) :=
  let f : A ≃ B :=
    { toFun := fun a => e ⟨a⟩
      invFun := fun b => (e.symm b).val
      left_inv := fun a => congrArg AddGroupOf.val (e.symm_apply_apply ⟨a⟩)
      right_inv := fun b => e.apply_symm_apply b }
  { toEquiv := f
    map_add' := fun x y => e.map_add ⟨x⟩ ⟨y⟩
    map_mul' := fun x y => by
      change f (G.mulInst.mul x y) = f (G.mulInst.mul (f.symm (f x)) (f.symm (f y)))
      simp }

private def braceEquivTrans {A₁ A₂ A₃ : Type} {B₁ : LeftBrace A₁} {B₂ : LeftBrace A₂}
    {B₃ : LeftBrace A₃} (e₁ : BraceEquiv B₁ B₂) (e₂ : BraceEquiv B₂ B₃) :
    BraceEquiv B₁ B₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_add' x y := by simp [e₁.map_add', e₂.map_add']
  map_mul' x y := by simp [e₁.map_mul', e₂.map_mul']

-- Classify left braces on ZMod (p^2) with standard addition
private lemma classify_brace_zmod_sq {p : ℕ} (hp : Nat.Prime p) (G : LeftBrace (ZMod (p ^ 2)))
    (hadd : G.addInst = (inferInstance : AddCommGroup (ZMod (p ^ 2)))) :
    Nonempty (BraceEquiv G (brace_p2_ii p)) ∨ Nonempty (BraceEquiv G (brace_p2_iii p)) := by
  rcases G with ⟨addI, mulI, bprop⟩
  dsimp only at hadd
  subst hadd
  let G : LeftBrace (ZMod (p ^ 2)) := ⟨inferInstance, mulI, bprop⟩
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  -- For every a, λ_a is multiplication by a unit u(a) ∈ (ZMod (p^2))ˣ
  have hlam_unit : ∀ a : ZMod (p ^ 2), ∃ u : (ZMod (p ^ 2))ˣ,
      ∀ b : ZMod (p ^ 2), G.mulInst.mul a b = a + (u : ZMod (p ^ 2)) * b := by
    intro a
    let f : AddAut (ZMod (p ^ 2)) :=
      { toFun := fun b => G.mulInst.mul a b - a
        invFun := fun b => G.mulInst.mul (G.mulInst.inv a) b - G.mulInst.inv a
        left_inv := fun b => congrArg AddGroupOf.val ((lambdaAddAut G a).left_inv ⟨b⟩)
        right_inv := fun b => congrArg AddGroupOf.val ((lambdaAddAut G a).right_inv ⟨b⟩)
        map_add' := fun x y => congrArg AddGroupOf.val ((lambdaAddAut G a).map_add ⟨x⟩ ⟨y⟩) }
    let u0 : ZMod (p ^ 2) := f 1
    let v0 : ZMod (p ^ 2) := f.symm 1
    have hf_eq : ∀ b : ZMod (p ^ 2), f b = u0 * b := fun b => by
      have h1 : f (b.val • (1 : ZMod (p ^ 2))) = b.val • f 1 := map_nsmul f b.val 1
      have h2 : b.val • (1 : ZMod (p ^ 2)) = b := by simp
      rw [h2, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm] at h1
      exact h1
    have hfs_eq : ∀ b : ZMod (p ^ 2), f.symm b = v0 * b := fun b => by
      have h1 : f.symm (b.val • (1 : ZMod (p ^ 2))) = b.val • f.symm 1 := map_nsmul f.symm b.val 1
      have h2 : b.val • (1 : ZMod (p ^ 2)) = b := by simp
      rw [h2, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm] at h1
      exact h1
    have huv : u0 * v0 = 1 := by
      have := f.apply_symm_apply 1
      rw [hfs_eq, hf_eq, mul_one] at this; exact this
    have hvu : v0 * u0 = 1 := by rw [mul_comm]; exact huv
    refine ⟨⟨u0, v0, huv, hvu⟩, fun b => ?_⟩
    have hfb : G.mulInst.mul a b - a = u0 * b := hf_eq b
    exact eq_add_of_sub_eq hfb |> fun h => by rw [add_comm] at h; exact h
  -- Define hom μ : MulGroupOf G →* (ZMod (p^2))ˣ
  let μ_val : ZMod (p ^ 2) → (ZMod (p ^ 2))ˣ := fun a => Classical.choose (hlam_unit a)
  have hμ_spec : ∀ a b : ZMod (p ^ 2), G.mulInst.mul a b = a + (μ_val a : ZMod (p ^ 2)) * b :=
    fun a => Classical.choose_spec (hlam_unit a)
  have hμ_mul : ∀ a b : ZMod (p ^ 2), μ_val (G.mulInst.mul a b) = μ_val a * μ_val b := by
    intro a b
    ext
    have h1 : a + (μ_val a : ZMod (p ^ 2)) * (b + (μ_val b : ZMod (p ^ 2)) * 1) =
        (a + (μ_val a : ZMod (p ^ 2)) * b) + (μ_val (G.mulInst.mul a b) : ZMod (p ^ 2)) * 1 := by
      calc a + (μ_val a : ZMod (p ^ 2)) * (b + (μ_val b : ZMod (p ^ 2)) * 1)
          = G.mulInst.mul a (G.mulInst.mul b 1) := by rw [← hμ_spec b 1, ← hμ_spec a]
        _ = G.mulInst.mul (G.mulInst.mul a b) 1 := (G.mulInst.mul_assoc a b 1).symm
        _ = G.mulInst.mul a b + (μ_val (G.mulInst.mul a b) : ZMod (p ^ 2)) * 1 := hμ_spec _ 1
        _ = (a + (μ_val a : ZMod (p ^ 2)) * b) + (μ_val (G.mulInst.mul a b) : ZMod (p ^ 2)) * 1 := by
            rw [hμ_spec a b]
    rw [Units.val_mul]
    linear_combination -h1
  have hμ_one : μ_val G.mulInst.one = 1 := by
    have h := hμ_mul G.mulInst.one G.mulInst.one
    have h11 : G.mulInst.mul G.mulInst.one G.mulInst.one = G.mulInst.one := G.mulInst.one_mul G.mulInst.one
    rw [h11] at h
    exact (mul_left_cancel (a := μ_val G.mulInst.one) (by simpa using h.symm)).symm
  let μ : MulGroupOf G →* (ZMod (p ^ 2))ˣ :=
    { toFun := fun a => μ_val a.val
      map_one' := hμ_one
      map_mul' := fun a b => hμ_mul a.val b.val }
  -- Every μ(a) has order dividing p^2, hence μ(a) ≡ 1 (mod p)
  have hμ_mod_p : ∀ a : ZMod (p ^ 2), ZMod.castHom (dvd_pow_self p (by norm_num)) (ZMod p) (μ_val a : ZMod (p ^ 2)) = 1 := by
    intro a
    let π := ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p)
    have hpow : (μ ⟨a⟩) ^ (p ^ 2) = 1 := by
      have hcard : Fintype.card (MulGroupOf G) = p ^ 2 := by
        rw [Fintype.card_congr ⟨MulGroupOf.val, MulGroupOf.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩,
          ZMod.card]
      have hpow_g : (⟨a⟩ : MulGroupOf G) ^ (p ^ 2) = 1 := by
        have h := pow_card_eq_one (x := (⟨a⟩ : MulGroupOf G))
        let n := Fintype.card (MulGroupOf G)
        change (⟨a⟩ : MulGroupOf G) ^ n = 1 at h
        change n = p ^ 2 at hcard
        rwa [hcard] at h
      rw [← map_pow, hpow_g, map_one]
    have hval_pow : (π (μ_val a : ZMod (p ^ 2))) ^ (p ^ 2) = 1 := by
      have h1 : ((μ_val a : ZMod (p ^ 2)) ^ (p ^ 2)) = 1 := by
        simpa [μ] using congrArg (fun u : (ZMod (p ^ 2))ˣ => (u : ZMod (p ^ 2))) hpow
      rw [← map_pow, h1, map_one]
    have hfermat : ∀ z : ZMod p, z ^ p = z := ZMod.pow_card
    let z0 : ZMod p := π (μ_val a : ZMod (p ^ 2))
    have h2 : z0 ^ (p ^ 2) = z0 := by
      rw [sq, pow_mul, hfermat, hfermat]
    change z0 = 1
    rw [← h2]; exact hval_pow
  -- Helper: if castHom z = 0 in ZMod p, then p ∣ z.val
  have hcast_zero_dvd : ∀ z : ZMod (p ^ 2),
      ZMod.castHom (dvd_pow_self p (by norm_num)) (ZMod p) z = 0 → p ∣ z.val := by
    intro z hz
    have h1 : ((z.val : ℕ) : ZMod p) = 0 := by
      have := congrArg (ZMod.castHom (dvd_pow_self p (by norm_num)) (ZMod p)) (ZMod.natCast_zmod_val z)
      rw [map_natCast] at this
      exact this.trans hz
    exact (ZMod.natCast_eq_zero_iff z.val p).mp h1
  -- Hence μ_val a = 1 + p * k(a) for unique k(a) : ZMod p
  have hμ_form : ∀ a : ZMod (p ^ 2), ∃ k : ZMod p,
      (μ_val a : ZMod (p ^ 2)) = 1 + (p : ZMod (p ^ 2)) * (k.val : ZMod (p ^ 2)) := by
    intro a
    have hsub : ZMod.castHom (dvd_pow_self p (by norm_num)) (ZMod p) ((μ_val a : ZMod (p ^ 2)) - 1) = 0 := by
      rw [map_sub, hμ_mod_p a, map_one, sub_self]
    have hdvd : p ∣ ((μ_val a : ZMod (p ^ 2)) - 1).val := hcast_zero_dvd _ hsub
    obtain ⟨m, hm⟩ := hdvd
    refine ⟨(m : ZMod p), ?_⟩
    have hm_lt : m < p := by
      have hlt : ((μ_val a : ZMod (p ^ 2)) - 1).val < p ^ 2 := ZMod.val_lt _
      rw [hm, sq] at hlt
      exact Nat.lt_of_mul_lt_mul_left hlt
    have hval_m : ((m : ZMod p)).val = m := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hm_lt]
    rw [hval_m]
    have hcast : ((μ_val a : ZMod (p ^ 2)) - 1) = (p : ZMod (p ^ 2)) * (m : ZMod (p ^ 2)) := by
      have := congrArg (fun n : ℕ => (n : ZMod (p ^ 2))) hm
      simpa [ZMod.natCast_zmod_val] using this
    linear_combination hcast
  let k : ZMod (p ^ 2) → ZMod p := fun a => Classical.choose (hμ_form a)
  have hk_spec : ∀ a : ZMod (p ^ 2),
      (μ_val a : ZMod (p ^ 2)) = 1 + (p : ZMod (p ^ 2)) * ((k a).val : ZMod (p ^ 2)) :=
    fun a => Classical.choose_spec (hμ_form a)
  have hp2_zero : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    have : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = ((p ^ 2 : ℕ) : ZMod (p ^ 2)) := by
      push_cast; ring
    rw [this, ZMod.natCast_self]
  have hp_inj : ∀ r s : ZMod p,
      (p : ZMod (p ^ 2)) * (r.val : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * (s.val : ZMod (p ^ 2)) →
      r = s := by
    intro r s hrs
    have h1 : ((p * r.val : ℕ) : ZMod (p ^ 2)) = ((p * s.val : ℕ) : ZMod (p ^ 2)) := by
      simpa using hrs
    have h2 : (p * r.val) % (p ^ 2) = (p * s.val) % (p ^ 2) := by
      have h := congrArg ZMod.val h1
      rwa [ZMod.val_natCast, ZMod.val_natCast] at h
    have hr_lt : p * r.val < p ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left r.val_lt hp.pos
    have hs_lt : p * s.val < p ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left s.val_lt hp.pos
    rw [Nat.mod_eq_of_lt hr_lt, Nat.mod_eq_of_lt hs_lt] at h2
    exact ZMod.val_injective p (Nat.eq_of_mul_eq_mul_left hp.pos h2)
  -- Show k(a + p * c) = k(a) and k(a + b) = k(a) + k(b)
  have hk_mul : ∀ a b : ZMod (p ^ 2), k (G.mulInst.mul a b) = k a + k b := by
    intro a b
    apply hp_inj
    have h1 := congrArg (fun u : (ZMod (p ^ 2))ˣ => (u : ZMod (p ^ 2))) (hμ_mul a b)
    simp only [Units.val_mul, hk_spec] at h1
    have h2 : (1 + (p : ZMod (p ^ 2)) * ((k a).val : ZMod (p ^ 2))) *
        (1 + (p : ZMod (p ^ 2)) * ((k b).val : ZMod (p ^ 2))) =
        1 + (p : ZMod (p ^ 2)) * (((k a + k b).val : ZMod (p ^ 2))) := by
      have hmod : ((k a).val + (k b).val : ℕ) = p * (((k a).val + (k b).val) / p) + (k a + k b).val := by
        rw [ZMod.val_add]; exact (Nat.div_add_mod _ p).symm
      have hcast : ((k a).val : ZMod (p ^ 2)) + ((k b).val : ZMod (p ^ 2)) =
          (p : ZMod (p ^ 2)) * ((((k a).val + (k b).val) / p : ℕ) : ZMod (p ^ 2)) +
          ((k a + k b).val : ZMod (p ^ 2)) := by
        have := congrArg (fun n : ℕ => (n : ZMod (p ^ 2))) hmod
        push_cast at this; exact this
      calc (1 + (p : ZMod (p ^ 2)) * ((k a).val : ZMod (p ^ 2))) *
            (1 + (p : ZMod (p ^ 2)) * ((k b).val : ZMod (p ^ 2)))
          = 1 + (p : ZMod (p ^ 2)) * (((k a).val : ZMod (p ^ 2)) + ((k b).val : ZMod (p ^ 2))) +
            ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * (((k a).val : ZMod (p ^ 2)) * ((k b).val : ZMod (p ^ 2))) := by ring
        _ = 1 + (p : ZMod (p ^ 2)) * (((k a).val : ZMod (p ^ 2)) + ((k b).val : ZMod (p ^ 2))) := by
            rw [hp2_zero]; ring
        _ = 1 + ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * ((((k a).val + (k b).val) / p : ℕ) : ZMod (p ^ 2)) +
            (p : ZMod (p ^ 2)) * ((k a + k b).val : ZMod (p ^ 2)) := by rw [hcast]; ring
        _ = 1 + (p : ZMod (p ^ 2)) * ((k a + k b).val : ZMod (p ^ 2)) := by rw [hp2_zero]; ring
    rw [h2] at h1
    exact add_left_cancel h1
  -- Show k(p * c) = 0 for all c
  have hk_p : ∀ c : ZMod (p ^ 2), k ((p : ZMod (p ^ 2)) * c) = 0 := by
    intro c
    by_contra hne
    have hmul_c : ∀ y : ZMod (p ^ 2),
        G.mulInst.mul ((p : ZMod (p ^ 2)) * c) y =
        y + (p : ZMod (p ^ 2)) * (c + ((k ((p : ZMod (p ^ 2)) * c)).val : ZMod (p ^ 2)) * y) := by
      intro y
      rw [hμ_spec, hk_spec]; ring
    let r : ZMod p := k ((p : ZMod (p ^ 2)) * c)
    let c0 : ZMod p := ZMod.castHom (dvd_pow_self p (by norm_num)) (ZMod p) c
    let y0 : ZMod p := -c0 * r⁻¹
    let y : ZMod (p ^ 2) := (y0.val : ZMod (p ^ 2))
    have hpc_ne : (p : ZMod (p ^ 2)) * c ≠ 0 := by
      intro h0
      rw [h0] at hne
      have hk0 : k 0 = 0 := by
        have h1 := hk_mul 0 0
        have h00 : G.mulInst.mul 0 0 = 0 := by
          have h10 : G.mulInst.one = 0 := bOne_eq_bZero G
          have h11 : G.mulInst.mul G.mulInst.one 0 = 0 := G.mulInst.one_mul 0
          rwa [h10] at h11
        rw [h00] at h1
        exact (add_left_cancel (a := k 0) (by simpa using h1.symm)).symm
      exact hne hk0
    have hsum_mod : ZMod.castHom (dvd_pow_self p (by norm_num)) (ZMod p)
        (c + ((r.val : ZMod (p ^ 2)) * y)) = 0 := by
      rw [map_add, map_mul]
      have hr_cast : ZMod.castHom (dvd_pow_self p (by norm_num)) (ZMod p) (r.val : ZMod (p ^ 2)) = r := by
        simp
      have hy_cast : ZMod.castHom (dvd_pow_self p (by norm_num)) (ZMod p) y = y0 := by
        simp [y]
      rw [hr_cast, hy_cast]
      change c0 + r * (-c0 * r⁻¹) = 0
      rw [mul_comm r, mul_assoc, inv_mul_cancel₀ hne, mul_one, add_neg_cancel]
    have hp_zero : (p : ZMod (p ^ 2)) * (c + (r.val : ZMod (p ^ 2)) * y) = 0 := by
      have hdvd : p ∣ (c + (r.val : ZMod (p ^ 2)) * y).val := hcast_zero_dvd _ hsum_mod
      obtain ⟨m, hm⟩ := hdvd
      have hcast : c + (r.val : ZMod (p ^ 2)) * y = (p : ZMod (p ^ 2)) * (m : ZMod (p ^ 2)) := by
        have := congrArg (fun n : ℕ => (n : ZMod (p ^ 2))) hm
        simpa [ZMod.natCast_zmod_val] using this
      rw [hcast, ← mul_assoc, hp2_zero, zero_mul]
    have hgy : G.mulInst.mul ((p : ZMod (p ^ 2)) * c) y = G.mulInst.mul G.mulInst.one y := by
      have h1y : G.mulInst.mul G.mulInst.one y = y := G.mulInst.one_mul y
      rw [hmul_c y, hp_zero, add_zero, h1y]
    have hpc_eq1 : (p : ZMod (p ^ 2)) * c = G.mulInst.one := by
      have hmg : (⟨(p : ZMod (p ^ 2)) * c⟩ : MulGroupOf G) * ⟨y⟩ = (⟨G.mulInst.one⟩ : MulGroupOf G) * ⟨y⟩ :=
        congrArg MulGroupOf.mk hgy
      exact congrArg MulGroupOf.val (mul_right_cancel hmg)
    have h10 : G.mulInst.one = 0 := bOne_eq_bZero G
    exact hpc_ne (hpc_eq1.trans h10)
  -- Therefore k(a + b) = k(a) + k(b) for all a, b
  have hk_add : ∀ a b : ZMod (p ^ 2), k (a + b) = k a + k b := by
    intro a b
    have hmul_ab : G.mulInst.mul a b = a + b + (p : ZMod (p ^ 2)) * (((k a).val : ZMod (p ^ 2)) * b) := by
      rw [hμ_spec, hk_spec]; ring
    have hstep : G.mulInst.mul (a + b) ((p : ZMod (p ^ 2)) * (((k a).val : ZMod (p ^ 2)) * b)) =
        G.mulInst.mul a b := by
      rw [hmul_ab, hμ_spec, hk_spec]
      calc a + b + (1 + (p : ZMod (p ^ 2)) * ((k (a + b)).val : ZMod (p ^ 2))) *
              ((p : ZMod (p ^ 2)) * (((k a).val : ZMod (p ^ 2)) * b))
          = a + b + (p : ZMod (p ^ 2)) * (((k a).val : ZMod (p ^ 2)) * b) +
            ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
              (((k (a + b)).val : ZMod (p ^ 2)) * (((k a).val : ZMod (p ^ 2)) * b)) := by ring
        _ = a + b + (p : ZMod (p ^ 2)) * (((k a).val : ZMod (p ^ 2)) * b) := by rw [hp2_zero]; ring
    have hk_eq := congrArg k hstep
    rw [hk_mul, hk_p, add_zero, hk_mul] at hk_eq
    exact hk_eq
  -- Hence k(a) = k(1) * a mod p
  let c1 : ZMod p := k 1
  have hk_lin : ∀ a : ZMod (p ^ 2),
      (p : ZMod (p ^ 2)) * ((k a).val : ZMod (p ^ 2)) =
      (p : ZMod (p ^ 2)) * (c1.val : ZMod (p ^ 2)) * a := by
    intro a
    have hk_nat : ∀ n : ℕ, k (n : ZMod (p ^ 2)) = (n : ZMod p) * c1 := by
      intro n
      induction n with
      | zero =>
        simp only [Nat.cast_zero, zero_mul]
        have := hk_p 0; simpa using this
      | succ n ih =>
        rw [Nat.cast_succ, hk_add, ih, Nat.cast_succ, add_mul, one_mul]
    have hka : k a = (a.val : ZMod p) * c1 := by
      have := hk_nat a.val
      rwa [ZMod.natCast_zmod_val] at this
    rw [hka]
    have hmod : ((a.val : ZMod p) * c1).val = (a.val * c1.val) % p := by
      rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
    have hdiv := (Nat.div_add_mod (a.val * c1.val) p).symm
    have hcast : ((a.val : ZMod (p ^ 2)) * (c1.val : ZMod (p ^ 2))) =
        (p : ZMod (p ^ 2)) * (((a.val * c1.val) / p : ℕ) : ZMod (p ^ 2)) +
        (((a.val : ZMod p) * c1).val : ZMod (p ^ 2)) := by
      rw [hmod]
      have := congrArg (fun n : ℕ => (n : ZMod (p ^ 2))) hdiv
      push_cast at this; exact this
    calc (p : ZMod (p ^ 2)) * ((((a.val : ZMod p) * c1).val) : ZMod (p ^ 2))
        = (p : ZMod (p ^ 2)) * ((((a.val : ZMod p) * c1).val) : ZMod (p ^ 2)) +
          ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * (((a.val * c1.val) / p : ℕ) : ZMod (p ^ 2)) := by
            rw [hp2_zero]; ring
      _ = (p : ZMod (p ^ 2)) * ((a.val : ZMod (p ^ 2)) * (c1.val : ZMod (p ^ 2))) := by
            rw [hcast]; ring
      _ = (p : ZMod (p ^ 2)) * (c1.val : ZMod (p ^ 2)) * a := by
            rw [ZMod.natCast_zmod_val]; ring
  by_cases hc1 : c1 = 0
  · left
    refine ⟨{ toEquiv := Equiv.refl _
              map_add' := fun _ _ => rfl
              map_mul' := fun x y => by
                change G.mulInst.mul x y = x + y
                rw [hμ_spec, hk_spec, hk_lin, hc1, ZMod.val_zero, Nat.cast_zero, mul_zero,
                  zero_mul, add_zero, one_mul] }⟩
  · right
    -- Rescale by u ∈ (ZMod (p^2))ˣ lifting c1 in ZMod p: F(x) = u * x sends G to brace_p2_iii
    have hcop : Nat.Coprime c1.val (p ^ 2) := by
      apply Nat.Coprime.pow_right 2
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hdvd
      exact hc1 ((ZMod.val_eq_zero c1).mp (Nat.eq_zero_of_dvd_of_lt hdvd c1.val_lt))
    let u : (ZMod (p ^ 2))ˣ := ZMod.unitOfCoprime c1.val hcop
    have hu_val : (u : ZMod (p ^ 2)) = (c1.val : ZMod (p ^ 2)) := ZMod.coe_unitOfCoprime c1.val hcop
    let e : ZMod (p ^ 2) ≃ ZMod (p ^ 2) :=
      { toFun := fun x => (u : ZMod (p ^ 2)) * x
        invFun := fun x => ((u⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) * x
        left_inv := fun x => by dsimp only; rw [← mul_assoc, Units.inv_mul, one_mul]
        right_inv := fun x => by dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul] }
    refine ⟨{ toEquiv := e
              map_add' := fun x y => mul_add (u : ZMod (p ^ 2)) x y
              map_mul' := fun x y => by
                change (u : ZMod (p ^ 2)) * G.mulInst.mul x y =
                  (u : ZMod (p ^ 2)) * x + (u : ZMod (p ^ 2)) * y +
                  (p : ZMod (p ^ 2)) * ((u : ZMod (p ^ 2)) * x) * ((u : ZMod (p ^ 2)) * y)
                rw [hμ_spec, hk_spec, hk_lin, ← hu_val]
                ring }⟩

-- Classify left braces on ZMod p × ZMod p with standard addition
private lemma classify_brace_zmod_prod {p : ℕ} (hp : Nat.Prime p) (G : LeftBrace (ZMod p × ZMod p))
    (hadd : G.addInst = (inferInstance : AddCommGroup (ZMod p × ZMod p))) :
    Nonempty (BraceEquiv G (brace_p2_iv p)) ∨ Nonempty (BraceEquiv G (brace_p2_v p)) := by
  rcases G with ⟨addI, mulI, bprop⟩
  dsimp only at hadd
  subst hadd
  let G : LeftBrace (ZMod p × ZMod p) := ⟨inferInstance, mulI, bprop⟩
  haveI : Fact p.Prime := ⟨hp⟩
  -- Every Multiplicative (AddAut (ZMod p × ZMod p)) is a ZMod p - linear equiv
  let toLinAut : Multiplicative (AddAut (AddGroupOf G)) →* ((ZMod p × ZMod p) ≃ₗ[ZMod p] (ZMod p × ZMod p)) :=
    { toFun := fun f' =>
        let f := Multiplicative.toAdd f'
        { toFun := fun x => (f ⟨x⟩).val
          invFun := fun x => (f.symm ⟨x⟩).val
          left_inv := fun x => congrArg AddGroupOf.val (f.symm_apply_apply ⟨x⟩)
          right_inv := fun x => congrArg AddGroupOf.val (f.apply_symm_apply ⟨x⟩)
          map_add' := fun x y => congrArg AddGroupOf.val (f.map_add ⟨x⟩ ⟨y⟩)
          map_smul' := fun c x => by
            have h : f (c.val • (⟨x⟩ : AddGroupOf G)) = c.val • f ⟨x⟩ := map_nsmul f c.val ⟨x⟩
            have hv := congrArg AddGroupOf.val h
            have hcx : ∀ u : ZMod p × ZMod p, c.val • u = c • u := fun u => by
              ext <;> simp [nsmul_eq_mul]
            change (f ⟨c.val • x⟩).val = c.val • (f ⟨x⟩).val at hv
            simpa [hcx] using hv }
      map_one' := by ext x <;> rfl
      map_mul' := fun f g => by ext x <;> rfl }
  let ρ : MulGroupOf G →* ((ZMod p × ZMod p) ≃ₗ[ZMod p] (ZMod p × ZMod p)) :=
    toLinAut.comp (lambdaHom G)
  have hρ_spec : ∀ a b : ZMod p × ZMod p, G.mulInst.mul a b = a + ρ ⟨a⟩ b := by
    intro a b
    change G.mulInst.mul a b = a + (G.mulInst.mul a b - a)
    abel
  -- Check |im(ρ)| divides gcd(p^2, |GL_2(ZMod p)|) = p
  have hcard_G : Fintype.card (MulGroupOf G) = p ^ 2 := by
    rw [Fintype.card_congr ⟨MulGroupOf.val, MulGroupOf.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩,
      Fintype.card_prod, ZMod.card, sq]
  have hcard_gl : Nat.card ((ZMod p × ZMod p) ≃ₗ[ZMod p] (ZMod p × ZMod p)) =
      (p ^ 2 - 1) * (p ^ 2 - p) := by
    classical
    -- Bijection with ordered pairs (v₁, v₂) of linearly independent vectors in (ZMod p)^2
    let eGL : ((ZMod p × ZMod p) ≃ₗ[ZMod p] (ZMod p × ZMod p)) ≃
        {pair : (ZMod p × ZMod p) × (ZMod p × ZMod p) //
          pair.1.1 * pair.2.2 - pair.1.2 * pair.2.1 ≠ 0} :=
      { toFun := fun f => ⟨(f (1, 0), f (0, 1)), by
          intro hdet
          let v₁ := f (1, 0)
          let v₂ := f (0, 1)
          have hne0 : v₁ ≠ 0 := by
            intro h; have := f.injective (h.trans (map_zero f).symm); exact one_ne_zero (congrArg Prod.fst this)
          -- Construct nonzero vector in ker f
          by_cases h11 : v₁.1 = 0
          · have h12 : v₁.2 ≠ 0 := fun h => hne0 (Prod.ext h11 h)
            have h21 : v₂.1 = 0 := by
              rw [h11, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hdet
              exact hdet.resolve_left h12
            have heq : f (v₂.2, -v₁.2) = 0 := by
              have hlin : (v₂.2, -v₁.2) = v₂.2 • ((1 : ZMod p), 0) + (-v₁.2) • (0, 1) := by
                ext <;> simp
              rw [hlin, map_add, map_smul, map_smul]
              ext
              · simp [v₁, v₂, h11, h21]
              · simp [v₁, v₂]; ring
            have h0 := f.injective (heq.trans (map_zero f).symm)
            exact h12 (neg_eq_zero.mp (congrArg Prod.snd h0))
          · have heq : f (v₂.1, -v₁.1) = 0 := by
              have hlin : (v₂.1, -v₁.1) = v₂.1 • ((1 : ZMod p), 0) + (-v₁.1) • (0, 1) := by
                ext <;> simp
              rw [hlin, map_add, map_smul, map_smul]
              ext
              · simp [v₁, v₂]; ring
              · simp [v₁, v₂]; linear_combination -hdet
            have h0 := f.injective (heq.trans (map_zero f).symm)
            exact h11 (neg_eq_zero.mp (congrArg Prod.snd h0))⟩
        invFun := fun ⟨⟨v₁, v₂⟩, hdet⟩ =>
          { toFun := fun u => u.1 • v₁ + u.2 • v₂
            invFun := fun w =>
              ((v₁.1 * v₂.2 - v₁.2 * v₂.1)⁻¹ * (v₂.2 * w.1 - v₂.1 * w.2),
               (v₁.1 * v₂.2 - v₁.2 * v₂.1)⁻¹ * (-v₁.2 * w.1 + v₁.1 * w.2))
            left_inv := fun ⟨a, b⟩ => by
              dsimp only
              have hinv : (v₁.1 * v₂.2 - v₁.2 * v₂.1) * (v₁.1 * v₂.2 - v₁.2 * v₂.1)⁻¹ = 1 :=
                mul_inv_cancel₀ hdet
              ext
              · change (v₁.1 * v₂.2 - v₁.2 * v₂.1)⁻¹ *
                  (v₂.2 * (a * v₁.1 + b * v₂.1) - v₂.1 * (a * v₁.2 + b * v₂.2)) = a
                linear_combination a * hinv
              · change (v₁.1 * v₂.2 - v₁.2 * v₂.1)⁻¹ *
                  (-v₁.2 * (a * v₁.1 + b * v₂.1) + v₁.1 * (a * v₁.2 + b * v₂.2)) = b
                linear_combination b * hinv
            right_inv := fun ⟨a, b⟩ => by
              dsimp only
              have hinv : (v₁.1 * v₂.2 - v₁.2 * v₂.1) * (v₁.1 * v₂.2 - v₁.2 * v₂.1)⁻¹ = 1 :=
                mul_inv_cancel₀ hdet
              ext
              · change (v₁.1 * v₂.2 - v₁.2 * v₂.1)⁻¹ * (v₂.2 * a - v₂.1 * b) * v₁.1 +
                  (v₁.1 * v₂.2 - v₁.2 * v₂.1)⁻¹ * (-v₁.2 * a + v₁.1 * b) * v₂.1 = a
                linear_combination a * hinv
              · change (v₁.1 * v₂.2 - v₁.2 * v₂.1)⁻¹ * (v₂.2 * a - v₂.1 * b) * v₁.2 +
                  (v₁.1 * v₂.2 - v₁.2 * v₂.1)⁻¹ * (-v₁.2 * a + v₁.1 * b) * v₂.2 = b
                linear_combination b * hinv
            map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => by ext <;> simp <;> ring
            map_smul' := fun c ⟨a, b⟩ => by ext <;> simp <;> ring }
        left_inv := fun f => by
          apply LinearEquiv.ext
          rintro ⟨a, b⟩
          change a • f (1, 0) + b • f (0, 1) = f (a, b)
          have hlin : (a, b) = a • ((1 : ZMod p), 0) + b • (0, 1) := by ext <;> simp
          conv_rhs => rw [hlin]
          rw [map_add, map_smul, map_smul]
        right_inv := fun ⟨⟨v₁, v₂⟩, hdet⟩ => by
          apply Subtype.ext; ext <;> simp }
    rw [Nat.card_congr eGL]
    -- Count pairs (v₁, v₂) with det ≠ 0: for each v₁ ≠ 0 (p^2 - 1 choices), v₂ not a multiple of v₁ (p^2 - p choices)
    let S₁ := {v : ZMod p × ZMod p // v ≠ 0}
    have hcard_S₁ : Fintype.card S₁ = p ^ 2 - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_prod, ZMod.card, ← sq, Fintype.card_unique]
    let fiber : S₁ → Type := fun v₁ => {v₂ : ZMod p × ZMod p // v₁.val.1 * v₂.2 - v₁.val.2 * v₂.1 ≠ 0}
    have hcard_fib : ∀ v₁ : S₁, Fintype.card (fiber v₁) = p ^ 2 - p := by
      intro v₁
      have hcompl : Fintype.card {v₂ : ZMod p × ZMod p // v₁.val.1 * v₂.2 - v₁.val.2 * v₂.1 = 0} = p := by
        let eLine : ZMod p ≃ {v₂ : ZMod p × ZMod p // v₁.val.1 * v₂.2 - v₁.val.2 * v₂.1 = 0} :=
          { toFun := fun t => ⟨t • v₁.val, by simp; ring⟩
            invFun := fun v₂ => if v₁.val.1 ≠ 0 then v₂.val.1 * v₁.val.1⁻¹ else v₂.val.2 * v₁.val.2⁻¹
            left_inv := fun t => by
              by_cases h1 : v₁.val.1 ≠ 0
              · simp [h1, mul_assoc, mul_inv_cancel₀ h1]
              · push Not at h1
                have h2 : v₁.val.2 ≠ 0 := fun h => v₁.property (Prod.ext h1 h)
                simp [h1, h2, mul_assoc, mul_inv_cancel₀ h2]
            right_inv := fun ⟨v₂, hv₂⟩ => by
              apply Subtype.ext
              by_cases h1 : v₁.val.1 ≠ 0
              · simp only [h1, ne_eq, not_false_eq_true, ↓reduceIte]
                ext
                · change (v₂.1 * v₁.val.1⁻¹) * v₁.val.1 = v₂.1
                  rw [mul_assoc, inv_mul_cancel₀ h1, mul_one]
                · change (v₂.1 * v₁.val.1⁻¹) * v₁.val.2 = v₂.2
                  have hsub : v₁.val.1 * v₂.2 = v₁.val.2 * v₂.1 := sub_eq_zero.mp hv₂
                  have hinv : v₁.val.1⁻¹ * v₁.val.1 = 1 := inv_mul_cancel₀ h1
                  linear_combination v₂.2 * hinv - v₁.val.1⁻¹ * hsub
              · push Not at h1
                have h2 : v₁.val.2 ≠ 0 := fun h => v₁.property (Prod.ext h1 h)
                simp only [h1, ne_eq, not_true_eq_false, ↓reduceIte]
                ext
                · change (v₂.2 * v₁.val.2⁻¹) * v₁.val.1 = v₂.1
                  rw [h1, mul_zero]
                  rw [h1, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hv₂
                  exact (hv₂.resolve_left h2).symm
                · change (v₂.2 * v₁.val.2⁻¹) * v₁.val.2 = v₂.2
                  rw [mul_assoc, inv_mul_cancel₀ h2, mul_one] }
        rw [← Fintype.card_congr eLine, ZMod.card]
      have htot := Fintype.card_subtype_compl (fun v₂ : ZMod p × ZMod p => v₁.val.1 * v₂.2 - v₁.val.2 * v₂.1 = 0)
      rw [Fintype.card_prod, ZMod.card, ← sq, hcompl] at htot
      exact htot
    let eSig : {pair : (ZMod p × ZMod p) × (ZMod p × ZMod p) //
        pair.1.1 * pair.2.2 - pair.1.2 * pair.2.1 ≠ 0} ≃ Sigma fiber :=
      { toFun := fun ⟨⟨v₁, v₂⟩, h⟩ =>
          ⟨⟨v₁, fun h0 => h (by simp [h0])⟩, ⟨v₂, h⟩⟩
        invFun := fun ⟨⟨v₁, _⟩, ⟨v₂, h⟩⟩ => ⟨(v₁, v₂), h⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    rw [Nat.card_congr eSig, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp_rw [hcard_fib, Finset.sum_const, Finset.card_univ, hcard_S₁, smul_eq_mul]
  -- Now |ρ.range| divides p^2 and (p^2 - 1) * (p^2 - p), hence divides p
  have hdvd_p2 : Nat.card ρ.range ∣ p ^ 2 := by
    rw [← hcard_G, ← Nat.card_eq_fintype_card]
    have h1 := Subgroup.card_mul_index ρ.ker
    have h2 : Nat.card (MulGroupOf G ⧸ ρ.ker) = Nat.card ρ.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange ρ).toEquiv
    rw [Subgroup.index_eq_card, h2] at h1
    exact ⟨Nat.card ρ.ker, by rw [← h1, mul_comm]⟩
  have hdvd_gl : Nat.card ρ.range ∣ (p ^ 2 - 1) * (p ^ 2 - p) := by
    have h1 := Subgroup.card_mul_index ρ.range
    exact ⟨ρ.range.index, by rw [← hcard_gl, ← h1]⟩
  have hdvd_p : Nat.card ρ.range ∣ p := by
    rw [Nat.dvd_prime_pow hp] at hdvd_p2
    obtain ⟨k, hk_le, hk_eq⟩ := hdvd_p2
    have hk_ne2 : k ≠ 2 := by
      intro hk2
      rw [hk_eq, hk2] at hdvd_gl
      have hfactor : (p ^ 2 - 1) * (p ^ 2 - p) = p * ((p ^ 2 - 1) * (p - 1)) := by
        have hp1 : 1 ≤ p := hp.one_le
        have hsub : p ^ 2 - p = p * (p - 1) := by
          zify [hp1, show p ≤ p ^ 2 by nlinarith]; ring
        rw [hsub]; ring
      rw [hfactor] at hdvd_gl
      have hdvd_gl' : p * p ∣ p * ((p ^ 2 - 1) * (p - 1)) := by rwa [← sq]
      have h1 : p ∣ (p ^ 2 - 1) * (p - 1) := (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd_gl'
      rcases hp.dvd_mul.mp h1 with h2 | h3
      · have hp2_ge : 1 ≤ p ^ 2 := by nlinarith [hp.two_le]
        have hadd : p ^ 2 - 1 + 1 = p ^ 2 := Nat.sub_add_cancel hp2_ge
        have h_one : p ∣ 1 := by
          have := (Nat.dvd_add_right h2).mp (by rw [hadd]; exact dvd_pow_self p (by norm_num))
          exact this
        exact hp.not_dvd_one h_one
      · have h_lt : p - 1 < p := Nat.sub_lt hp.pos Nat.one_pos
        have h_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
        exact Nat.not_dvd_of_pos_of_lt h_pos h_lt h3
    rw [hk_eq]
    simpa using pow_dvd_pow p (by omega : k ≤ 1)
  rcases hp.eq_one_or_self_of_dvd _ hdvd_p with htriv | hprime
  · left
    have hρ1 : ∀ a : ZMod p × ZMod p, ρ ⟨a⟩ = 1 := by
      intro a
      have hsub : Subsingleton ρ.range := (Nat.card_eq_one_iff_unique.mp htriv).1
      have : (⟨ρ ⟨a⟩, ⟨⟨a⟩, rfl⟩⟩ : ρ.range) = 1 := Subsingleton.elim _ _
      exact congrArg Subtype.val this
    refine ⟨{ toEquiv := Equiv.refl _
              map_add' := fun _ _ => rfl
              map_mul' := fun x y => by
                change G.mulInst.mul x y = (x.1 + y.1, x.2 + y.2)
                rw [hρ_spec, hρ1 x]
                rfl }⟩
  · right
    classical
    -- |im(ρ)| = p, so |socle| = p (1-dimensional ZMod p subspace)
    -- Pick a₀ with ρ(a₀) ≠ 1; let A := ρ(a₀). Since |im(ρ)| = p, im(ρ) is generated by A.
    have hker_card : Nat.card ρ.ker = p := by
      have h1 := Subgroup.card_mul_index ρ.ker
      have h2 : Nat.card (MulGroupOf G ⧸ ρ.ker) = Nat.card ρ.range :=
        Nat.card_congr (QuotientGroup.quotientKerEquivRange ρ).toEquiv
      have h3 : Nat.card (MulGroupOf G) = p ^ 2 := by rw [Nat.card_eq_fintype_card, hcard_G]
      rw [Subgroup.index_eq_card, h2, hprime, h3] at h1
      nlinarith [hp.pos]
    have hsoc_eq : ∀ a : ZMod p × ZMod p,
        (⟨a⟩ : AddGroupOf G) ∈ socleSubgroup G ↔ (⟨a⟩ : MulGroupOf G) ∈ ρ.ker := by
      intro a
      constructor
      · intro ha
        change ρ ⟨a⟩ = 1
        ext x
        · change (lambdaAddAut G a ⟨x⟩).val.1 = x.1; rw [ha]; rfl
        · change (lambdaAddAut G a ⟨x⟩).val.2 = x.2; rw [ha]; rfl
      · intro ha
        change lambdaAddAut G a = 0
        ext ⟨x⟩
        have hx := congrArg (fun f : (ZMod p × ZMod p) ≃ₗ[ZMod p] (ZMod p × ZMod p) => f x) ha
        exact congrArg AddGroupOf.mk hx
    -- Socle is a 1-dimensional ZMod p subspace of ZMod p × ZMod p
    let S : Submodule (ZMod p) (ZMod p × ZMod p) :=
      { carrier := {a | (⟨a⟩ : AddGroupOf G) ∈ socleSubgroup G}
        add_mem' := fun {a b} ha hb => (socleSubgroup G).add_mem ha hb
        zero_mem' := (socleSubgroup G).zero_mem
        smul_mem' := fun c a ha => by
          have h := (socleSubgroup G).nsmul_mem ha c.val
          have hcx : c.val • a = c • a := by ext <;> simp [nsmul_eq_mul]
          change (⟨c.val • a⟩ : AddGroupOf G) ∈ socleSubgroup G at h
          rwa [hcx] at h }
    have hS_card : Nat.card S = p := by
      have heq : S ≃ ρ.ker :=
        { toFun := fun x => ⟨⟨x.val⟩, (hsoc_eq x.val).mp x.property⟩
          invFun := fun x => ⟨x.val.val, (hsoc_eq x.val.val).mpr x.property⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨⟨_⟩, _⟩ => rfl }
      rw [Nat.card_congr heq, hker_card]
    have hS_dim : Module.finrank (ZMod p) S = 1 := by
      have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := S)
      rw [← Nat.card_eq_fintype_card, ZMod.card, hS_card] at hc
      have : p ^ 1 = p ^ Module.finrank (ZMod p) S := by simpa using hc
      exact (Nat.pow_right_injective hp.two_le this).symm
    -- Pick a₀ ∉ S, so ρ(a₀) generates ρ.range (order p)
    have hex_nS : ∃ a₀ : ZMod p × ZMod p, a₀ ∉ S := by
      by_contra hall
      push Not at hall
      have htop : S = ⊤ := eq_top_iff.mpr (fun x _ => hall x)
      have hcard_top : Nat.card S = p ^ 2 := by
        rw [htop, Nat.card_congr Submodule.topEquiv.toEquiv, Nat.card_eq_fintype_card,
          Fintype.card_prod, ZMod.card, sq]
      rw [hS_card] at hcard_top
      nlinarith [hp.two_le]
    obtain ⟨a₀, ha₀_nS⟩ := hex_nS
    let A := ρ ⟨a₀⟩
    have hA_ne1 : A ≠ 1 := fun h => ha₀_nS ((hsoc_eq a₀).mpr h)
    have hA_pow_p : A ^ p = 1 := by
      have h1 : (⟨A, ⟨⟨a₀⟩, rfl⟩⟩ : ρ.range) ^ p = 1 := by
        have hcard_r := pow_card_eq_one (x := (⟨A, ⟨⟨a₀⟩, rfl⟩⟩ : ρ.range))
        let n := Fintype.card ρ.range
        change (⟨A, ⟨⟨a₀⟩, rfl⟩⟩ : ρ.range) ^ n = 1 at hcard_r
        have hn : n = p := by dsimp only [n]; rw [← Nat.card_eq_fintype_card]; exact hprime
        rwa [hn] at hcard_r
      exact congrArg Subtype.val h1
    -- For every x, A(x) - x ∈ S (because ρ induces trivial action on G/S of order p!)
    have hA_sub_mem : ∀ x : ZMod p × ZMod p, A x - x ∈ S := by
      intro x
      -- In quotSocle G (order p), multiplication = addition, so [a₀] · [x] = [a₀] + [x]
      -- Hence a₀ · x - (a₀ + x) ∈ S, i.e., A x - x ∈ S!
      let Q := quotSocle G
      haveI : Fintype (AddGroupOf G ⧸ socleSubgroup G) := Fintype.ofFinite _
      have hQ_card : Fintype.card (AddGroupOf G ⧸ socleSubgroup G) = p := by
        have hcard_S : Nat.card (socleSubgroup G) = p := by
          have heq : S ≃ socleSubgroup G :=
            { toFun := fun s => ⟨⟨s.val⟩, s.property⟩
              invFun := fun s => ⟨s.val.val, s.property⟩
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun ⟨⟨_⟩, _⟩ => rfl }
          rw [← Nat.card_congr heq, hS_card]
        have hcard_add : Nat.card (AddGroupOf G) = p ^ 2 := by
          rw [Nat.card_eq_fintype_card,
            Fintype.card_congr ⟨AddGroupOf.val, AddGroupOf.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩,
            Fintype.card_prod, ZMod.card, sq]
        have hindex := AddSubgroup.card_mul_index (socleSubgroup G)
        rw [hcard_S, hcard_add] at hindex
        have hidx : (socleSubgroup G).index = p := by nlinarith [hp.pos]
        rw [← Nat.card_eq_fintype_card, ← AddSubgroup.index_eq_card, hidx]
      -- On Q of prime order p, λ_q = 1 for all q
      have hQ_triv : ∀ q₁ q₂ : AddGroupOf G ⧸ socleSubgroup G,
          Q.mulInst.mul q₁ q₂ = Q.addInst.add q₁ q₂ := by
        have hq_aut : ∀ q : AddGroupOf G ⧸ socleSubgroup G, lambdaAddAut Q q = 0 := by
          intro q
          obtain ⟨eQ⟩ := addCommGroup_prime_equiv_zmod hp (A := AddGroupOf Q)
            (by rw [Fintype.card_congr ⟨AddGroupOf.val, AddGroupOf.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩, hQ_card])
          let φ : MulGroupOf Q →* Multiplicative (AddAut (ZMod p)) :=
            { toFun := fun u => Multiplicative.ofAdd (eQ.symm.trans ((lambdaAddAut Q u.val).trans eQ))
              map_one' := by
                apply Multiplicative.toAdd.injective
                ext z
                change eQ (lambdaAddAut Q Q.mulInst.one (eQ.symm z)) = z
                rw [lambdaAddAut_one]; exact eQ.apply_symm_apply z
              map_mul' := fun u v => by
                apply Multiplicative.toAdd.injective
                ext z
                change eQ (lambdaAddAut Q (Q.mulInst.mul u.val v.val) (eQ.symm z)) =
                  eQ (lambdaAddAut Q u.val (eQ.symm (eQ (lambdaAddAut Q v.val (eQ.symm z)))))
                rw [eQ.symm_apply_apply, lambdaAddAut_mul]; rfl }
          let eAut : Multiplicative (AddAut (ZMod p)) ≃ (ZMod p)ˣ :=
            { toFun := fun f' =>
                let f := Multiplicative.toAdd f'
                ⟨f 1, f.symm 1,
                  by have h := f.apply_symm_apply 1
                     have h1 : ∀ z : ZMod p, f z = f 1 * z := fun z => by
                       have hz := map_nsmul f z.val 1
                       rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm] at hz
                       exact hz
                     rw [h1] at h; exact h,
                  by have h := f.symm_apply_apply 1
                     have h1 : ∀ z : ZMod p, f.symm z = f.symm 1 * z := fun z => by
                       have hz := map_nsmul f.symm z.val 1
                       rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm] at hz
                       exact hz
                     rw [h1] at h; exact h⟩
              invFun := fun u =>
                Multiplicative.ofAdd
                  { toFun := fun z => (u : ZMod p) * z
                    invFun := fun z => ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * z
                    left_inv := fun z => by dsimp only; rw [← mul_assoc, Units.inv_mul, one_mul]
                    right_inv := fun z => by dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul]
                    map_add' := fun x y => mul_add _ x y }
              left_inv := fun f' => by
                apply Multiplicative.toAdd.injective
                ext z
                have hz := map_nsmul (Multiplicative.toAdd f') z.val 1
                rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm] at hz
                exact hz.symm
              right_inv := fun u => Units.ext (mul_one (u : ZMod p)) }
          letI : Fintype (Multiplicative (AddAut (ZMod p))) := Fintype.ofEquiv (ZMod p)ˣ eAut.symm
          have hcard_aut : Fintype.card (Multiplicative (AddAut (ZMod p))) = p - 1 := by
            rw [Fintype.card_congr eAut, ZMod.card_units_eq_totient, Nat.totient_prime hp]
          have hpow1 : (φ ⟨q⟩) ^ p = 1 := by
            have hc : Fintype.card (MulGroupOf Q) = p := by
              rw [Fintype.card_congr ⟨MulGroupOf.val, MulGroupOf.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩, hQ_card]
            have hq_pow : (⟨q⟩ : MulGroupOf Q) ^ p = 1 := by
              have h := pow_card_eq_one (x := (⟨q⟩ : MulGroupOf Q))
              let n := Fintype.card (MulGroupOf Q)
              change (⟨q⟩ : MulGroupOf Q) ^ n = 1 at h
              change n = p at hc
              rwa [hc] at h
            rw [← map_pow, hq_pow, map_one]
          have hpow2 : (φ ⟨q⟩) ^ (p - 1) = 1 := by
            have h := pow_card_eq_one (x := φ ⟨q⟩)
            let n := Fintype.card (Multiplicative (AddAut (ZMod p)))
            change (φ ⟨q⟩) ^ n = 1 at h
            change n = p - 1 at hcard_aut
            rwa [hcard_aut] at h
          have hφ1 : φ ⟨q⟩ = 1 :=
            eq_one_of_pow_prime_and_pred hp.one_le hpow1 hpow2
          ext z
          have hz := congrArg (fun g : Multiplicative (AddAut (ZMod p)) => Multiplicative.toAdd g (eQ z)) hφ1
          change eQ (lambdaAddAut Q q (eQ.symm (eQ z))) = eQ z at hz
          rw [eQ.symm_apply_apply] at hz
          exact eQ.injective hz
        intro q₁ q₂
        exact (mem_socle_iff_mul_eq_add Q q₁).mp (hq_aut q₁) q₂
      have hq := hQ_triv (QuotientAddGroup.mk (⟨a₀⟩ : AddGroupOf G)) (QuotientAddGroup.mk (⟨x⟩ : AddGroupOf G))
      change QuotientAddGroup.mk (⟨G.mulInst.mul a₀ x⟩ : AddGroupOf G) =
        QuotientAddGroup.mk (⟨a₀ + x⟩ : AddGroupOf G) at hq
      rw [QuotientAddGroup.eq] at hq
      have hneg := (socleSubgroup G).neg_mem hq
      have hmem : (⟨G.mulInst.mul a₀ x - (a₀ + x)⟩ : AddGroupOf G) ∈ socleSubgroup G := by
        convert hneg using 1
        apply addGroupOf_ext
        change G.mulInst.mul a₀ x - (a₀ + x) = -( -(G.mulInst.mul a₀ x) + (a₀ + x) )
        abel
      have heq : G.mulInst.mul a₀ x - (a₀ + x) = A x - x := by
        rw [hρ_spec a₀ x]; abel
      rw [← heq]; exact hmem
    -- A acts as identity on S (since A maps S into S and A^p = 1 on 1-dim F_p space)
    have hA_on_S : ∀ s ∈ S, A s = s := by
      intro s hs
      have hAs_mem : A s ∈ S := by
        have h1 := hA_sub_mem s
        have := S.add_mem h1 hs
        simpa using this
      by_cases hs0 : s = 0
      · rw [hs0, map_zero]
      · -- S is 1-dim, so A s = c • s for some c : ZMod p; then c^p = 1 so c = 1
        have hex_c : ∃ c : ZMod p, A s = c • s := by
          have hli : LinearIndependent (ZMod p) (fun _ : Unit => (⟨s, hs⟩ : S)) := by
            rw [linearIndependent_unique_iff]; exact fun h => hs0 (congrArg Subtype.val h)
          have hspan : ⊤ ≤ Submodule.span (ZMod p) (Set.range (fun _ : Unit => (⟨s, hs⟩ : S))) := by
            rw [top_le_iff]
            apply Submodule.eq_top_of_finrank_eq
            rw [finrank_span_eq_card hli, Fintype.card_unique, hS_dim]
          let bS : Module.Basis Unit (ZMod p) S := Module.Basis.mk hli hspan
          refine ⟨bS.repr ⟨A s, hAs_mem⟩ (), ?_⟩
          have hrep := bS.sum_repr ⟨A s, hAs_mem⟩
          simp only [Finset.univ_unique, Finset.sum_singleton] at hrep
          have hb : (bS ()).val = s := by simp [bS]
          have := congrArg Subtype.val hrep
          simpa [hb] using this.symm
        obtain ⟨c, hc⟩ := hex_c
        have hpow_s : ∀ n : ℕ, (A ^ n) s = (c ^ n) • s := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ', LinearEquiv.mul_apply, ih, map_smul, hc, smul_smul, pow_succ', mul_comm]
        have hcp : (c ^ p) • s = s := by
          rw [← hpow_s p, hA_pow_p]; rfl
        have hc1 : c = 1 := by
          rw [ZMod.pow_card] at hcp
          have hsub : (c - 1) • s = 0 := by rw [sub_smul, one_smul, hcp, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hs0)
        rw [hc, hc1, one_smul]
    -- v₁ := A a₀ - a₀ is nonzero and lies in S!
    let v₁ : ZMod p × ZMod p := A a₀ - a₀
    have hv₁_S : v₁ ∈ S := hA_sub_mem a₀
    have hv₁_ne0 : v₁ ≠ 0 := by
      intro h0
      have hAa0 : A a₀ = a₀ := sub_eq_zero.mp h0
      -- Since {s₀, a₀} spans (ZMod p)^2 and A fixes both S and a₀, A = 1, contradiction!
      apply hA_ne1
      have hspan : ∀ w : ZMod p × ZMod p, ∃ (s : ZMod p × ZMod p) (c : ZMod p), s ∈ S ∧ w = s + c • a₀ := by
        have hex_s : ∃ s ∈ S, s ≠ 0 := by
          have hnt : Nontrivial S := by
            rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card, hS_card]
            exact hp.one_lt
          obtain ⟨⟨s, hs⟩, hne⟩ := exists_ne (0 : S)
          exact ⟨s, hs, fun h => hne (Subtype.ext h)⟩
        obtain ⟨s, hs, hs0⟩ := hex_s
        have hli : LinearIndependent (ZMod p) ![s, a₀] := by
          rw [Fintype.linearIndependent_iff]
          intro f hf
          have hcomb : f 0 • s + f 1 • a₀ = 0 := by simpa [Fin.sum_univ_two] using hf
          have hf1 : f 1 = 0 := by
            by_contra h1
            have ha0_eq : a₀ = (-(f 1)⁻¹ * f 0) • s := by
              have h2 : f 1 • a₀ = -(f 0 • s) := eq_neg_of_add_eq_zero_right hcomb
              have h3 := congrArg ((f 1)⁻¹ • ·) h2
              rw [inv_smul_smul₀ h1, smul_neg, smul_smul, ← neg_smul, ← neg_mul] at h3
              exact h3
            exact ha₀_nS (ha0_eq ▸ S.smul_mem _ hs)
          have hf0 : f 0 = 0 := by
            rw [hf1, zero_smul, add_zero] at hcomb
            exact (smul_eq_zero.mp hcomb).resolve_right hs0
          intro i; fin_cases i <;> assumption
        have htop : ⊤ ≤ Submodule.span (ZMod p) (Set.range ![s, a₀]) := by
          rw [top_le_iff]
          apply Submodule.eq_top_of_finrank_eq
          rw [finrank_span_eq_card hli, Fintype.card_fin]
          have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := ZMod p × ZMod p)
          rw [Fintype.card_prod, ZMod.card, ← sq] at hc
          exact Nat.pow_right_injective hp.two_le hc
        let bas := Module.Basis.mk hli htop
        intro w
        refine ⟨bas.repr w 0 • s, bas.repr w 1, S.smul_mem _ hs, ?_⟩
        have hw := bas.sum_repr w
        simp only [Fin.sum_univ_two, bas, Module.Basis.coe_mk, Matrix.cons_val_zero,
          Matrix.cons_val_one] at hw
        exact hw.symm
      ext w
      · obtain ⟨s, c, hs, rfl⟩ := hspan w
        simp [map_add, map_smul, hA_on_S s hs, hAa0]
      · obtain ⟨s, c, hs, rfl⟩ := hspan w
        simp [map_add, map_smul, hA_on_S s hs, hAa0]
    -- Now {v₁, a₀} is a basis of (ZMod p)^2 with A v₁ = v₁, A a₀ = v₁ + a₀, and ρ(x v₁ + y a₀) = A^y!
    have hli : LinearIndependent (ZMod p) ![v₁, a₀] := by
      rw [Fintype.linearIndependent_iff]
      intro f hf
      have hcomb : f 0 • v₁ + f 1 • a₀ = 0 := by simpa [Fin.sum_univ_two] using hf
      have hf1 : f 1 = 0 := by
        by_contra h1
        have ha0_eq : a₀ = (-(f 1)⁻¹ * f 0) • v₁ := by
          have h2 : f 1 • a₀ = -(f 0 • v₁) := eq_neg_of_add_eq_zero_right hcomb
          have h3 := congrArg ((f 1)⁻¹ • ·) h2
          rw [inv_smul_smul₀ h1, smul_neg, smul_smul, ← neg_smul, ← neg_mul] at h3
          exact h3
        exact ha₀_nS (ha0_eq ▸ S.smul_mem _ hv₁_S)
      have hf0 : f 0 = 0 := by
        rw [hf1, zero_smul, add_zero] at hcomb
        exact (smul_eq_zero.mp hcomb).resolve_right hv₁_ne0
      intro i; fin_cases i <;> assumption
    have htop : ⊤ ≤ Submodule.span (ZMod p) (Set.range ![v₁, a₀]) := by
      rw [top_le_iff]
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hli, Fintype.card_fin]
      have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := ZMod p × ZMod p)
      rw [Fintype.card_prod, ZMod.card, ← sq] at hc
      exact Nat.pow_right_injective hp.two_le hc
    let bas : Module.Basis (Fin 2) (ZMod p) (ZMod p × ZMod p) := Module.Basis.mk hli htop
    have hbas0 : bas 0 = v₁ := by simp [bas]
    have hbas1 : bas 1 = a₀ := by simp [bas]
    -- Show ρ(x • v₁ + y • a₀) = A ^ y.val
    have hA_pow : ∀ (n : ℕ) (x y : ZMod p), (A ^ n) (x • v₁ + y • a₀) = (x + (n : ZMod p) * y) • v₁ + y • a₀ := by
      intro n x y
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', LinearEquiv.mul_apply, ih, map_add, map_smul, map_smul, hA_on_S v₁ hv₁_S]
        have hAa0 : A a₀ = v₁ + a₀ := by dsimp only [v₁]; abel
        rw [hAa0, smul_add, Nat.cast_succ, add_mul, one_mul, ← add_assoc, ← add_smul, add_assoc]
    -- Show ρ(x • v₁ + y • a₀) = A ^ y.val
    have hρ_formula : ∀ (x y : ZMod p), ρ ⟨x • v₁ + y • a₀⟩ = A ^ y.val := by
      -- First prove by induction on n : ℕ that ∃ s ∈ S, (⟨a₀⟩ : MulGroupOf G) ^ n = ⟨s + (n : ZMod p) • a₀⟩
      have hpow_a0 : ∀ n : ℕ, ∃ s : ZMod p × ZMod p, s ∈ S ∧
          (⟨a₀⟩ : MulGroupOf G) ^ n = ⟨s + (n : ZMod p) • a₀⟩ := by
        intro n
        induction n with
        | zero =>
          refine ⟨0, S.zero_mem, ?_⟩
          rw [pow_zero]
          apply congrArg MulGroupOf.mk
          have h10 : G.mulInst.one = 0 := bOne_eq_bZero G
          exact h10.trans (by simp)
        | succ n ih =>
          obtain ⟨s, hs, hn⟩ := ih
          rw [pow_succ', hn]
          have hmul : G.mulInst.mul a₀ (s + (n : ZMod p) • a₀) =
              (s + (n : ZMod p) • v₁) + ((n + 1 : ℕ) : ZMod p) • a₀ := by
            rw [hρ_spec a₀, map_add, map_smul, hA_on_S s hs]
            have hAa0 : A a₀ = v₁ + a₀ := by dsimp only [v₁]; abel
            rw [hAa0, smul_add, Nat.cast_succ, add_smul, one_smul]
            abel
          refine ⟨s + (n : ZMod p) • v₁, S.add_mem hs (S.smul_mem _ hv₁_S), ?_⟩
          exact congrArg MulGroupOf.mk hmul
      intro x y
      obtain ⟨s, hs, hy_pow⟩ := hpow_a0 y.val
      rw [ZMod.natCast_zmod_val] at hy_pow
      -- Difference (x • v₁ + y • a₀) - (s + y • a₀) = x • v₁ - s ∈ S, so ρ agrees!
      have hdiff_S : (x • v₁ + y • a₀) - (s + y • a₀) ∈ S := by
        have : (x • v₁ + y • a₀) - (s + y • a₀) = x • v₁ - s := by abel
        rw [this]; exact S.sub_mem (S.smul_mem _ hv₁_S) hs
      obtain ⟨t, ht, hmul_eq⟩ := socle_add_eq_mul_coset G (s + y • a₀) ((x • v₁ + y • a₀) - (s + y • a₀)) hdiff_S
      have hxy_eq : x • v₁ + y • a₀ = G.mulInst.mul (s + y • a₀) t := by
        have hsub : x • v₁ + y • a₀ = (s + y • a₀) + ((x • v₁ + y • a₀) - (s + y • a₀)) := by abel
        exact hsub.trans hmul_eq
      have hρt : ρ ⟨t⟩ = 1 := (hsoc_eq t).mp ht
      have hρ_eq : ρ ⟨x • v₁ + y • a₀⟩ = ρ ⟨s + y • a₀⟩ := by
        rw [hxy_eq]
        exact (ρ.map_mul ⟨s + y • a₀⟩ ⟨t⟩).trans (by rw [hρt, mul_one])
      rw [hρ_eq, ← hy_pow, map_pow]
    -- Build BraceEquiv from brace_p2_v p to G, then invert!
    let eLin : (ZMod p × ZMod p) ≃ₗ[ZMod p] (ZMod p × ZMod p) :=
      { toFun := fun u => u.1 • v₁ + u.2 • a₀
        invFun := fun w => (bas.repr w 0, bas.repr w 1)
        left_inv := fun ⟨x, y⟩ => by
          dsimp only
          have h : x • v₁ + y • a₀ = x • bas 0 + y • bas 1 := by rw [hbas0, hbas1]
          rw [h, map_add, map_smul, map_smul]
          ext <;> simp
        right_inv := fun w => by
          have hw := bas.sum_repr w
          simp only [Fin.sum_univ_two, hbas0, hbas1] at hw
          exact hw
        map_add' := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ => by simp [add_smul]; abel
        map_smul' := fun c ⟨x, y⟩ => by simp [smul_add, smul_smul] }
    let eBrace : BraceEquiv (brace_p2_v p) G :=
      { toEquiv := eLin.toEquiv
        map_add' := fun u v => eLin.map_add u v
        map_mul' := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ => by
          change (x₁ + x₂ + y₁ * y₂) • v₁ + (y₁ + y₂) • a₀ =
            G.mulInst.mul (x₁ • v₁ + y₁ • a₀) (x₂ • v₁ + y₂ • a₀)
          rw [hρ_spec, hρ_formula x₁ y₁, hA_pow y₁.val x₂ y₂, ZMod.natCast_zmod_val]
          simp only [add_smul]; abel }
    refine ⟨{ toEquiv := eBrace.toEquiv.symm
              map_add' := fun x y => by
                apply eBrace.toEquiv.injective
                rw [eBrace.map_add', eBrace.toEquiv.apply_symm_apply,
                  eBrace.toEquiv.apply_symm_apply, eBrace.toEquiv.apply_symm_apply]
              map_mul' := fun x y => by
                apply eBrace.toEquiv.injective
                rw [eBrace.map_mul', eBrace.toEquiv.apply_symm_apply,
                  eBrace.toEquiv.apply_symm_apply, eBrace.toEquiv.apply_symm_apply] }⟩

private lemma mul_iii_2 :
    Nonempty (MulGroupOf (brace_p2_iii 2) ≃* Multiplicative (ZMod 2 × ZMod 2)) :=
  ⟨{ toFun := fun x =>
       Multiplicative.ofAdd (((x.val.val % 2 : ℕ) : ZMod 2), (((x.val.val / 2) % 2 : ℕ) : ZMod 2))
     invFun := fun y =>
       ⟨(((Multiplicative.toAdd y).1.val + 2 * (Multiplicative.toAdd y).2.val : ℕ) : ZMod (2 ^ 2))⟩
     left_inv := fun ⟨x⟩ => by
       apply congrArg MulGroupOf.mk
       change (((((x.val % 2 : ℕ) : ZMod 2).val + 2 * (((x.val / 2) % 2 : ℕ) : ZMod 2).val : ℕ) : ZMod 4)) = x
       fin_cases x <;> rfl
     right_inv := fun y => by
       rcases y with ⟨a, b⟩
       apply Multiplicative.toAdd.injective
       change ((((((a.val + 2 * b.val : ℕ) : ZMod 4).val % 2 : ℕ) : ZMod 2),
                (((((a.val + 2 * b.val : ℕ) : ZMod 4).val / 2) % 2 : ℕ) : ZMod 2))) = (a, b)
       fin_cases a <;> fin_cases b <;> rfl
     map_mul' := fun ⟨x⟩ ⟨y⟩ => by
       apply Multiplicative.toAdd.injective
       change (((((x + y + (2 : ZMod 4) * x * y).val % 2 : ℕ) : ZMod 2),
                ((((x + y + (2 : ZMod 4) * x * y).val / 2) % 2 : ℕ) : ZMod 2))) =
         ((((x.val % 2 : ℕ) : ZMod 2) + ((y.val % 2 : ℕ) : ZMod 2)),
          ((((x.val / 2) % 2 : ℕ) : ZMod 2) + (((y.val / 2) % 2 : ℕ) : ZMod 2)))
       fin_cases x <;> fin_cases y <;> rfl }⟩

private lemma mul_v_2 :
    Nonempty (MulGroupOf (brace_p2_v 2) ≃* Multiplicative (ZMod 4)) :=
  ⟨{ toFun := fun u =>
       Multiplicative.ofAdd ((2 * u.val.1.val + u.val.2.val : ℕ) : ZMod 4)
     invFun := fun z =>
       ⟨(((Multiplicative.toAdd z).val / 2 : ℕ) : ZMod 2),
        (((Multiplicative.toAdd z).val % 2 : ℕ) : ZMod 2)⟩
     left_inv := fun ⟨⟨a, b⟩⟩ => by
       apply congrArg MulGroupOf.mk
       change (((((2 * a.val + b.val : ℕ) : ZMod 4).val / 2 : ℕ) : ZMod 2),
                ((((2 * a.val + b.val : ℕ) : ZMod 4).val % 2 : ℕ) : ZMod 2)) = (a, b)
       fin_cases a <;> fin_cases b <;> rfl
     right_inv := fun z => by
       apply Multiplicative.toAdd.injective
       change ((2 * (((Multiplicative.toAdd z).val / 2 : ℕ) : ZMod 2).val +
         (((Multiplicative.toAdd z).val % 2 : ℕ) : ZMod 2).val : ℕ) : ZMod 4) = Multiplicative.toAdd z
       generalize Multiplicative.toAdd z = w
       fin_cases w <;> rfl
     map_mul' := fun ⟨⟨a₁, b₁⟩⟩ ⟨⟨a₂, b₂⟩⟩ => by
       apply Multiplicative.toAdd.injective
       change ((2 * (a₁ + a₂ + b₁ * b₂).val + (b₁ + b₂).val : ℕ) : ZMod 4) =
         ((2 * a₁.val + b₁.val : ℕ) : ZMod 4) + ((2 * a₂.val + b₂.val : ℕ) : ZMod 4)
       fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> rfl }⟩

theorem prove_claim_2 : claim_2 := by
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  -- Helper: order p braces are trivial
  have hord_p : ∀ (A : Type) [Fintype A] (G : LeftBrace A), Fintype.card A = p →
      Nonempty (BraceEquiv G (brace_p_i p)) := by
    intro A _ G hcard
    obtain ⟨eAdd⟩ := addCommGroup_prime_equiv_zmod hp (A := AddGroupOf G)
      (by rw [Fintype.card_congr ⟨AddGroupOf.val, AddGroupOf.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩, hcard])
    let G' := transportBrace G eAdd
    have htriv : ∀ a b : ZMod p, G'.mulInst.mul a b = a + b := by
      have hlam1 : ∀ a : ZMod p, lambdaAddAut G' a = 0 := by
        intro a
        let eAut : Multiplicative (AddAut (AddGroupOf G')) ≃ (ZMod p)ˣ :=
          { toFun := fun f' =>
              let f := Multiplicative.toAdd f'
              ⟨(f ⟨1⟩).val, (f.symm ⟨1⟩).val,
                by have h := congrArg AddGroupOf.val (f.apply_symm_apply ⟨1⟩)
                   have h1 : ∀ z : ZMod p, (f ⟨z⟩).val = (f ⟨1⟩).val * z := fun z => by
                     have hz := congrArg AddGroupOf.val (map_nsmul f z.val ⟨1⟩)
                     change (f ⟨z.val • (1 : ZMod p)⟩).val = z.val • (f ⟨1⟩).val at hz
                     rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm] at hz
                     exact hz
                   rw [h1] at h; exact h,
                by have h := congrArg AddGroupOf.val (f.symm_apply_apply ⟨1⟩)
                   have h1 : ∀ z : ZMod p, (f.symm ⟨z⟩).val = (f.symm ⟨1⟩).val * z := fun z => by
                     have hz := congrArg AddGroupOf.val (map_nsmul f.symm z.val ⟨1⟩)
                     change (f.symm ⟨z.val • (1 : ZMod p)⟩).val = z.val • (f.symm ⟨1⟩).val at hz
                     rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm] at hz
                     exact hz
                   rw [h1] at h; exact h⟩
            invFun := fun u =>
              Multiplicative.ofAdd
                { toFun := fun z => ⟨(u : ZMod p) * z.val⟩
                  invFun := fun z => ⟨((u⁻¹ : (ZMod p)ˣ) : ZMod p) * z.val⟩
                  left_inv := fun ⟨z⟩ => congrArg AddGroupOf.mk (by dsimp only; rw [← mul_assoc, Units.inv_mul, one_mul])
                  right_inv := fun ⟨z⟩ => congrArg AddGroupOf.mk (by dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul])
                  map_add' := fun ⟨x⟩ ⟨y⟩ => congrArg AddGroupOf.mk (mul_add _ x y) }
            left_inv := fun f' => by
              apply Multiplicative.toAdd.injective
              ext ⟨z⟩
              apply addGroupOf_ext
              have hz := congrArg AddGroupOf.val (map_nsmul (Multiplicative.toAdd f') z.val ⟨1⟩)
              change ((Multiplicative.toAdd f') ⟨z.val • (1 : ZMod p)⟩).val = z.val • ((Multiplicative.toAdd f') ⟨1⟩).val at hz
              rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm] at hz
              exact hz.symm
            right_inv := fun u => Units.ext (mul_one (u : ZMod p)) }
        letI : Fintype (Multiplicative (AddAut (AddGroupOf G'))) := Fintype.ofEquiv (ZMod p)ˣ eAut.symm
        have hcard_aut : Fintype.card (Multiplicative (AddAut (AddGroupOf G'))) = p - 1 := by
          rw [Fintype.card_congr eAut, ZMod.card_units_eq_totient, Nat.totient_prime hp]
        have hpow_p : (lambdaHom G' ⟨a⟩) ^ p = 1 := by
          have hc : Fintype.card (MulGroupOf G') = p := by
            rw [Fintype.card_congr ⟨MulGroupOf.val, MulGroupOf.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩, ZMod.card]
          have ha_pow : (⟨a⟩ : MulGroupOf G') ^ p = 1 := by
            have h := pow_card_eq_one (x := (⟨a⟩ : MulGroupOf G'))
            let n := Fintype.card (MulGroupOf G')
            change (⟨a⟩ : MulGroupOf G') ^ n = 1 at h
            change n = p at hc
            rwa [hc] at h
          rw [← map_pow, ha_pow, map_one]
        have hpow_pm1 : (lambdaHom G' ⟨a⟩) ^ (p - 1) = 1 := by
          have h := pow_card_eq_one (x := lambdaHom G' ⟨a⟩)
          let n := Fintype.card (Multiplicative (AddAut (AddGroupOf G')))
          change (lambdaHom G' ⟨a⟩) ^ n = 1 at h
          change n = p - 1 at hcard_aut
          rwa [hcard_aut] at h
        have hg1 : lambdaHom G' ⟨a⟩ = 1 :=
          eq_one_of_pow_prime_and_pred hp.one_le hpow_p hpow_pm1
        exact congrArg Multiplicative.toAdd hg1
      intro a b
      exact (mem_socle_iff_mul_eq_add G' a).mp (hlam1 a) b
    refine ⟨braceEquivTrans (transportBraceEquiv G eAdd)
      { toEquiv := Equiv.refl _
        map_add' := fun _ _ => rfl
        map_mul' := htriv }⟩
  -- Multiplicative group of brace_p_i
  have hmul_i : Nonempty (MulGroupOf (brace_p_i p) ≃* Multiplicative (ZMod p)) :=
    ⟨{ toFun := fun x => Multiplicative.ofAdd x.val
       invFun := fun x => ⟨Multiplicative.toAdd x⟩
       left_inv := fun ⟨_⟩ => rfl
       right_inv := fun _ => rfl
       map_mul' := fun _ _ => rfl }⟩
  -- Order p^2 classification
  have hord_p2 : ∀ (A : Type) [Fintype A] (G : LeftBrace A), Fintype.card A = p ^ 2 →
      (Nonempty (AddGroupOf G ≃+ ZMod (p ^ 2)) ∧
        (Nonempty (BraceEquiv G (brace_p2_ii p)) ∨ Nonempty (BraceEquiv G (brace_p2_iii p)))) ∨
      (Nonempty (AddGroupOf G ≃+ (ZMod p × ZMod p)) ∧
        (Nonempty (BraceEquiv G (brace_p2_iv p)) ∨ Nonempty (BraceEquiv G (brace_p2_v p)))) := by
    intro A _ G hcard
    have hc_add : Fintype.card (AddGroupOf G) = p ^ 2 := by
      rw [Fintype.card_congr ⟨AddGroupOf.val, AddGroupOf.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩, hcard]
    rcases addCommGroup_prime_sq_classify hp hc_add with h | h
    · obtain ⟨e⟩ := h
      left
      refine ⟨⟨e⟩, ?_⟩
      rcases classify_brace_zmod_sq hp (transportBrace G e) rfl with h2 | h2
      · obtain ⟨e2⟩ := h2; exact Or.inl ⟨braceEquivTrans (transportBraceEquiv G e) e2⟩
      · obtain ⟨e2⟩ := h2; exact Or.inr ⟨braceEquivTrans (transportBraceEquiv G e) e2⟩
    · obtain ⟨e⟩ := h
      right
      refine ⟨⟨e⟩, ?_⟩
      rcases classify_brace_zmod_prod hp (transportBrace G e) rfl with h2 | h2
      · obtain ⟨e2⟩ := h2; exact Or.inl ⟨braceEquivTrans (transportBraceEquiv G e) e2⟩
      · obtain ⟨e2⟩ := h2; exact Or.inr ⟨braceEquivTrans (transportBraceEquiv G e) e2⟩
  -- Pairwise non-isomorphisms
  have hne_add : ¬ Nonempty (ZMod (p ^ 2) ≃+ (ZMod p × ZMod p)) := by
    rintro ⟨e⟩
    have h0 : p • e 1 = 0 := by
      ext <;> simp [nsmul_eq_mul]
    have h1 : e (p • (1 : ZMod (p ^ 2))) = 0 := by rw [map_nsmul, h0]
    have hp0 : (p : ZMod (p ^ 2)) = 0 := by
      have := e.injective (h1.trans (map_zero e).symm)
      simpa using this
    have hdvd : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp hp0
    exact Nat.not_dvd_of_pos_of_lt hp.pos (by nlinarith [hp.two_le]) hdvd
  have hne_ii_iii : ¬ Nonempty (BraceEquiv (brace_p2_ii p) (brace_p2_iii p)) := by
    rintro ⟨e⟩
    -- In brace_p2_ii, mul = add; in brace_p2_iii, 1 · 1 = 2 + p ≠ 2 = 1 + 1
    have htriv : ∀ x y : ZMod (p ^ 2), (brace_p2_iii p).mulInst.mul x y = x + y := by
      intro x y
      have h := e.map_mul' (e.toEquiv.symm x) (e.toEquiv.symm y)
      have ha := e.map_add' (e.toEquiv.symm x) (e.toEquiv.symm y)
      change e.toEquiv (e.toEquiv.symm x + e.toEquiv.symm y) =
        e.toEquiv (e.toEquiv.symm x) + e.toEquiv (e.toEquiv.symm y) at ha
      rw [e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply] at ha
      change e.toEquiv (e.toEquiv.symm x + e.toEquiv.symm y) =
        (brace_p2_iii p).mulInst.mul (e.toEquiv (e.toEquiv.symm x)) (e.toEquiv (e.toEquiv.symm y)) at h
      rw [ha, e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply] at h
      exact h.symm
    have h11 := htriv 1 1
    change (1 : ZMod (p ^ 2)) + 1 + (p : ZMod (p ^ 2)) * 1 * 1 = 1 + 1 at h11
    have hp0 : (p : ZMod (p ^ 2)) = 0 := by linear_combination h11
    have hdvd : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp hp0
    exact Nat.not_dvd_of_pos_of_lt hp.pos (by nlinarith [hp.two_le]) hdvd
  have hne_iv_v : ¬ Nonempty (BraceEquiv (brace_p2_iv p) (brace_p2_v p)) := by
    rintro ⟨e⟩
    have htriv : ∀ x y : ZMod p × ZMod p, (brace_p2_v p).mulInst.mul x y = x + y := by
      intro x y
      have h := e.map_mul' (e.toEquiv.symm x) (e.toEquiv.symm y)
      have ha := e.map_add' (e.toEquiv.symm x) (e.toEquiv.symm y)
      change e.toEquiv (e.toEquiv.symm x + e.toEquiv.symm y) =
        e.toEquiv (e.toEquiv.symm x) + e.toEquiv (e.toEquiv.symm y) at ha
      rw [e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply] at ha
      change e.toEquiv (e.toEquiv.symm x + e.toEquiv.symm y) =
        (brace_p2_v p).mulInst.mul (e.toEquiv (e.toEquiv.symm x)) (e.toEquiv (e.toEquiv.symm y)) at h
      rw [ha, e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply] at h
      exact h.symm
    have h11 := congrArg Prod.fst (htriv (0, 1) (0, 1))
    change (0 : ZMod p) + 0 + 1 * 1 = 0 + 0 at h11
    simp at h11
  have hne_ii_iv : ¬ Nonempty (BraceEquiv (brace_p2_ii p) (brace_p2_iv p)) := fun ⟨e⟩ =>
    hne_add ⟨{ toFun := fun x => e.toEquiv x
               invFun := fun y => e.toEquiv.symm y
               left_inv := e.toEquiv.symm_apply_apply
               right_inv := e.toEquiv.apply_symm_apply
               map_add' := e.map_add' }⟩
  have hne_ii_v : ¬ Nonempty (BraceEquiv (brace_p2_ii p) (brace_p2_v p)) := fun ⟨e⟩ =>
    hne_add ⟨{ toFun := fun x => e.toEquiv x
               invFun := fun y => e.toEquiv.symm y
               left_inv := e.toEquiv.symm_apply_apply
               right_inv := e.toEquiv.apply_symm_apply
               map_add' := e.map_add' }⟩
  have hne_iii_iv : ¬ Nonempty (BraceEquiv (brace_p2_iii p) (brace_p2_iv p)) := fun ⟨e⟩ =>
    hne_add ⟨{ toFun := fun x => e.toEquiv x
               invFun := fun y => e.toEquiv.symm y
               left_inv := e.toEquiv.symm_apply_apply
               right_inv := e.toEquiv.apply_symm_apply
               map_add' := e.map_add' }⟩
  have hne_iii_v : ¬ Nonempty (BraceEquiv (brace_p2_iii p) (brace_p2_v p)) := fun ⟨e⟩ =>
    hne_add ⟨{ toFun := fun x => e.toEquiv x
               invFun := fun y => e.toEquiv.symm y
               left_inv := e.toEquiv.symm_apply_apply
               right_inv := e.toEquiv.apply_symm_apply
               map_add' := e.map_add' }⟩
  -- Multiplicative groups of (ii), (iii), (iv), (v)
  have hmul_ii : Nonempty (MulGroupOf (brace_p2_ii p) ≃* Multiplicative (ZMod (p ^ 2))) :=
    ⟨{ toFun := fun x => Multiplicative.ofAdd x.val
       invFun := fun x => ⟨Multiplicative.toAdd x⟩
       left_inv := fun ⟨_⟩ => rfl
       right_inv := fun _ => rfl
       map_mul' := fun _ _ => rfl }⟩
  have hmul_iv : Nonempty (MulGroupOf (brace_p2_iv p) ≃* Multiplicative (ZMod p × ZMod p)) :=
    ⟨{ toFun := fun x => Multiplicative.ofAdd x.val
       invFun := fun x => ⟨Multiplicative.toAdd x⟩
       left_inv := fun ⟨_⟩ => rfl
       right_inv := fun _ => rfl
       map_mul' := fun _ _ => rfl }⟩
  have hmul_iii : if p = 2 then Nonempty (MulGroupOf (brace_p2_iii p) ≃* Multiplicative (ZMod 2 × ZMod 2))
      else Nonempty (MulGroupOf (brace_p2_iii p) ≃* Multiplicative (ZMod (p ^ 2))) := by
    split_ifs with hp2
    · subst hp2; exact mul_iii_2
    · -- For odd prime p, (1 : MulGroupOf (brace_p2_iii p)) has order p^2
      have hcomm : ∀ x y : MulGroupOf (brace_p2_iii p), x * y = y * x := fun ⟨x⟩ ⟨y⟩ => by
        apply congrArg MulGroupOf.mk; change x + y + (p : ZMod (p ^ 2)) * x * y = y + x + (p : ZMod (p ^ 2)) * y * x; ring
      have hp2_zero : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
        have : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = ((p ^ 2 : ℕ) : ZMod (p ^ 2)) := by push_cast; ring
        rw [this, ZMod.natCast_self]
      have hpow1 : ∀ n : ℕ, ((⟨1⟩ : MulGroupOf (brace_p2_iii p)) ^ n).val =
          (n : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * ((Nat.choose n 2 : ℕ) : ZMod (p ^ 2)) := by
        intro n
        induction n with
        | zero => simp; rfl
        | succ n ih =>
          have hstep : ((⟨1⟩ : MulGroupOf (brace_p2_iii p)) ^ (n + 1)).val =
              ((⟨1⟩ : MulGroupOf (brace_p2_iii p)) ^ n).val + 1 +
              (p : ZMod (p ^ 2)) * ((⟨1⟩ : MulGroupOf (brace_p2_iii p)) ^ n).val * 1 :=
            congrArg MulGroupOf.val (pow_succ (⟨1⟩ : MulGroupOf (brace_p2_iii p)) n)
          rw [hstep, ih]
          have hch : Nat.choose (n + 1) 2 = Nat.choose n 2 + n := by
            rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
          have hch' : ((Nat.choose (n + 1) 2 : ℕ) : ZMod (p ^ 2)) =
              ((Nat.choose n 2 + n : ℕ) : ZMod (p ^ 2)) := congrArg (fun m : ℕ => (m : ZMod (p ^ 2))) hch
          rw [hch']
          calc (n : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (Nat.choose n 2 : ZMod (p ^ 2)) + 1 +
                (p : ZMod (p ^ 2)) * ((n : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (Nat.choose n 2 : ZMod (p ^ 2))) * 1
              = ((n + 1 : ℕ) : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (((Nat.choose n 2 + n : ℕ) : ZMod (p ^ 2))) +
                ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * (Nat.choose n 2 : ZMod (p ^ 2)) := by push_cast; ring
            _ = ((n + 1 : ℕ) : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (((Nat.choose n 2 + n : ℕ) : ZMod (p ^ 2))) := by
                rw [hp2_zero]; ring
      have hpow_p_ne : (⟨1⟩ : MulGroupOf (brace_p2_iii p)) ^ p ≠ 1 := by
        intro h1
        have hv := congrArg MulGroupOf.val h1
        rw [hpow1 p] at hv
        change (p : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (Nat.choose p 2 : ZMod (p ^ 2)) = 0 at hv
        have hp_odd : Odd p := hp.odd_of_ne_two hp2
        have hdvd_ch : p ∣ Nat.choose p 2 := by
          obtain ⟨k, hk⟩ := hp_odd
          have hch : Nat.choose p 2 = p * k := by
            rw [Nat.choose_two_right, hk]
            have hm : (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) := by
              rw [Nat.add_sub_cancel]; ring
            rw [hm, Nat.mul_div_cancel_left _ (by norm_num)]
          exact ⟨k, hch⟩
        obtain ⟨k, hk⟩ := hdvd_ch
        have hterm0 : (p : ZMod (p ^ 2)) * (Nat.choose p 2 : ZMod (p ^ 2)) = 0 := by
          rw [hk, Nat.cast_mul, ← mul_assoc, hp2_zero, zero_mul]
        rw [hterm0, add_zero] at hv
        have hdvd : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp hv
        exact Nat.not_dvd_of_pos_of_lt hp.pos (by nlinarith [hp.two_le]) hdvd
      have hord1 : orderOf (⟨1⟩ : MulGroupOf (brace_p2_iii p)) = p ^ 2 := by
        have hcard : Fintype.card (MulGroupOf (brace_p2_iii p)) = p ^ 2 := by
          rw [Fintype.card_congr ⟨MulGroupOf.val, MulGroupOf.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩, ZMod.card]
        have hdvd : orderOf (⟨1⟩ : MulGroupOf (brace_p2_iii p)) ∣ p ^ 2 := by
          have h0 := orderOf_dvd_card (x := (⟨1⟩ : MulGroupOf (brace_p2_iii p)))
          let n := Fintype.card (MulGroupOf (brace_p2_iii p))
          change orderOf (⟨1⟩ : MulGroupOf (brace_p2_iii p)) ∣ n at h0
          change n = p ^ 2 at hcard
          rwa [hcard] at h0
        rw [Nat.dvd_prime_pow hp] at hdvd
        obtain ⟨k, hk_le, hk_eq⟩ := hdvd
        have hk2 : k = 2 := by
          by_contra hne
          have hle1 : k ≤ 1 := by omega
          have hd : orderOf (⟨1⟩ : MulGroupOf (brace_p2_iii p)) ∣ p := by
            rw [hk_eq]; simpa using pow_dvd_pow p hle1
          exact hpow_p_ne (orderOf_dvd_iff_pow_eq_one.mp hd)
        rw [hk_eq, hk2]
      have hpow_p2 : (⟨1⟩ : MulGroupOf (brace_p2_iii p)) ^ (p ^ 2) = 1 := by
        have h0 := pow_orderOf_eq_one (x := (⟨1⟩ : MulGroupOf (brace_p2_iii p)))
        let n := orderOf (⟨1⟩ : MulGroupOf (brace_p2_iii p))
        change (⟨1⟩ : MulGroupOf (brace_p2_iii p)) ^ n = 1 at h0
        change n = p ^ 2 at hord1
        rwa [hord1] at h0
      -- Define Multiplicative (ZMod (p^2)) →* MulGroupOf (brace_p2_iii p) sending 1 ↦ ⟨1⟩
      let φ : Multiplicative (ZMod (p ^ 2)) →* MulGroupOf (brace_p2_iii p) :=
        { toFun := fun z => (⟨1⟩ : MulGroupOf (brace_p2_iii p)) ^ (Multiplicative.toAdd z).val
          map_one' := by simp
          map_mul' := fun x y => by
            change (⟨1⟩ : MulGroupOf (brace_p2_iii p)) ^ ((Multiplicative.toAdd x + Multiplicative.toAdd y).val) =
              (⟨1⟩ : MulGroupOf (brace_p2_iii p)) ^ (Multiplicative.toAdd x).val *
              (⟨1⟩ : MulGroupOf (brace_p2_iii p)) ^ (Multiplicative.toAdd y).val
            rw [← pow_add, ZMod.val_add]
            have hdiv := (Nat.div_add_mod ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) (p ^ 2)).symm
            conv_rhs => rw [hdiv, pow_add, pow_mul, hpow_p2, one_pow, one_mul] }
      have hinj : Function.Injective φ := by
        rw [injective_iff_map_eq_one]
        intro z hz
        have hord_dvd' : orderOf (⟨1⟩ : MulGroupOf (brace_p2_iii p)) ∣ (Multiplicative.toAdd z).val :=
          orderOf_dvd_of_pow_eq_one hz
        let n : ℕ := (Multiplicative.toAdd z).val
        have hdvd : p ^ 2 ∣ n := by
          change orderOf (⟨1⟩ : MulGroupOf (brace_p2_iii p)) ∣ n at hord_dvd'
          rwa [hord1] at hord_dvd'
        have hz0 : (Multiplicative.toAdd z).val = 0 :=
          Nat.eq_zero_of_dvd_of_lt hdvd (Multiplicative.toAdd z).val_lt
        exact (ZMod.val_eq_zero (Multiplicative.toAdd z)).mp hz0
      have hbij : Function.Bijective φ :=
        (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, by
          rw [Fintype.card_congr ⟨MulGroupOf.val, MulGroupOf.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩]
          simp [ZMod.card]⟩
      exact ⟨(MulEquiv.ofBijective φ hbij).symm⟩
  have hmul_v : if p = 2 then Nonempty (MulGroupOf (brace_p2_v p) ≃* Multiplicative (ZMod 4))
      else Nonempty (MulGroupOf (brace_p2_v p) ≃* Multiplicative (ZMod p × ZMod p)) := by
    split_ifs with hp2
    · subst hp2; exact mul_v_2
    · -- For odd prime p, (x, y) ↦ (x - (2⁻¹)*y^2, y) is a group isomorphism to (ZMod p × ZMod p, +)!
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
        have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
        have hge : 2 ≤ p := hp.two_le
        exact hp2 (by omega)
      refine ⟨{ toFun := fun u =>
                  Multiplicative.ofAdd (u.val.1 - (2 : ZMod p)⁻¹ * (u.val.2 * u.val.2), u.val.2)
                invFun := fun z =>
                  ⟨((Multiplicative.toAdd z).1 + (2 : ZMod p)⁻¹ * ((Multiplicative.toAdd z).2 * (Multiplicative.toAdd z).2),
                    (Multiplicative.toAdd z).2)⟩
                left_inv := fun ⟨⟨x, y⟩⟩ => by
                  apply congrArg MulGroupOf.mk
                  apply Prod.ext
                  · change x - (2 : ZMod p)⁻¹ * (y * y) + (2 : ZMod p)⁻¹ * (y * y) = x; ring
                  · rfl
                right_inv := fun z => by
                  rcases z with ⟨x, y⟩
                  apply Multiplicative.toAdd.injective
                  apply Prod.ext
                  · change x + (2 : ZMod p)⁻¹ * (y * y) - (2 : ZMod p)⁻¹ * (y * y) = x; ring
                  · rfl
                map_mul' := fun ⟨⟨x₁, y₁⟩⟩ ⟨⟨x₂, y₂⟩⟩ => by
                  apply Multiplicative.toAdd.injective
                  apply Prod.ext
                  · change x₁ + x₂ + y₁ * y₂ - (2 : ZMod p)⁻¹ * ((y₁ + y₂) * (y₁ + y₂)) =
                      (x₁ - (2 : ZMod p)⁻¹ * (y₁ * y₁)) + (x₂ - (2 : ZMod p)⁻¹ * (y₂ * y₂))
                    have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
                    linear_combination -y₁ * y₂ * h2inv
                  · rfl }⟩
  exact ⟨hord_p, hmul_i, hord_p2, hne_ii_iii, hne_ii_iv, hne_ii_v, hne_iii_iv, hne_iii_v,
    hne_iv_v, hmul_ii, hmul_iii, hmul_iv, hmul_v⟩

-- ============================================================================
-- Refutation of claim_3 (Proposition 2.5) and claim_4 (Theorem 3.2)
-- ============================================================================

-- Non-abelian semidirect product ZMod 9 ⋊ ZMod 3 (order 27, image of M_3(3))
private structure Semidirect3 where
  a : ZMod 9
  b : ZMod 3
deriving DecidableEq

private instance : Fintype Semidirect3 :=
  Fintype.ofEquiv (ZMod 9 × ZMod 3)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun s => (s.a, s.b)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

private lemma sd3_mul_coeff (b₁ b₂ : ZMod 3) :
    (1 + 3 * (b₁.val : ZMod 9)) * (1 + 3 * (b₂.val : ZMod 9)) = 1 + 3 * ((b₁ + b₂).val : ZMod 9) := by
  revert b₁ b₂; decide

private lemma sd3_inv_coeff (b : ZMod 3) :
    (1 + 3 * ((-b).val : ZMod 9)) * (1 + 3 * (b.val : ZMod 9)) = 1 := by
  revert b; decide

private instance : Group Semidirect3 :=
  mkGroup
    (fun x y => ⟨x.a + (1 + 3 * (x.b.val : ZMod 9)) * y.a, x.b + y.b⟩)
    ⟨0, 0⟩
    (fun x => ⟨-(1 + 3 * ((-x.b).val : ZMod 9)) * x.a, -x.b⟩)
    (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨a₃, b₃⟩ => by
      have hc := sd3_mul_coeff b₁ b₂
      congr 1
      · change a₁ + (1 + 3 * (b₁.val : ZMod 9)) * a₂ + (1 + 3 * ((b₁ + b₂).val : ZMod 9)) * a₃ =
          a₁ + (1 + 3 * (b₁.val : ZMod 9)) * (a₂ + (1 + 3 * (b₂.val : ZMod 9)) * a₃)
        linear_combination -a₃ * hc
      · exact add_assoc b₁ b₂ b₃)
    (fun ⟨a, b⟩ => by
      congr 1
      · change 0 + (1 + 3 * ((0 : ZMod 3).val : ZMod 9)) * a = a; simp
      · exact zero_add b)
    (fun ⟨a, b⟩ => by
      congr 1
      · change -(1 + 3 * ((-b).val : ZMod 9)) * a + (1 + 3 * ((-b).val : ZMod 9)) * a = 0; ring
      · exact neg_add_cancel b)

-- Homomorphism M3_group 3 →* Semidirect3 sending x ↦ (1, 0), y ↦ (0, 2)
private def m3ToSemidirect3 : M3_group 3 →* Semidirect3 :=
  PresentedGroup.toGroup (f := fun i : Fin 2 => if i = 0 then (⟨1, 0⟩ : Semidirect3) else ⟨0, 2⟩) (by
    intro r hr
    simp only [M3_rels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl <;> decide)

private lemma m3_3_not_comm : ¬ (∀ a b : M3_group 3, a * b = b * a) := by
  intro hcomm
  let x : M3_group 3 := PresentedGroup.of 0
  let y : M3_group 3 := PresentedGroup.of 1
  have h := congrArg m3ToSemidirect3 (hcomm x y)
  simp only [map_mul, m3ToSemidirect3, x, y, PresentedGroup.toGroup.of] at h
  exact absurd h (by decide)

private lemma m3_3_not_exp3 : ∃ g : M3_group 3, g ^ 3 ≠ 1 := by
  refine ⟨PresentedGroup.of 0, fun h => ?_⟩
  have h' := congrArg m3ToSemidirect3 h
  simp only [map_pow, map_one, m3ToSemidirect3, PresentedGroup.toGroup.of] at h'
  exact absurd h' (by decide)

-- M_printed 3 is abelian because [x, y] = 1 and [x, y] = z force z = 1 and x * y = y * x
private lemma m_printed_comm (p : ℕ) : ∀ a b : M_printed p, a * b = b * a := by
  let x : M_printed p := PresentedGroup.of 0
  let y : M_printed p := PresentedGroup.of 1
  let z : M_printed p := PresentedGroup.of 2
  let qmk : FreeGroup (Fin 3) →* M_printed p :=
    QuotientGroup.mk' (Subgroup.normalClosure (M_printed_rels p))
  have hrel : ∀ r ∈ M_printed_rels p, qmk r = (1 : M_printed p) := fun r hr =>
    (QuotientGroup.eq_one_iff r).mpr (Subgroup.subset_normalClosure hr)
  have hxy1 : x * y * x⁻¹ * y⁻¹ = 1 :=
    hrel _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hxyz : x * y * x⁻¹ * y⁻¹ * z⁻¹ = 1 :=
    hrel _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  have hz1 : z = 1 := by
    rw [hxy1, one_mul] at hxyz
    exact inv_eq_one.mp hxyz
  have hxy : x * y = y * x := by
    have h1 := congrArg (· * y) hxy1
    have h2 : x * y * x⁻¹ = y := by simpa [mul_assoc] using h1
    have h3 := congrArg (· * x) h2
    simpa [mul_assoc] using h3
  let gen : Fin 3 → M_printed p := fun i => PresentedGroup.of i
  have hgen_comm : ∀ i j : Fin 3, gen i * gen j = gen j * gen i := by
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact hxy
    · change x * z = z * x; rw [hz1, mul_one, one_mul]
    · exact hxy.symm
    · rfl
    · change y * z = z * y; rw [hz1, mul_one, one_mul]
    · change z * x = x * z; rw [hz1, mul_one, one_mul]
    · change z * y = y * z; rw [hz1, mul_one, one_mul]
    · rfl
  -- Every element is a product of generators/inverses, and generators commute pairwise
  have hcomm_gen_all : ∀ (i : Fin 3) (b : M_printed p), gen i * b = b * gen i := by
    intro i b
    refine Quotient.inductionOn' b (fun w => ?_)
    change gen i * qmk w = qmk w * gen i
    induction w using FreeGroup.induction_on with
    | one => simp
    | of j => exact hgen_comm i j
    | inv_of j =>
      have hinv : qmk (FreeGroup.of j)⁻¹ = (gen j)⁻¹ := map_inv qmk _
      rw [hinv]
      have h1 := hgen_comm j i
      have h2 := congrArg (fun t => (gen j)⁻¹ * t * (gen j)⁻¹) h1
      simpa [mul_assoc] using h2
    | mul u v ihu ihv =>
      rw [map_mul, ← mul_assoc, ihu, mul_assoc, ihv, ← mul_assoc]
  intro a b
  refine Quotient.inductionOn' a (fun w => ?_)
  change qmk w * b = b * qmk w
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i => exact hcomm_gen_all i b
  | inv_of i =>
    have hinv : qmk (FreeGroup.of i)⁻¹ = (gen i)⁻¹ := map_inv qmk _
    rw [hinv]
    have h1 := hcomm_gen_all i b
    have h2 := congrArg (fun t => (gen i)⁻¹ * t * (gen i)⁻¹) h1
    simpa [mul_assoc] using h2.symm
  | mul u v ihu ihv =>
    rw [map_mul, mul_assoc, ihv, ← mul_assoc, ihu, mul_assoc]

-- Heisenberg group over ZMod 3: order 27, non-abelian, exponent 3
private structure Heisenberg3 where
  x : ZMod 3
  y : ZMod 3
  z : ZMod 3
deriving DecidableEq

private instance : Fintype Heisenberg3 :=
  Fintype.ofEquiv (ZMod 3 × ZMod 3 × ZMod 3)
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun h => (h.x, h.y, h.z)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

private instance : Group Heisenberg3 :=
  mkGroup
    (fun u v => ⟨u.x + v.x, u.y + v.y, u.z + v.z + u.x * v.y⟩)
    ⟨0, 0, 0⟩
    (fun u => ⟨-u.x, -u.y, -u.z + u.x * u.y⟩)
    (fun ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ ⟨x₃, y₃, z₃⟩ => by congr 1 <;> ring)
    (fun ⟨x, y, z⟩ => by congr 1 <;> ring)
    (fun ⟨x, y, z⟩ => by congr 1 <;> ring)

theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  have hcard : Fintype.card Heisenberg3 = 3 ^ 3 := by
    rw [Fintype.card_congr
      { toFun := fun u : Heisenberg3 => (u.x, u.y, u.z)
        invFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }]
    decide
  have hnc : ¬ (∀ a b : Heisenberg3, a * b = b * a) := by
    intro hcomm
    have hxy := hcomm ⟨1, 0, 0⟩ ⟨0, 1, 0⟩
    exact absurd hxy (by decide)
  have h3 := (h 3 (by decide) Heisenberg3 hcard hnc).2 (by decide)
  rcases h3 with h_mp | h_m3
  · obtain ⟨e⟩ := h_mp
    -- Contradiction: Heisenberg3 is non-abelian, while M_printed 3 is abelian
    have hcomm : ∀ a b : Heisenberg3, a * b = b * a := fun a b => by
      apply e.injective
      rw [map_mul, map_mul]
      exact m_printed_comm 3 (e a) (e b)
    exact hnc hcomm
  · obtain ⟨e⟩ := h_m3
    -- Contradiction: Heisenberg3 has exponent 3, while M3_group 3 has g^3 ≠ 1
    obtain ⟨g, hg⟩ := m3_3_not_exp3
    have hexp : ∀ a : Heisenberg3, a ^ 3 = 1 := by
      rintro ⟨x, y, z⟩
      fin_cases x <;> fin_cases y <;> fin_cases z <;> rfl
    have h1 : g ^ 3 = 1 := by
      have := congrArg e (hexp (e.symm g))
      simpa [map_pow, map_one] using this
    exact hg h1

theorem refute_claim_4 : ¬ claim_4 := by
  intro h
  have hε : ¬ IsSquare (2 : ZMod 3) := by decide
  have h3 := h 3 (by decide) (by decide) (2 : ZMod 3) hε
  -- Extract item (2), Socle of order p^3: trivial brace on ZMod 3 × ZMod 9 claimed isomorphic to M3_group 3
  have htriv_m3 : isBraceEntry (A := ZMod 3 × ZMod 9) (fun u v => (u.1 + v.1, u.2 + v.2))
      (3 ^ 3) (M3_group 3) :=
    h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨B, _, hmul, _, ⟨e⟩⟩ := htriv_m3
  have hcomm_B : ∀ a b : MulGroupOf B, a * b = b * a := fun ⟨a⟩ ⟨b⟩ => by
    apply congrArg MulGroupOf.mk
    change B.mulInst.mul a b = B.mulInst.mul b a
    rw [hmul a b, hmul b a]
    exact Prod.ext (add_comm _ _) (add_comm _ _)
  have hcomm_M3 : ∀ a b : M3_group 3, a * b = b * a := fun a b => by
    have := congrArg e (hcomm_B (e.symm a) (e.symm b))
    simpa [map_mul] using this
  exact m3_3_not_comm hcomm_M3

end Audit.A3071
