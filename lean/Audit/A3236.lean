import Mathlib

set_option autoImplicit false

namespace Audit.A3236

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open scoped TensorProduct ModuleCat

/-! Formalization of Proposition 19 (parts 1 through 5) from arXiv:1201.0419v3
(The tensor structure on the representation category of the W_p triplet algebra,
A. Tsuchiya and S. Wood).

Per Section 2.2 of the paper, monoidal categories are C-linear and abelian, and an object
M is rigid with right dual Mv iff there exist evaluation e : Mv ⊗ M -> 1 and coevaluation
i : 1 -> M ⊗ Mv satisfying the two zigzag equations (Mathlib's ExactPairing M Mv, which
automatically yields the natural weak-rigidity isomorphism Hom(- ⊗ M, 1) ≅ Hom(-, Mv)). -/

/-! ## Formal Statements of Claims 1 through 5 (Proposition 19) -/

/-- Proposition 19(1), as printed: for any rigid object M in a C-linear abelian monoidal
category C, the functors M ⊗ - and - ⊗ M are exact. -/
def claim_1 : Prop :=
  ∀ (C : Type 1) [Category.{0} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    (M Mv : C), Nonempty (ExactPairing M Mv) →
      (∀ S : ShortComplex C, S.ShortExact → (S.map (tensorLeft M)).ShortExact) ∧
      (∀ S : ShortComplex C, S.ShortExact → (S.map (tensorRight M)).ShortExact)

/-- Proposition 19(2): for a rigid object M with dual Mv and arbitrary objects N, L,
Hom(N, M ⊗ L) ≅ Hom(Mv ⊗ N, L). -/
def claim_2 : Prop :=
  ∀ (C : Type 1) [Category.{0} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    (M Mv N L : C), Nonempty (ExactPairing M Mv) →
      Nonempty ((N ⟶ M ⊗ L) ≃ₗ[ℂ] (Mv ⊗ N ⟶ L))

/-- Proposition 19(3), as printed: for a rigid object M with dual Mv, Mv ⊗ P is projective
for every projective P, and M ⊗ I is injective for every injective I when Mv is also rigid. -/
def claim_3 : Prop :=
  ∀ (C : Type 1) [Category.{0} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    (M Mv : C), Nonempty (ExactPairing M Mv) →
      (∀ (P : C), Projective P → Projective (Mv ⊗ P)) ∧
      (∀ (I : C), Injective I → (∃ Mvv : C, Nonempty (ExactPairing Mv Mvv)) → Injective (M ⊗ I))

/-- Proposition 19(4): under (a) enough projectives and injectives, (b) projectives coincide
with injectives, and (c) all projectives are rigid, rigidity satisfies the 2-out-of-3
property on short exact sequences. -/
def claim_4 : Prop :=
  ∀ (C : Type 1) [Category.{0} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C],
    EnoughProjectives C → EnoughInjectives C →
    (∀ X : C, Projective X ↔ Injective X) →
    (∀ P : C, Projective P → ∃ Pv : C, Nonempty (ExactPairing P Pv)) →
    ∀ (S : ShortComplex C), S.ShortExact →
      ((∃ Lv, Nonempty (ExactPairing S.X₁ Lv)) ∧ (∃ Mv, Nonempty (ExactPairing S.X₂ Mv)) →
        ∃ Nv, Nonempty (ExactPairing S.X₃ Nv)) ∧
      ((∃ Lv, Nonempty (ExactPairing S.X₁ Lv)) ∧ (∃ Nv, Nonempty (ExactPairing S.X₃ Nv)) →
        ∃ Mv, Nonempty (ExactPairing S.X₂ Mv)) ∧
      ((∃ Mv, Nonempty (ExactPairing S.X₂ Mv)) ∧ (∃ Nv, Nonempty (ExactPairing S.X₃ Nv)) →
        ∃ Lv, Nonempty (ExactPairing S.X₁ Lv))

/-- Proposition 19(5): if M, N are rigid objects with duals Mv, Nv, then M ⊗ N is rigid
with dual Nv ⊗ Mv. -/
def claim_5 : Prop :=
  ∀ (C : Type 1) [Category.{0} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    (M Mv N Nv : C),
    Nonempty (ExactPairing M Mv) → Nonempty (ExactPairing N Nv) →
    Nonempty (ExactPairing (M ⊗ N) (Nv ⊗ Mv))

/-! ## Proof of claim_2 (Proposition 19(2)) and claim_5 (Proposition 19(5)) -/

theorem prove_claim_2 : claim_2 := by
  intro C _ _ _ _ _ _ M Mv N L ⟨hpair⟩
  letI : ExactPairing M Mv := hpair
  refine ⟨{
    toFun := (tensorLeftHomEquiv N M Mv L).symm
    invFun := tensorLeftHomEquiv N M Mv L
    left_inv := (tensorLeftHomEquiv N M Mv L).right_inv
    right_inv := (tensorLeftHomEquiv N M Mv L).left_inv
    map_add' := fun f g => by simp [tensorLeftHomEquiv]
    map_smul' := fun c f => by simp [tensorLeftHomEquiv]
  }⟩

theorem prove_claim_5 : claim_5 := by
  intro C _ _ _ _ _ _ M Mv N Nv ⟨hM⟩ ⟨hN⟩
  letI : ExactPairing M Mv := hM
  letI : ExactPairing N Nv := hN
  exact ⟨ExactPairing.tensor⟩

/-! ## Counterexample Algebras: R = C[eps]/(eps^2) and A = C[x, y]/(x^2, y^2) -/

private structure DualC where
  re : ℂ
  im : ℂ

private lemma DualC.ext' {u v : DualC} (h1 : u.re = v.re) (h2 : u.im = v.im) : u = v := by
  cases u; cases v; congr

private def dualCMul (u v : DualC) : DualC :=
  ⟨u.re * v.re, u.re * v.im + u.im * v.re⟩

private def dualCPow : ℕ → DualC → DualC
  | 0, _ => ⟨1, 0⟩
  | n + 1, u => dualCMul (dualCPow n u) u

private instance : CommRing DualC where
  add u v := ⟨u.re + v.re, u.im + v.im⟩
  zero := ⟨0, 0⟩
  neg u := ⟨-u.re, -u.im⟩
  sub u v := ⟨u.re - v.re, u.im - v.im⟩
  mul := dualCMul
  one := ⟨1, 0⟩
  nsmul n u := ⟨n • u.re, n • u.im⟩
  zsmul n u := ⟨n • u.re, n • u.im⟩
  npow := dualCPow
  add_assoc a b c := DualC.ext' (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := DualC.ext' (zero_add _) (zero_add _)
  add_zero a := DualC.ext' (add_zero _) (add_zero _)
  nsmul_zero a := DualC.ext' (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n a := DualC.ext' (AddMonoid.nsmul_succ n a.re) (AddMonoid.nsmul_succ n a.im)
  zsmul_zero' a := DualC.ext' (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n a := DualC.ext' (SubNegMonoid.zsmul_succ' n a.re) (SubNegMonoid.zsmul_succ' n a.im)
  zsmul_neg' n a := DualC.ext' (SubNegMonoid.zsmul_neg' n a.re) (SubNegMonoid.zsmul_neg' n a.im)
  neg_add_cancel a := DualC.ext' (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := DualC.ext' (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg a b := DualC.ext' (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  mul_assoc a b c := DualC.ext' (by change (dualCMul (dualCMul a b) c).re = (dualCMul a (dualCMul b c)).re; dsimp [dualCMul]; all_goals ring) (by change (dualCMul (dualCMul a b) c).im = (dualCMul a (dualCMul b c)).im; dsimp [dualCMul]; all_goals ring)
  one_mul a := DualC.ext' (by change (dualCMul ⟨1, 0⟩ a).re = a.re; dsimp [dualCMul]; all_goals ring) (by change (dualCMul ⟨1, 0⟩ a).im = a.im; dsimp [dualCMul]; all_goals ring)
  mul_one a := DualC.ext' (by change (dualCMul a ⟨1, 0⟩).re = a.re; dsimp [dualCMul]; all_goals ring) (by change (dualCMul a ⟨1, 0⟩).im = a.im; dsimp [dualCMul]; all_goals ring)
  left_distrib a b c := DualC.ext' (by change (dualCMul a ⟨b.re + c.re, b.im + c.im⟩).re = (dualCMul a b).re + (dualCMul a c).re; dsimp [dualCMul]; all_goals ring) (by change (dualCMul a ⟨b.re + c.re, b.im + c.im⟩).im = (dualCMul a b).im + (dualCMul a c).im; dsimp [dualCMul]; all_goals ring)
  right_distrib a b c := DualC.ext' (by change (dualCMul ⟨a.re + b.re, a.im + b.im⟩ c).re = (dualCMul a c).re + (dualCMul b c).re; dsimp [dualCMul]; all_goals ring) (by change (dualCMul ⟨a.re + b.re, a.im + b.im⟩ c).im = (dualCMul a c).im + (dualCMul b c).im; dsimp [dualCMul]; all_goals ring)
  zero_mul a := DualC.ext' (by change (dualCMul ⟨0, 0⟩ a).re = 0; dsimp [dualCMul]; all_goals ring) (by change (dualCMul ⟨0, 0⟩ a).im = 0; dsimp [dualCMul]; all_goals ring)
  mul_zero a := DualC.ext' (by change (dualCMul a ⟨0, 0⟩).re = 0; dsimp [dualCMul]; all_goals ring) (by change (dualCMul a ⟨0, 0⟩).im = 0; dsimp [dualCMul]; all_goals ring)
  mul_comm a b := DualC.ext' (by change (dualCMul a b).re = (dualCMul b a).re; dsimp [dualCMul]; all_goals ring) (by change (dualCMul a b).im = (dualCMul b a).im; dsimp [dualCMul]; all_goals ring)

private structure Dual2C where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ

private lemma Dual2C.ext' {u v : Dual2C}
    (ha : u.a = v.a) (hb : u.b = v.b) (hc : u.c = v.c) (hd : u.d = v.d) : u = v := by
  cases u; cases v; congr

private def dual2CMul (u v : Dual2C) : Dual2C :=
  ⟨u.a * v.a, u.a * v.b + u.b * v.a, u.a * v.c + u.c * v.a,
   u.a * v.d + u.b * v.c + u.c * v.b + u.d * v.a⟩

private def dual2CPow : ℕ → Dual2C → Dual2C
  | 0, _ => ⟨1, 0, 0, 0⟩
  | n + 1, u => dual2CMul (dual2CPow n u) u

private instance : CommRing Dual2C where
  add u v := ⟨u.a + v.a, u.b + v.b, u.c + v.c, u.d + v.d⟩
  zero := ⟨0, 0, 0, 0⟩
  neg u := ⟨-u.a, -u.b, -u.c, -u.d⟩
  sub u v := ⟨u.a - v.a, u.b - v.b, u.c - v.c, u.d - v.d⟩
  mul := dual2CMul
  one := ⟨1, 0, 0, 0⟩
  nsmul n u := ⟨n • u.a, n • u.b, n • u.c, n • u.d⟩
  zsmul n u := ⟨n • u.a, n • u.b, n • u.c, n • u.d⟩
  npow := dual2CPow
  add_assoc x y z := Dual2C.ext' (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add x := Dual2C.ext' (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  add_zero x := Dual2C.ext' (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  nsmul_zero x := Dual2C.ext' (zero_nsmul _) (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n x := Dual2C.ext' (AddMonoid.nsmul_succ n x.a) (AddMonoid.nsmul_succ n x.b)
    (AddMonoid.nsmul_succ n x.c) (AddMonoid.nsmul_succ n x.d)
  zsmul_zero' x := Dual2C.ext' (zero_zsmul _) (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n x := Dual2C.ext' (SubNegMonoid.zsmul_succ' n x.a) (SubNegMonoid.zsmul_succ' n x.b)
    (SubNegMonoid.zsmul_succ' n x.c) (SubNegMonoid.zsmul_succ' n x.d)
  zsmul_neg' n x := Dual2C.ext' (SubNegMonoid.zsmul_neg' n x.a) (SubNegMonoid.zsmul_neg' n x.b)
    (SubNegMonoid.zsmul_neg' n x.c) (SubNegMonoid.zsmul_neg' n x.d)
  neg_add_cancel x := Dual2C.ext' (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm x y := Dual2C.ext' (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg x y := Dual2C.ext' (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
    (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  mul_assoc x y z := Dual2C.ext'
    (by change (dual2CMul (dual2CMul x y) z).a = (dual2CMul x (dual2CMul y z)).a; dsimp [dual2CMul]; all_goals ring)
    (by change (dual2CMul (dual2CMul x y) z).b = (dual2CMul x (dual2CMul y z)).b; dsimp [dual2CMul]; all_goals ring)
    (by change (dual2CMul (dual2CMul x y) z).c = (dual2CMul x (dual2CMul y z)).c; dsimp [dual2CMul]; all_goals ring)
    (by change (dual2CMul (dual2CMul x y) z).d = (dual2CMul x (dual2CMul y z)).d; dsimp [dual2CMul]; all_goals ring)
  one_mul x := Dual2C.ext'
    (by change (dual2CMul ⟨1, 0, 0, 0⟩ x).a = x.a; dsimp [dual2CMul]; all_goals ring)
    (by change (dual2CMul ⟨1, 0, 0, 0⟩ x).b = x.b; dsimp [dual2CMul]; all_goals ring)
    (by change (dual2CMul ⟨1, 0, 0, 0⟩ x).c = x.c; dsimp [dual2CMul]; all_goals ring)
    (by change (dual2CMul ⟨1, 0, 0, 0⟩ x).d = x.d; dsimp [dual2CMul]; all_goals ring)
  mul_one x := Dual2C.ext'
    (by change (dual2CMul x ⟨1, 0, 0, 0⟩).a = x.a; dsimp [dual2CMul]; all_goals ring)
    (by change (dual2CMul x ⟨1, 0, 0, 0⟩).b = x.b; dsimp [dual2CMul]; all_goals ring)
    (by change (dual2CMul x ⟨1, 0, 0, 0⟩).c = x.c; dsimp [dual2CMul]; all_goals ring)
    (by change (dual2CMul x ⟨1, 0, 0, 0⟩).d = x.d; dsimp [dual2CMul]; all_goals ring)
  left_distrib x y z := Dual2C.ext'
    (by change (dual2CMul x ⟨y.a + z.a, y.b + z.b, y.c + z.c, y.d + z.d⟩).a = (dual2CMul x y).a + (dual2CMul x z).a; dsimp [dual2CMul]; all_goals ring)
    (by change (dual2CMul x ⟨y.a + z.a, y.b + z.b, y.c + z.c, y.d + z.d⟩).b = (dual2CMul x y).b + (dual2CMul x z).b; dsimp [dual2CMul]; all_goals ring)
    (by change (dual2CMul x ⟨y.a + z.a, y.b + z.b, y.c + z.c, y.d + z.d⟩).c = (dual2CMul x y).c + (dual2CMul x z).c; dsimp [dual2CMul]; all_goals ring)
    (by change (dual2CMul x ⟨y.a + z.a, y.b + z.b, y.c + z.c, y.d + z.d⟩).d = (dual2CMul x y).d + (dual2CMul x z).d; dsimp [dual2CMul]; all_goals ring)
  right_distrib x y z := Dual2C.ext'
    (by change (dual2CMul ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩ z).a = (dual2CMul x z).a + (dual2CMul y z).a; dsimp [dual2CMul]; all_goals ring)
    (by change (dual2CMul ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩ z).b = (dual2CMul x z).b + (dual2CMul y z).b; dsimp [dual2CMul]; all_goals ring)
    (by change (dual2CMul ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩ z).c = (dual2CMul x z).c + (dual2CMul y z).c; dsimp [dual2CMul]; all_goals ring)
    (by change (dual2CMul ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩ z).d = (dual2CMul x z).d + (dual2CMul y z).d; dsimp [dual2CMul]; all_goals ring)
  zero_mul x := Dual2C.ext'
    (by change (dual2CMul ⟨0, 0, 0, 0⟩ x).a = 0; dsimp [dual2CMul]; all_goals ring)
    (by change (dual2CMul ⟨0, 0, 0, 0⟩ x).b = 0; dsimp [dual2CMul]; all_goals ring)
    (by change (dual2CMul ⟨0, 0, 0, 0⟩ x).c = 0; dsimp [dual2CMul]; all_goals ring)
    (by change (dual2CMul ⟨0, 0, 0, 0⟩ x).d = 0; dsimp [dual2CMul]; all_goals ring)
  mul_zero x := Dual2C.ext'
    (by change (dual2CMul x ⟨0, 0, 0, 0⟩).a = 0; dsimp [dual2CMul]; all_goals ring)
    (by change (dual2CMul x ⟨0, 0, 0, 0⟩).b = 0; dsimp [dual2CMul]; all_goals ring)
    (by change (dual2CMul x ⟨0, 0, 0, 0⟩).c = 0; dsimp [dual2CMul]; all_goals ring)
    (by change (dual2CMul x ⟨0, 0, 0, 0⟩).d = 0; dsimp [dual2CMul]; all_goals ring)
  mul_comm x y := Dual2C.ext'
    (by change (dual2CMul x y).a = (dual2CMul y x).a; dsimp [dual2CMul]; all_goals ring)
    (by change (dual2CMul x y).b = (dual2CMul y x).b; dsimp [dual2CMul]; all_goals ring)
    (by change (dual2CMul x y).c = (dual2CMul y x).c; dsimp [dual2CMul]; all_goals ring)
    (by change (dual2CMul x y).d = (dual2CMul y x).d; dsimp [dual2CMul]; all_goals ring)

private instance : Algebra ℂ Dual2C where
  algebraMap :=
    { toFun := fun z => ⟨z, 0, 0, 0⟩
      map_one' := rfl
      map_mul' := fun z₁ z₂ => Dual2C.ext' (by change z₁ * z₂ = (dual2CMul ⟨z₁, 0, 0, 0⟩ ⟨z₂, 0, 0, 0⟩).a; dsimp [dual2CMul]; all_goals ring) (by change 0 = (dual2CMul ⟨z₁, 0, 0, 0⟩ ⟨z₂, 0, 0, 0⟩).b; dsimp [dual2CMul]; all_goals ring) (by change 0 = (dual2CMul ⟨z₁, 0, 0, 0⟩ ⟨z₂, 0, 0, 0⟩).c; dsimp [dual2CMul]; all_goals ring) (by change 0 = (dual2CMul ⟨z₁, 0, 0, 0⟩ ⟨z₂, 0, 0, 0⟩).d; dsimp [dual2CMul]; all_goals ring)
      map_zero' := rfl
      map_add' := fun z₁ z₂ => Dual2C.ext' rfl (by change (0 : ℂ) = 0 + 0; ring) (by change (0 : ℂ) = 0 + 0; ring) (by change (0 : ℂ) = 0 + 0; ring) }
  smul z u := ⟨z * u.a, z * u.b, z * u.c, z * u.d⟩
  commutes' z u := mul_comm _ _
  smul_def' z u := Dual2C.ext' (by change z * u.a = (dual2CMul ⟨z, 0, 0, 0⟩ u).a; dsimp [dual2CMul]; all_goals ring) (by change z * u.b = (dual2CMul ⟨z, 0, 0, 0⟩ u).b; dsimp [dual2CMul]; all_goals ring) (by change z * u.c = (dual2CMul ⟨z, 0, 0, 0⟩ u).c; dsimp [dual2CMul]; all_goals ring) (by change z * u.d = (dual2CMul ⟨z, 0, 0, 0⟩ u).d; dsimp [dual2CMul]; all_goals ring)


@[simp] private lemma dualC_add_re (u v : DualC) : (u + v).re = u.re + v.re := rfl
@[simp] private lemma dualC_add_im (u v : DualC) : (u + v).im = u.im + v.im := rfl
@[simp] private lemma dualC_sub_re (u v : DualC) : (u - v).re = u.re - v.re := rfl
@[simp] private lemma dualC_sub_im (u v : DualC) : (u - v).im = u.im - v.im := rfl
@[simp] private lemma dualC_neg_re (u : DualC) : (-u).re = -u.re := rfl
@[simp] private lemma dualC_neg_im (u : DualC) : (-u).im = -u.im := rfl
@[simp] private lemma dualC_zero_re : (0 : DualC).re = 0 := rfl
@[simp] private lemma dualC_zero_im : (0 : DualC).im = 0 := rfl
@[simp] private lemma dualC_one_re : (1 : DualC).re = 1 := rfl
@[simp] private lemma dualC_one_im : (1 : DualC).im = 0 := rfl
@[simp] private lemma dualC_mul_re (u v : DualC) : (u * v).re = u.re * v.re := rfl
@[simp] private lemma dualC_mul_im (u v : DualC) : (u * v).im = u.re * v.im + u.im * v.re := rfl

@[simp] private lemma dual2C_add_a (u v : Dual2C) : (u + v).a = u.a + v.a := rfl
@[simp] private lemma dual2C_add_b (u v : Dual2C) : (u + v).b = u.b + v.b := rfl
@[simp] private lemma dual2C_add_c (u v : Dual2C) : (u + v).c = u.c + v.c := rfl
@[simp] private lemma dual2C_add_d (u v : Dual2C) : (u + v).d = u.d + v.d := rfl
@[simp] private lemma dual2C_sub_a (u v : Dual2C) : (u - v).a = u.a - v.a := rfl
@[simp] private lemma dual2C_sub_b (u v : Dual2C) : (u - v).b = u.b - v.b := rfl
@[simp] private lemma dual2C_sub_c (u v : Dual2C) : (u - v).c = u.c - v.c := rfl
@[simp] private lemma dual2C_sub_d (u v : Dual2C) : (u - v).d = u.d - v.d := rfl
@[simp] private lemma dual2C_neg_a (u : Dual2C) : (-u).a = -u.a := rfl
@[simp] private lemma dual2C_neg_b (u : Dual2C) : (-u).b = -u.b := rfl
@[simp] private lemma dual2C_neg_c (u : Dual2C) : (-u).c = -u.c := rfl
@[simp] private lemma dual2C_neg_d (u : Dual2C) : (-u).d = -u.d := rfl
@[simp] private lemma dual2C_zero_a : (0 : Dual2C).a = 0 := rfl
@[simp] private lemma dual2C_zero_b : (0 : Dual2C).b = 0 := rfl
@[simp] private lemma dual2C_zero_c : (0 : Dual2C).c = 0 := rfl
@[simp] private lemma dual2C_zero_d : (0 : Dual2C).d = 0 := rfl
@[simp] private lemma dual2C_one_a : (1 : Dual2C).a = 1 := rfl
@[simp] private lemma dual2C_one_b : (1 : Dual2C).b = 0 := rfl
@[simp] private lemma dual2C_one_c : (1 : Dual2C).c = 0 := rfl
@[simp] private lemma dual2C_one_d : (1 : Dual2C).d = 0 := rfl
@[simp] private lemma dual2C_mul_a (u v : Dual2C) : (u * v).a = u.a * v.a := rfl
@[simp] private lemma dual2C_mul_b (u v : Dual2C) : (u * v).b = u.a * v.b + u.b * v.a := rfl
@[simp] private lemma dual2C_mul_c (u v : Dual2C) : (u * v).c = u.a * v.c + u.c * v.a := rfl
@[simp] private lemma dual2C_mul_d (u v : Dual2C) :
    (u * v).d = u.a * v.d + u.b * v.c + u.c * v.b + u.d * v.a := rfl
@[simp] private lemma dual2C_smul_a (z : ℂ) (u : Dual2C) : (z • u).a = z * u.a := rfl
@[simp] private lemma dual2C_smul_b (z : ℂ) (u : Dual2C) : (z • u).b = z * u.b := rfl
@[simp] private lemma dual2C_smul_c (z : ℂ) (u : Dual2C) : (z • u).c = z * u.c := rfl
@[simp] private lemma dual2C_smul_d (z : ℂ) (u : Dual2C) : (z • u).d = z * u.d := rfl

private def epsR : DualC := ⟨0, 1⟩
private def inlC (z : ℂ) : DualC := ⟨z, 0⟩
private def projR (r : DualC) : DualC := ⟨r.re, 0⟩
private def xA : Dual2C := ⟨0, 1, 0, 0⟩
private def yA : Dual2C := ⟨0, 0, 1, 0⟩
private def fstR (u : Dual2C) : DualC := ⟨u.a, u.b⟩
private def sndR (u : Dual2C) : DualC := ⟨u.c, u.d⟩

private def iLHom : DualC →+* Dual2C where
  toFun r := ⟨r.re, r.im, 0, 0⟩
  map_one' := rfl
  map_mul' r s := Dual2C.ext' rfl rfl (by simp; all_goals ring) (by simp; all_goals ring)
  map_zero' := rfl
  map_add' r s := Dual2C.ext' rfl rfl (by simp; all_goals ring) (by simp; all_goals ring)

private def iRHom : DualC →+* Dual2C where
  toFun r := ⟨r.re, 0, r.im, 0⟩
  map_one' := rfl
  map_mul' r s := Dual2C.ext' rfl (by simp; all_goals ring) (by simp; all_goals ring) (by simp; all_goals ring)
  map_zero' := rfl
  map_add' r s := Dual2C.ext' rfl (by simp; all_goals ring) (by simp; all_goals ring) (by simp; all_goals ring)

private lemma iL_inlC_eq_iR_inlC (z : ℂ) : iLHom (inlC z) = iRHom (inlC z) := rfl

private lemma algebraMap_eq_iL_inlC (z : ℂ) : algebraMap ℂ Dual2C z = iLHom (inlC z) := rfl

private lemma epsR_mul_epsR : epsR * epsR = 0 :=
  DualC.ext' (by simp [dualCMul, dual2CMul, epsR]; all_goals ring) (by simp [dualCMul, dual2CMul, epsR]; all_goals ring)

private lemma yA_mul_yA : yA * yA = 0 :=
  Dual2C.ext' (by simp [dualCMul, dual2CMul, yA]; all_goals ring) (by simp [dualCMul, dual2CMul, yA]; all_goals ring) (by simp [dualCMul, dual2CMul, yA]; all_goals ring) (by simp [dualCMul, dual2CMul, yA]; all_goals ring)

private lemma iRHom_epsR : iRHom epsR = yA := rfl

private lemma iR_eq_decomp (r : DualC) :
    iRHom r = iLHom (inlC r.re) + iLHom (inlC r.im) * yA :=
  Dual2C.ext' (by simp [dualCMul, dual2CMul, iRHom, iLHom, inlC, yA]; all_goals ring)
    (by simp [dualCMul, dual2CMul, iRHom, iLHom, inlC, yA]; all_goals ring)
    (by simp [dualCMul, dual2CMul, iRHom, iLHom, inlC, yA]; all_goals ring)
    (by simp [dualCMul, dual2CMul, iRHom, iLHom, inlC, yA]; all_goals ring)

private lemma Dual2C_decomp (u : Dual2C) :
    u = iLHom (fstR u) + iLHom (sndR u) * yA :=
  Dual2C.ext' (by simp [dualCMul, dual2CMul, iLHom, fstR, sndR, yA]; all_goals ring)
    (by simp [dualCMul, dual2CMul, iLHom, fstR, sndR, yA]; all_goals ring)
    (by simp [dualCMul, dual2CMul, iLHom, fstR, sndR, yA]; all_goals ring)
    (by simp [dualCMul, dual2CMul, iLHom, fstR, sndR, yA]; all_goals ring)

private lemma fstR_mul (u v : Dual2C) : fstR (u * v) = fstR u * fstR v :=
  DualC.ext' (by simp [dualCMul, dual2CMul, fstR]; all_goals ring) (by simp [dualCMul, dual2CMul, fstR]; all_goals ring)

private lemma sndR_mul (u v : Dual2C) :
    sndR (u * v) = fstR u * sndR v + sndR u * fstR v :=
  DualC.ext' (by simp [dualCMul, dual2CMul, fstR, sndR]; all_goals ring) (by simp [dualCMul, dual2CMul, fstR, sndR]; all_goals ring)

private lemma fstR_add (u v : Dual2C) : fstR (u + v) = fstR u + fstR v := rfl
private lemma sndR_add (u v : Dual2C) : sndR (u + v) = sndR u + sndR v := rfl
private lemma fstR_one : fstR 1 = 1 := rfl
private lemma sndR_one : sndR 1 = 0 := rfl
private lemma fstR_zero : fstR 0 = 0 := rfl
private lemma sndR_zero : sndR 0 = 0 := rfl

/-! ## Counterexample Category: (R, R)-Bimodules = ModuleCat Dual2C -/

private structure RightR (M : Type) where
  val : M

private structure LeftR (N : Type) where
  val : N

private instance (M : Type) [AddCommGroup M] : AddCommGroup (RightR M) where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul n a := ⟨n • a.val⟩
  add_assoc a b c := congrArg RightR.mk (add_assoc _ _ _)
  zero_add a := congrArg RightR.mk (zero_add _)
  add_zero a := congrArg RightR.mk (add_zero _)
  nsmul_zero a := congrArg RightR.mk (AddMonoid.nsmul_zero a.val)
  nsmul_succ n a := congrArg RightR.mk (AddMonoid.nsmul_succ n a.val)
  zsmul_zero' a := congrArg RightR.mk (SubNegMonoid.zsmul_zero' a.val)
  zsmul_succ' n a := congrArg RightR.mk (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := congrArg RightR.mk (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := congrArg RightR.mk (neg_add_cancel _)
  add_comm a b := congrArg RightR.mk (add_comm _ _)
  sub_eq_add_neg a b := congrArg RightR.mk (SubNegMonoid.sub_eq_add_neg a.val b.val)
@[simp] private lemma RightR.val_zero {M : Type} [AddCommGroup M] : (0 : RightR M).val = 0 := rfl
@[simp] private lemma RightR.val_add {M : Type} [AddCommGroup M] (a b : RightR M) : (a + b).val = a.val + b.val := rfl

private instance (N : Type) [AddCommGroup N] : AddCommGroup (LeftR N) where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul n a := ⟨n • a.val⟩
  add_assoc a b c := congrArg LeftR.mk (add_assoc _ _ _)
  zero_add a := congrArg LeftR.mk (zero_add _)
  add_zero a := congrArg LeftR.mk (add_zero _)
  nsmul_zero a := congrArg LeftR.mk (AddMonoid.nsmul_zero a.val)
  nsmul_succ n a := congrArg LeftR.mk (AddMonoid.nsmul_succ n a.val)
  zsmul_zero' a := congrArg LeftR.mk (SubNegMonoid.zsmul_zero' a.val)
  zsmul_succ' n a := congrArg LeftR.mk (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := congrArg LeftR.mk (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := congrArg LeftR.mk (neg_add_cancel _)
  add_comm a b := congrArg LeftR.mk (add_comm _ _)
  sub_eq_add_neg a b := congrArg LeftR.mk (SubNegMonoid.sub_eq_add_neg a.val b.val)
@[simp] private lemma LeftR.val_zero {N : Type} [AddCommGroup N] : (0 : LeftR N).val = 0 := rfl
@[simp] private lemma LeftR.val_add {N : Type} [AddCommGroup N] (a b : LeftR N) : (a + b).val = a.val + b.val := rfl

private instance (M : Type) [AddCommGroup M] [Module Dual2C M] : Module DualC (RightR M) where
  smul r m := ⟨iRHom r • m.val⟩
  one_smul m := by cases m; exact congrArg RightR.mk (by change iRHom 1 • _ = _; rw [map_one, one_smul])
  mul_smul r s m := congrArg RightR.mk (by
    change iRHom (r * s) • m.val = iRHom r • (iRHom s • m.val); rw [map_mul, mul_smul])
  smul_zero r := congrArg RightR.mk (by change iRHom r • (0 : M) = 0; exact smul_zero _)
  smul_add r m n := congrArg RightR.mk (by
    change iRHom r • (m.val + n.val) = iRHom r • m.val + iRHom r • n.val; exact smul_add _ _ _)
  add_smul r s m := congrArg RightR.mk (by
    change iRHom (r + s) • m.val = iRHom r • m.val + iRHom s • m.val; rw [map_add, add_smul])
  zero_smul m := congrArg RightR.mk (by
    change iRHom 0 • m.val = 0; rw [map_zero, zero_smul])

private instance (N : Type) [AddCommGroup N] [Module Dual2C N] : Module DualC (LeftR N) where
  smul r n := ⟨iLHom r • n.val⟩
  one_smul n := by cases n; exact congrArg LeftR.mk (by change iLHom 1 • _ = _; rw [map_one, one_smul])
  mul_smul r s n := congrArg LeftR.mk (by
    change iLHom (r * s) • n.val = iLHom r • (iLHom s • n.val); rw [map_mul, mul_smul])
  smul_zero r := congrArg LeftR.mk (by change iLHom r • (0 : N) = 0; exact smul_zero _)
  smul_add r m n := congrArg LeftR.mk (by
    change iLHom r • (m.val + n.val) = iLHom r • m.val + iLHom r • n.val; exact smul_add _ _ _)
  add_smul r s n := congrArg LeftR.mk (by
    change iLHom (r + s) • n.val = iLHom r • n.val + iLHom s • n.val; rw [map_add, add_smul])
  zero_smul n := congrArg LeftR.mk (by
    change iLHom 0 • n.val = 0; rw [map_zero, zero_smul])

private abbrev BimodTensor (M N : ModuleCat.{0} Dual2C) : Type :=
  RightR M ⊗[DualC] LeftR N

private def actLRightR (M : Type) [AddCommGroup M] [Module Dual2C M] (r : DualC) :
    RightR M →ₗ[DualC] RightR M where
  toFun m := ⟨iLHom r • m.val⟩
  map_add' m₁ m₂ := congrArg RightR.mk (smul_add _ _ _)
  map_smul' s m := congrArg RightR.mk (by
    change iLHom r • (iRHom s • m.val) = iRHom s • (iLHom r • m.val)
    rw [← mul_smul, ← mul_smul, mul_comm])

private def actYLeftR (N : Type) [AddCommGroup N] [Module Dual2C N] :
    LeftR N →ₗ[DualC] LeftR N where
  toFun n := ⟨yA • n.val⟩
  map_add' n₁ n₂ := congrArg LeftR.mk (smul_add _ _ _)
  map_smul' s n := congrArg LeftR.mk (by
    change yA • (iLHom s • n.val) = iLHom s • (yA • n.val)
    rw [← mul_smul, ← mul_smul, mul_comm])

private def actLBT (M N : Type) [AddCommGroup M] [Module Dual2C M]
    [AddCommGroup N] [Module Dual2C N] (r : DualC) :
    (RightR M ⊗[DualC] LeftR N) →ₗ[DualC] (RightR M ⊗[DualC] LeftR N) :=
  TensorProduct.map (actLRightR M r) LinearMap.id

private def actYBT (M N : Type) [AddCommGroup M] [Module Dual2C M]
    [AddCommGroup N] [Module Dual2C N] :
    (RightR M ⊗[DualC] LeftR N) →ₗ[DualC] (RightR M ⊗[DualC] LeftR N) :=
  TensorProduct.map LinearMap.id (actYLeftR N)

private lemma actLBT_zero (M N : Type) [AddCommGroup M] [Module Dual2C M]
    [AddCommGroup N] [Module Dual2C N] (t : RightR M ⊗[DualC] LeftR N) :
    actLBT M N 0 t = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m n =>
    change RightR.mk (iLHom 0 • m.val) ⊗ₜ[DualC] n = 0
    rw [map_zero, zero_smul]
    exact TensorProduct.zero_tmul _ _
  | add x y hx hy => rw [map_add, hx, hy, add_zero]

private lemma actLBT_one (M N : Type) [AddCommGroup M] [Module Dual2C M]
    [AddCommGroup N] [Module Dual2C N] (t : RightR M ⊗[DualC] LeftR N) :
    actLBT M N 1 t = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m n =>
    change RightR.mk (iLHom 1 • m.val) ⊗ₜ[DualC] n = m ⊗ₜ[DualC] n
    rw [map_one, one_smul]
  | add x y hx hy => rw [map_add, hx, hy]

private lemma actLBT_add (M N : Type) [AddCommGroup M] [Module Dual2C M]
    [AddCommGroup N] [Module Dual2C N] (r s : DualC) (t : RightR M ⊗[DualC] LeftR N) :
    actLBT M N (r + s) t = actLBT M N r t + actLBT M N s t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m n =>
    change RightR.mk (iLHom (r + s) • m.val) ⊗ₜ[DualC] n =
      RightR.mk (iLHom r • m.val) ⊗ₜ[DualC] n + RightR.mk (iLHom s • m.val) ⊗ₜ[DualC] n
    rw [← TensorProduct.add_tmul]
    congr 1
    exact congrArg RightR.mk (by rw [map_add, add_smul])
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]; abel

private lemma actLBT_mul (M N : Type) [AddCommGroup M] [Module Dual2C M]
    [AddCommGroup N] [Module Dual2C N] (r s : DualC) (t : RightR M ⊗[DualC] LeftR N) :
    actLBT M N (r * s) t = actLBT M N r (actLBT M N s t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m n =>
    change RightR.mk (iLHom (r * s) • m.val) ⊗ₜ[DualC] n =
      RightR.mk (iLHom r • (iLHom s • m.val)) ⊗ₜ[DualC] n
    congr 1
    exact congrArg RightR.mk (by rw [map_mul, mul_smul])
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

private lemma actYBT_comp_actYBT (M N : Type) [AddCommGroup M] [Module Dual2C M]
    [AddCommGroup N] [Module Dual2C N] (t : RightR M ⊗[DualC] LeftR N) :
    actYBT M N (actYBT M N t) = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m n =>
    change m ⊗ₜ[DualC] LeftR.mk (yA • (yA • n.val)) = 0
    rw [← mul_smul, yA_mul_yA, zero_smul]
    exact TensorProduct.tmul_zero _ _
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

private lemma actLBT_actYBT_comm (M N : Type) [AddCommGroup M] [Module Dual2C M]
    [AddCommGroup N] [Module Dual2C N] (r : DualC) (t : RightR M ⊗[DualC] LeftR N) :
    actLBT M N r (actYBT M N t) = actYBT M N (actLBT M N r t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m n => rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

private instance bimodTensorModule (M N : Type) [AddCommGroup M] [Module Dual2C M]
    [AddCommGroup N] [Module Dual2C N] :
    Module Dual2C (RightR M ⊗[DualC] LeftR N) where
  smul u t := actLBT M N (fstR u) t + actLBT M N (sndR u) (actYBT M N t)
  one_smul t := by
    change actLBT M N 1 t + actLBT M N 0 (actYBT M N t) = t
    rw [actLBT_one, actLBT_zero, add_zero]
  mul_smul u v t := by
    change actLBT M N (fstR (u * v)) t + actLBT M N (sndR (u * v)) (actYBT M N t) =
      actLBT M N (fstR u) (actLBT M N (fstR v) t + actLBT M N (sndR v) (actYBT M N t)) +
        actLBT M N (sndR u) (actYBT M N (actLBT M N (fstR v) t + actLBT M N (sndR v) (actYBT M N t)))
    rw [fstR_mul, sndR_mul, map_add, map_add, map_add]
    rw [← actLBT_actYBT_comm M N (fstR v), ← actLBT_actYBT_comm M N (sndR v)]
    rw [actYBT_comp_actYBT, map_zero, map_zero, add_zero]
    rw [actLBT_add, actLBT_mul, actLBT_mul, actLBT_mul]
    abel
  smul_zero u := by
    change actLBT M N (fstR u) 0 + actLBT M N (sndR u) (actYBT M N 0) = 0
    simp
  smul_add u t₁ t₂ := by
    change actLBT M N (fstR u) (t₁ + t₂) + actLBT M N (sndR u) (actYBT M N (t₁ + t₂)) =
      (actLBT M N (fstR u) t₁ + actLBT M N (sndR u) (actYBT M N t₁)) +
      (actLBT M N (fstR u) t₂ + actLBT M N (sndR u) (actYBT M N t₂))
    rw [map_add, map_add, map_add]
    abel
  add_smul u v t := by
    change actLBT M N (fstR (u + v)) t + actLBT M N (sndR (u + v)) (actYBT M N t) =
      (actLBT M N (fstR u) t + actLBT M N (sndR u) (actYBT M N t)) +
      (actLBT M N (fstR v) t + actLBT M N (sndR v) (actYBT M N t))
    rw [fstR_add, sndR_add, actLBT_add, actLBT_add]
    abel
  zero_smul t := by
    change actLBT M N 0 t + actLBT M N 0 (actYBT M N t) = 0
    rw [actLBT_zero, actLBT_zero, add_zero]

private abbrev bimodTensorObj (M N : ModuleCat.{0} Dual2C) : ModuleCat.{0} Dual2C :=
  ModuleCat.of Dual2C (BimodTensor M N)

private lemma bimodTensor_iL_smul (M N : ModuleCat.{0} Dual2C) (r : DualC)
    (m : RightR M) (n : LeftR N) :
    (iLHom r • (m ⊗ₜ[DualC] n) : bimodTensorObj M N) =
      RightR.mk (iLHom r • m.val) ⊗ₜ[DualC] n := by
  change actLBT M N r (m ⊗ₜ[DualC] n) + actLBT M N 0 (actYBT M N (m ⊗ₜ[DualC] n)) = _
  rw [actLBT_zero, add_zero]
  rfl

private lemma bimodTensor_iR_smul (M N : ModuleCat.{0} Dual2C) (r : DualC)
    (m : RightR M) (n : LeftR N) :
    (iRHom r • (m ⊗ₜ[DualC] n) : bimodTensorObj M N) =
      m ⊗ₜ[DualC] LeftR.mk (iRHom r • n.val) := by
  change actLBT M N (inlC r.re) (m ⊗ₜ[DualC] n) +
      actLBT M N (inlC r.im) (actYBT M N (m ⊗ₜ[DualC] n)) = _
  have ha : actLBT M N (inlC r.re) (m ⊗ₜ[DualC] n) =
      m ⊗ₜ[DualC] LeftR.mk (iLHom (inlC r.re) • n.val) := by
    change RightR.mk (iLHom (inlC r.re) • m.val) ⊗ₜ[DualC] n = _
    rw [iL_inlC_eq_iR_inlC]
    change (inlC r.re • m) ⊗ₜ[DualC] n = _
    rw [TensorProduct.smul_tmul]
    rfl
  have hb : actLBT M N (inlC r.im) (actYBT M N (m ⊗ₜ[DualC] n)) =
      m ⊗ₜ[DualC] LeftR.mk ((iLHom (inlC r.im) * yA) • n.val) := by
    change RightR.mk (iLHom (inlC r.im) • m.val) ⊗ₜ[DualC] LeftR.mk (yA • n.val) = _
    conv_lhs => rw [iL_inlC_eq_iR_inlC]
    change (inlC r.im • m) ⊗ₜ[DualC] LeftR.mk (yA • n.val) = _
    rw [TensorProduct.smul_tmul]
    congr 1
    exact congrArg LeftR.mk (by change iLHom (inlC r.im) • (yA • n.val) = _; rw [mul_smul])
  rw [ha, hb, ← TensorProduct.tmul_add]
  congr 1
  exact congrArg LeftR.mk (by rw [iR_eq_decomp r, add_smul])

private lemma bimodTensor_map_linear {M₁ M₂ N₁ N₂ : ModuleCat.{0} Dual2C}
    (f : M₁ ⟶ M₂) (g : N₁ ⟶ N₂) :
    let fR : RightR M₁ →ₗ[DualC] RightR M₂ :=
      { toFun := fun m => ⟨f.hom m.val⟩
        map_add' := fun a b => congrArg RightR.mk (map_add f.hom a.val b.val)
        map_smul' := fun r m => congrArg RightR.mk (f.hom.map_smul (iRHom r) m.val) }
    let gL : LeftR N₁ →ₗ[DualC] LeftR N₂ :=
      { toFun := fun n => ⟨g.hom n.val⟩
        map_add' := fun a b => congrArg LeftR.mk (map_add g.hom a.val b.val)
        map_smul' := fun r n => congrArg LeftR.mk (g.hom.map_smul (iLHom r) n.val) }
    ∀ (u : Dual2C) (t : BimodTensor M₁ N₁),
      TensorProduct.map fR gL ((u • t : bimodTensorObj M₁ N₁)) =
        (u • TensorProduct.map fR gL t : bimodTensorObj M₂ N₂) := by
  intro fR gL u t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m n =>
    change TensorProduct.map fR gL
      (RightR.mk (iLHom (fstR u) • m.val) ⊗ₜ[DualC] n +
        RightR.mk (iLHom (sndR u) • m.val) ⊗ₜ[DualC] LeftR.mk (yA • n.val)) =
      RightR.mk (iLHom (fstR u) • f.hom m.val) ⊗ₜ[DualC] LeftR.mk (g.hom n.val) +
        RightR.mk (iLHom (sndR u) • f.hom m.val) ⊗ₜ[DualC] LeftR.mk (yA • g.hom n.val)
    rw [map_add, TensorProduct.map_tmul, TensorProduct.map_tmul]
    congr 1
    · congr 1
      exact congrArg RightR.mk (f.hom.map_smul (iLHom (fstR u)) m.val)
    · congr 1
      · exact congrArg RightR.mk (f.hom.map_smul (iLHom (sndR u)) m.val)
      · exact congrArg LeftR.mk (g.hom.map_smul yA n.val)
  | add x y hx hy =>
    rw [smul_add, map_add, hx, hy, map_add, smul_add]

private def bimodTensorHom {M₁ M₂ N₁ N₂ : ModuleCat.{0} Dual2C}
    (f : M₁ ⟶ M₂) (g : N₁ ⟶ N₂) : bimodTensorObj M₁ N₁ ⟶ bimodTensorObj M₂ N₂ :=
  let fR : RightR M₁ →ₗ[DualC] RightR M₂ :=
    { toFun := fun m => ⟨f.hom m.val⟩
      map_add' := fun a b => congrArg RightR.mk (map_add f.hom a.val b.val)
      map_smul' := fun r m => congrArg RightR.mk (f.hom.map_smul (iRHom r) m.val) }
  let gL : LeftR N₁ →ₗ[DualC] LeftR N₂ :=
    { toFun := fun n => ⟨g.hom n.val⟩
      map_add' := fun a b => congrArg LeftR.mk (map_add g.hom a.val b.val)
      map_smul' := fun r n => congrArg LeftR.mk (g.hom.map_smul (iLHom r) n.val) }
  ModuleCat.ofHom
    { toFun := TensorProduct.map fR gL
      map_add' := map_add _
      map_smul' := fun u t => bimodTensor_map_linear f g u t }

private lemma bimodTensorHom_tmul {M₁ M₂ N₁ N₂ : ModuleCat.{0} Dual2C}
    (f : M₁ ⟶ M₂) (g : N₁ ⟶ N₂) (m : M₁) (n : N₁) :
    (bimodTensorHom f g).hom (RightR.mk m ⊗ₜ[DualC] LeftR.mk n) =
      RightR.mk (f.hom m) ⊗ₜ[DualC] LeftR.mk (g.hom n) := rfl

private lemma bimodTensor_hom_ext {M N P : ModuleCat.{0} Dual2C}
    {f g : bimodTensorObj M N ⟶ P}
    (h : ∀ (m : M) (n : N),
      f.hom (RightR.mk m ⊗ₜ[DualC] LeftR.mk n) = g.hom (RightR.mk m ⊗ₜ[DualC] LeftR.mk n)) :
    f = g := by
  ext t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m n => exact h m.val n.val
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Regular (R, R)-bimodule R, serving as the tensor unit. -/
private structure RegRType where
  val : DualC

private instance : AddCommGroup RegRType where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul n a := ⟨n • a.val⟩
  add_assoc a b c := congrArg RegRType.mk (add_assoc _ _ _)
  zero_add a := congrArg RegRType.mk (zero_add _)
  add_zero a := congrArg RegRType.mk (add_zero _)
  nsmul_zero a := congrArg RegRType.mk (AddMonoid.nsmul_zero a.val)
  nsmul_succ n a := congrArg RegRType.mk (AddMonoid.nsmul_succ n a.val)
  zsmul_zero' a := congrArg RegRType.mk (SubNegMonoid.zsmul_zero' a.val)
  zsmul_succ' n a := congrArg RegRType.mk (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := congrArg RegRType.mk (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := congrArg RegRType.mk (neg_add_cancel _)
  add_comm a b := congrArg RegRType.mk (add_comm _ _)
  sub_eq_add_neg a b := congrArg RegRType.mk (SubNegMonoid.sub_eq_add_neg a.val b.val)
@[simp] private lemma RegRType.val_zero : (0 : RegRType).val = 0 := rfl
@[simp] private lemma RegRType.val_add (a b : RegRType) : (a + b).val = a.val + b.val := rfl

private instance regRModule : Module Dual2C RegRType where
  smul u r := ⟨fstR u * r.val + sndR u * (epsR * r.val)⟩
  one_smul r := by
    cases r
    exact congrArg RegRType.mk (by change 1 * _ + 0 * (epsR * _) = _; ring)
  mul_smul u v r := congrArg RegRType.mk (by
    change fstR (u * v) * r.val + sndR (u * v) * (epsR * r.val) =
      fstR u * (fstR v * r.val + sndR v * (epsR * r.val)) +
      sndR u * (epsR * (fstR v * r.val + sndR v * (epsR * r.val)))
    rw [fstR_mul, sndR_mul]
    calc (fstR u * fstR v) * r.val + (fstR u * sndR v + sndR u * fstR v) * (epsR * r.val)
        = fstR u * (fstR v * r.val + sndR v * (epsR * r.val)) +
          sndR u * (epsR * (fstR v * r.val)) + sndR u * sndR v * (epsR * epsR) * r.val := by
            rw [epsR_mul_epsR]; ring
      _ = fstR u * (fstR v * r.val + sndR v * (epsR * r.val)) +
          sndR u * (epsR * (fstR v * r.val + sndR v * (epsR * r.val))) := by ring)
  smul_zero u := congrArg RegRType.mk (by change fstR u * 0 + sndR u * (epsR * 0) = 0; ring)
  smul_add u r s := congrArg RegRType.mk (by
    change fstR u * (r.val + s.val) + sndR u * (epsR * (r.val + s.val)) =
      (fstR u * r.val + sndR u * (epsR * r.val)) + (fstR u * s.val + sndR u * (epsR * s.val))
    ring)
  add_smul u v r := congrArg RegRType.mk (by
    change fstR (u + v) * r.val + sndR (u + v) * (epsR * r.val) =
      (fstR u * r.val + sndR u * (epsR * r.val)) + (fstR v * r.val + sndR v * (epsR * r.val))
    rw [fstR_add, sndR_add]; ring)
  zero_smul r := congrArg RegRType.mk (by change 0 * r.val + 0 * (epsR * r.val) = 0; ring)

private abbrev regRObj : ModuleCat.{0} Dual2C :=
  ModuleCat.of Dual2C RegRType

private lemma regR_iL_smul (r : DualC) (u : RegRType) :
    (iLHom r • u : regRObj) = ⟨r * u.val⟩ :=
  congrArg RegRType.mk (by change r * u.val + 0 * (epsR * u.val) = r * u.val; ring)

private lemma regR_iR_smul (r : DualC) (u : RegRType) :
    (iRHom r • u : regRObj) = ⟨r * u.val⟩ :=
  congrArg RegRType.mk (by
    change inlC r.re * u.val + inlC r.im * (epsR * u.val) = r * u.val
    exact DualC.ext' (by simp [dualCMul, dual2CMul, inlC, epsR]; all_goals ring) (by simp [dualCMul, dual2CMul, inlC, epsR]; all_goals ring))

private lemma regR_yA_smul (u : RegRType) :
    (yA • u : regRObj) = ⟨epsR * u.val⟩ :=
  congrArg RegRType.mk (by change 0 * u.val + 1 * (epsR * u.val) = epsR * u.val; ring)

/-- Left unitor: regRObj ⊗ M ≅ M. -/
private def bimodLeftUnitor (M : ModuleCat.{0} Dual2C) : bimodTensorObj regRObj M ≅ M := by
  let bil : RightR regRObj →ₗ[DualC] LeftR M →ₗ[DualC] LeftR M :=
    { toFun := fun r =>
        { toFun := fun m => ⟨iLHom r.val.val • m.val⟩
          map_add' := fun a b => congrArg LeftR.mk (smul_add _ _ _)
          map_smul' := fun s m => congrArg LeftR.mk (by
            change iLHom r.val.val • (iLHom s • m.val) = iLHom s • (iLHom r.val.val • m.val)
            rw [← mul_smul, ← mul_smul, mul_comm]) }
      map_add' := fun r₁ r₂ => by
        ext m; exact congrArg LeftR.mk (by
          change iLHom (r₁.val.val + r₂.val.val) • m.val =
            iLHom r₁.val.val • m.val + iLHom r₂.val.val • m.val
          rw [map_add, add_smul])
      map_smul' := fun s r => by
        ext m
        apply congrArg LeftR.mk
        have h : (s • r : RightR regRObj).val.val = s * r.val.val := by
          change (iRHom s • r.val : regRObj).val = s * r.val.val
          rw [regR_iR_smul]
        change iLHom ((s • r : RightR regRObj).val.val) • m.val =
          iLHom s • (iLHom r.val.val • m.val)
        rw [h, map_mul, mul_smul] }
  let raw : BimodTensor regRObj M →ₗ[DualC] LeftR M := TensorProduct.lift bil
  let toLin : bimodTensorObj regRObj M →ₗ[Dual2C] M :=
    { toFun := fun t => (raw t).val
      map_add' := fun x y => congrArg LeftR.val (map_add raw x y)
      map_smul' := fun u t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul r m =>
          have h1 : (u • (r ⊗ₜ[DualC] m) : bimodTensorObj regRObj M) =
              RightR.mk ⟨fstR u * r.val.val⟩ ⊗ₜ[DualC] m +
              RightR.mk ⟨sndR u * r.val.val⟩ ⊗ₜ[DualC] LeftR.mk (yA • m.val) := by
            change actLBT regRObj M (fstR u) (r ⊗ₜ[DualC] m) +
              actLBT regRObj M (sndR u) (actYBT regRObj M (r ⊗ₜ[DualC] m)) = _
            congr 1
            · change RightR.mk (iLHom (fstR u) • r.val) ⊗ₜ[DualC] m = _
              rw [regR_iL_smul]
            · change RightR.mk (iLHom (sndR u) • r.val) ⊗ₜ[DualC] LeftR.mk (yA • m.val) = _
              rw [regR_iL_smul]
          change (raw (u • (r ⊗ₜ[DualC] m) : bimodTensorObj regRObj M)).val =
            u • (raw (r ⊗ₜ[DualC] m)).val
          rw [h1, map_add]
          change iLHom (fstR u * r.val.val) • m.val + iLHom (sndR u * r.val.val) • (yA • m.val) =
            u • (iLHom r.val.val • m.val)
          conv_rhs => rw [Dual2C_decomp u]
          rw [add_smul, map_mul, map_mul, ← mul_smul, ← mul_smul, ← mul_smul]
          congr 1
          congr 1
          ring
        | add x y hx hy =>
          change (raw (u • (x + y) : bimodTensorObj regRObj M)).val = u • (raw (x + y)).val
          rw [smul_add, map_add, map_add, LeftR.val_add, LeftR.val_add, smul_add]
          exact congrArg₂ (· + ·) hx hy }
  let invLin : M →ₗ[Dual2C] bimodTensorObj regRObj M :=
    { toFun := fun m => RightR.mk ⟨1⟩ ⊗ₜ[DualC] LeftR.mk m
      map_add' := fun m₁ m₂ => by rw [← TensorProduct.tmul_add]; rfl
      map_smul' := fun u m => by
        change RightR.mk ⟨1⟩ ⊗ₜ[DualC] LeftR.mk (u • m) =
          actLBT regRObj M (fstR u) (RightR.mk ⟨1⟩ ⊗ₜ[DualC] LeftR.mk m) +
          actLBT regRObj M (sndR u) (actYBT regRObj M (RightR.mk ⟨1⟩ ⊗ₜ[DualC] LeftR.mk m))
        have ha1 : actLBT regRObj M (fstR u) (RightR.mk ⟨1⟩ ⊗ₜ[DualC] LeftR.mk m) =
            RightR.mk ⟨1⟩ ⊗ₜ[DualC] LeftR.mk (iLHom (fstR u) • m) := by
          change RightR.mk (iLHom (fstR u) • (⟨1⟩ : RegRType)) ⊗ₜ[DualC] LeftR.mk m = _
          rw [regR_iL_smul, mul_one]
          have hsm : RightR.mk (⟨fstR u⟩ : RegRType) = fstR u • RightR.mk ⟨1⟩ := by
            apply congrArg RightR.mk
            change (⟨fstR u⟩ : RegRType) = iRHom (fstR u) • (⟨1⟩ : RegRType)
            rw [regR_iR_smul, mul_one]
          rw [hsm, TensorProduct.smul_tmul]
          rfl
        have ha2 : actLBT regRObj M (sndR u) (actYBT regRObj M (RightR.mk ⟨1⟩ ⊗ₜ[DualC] LeftR.mk m)) =
            RightR.mk ⟨1⟩ ⊗ₜ[DualC] LeftR.mk ((iLHom (sndR u) * yA) • m) := by
          change RightR.mk (iLHom (sndR u) • (⟨1⟩ : RegRType)) ⊗ₜ[DualC] LeftR.mk (yA • m) = _
          rw [regR_iL_smul, mul_one]
          have hsm : RightR.mk (⟨sndR u⟩ : RegRType) = sndR u • RightR.mk ⟨1⟩ := by
            apply congrArg RightR.mk
            change (⟨sndR u⟩ : RegRType) = iRHom (sndR u) • (⟨1⟩ : RegRType)
            rw [regR_iR_smul, mul_one]
          rw [hsm, TensorProduct.smul_tmul]
          congr 1
          exact congrArg LeftR.mk (by rw [mul_smul])
        rw [ha1, ha2, ← TensorProduct.tmul_add]
        congr 1
        exact congrArg LeftR.mk (by conv_lhs => rw [Dual2C_decomp u]; rw [add_smul]) }
  refine {
    hom := ModuleCat.ofHom toLin
    inv := ModuleCat.ofHom invLin
    hom_inv_id := by
      ext t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul r m =>
        change RightR.mk ⟨1⟩ ⊗ₜ[DualC] LeftR.mk (iLHom r.val.val • m.val) = r ⊗ₜ[DualC] m
        change RightR.mk ⟨1⟩ ⊗ₜ[DualC] (r.val.val • m) = r ⊗ₜ[DualC] m
        rw [← TensorProduct.smul_tmul]
        congr 1
        apply congrArg RightR.mk
        change (iRHom r.val.val • (⟨1⟩ : RegRType) : regRObj) = r.val
        rw [regR_iR_smul, mul_one]
      | add x y hx hy =>
        change invLin (toLin (x + y)) = x + y
        rw [map_add, map_add]
        exact congrArg₂ (· + ·) hx hy
    inv_hom_id := by
      ext m
      change iLHom 1 • m = m
      rw [map_one, one_smul]
  }

/-- Right unitor: M ⊗ regRObj ≅ M. -/
private def bimodRightUnitor (M : ModuleCat.{0} Dual2C) : bimodTensorObj M regRObj ≅ M := by
  let bil : RightR M →ₗ[DualC] LeftR regRObj →ₗ[DualC] RightR M :=
    { toFun := fun m =>
        { toFun := fun r => ⟨iRHom r.val.val • m.val⟩
          map_add' := fun a b => congrArg RightR.mk (by
            change iRHom (a.val.val + b.val.val) • m.val =
              iRHom a.val.val • m.val + iRHom b.val.val • m.val
            rw [map_add, add_smul])
          map_smul' := fun s r => congrArg RightR.mk (by
            have h : (s • r : LeftR regRObj).val.val = s * r.val.val := by
              change (iLHom s • r.val : regRObj).val = s * r.val.val
              rw [regR_iL_smul]
            change iRHom ((s • r : LeftR regRObj).val.val) • m.val =
              iRHom s • (iRHom r.val.val • m.val)
            rw [h, map_mul, mul_smul]) }
      map_add' := fun m₁ m₂ => by ext r; exact congrArg RightR.mk (smul_add _ _ _)
      map_smul' := fun s m => by
        ext r
        apply congrArg RightR.mk
        change iRHom r.val.val • (iRHom s • m.val) = iRHom s • (iRHom r.val.val • m.val)
        rw [← mul_smul, ← mul_smul, mul_comm] }
  let raw : BimodTensor M regRObj →ₗ[DualC] RightR M := TensorProduct.lift bil
  let toLin : bimodTensorObj M regRObj →ₗ[Dual2C] M :=
    { toFun := fun t => (raw t).val
      map_add' := fun x y => congrArg RightR.val (map_add raw x y)
      map_smul' := fun u t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul m r =>
          have h1 : (u • (m ⊗ₜ[DualC] r) : bimodTensorObj M regRObj) =
              RightR.mk (iLHom (fstR u) • m.val) ⊗ₜ[DualC] r +
              RightR.mk (iLHom (sndR u) • m.val) ⊗ₜ[DualC] LeftR.mk ⟨epsR * r.val.val⟩ := by
            change actLBT M regRObj (fstR u) (m ⊗ₜ[DualC] r) +
              actLBT M regRObj (sndR u) (actYBT M regRObj (m ⊗ₜ[DualC] r)) = _
            congr 1
            change RightR.mk (iLHom (sndR u) • m.val) ⊗ₜ[DualC] LeftR.mk (yA • r.val) = _
            rw [regR_yA_smul]
          change (raw (u • (m ⊗ₜ[DualC] r) : bimodTensorObj M regRObj)).val =
            u • (raw (m ⊗ₜ[DualC] r)).val
          rw [h1, map_add]
          change iRHom r.val.val • (iLHom (fstR u) • m.val) +
            iRHom (epsR * r.val.val) • (iLHom (sndR u) • m.val) = u • (iRHom r.val.val • m.val)
          conv_rhs => rw [Dual2C_decomp u]
          rw [add_smul, map_mul, iRHom_epsR]
          rw [← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul]
          congr 1 <;> [congr 1; congr 1] <;> ring
        | add x y hx hy =>
          change (raw (u • (x + y) : bimodTensorObj M regRObj)).val = u • (raw (x + y)).val
          rw [smul_add, map_add, map_add, RightR.val_add, RightR.val_add, smul_add]
          exact congrArg₂ (· + ·) hx hy }
  let invLin : M →ₗ[Dual2C] bimodTensorObj M regRObj :=
    { toFun := fun m => RightR.mk m ⊗ₜ[DualC] LeftR.mk ⟨1⟩
      map_add' := fun m₁ m₂ => by rw [← TensorProduct.add_tmul]; rfl
      map_smul' := fun u m => by
        change RightR.mk (u • m) ⊗ₜ[DualC] LeftR.mk (⟨1⟩ : RegRType) =
          actLBT M regRObj (fstR u) (RightR.mk m ⊗ₜ[DualC] LeftR.mk (⟨1⟩ : RegRType)) +
          actLBT M regRObj (sndR u) (actYBT M regRObj (RightR.mk m ⊗ₜ[DualC] LeftR.mk (⟨1⟩ : RegRType)))
        have ha2 : actLBT M regRObj (sndR u) (actYBT M regRObj (RightR.mk m ⊗ₜ[DualC] LeftR.mk (⟨1⟩ : RegRType))) =
            RightR.mk ((iLHom (sndR u) * yA) • m) ⊗ₜ[DualC] LeftR.mk (⟨1⟩ : RegRType) := by
          change RightR.mk (iLHom (sndR u) • m) ⊗ₜ[DualC] LeftR.mk (yA • (⟨1⟩ : RegRType)) = _
          rw [regR_yA_smul, mul_one]
          have hsm : LeftR.mk (⟨epsR⟩ : RegRType) = epsR • LeftR.mk (⟨1⟩ : RegRType) := by
            apply congrArg LeftR.mk
            change (⟨epsR⟩ : RegRType) = iLHom epsR • (⟨1⟩ : RegRType)
            rw [regR_iL_smul, mul_one]
          rw [hsm, ← TensorProduct.smul_tmul]
          congr 1
          apply congrArg RightR.mk
          change iRHom epsR • (iLHom (sndR u) • m) = (iLHom (sndR u) * yA) • m
          rw [iRHom_epsR, ← mul_smul, mul_comm]
        rw [ha2]
        change RightR.mk (u • m) ⊗ₜ[DualC] LeftR.mk (⟨1⟩ : RegRType) =
          RightR.mk (iLHom (fstR u) • m) ⊗ₜ[DualC] LeftR.mk (⟨1⟩ : RegRType) +
          RightR.mk ((iLHom (sndR u) * yA) • m) ⊗ₜ[DualC] LeftR.mk (⟨1⟩ : RegRType)
        rw [← TensorProduct.add_tmul]
        congr 1
        exact congrArg RightR.mk (by conv_lhs => rw [Dual2C_decomp u]; rw [add_smul]) }
  refine {
    hom := ModuleCat.ofHom toLin
    inv := ModuleCat.ofHom invLin
    hom_inv_id := by
      ext t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul m r =>
        change RightR.mk (iRHom r.val.val • m.val) ⊗ₜ[DualC] LeftR.mk ⟨1⟩ = m ⊗ₜ[DualC] r
        change (r.val.val • m) ⊗ₜ[DualC] LeftR.mk ⟨1⟩ = m ⊗ₜ[DualC] r
        rw [TensorProduct.smul_tmul]
        congr 1
        apply congrArg LeftR.mk
        change (iLHom r.val.val • (⟨1⟩ : RegRType) : regRObj) = r.val
        rw [regR_iL_smul, mul_one]
      | add x y hx hy =>
        change invLin (toLin (x + y)) = x + y
        rw [map_add, map_add]
        exact congrArg₂ (· + ·) hx hy
    inv_hom_id := by
      ext m
      change iRHom 1 • m = m
      rw [map_one, one_smul]
  }

/-- Middle R-module wrapper on L ⊗ (M ⊗ N), scaling the inner tensor M ⊗_R N. -/
private structure MidR (L M N : ModuleCat.{0} Dual2C) where
  val : BimodTensor L (bimodTensorObj M N)

private instance (L M N : ModuleCat.{0} Dual2C) : AddCommGroup (MidR L M N) where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul n a := ⟨n • a.val⟩
  add_assoc a b c := congrArg MidR.mk (add_assoc _ _ _)
  zero_add a := congrArg MidR.mk (zero_add _)
  add_zero a := congrArg MidR.mk (add_zero _)
  nsmul_zero a := congrArg MidR.mk (AddMonoid.nsmul_zero a.val)
  nsmul_succ n a := congrArg MidR.mk (AddMonoid.nsmul_succ n a.val)
  zsmul_zero' a := congrArg MidR.mk (SubNegMonoid.zsmul_zero' a.val)
  zsmul_succ' n a := congrArg MidR.mk (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := congrArg MidR.mk (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := congrArg MidR.mk (neg_add_cancel _)
  add_comm a b := congrArg MidR.mk (add_comm _ _)
  sub_eq_add_neg a b := congrArg MidR.mk (SubNegMonoid.sub_eq_add_neg a.val b.val)
@[simp] private lemma MidR.val_zero {L M N : ModuleCat.{0} Dual2C} : (0 : MidR L M N).val = 0 := rfl
@[simp] private lemma MidR.val_add {L M N : ModuleCat.{0} Dual2C} (a b : MidR L M N) : (a + b).val = a.val + b.val := rfl

private def midSmulMN (M N : ModuleCat.{0} Dual2C) (s : DualC) :
    LeftR (bimodTensorObj M N) →ₗ[DualC] LeftR (bimodTensorObj M N) where
  toFun x := ⟨s • x.val⟩
  map_add' a b := congrArg LeftR.mk (smul_add s a.val b.val)
  map_smul' r x := congrArg LeftR.mk (by
    change s • (iLHom r • x.val : bimodTensorObj M N) =
      (iLHom r • (s • x.val) : bimodTensorObj M N)
    change s • (actLBT M N r x.val + actLBT M N 0 (actYBT M N x.val)) =
      actLBT M N r (s • x.val) + actLBT M N 0 (actYBT M N (s • x.val))
    rw [actLBT_zero, actLBT_zero, add_zero, add_zero, map_smul])

private instance (L M N : ModuleCat.{0} Dual2C) : Module DualC (MidR L M N) where
  smul s x := ⟨TensorProduct.map LinearMap.id (midSmulMN M N s) x.val⟩
  one_smul x := by
    cases x with | mk xv =>
    apply congrArg MidR.mk
    change TensorProduct.map LinearMap.id (midSmulMN M N 1) xv = xv
    induction xv using TensorProduct.induction_on with
    | zero => simp
    | tmul l u =>
      rw [TensorProduct.map_tmul]
      congr 1
      exact congrArg LeftR.mk (one_smul DualC u.val)
    | add a b ha hb => rw [map_add, ha, hb]
  mul_smul r s x := congrArg MidR.mk (by
    change TensorProduct.map LinearMap.id (midSmulMN M N (r * s)) x.val =
      TensorProduct.map LinearMap.id (midSmulMN M N r)
        (TensorProduct.map LinearMap.id (midSmulMN M N s) x.val)
    induction x.val using TensorProduct.induction_on with
    | zero => simp
    | tmul l u =>
      simp only [TensorProduct.map_tmul]
      congr 1
      exact congrArg LeftR.mk (mul_smul r s u.val)
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb])
  smul_zero s := congrArg MidR.mk (map_zero _)
  smul_add s a b := congrArg MidR.mk (map_add _ _ _)
  add_smul r s x := congrArg MidR.mk (by
    change TensorProduct.map LinearMap.id (midSmulMN M N (r + s)) x.val =
      TensorProduct.map LinearMap.id (midSmulMN M N r) x.val +
      TensorProduct.map LinearMap.id (midSmulMN M N s) x.val
    induction x.val using TensorProduct.induction_on with
    | zero => simp
    | tmul l u =>
      simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq]
      rw [← TensorProduct.tmul_add]
      congr 1
      exact congrArg LeftR.mk (add_smul r s u.val)
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]; abel)
  zero_smul x := congrArg MidR.mk (by
    change TensorProduct.map LinearMap.id (midSmulMN M N 0) x.val = 0
    induction x.val using TensorProduct.induction_on with
    | zero => simp
    | tmul l u =>
      rw [TensorProduct.map_tmul]
      change l ⊗ₜ[DualC] LeftR.mk ((0 : DualC) • u.val) = 0
      rw [zero_smul]
      exact TensorProduct.tmul_zero _ _
    | add a b ha hb => rw [map_add, ha, hb, add_zero])

/-- Middle R-module wrapper on (L ⊗ M) ⊗ N, scaling the inner tensor L ⊗_R M. -/
private structure MidL (L M N : ModuleCat.{0} Dual2C) where
  val : BimodTensor (bimodTensorObj L M) N

private instance (L M N : ModuleCat.{0} Dual2C) : AddCommGroup (MidL L M N) where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul n a := ⟨n • a.val⟩
  add_assoc a b c := congrArg MidL.mk (add_assoc _ _ _)
  zero_add a := congrArg MidL.mk (zero_add _)
  add_zero a := congrArg MidL.mk (add_zero _)
  nsmul_zero a := congrArg MidL.mk (AddMonoid.nsmul_zero a.val)
  nsmul_succ n a := congrArg MidL.mk (AddMonoid.nsmul_succ n a.val)
  zsmul_zero' a := congrArg MidL.mk (SubNegMonoid.zsmul_zero' a.val)
  zsmul_succ' n a := congrArg MidL.mk (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := congrArg MidL.mk (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := congrArg MidL.mk (neg_add_cancel _)
  add_comm a b := congrArg MidL.mk (add_comm _ _)
  sub_eq_add_neg a b := congrArg MidL.mk (SubNegMonoid.sub_eq_add_neg a.val b.val)
@[simp] private lemma MidL.val_zero {L M N : ModuleCat.{0} Dual2C} : (0 : MidL L M N).val = 0 := rfl
@[simp] private lemma MidL.val_add {L M N : ModuleCat.{0} Dual2C} (a b : MidL L M N) : (a + b).val = a.val + b.val := rfl

private def midSmulLM (L M : ModuleCat.{0} Dual2C) (s : DualC) :
    RightR (bimodTensorObj L M) →ₗ[DualC] RightR (bimodTensorObj L M) where
  toFun x := ⟨s • x.val⟩
  map_add' a b := congrArg RightR.mk (smul_add s a.val b.val)
  map_smul' r x := congrArg RightR.mk (by
    change s • (iRHom r • x.val : bimodTensorObj L M) =
      (iRHom r • (s • x.val) : bimodTensorObj L M)
    change s • (actLBT L M (inlC r.re) x.val +
        actLBT L M (inlC r.im) (actYBT L M x.val)) =
      actLBT L M (inlC r.re) (s • x.val) +
        actLBT L M (inlC r.im) (actYBT L M (s • x.val))
    rw [smul_add, map_smul, map_smul, map_smul])

private instance (L M N : ModuleCat.{0} Dual2C) : Module DualC (MidL L M N) where
  smul s x := ⟨TensorProduct.map (midSmulLM L M s) LinearMap.id x.val⟩
  one_smul x := by
    cases x with | mk xv =>
    apply congrArg MidL.mk
    change TensorProduct.map (midSmulLM L M 1) LinearMap.id xv = xv
    induction xv using TensorProduct.induction_on with
    | zero => simp
    | tmul u n =>
      rw [TensorProduct.map_tmul]
      congr 1
      exact congrArg RightR.mk (one_smul DualC u.val)
    | add a b ha hb => rw [map_add, ha, hb]
  mul_smul r s x := congrArg MidL.mk (by
    change TensorProduct.map (midSmulLM L M (r * s)) LinearMap.id x.val =
      TensorProduct.map (midSmulLM L M r) LinearMap.id
        (TensorProduct.map (midSmulLM L M s) LinearMap.id x.val)
    induction x.val using TensorProduct.induction_on with
    | zero => simp
    | tmul u n =>
      simp only [TensorProduct.map_tmul]
      congr 1
      exact congrArg RightR.mk (mul_smul r s u.val)
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb])
  smul_zero s := congrArg MidL.mk (map_zero _)
  smul_add s a b := congrArg MidL.mk (map_add _ _ _)
  add_smul r s x := congrArg MidL.mk (by
    change TensorProduct.map (midSmulLM L M (r + s)) LinearMap.id x.val =
      TensorProduct.map (midSmulLM L M r) LinearMap.id x.val +
      TensorProduct.map (midSmulLM L M s) LinearMap.id x.val
    induction x.val using TensorProduct.induction_on with
    | zero => simp
    | tmul u n =>
      simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq]
      rw [← TensorProduct.add_tmul]
      congr 1
      exact congrArg RightR.mk (add_smul r s u.val)
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]; abel)
  zero_smul x := congrArg MidL.mk (by
    change TensorProduct.map (midSmulLM L M 0) LinearMap.id x.val = 0
    induction x.val using TensorProduct.induction_on with
    | zero => simp
    | tmul u n =>
      rw [TensorProduct.map_tmul]
      change RightR.mk ((0 : DualC) • u.val) ⊗ₜ[DualC] n = 0
      rw [zero_smul]
      exact TensorProduct.zero_tmul _ _
    | add a b ha hb => rw [map_add, ha, hb, add_zero])

/-- Associator forward map: (L ⊗ M) ⊗ N ⟶ L ⊗ (M ⊗ N). -/
private def bimodAssocHom (L M N : ModuleCat.{0} Dual2C) :
    bimodTensorObj (bimodTensorObj L M) N ⟶ bimodTensorObj L (bimodTensorObj M N) := by
  let inner (n : LeftR N) : RightR L →ₗ[DualC] LeftR M →ₗ[DualC]
      BimodTensor L (bimodTensorObj M N) :=
    { toFun := fun l =>
        { toFun := fun m => l ⊗ₜ[DualC] LeftR.mk (RightR.mk m.val ⊗ₜ[DualC] n)
          map_add' := fun m₁ m₂ => by
            rw [← TensorProduct.tmul_add]; congr 1
            exact congrArg LeftR.mk (TensorProduct.add_tmul (RightR.mk m₁.val) (RightR.mk m₂.val) n)
          map_smul' := fun s m => by
            change l ⊗ₜ[DualC] LeftR.mk (RightR.mk (iLHom s • m.val) ⊗ₜ[DualC] n) =
              s • (l ⊗ₜ[DualC] LeftR.mk (RightR.mk m.val ⊗ₜ[DualC] n))
            rw [← TensorProduct.tmul_smul]
            congr 1
            apply congrArg LeftR.mk
            exact (bimodTensor_iL_smul M N s (RightR.mk m.val) n).symm }
      map_add' := fun l₁ l₂ => by ext m; exact TensorProduct.add_tmul _ _ _
      map_smul' := fun s l => by ext m; exact (TensorProduct.smul_tmul' _ _ _).symm }
  let outer : RightR (bimodTensorObj L M) →ₗ[DualC] LeftR N →ₗ[DualC] MidR L M N :=
    { toFun := fun lm =>
        { toFun := fun n => ⟨TensorProduct.lift (inner n) lm.val⟩
          map_add' := fun n₁ n₂ => congrArg MidR.mk (by
            induction lm.val using TensorProduct.induction_on with
            | zero => simp
            | tmul l m =>
              simp only [TensorProduct.lift.tmul]
              change l ⊗ₜ[DualC] LeftR.mk (RightR.mk m.val ⊗ₜ[DualC] (n₁ + n₂)) =
                l ⊗ₜ[DualC] LeftR.mk (RightR.mk m.val ⊗ₜ[DualC] n₁) +
                l ⊗ₜ[DualC] LeftR.mk (RightR.mk m.val ⊗ₜ[DualC] n₂)
              rw [← TensorProduct.tmul_add]; congr 1
              exact congrArg LeftR.mk (TensorProduct.tmul_add _ _ _)
            | add x y hx hy =>
              simp only [map_add] at hx hy ⊢
              rw [hx, hy]; abel)
          map_smul' := fun s n => congrArg MidR.mk (by
            induction lm.val using TensorProduct.induction_on with
            | zero => simp
            | tmul l m =>
              simp only [TensorProduct.lift.tmul]
              change l ⊗ₜ[DualC] LeftR.mk (RightR.mk m.val ⊗ₜ[DualC] (s • n)) =
                TensorProduct.map LinearMap.id (midSmulMN M N s)
                  (l ⊗ₜ[DualC] LeftR.mk (RightR.mk m.val ⊗ₜ[DualC] n))
              rw [TensorProduct.map_tmul]
              congr 1
              exact congrArg LeftR.mk (TensorProduct.tmul_smul _ _ _)
            | add x y hx hy =>
              simp only [map_add] at hx hy ⊢
              rw [hx, hy]) }
      map_add' := fun lm₁ lm₂ => by
        ext n
        exact congrArg MidR.mk (map_add (TensorProduct.lift (inner n)) lm₁.val lm₂.val)
      map_smul' := fun s lm => by
        ext n
        apply congrArg MidR.mk
        change TensorProduct.lift (inner n) (iRHom s • lm.val : bimodTensorObj L M) =
          TensorProduct.map LinearMap.id (midSmulMN M N s) (TensorProduct.lift (inner n) lm.val)
        induction lm.val using TensorProduct.induction_on with
        | zero => simp
        | tmul l m =>
          rw [bimodTensor_iR_smul, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
          change l ⊗ₜ[DualC] LeftR.mk (RightR.mk (iRHom s • m.val) ⊗ₜ[DualC] n) =
            TensorProduct.map LinearMap.id (midSmulMN M N s)
              (l ⊗ₜ[DualC] LeftR.mk (RightR.mk m.val ⊗ₜ[DualC] n))
          rw [TensorProduct.map_tmul]
          exact congrArg (l ⊗ₜ[DualC] ·)
            (congrArg LeftR.mk (TensorProduct.smul_tmul' s (RightR.mk m.val) n).symm)
        | add x y hx hy =>
          rw [smul_add, map_add, map_add, map_add, hx, hy] }
  let rawMap : BimodTensor (bimodTensorObj L M) N →ₗ[DualC] MidR L M N :=
    TensorProduct.lift outer
  refine ModuleCat.ofHom
    { toFun := fun t => (rawMap t).val
      map_add' := fun t₁ t₂ => congrArg MidR.val (map_add rawMap t₁ t₂)
      map_smul' := fun u t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul lm n =>
          cases lm with | mk lmv =>
          induction lmv using TensorProduct.induction_on with
          | zero =>
            change (rawMap (u • (RightR.mk (0 : BimodTensor L M) ⊗ₜ[DualC] n) :
                bimodTensorObj (bimodTensorObj L M) N)).val =
              (u • (rawMap (RightR.mk (0 : BimodTensor L M) ⊗ₜ[DualC] n)).val :
                bimodTensorObj L (bimodTensorObj M N))
            have h0 : (RightR.mk (0 : BimodTensor L M) ⊗ₜ[DualC] n) = 0 :=
              TensorProduct.zero_tmul _ _
            rw [h0, smul_zero, map_zero, MidR.val_zero, smul_zero]
          | tmul l m =>
            have hlhs : (u • (RightR.mk (l ⊗ₜ[DualC] m) ⊗ₜ[DualC] n) :
                bimodTensorObj (bimodTensorObj L M) N) =
                RightR.mk (RightR.mk (iLHom (fstR u) • l.val) ⊗ₜ[DualC] m) ⊗ₜ[DualC] n +
                RightR.mk (RightR.mk (iLHom (sndR u) • l.val) ⊗ₜ[DualC] m) ⊗ₜ[DualC]
                  LeftR.mk (yA • n.val) := by
              change actLBT (bimodTensorObj L M) N (fstR u)
                  (RightR.mk (l ⊗ₜ[DualC] m) ⊗ₜ[DualC] n) +
                actLBT (bimodTensorObj L M) N (sndR u)
                  (actYBT (bimodTensorObj L M) N (RightR.mk (l ⊗ₜ[DualC] m) ⊗ₜ[DualC] n)) = _
              congr 1
              · change RightR.mk (iLHom (fstR u) • (l ⊗ₜ[DualC] m) : bimodTensorObj L M) ⊗ₜ[DualC] n = _
                rw [bimodTensor_iL_smul]
              · change RightR.mk (iLHom (sndR u) • (l ⊗ₜ[DualC] m) : bimodTensorObj L M) ⊗ₜ[DualC]
                    LeftR.mk (yA • n.val) = _
                rw [bimodTensor_iL_smul]
            have hrhs : (u • (l ⊗ₜ[DualC] LeftR.mk (RightR.mk m.val ⊗ₜ[DualC] n)) :
                bimodTensorObj L (bimodTensorObj M N)) =
                RightR.mk (iLHom (fstR u) • l.val) ⊗ₜ[DualC] LeftR.mk (RightR.mk m.val ⊗ₜ[DualC] n) +
                RightR.mk (iLHom (sndR u) • l.val) ⊗ₜ[DualC]
                  LeftR.mk (RightR.mk m.val ⊗ₜ[DualC] LeftR.mk (yA • n.val)) := by
              change actLBT L (bimodTensorObj M N) (fstR u)
                  (l ⊗ₜ[DualC] LeftR.mk (RightR.mk m.val ⊗ₜ[DualC] n)) +
                actLBT L (bimodTensorObj M N) (sndR u)
                  (actYBT L (bimodTensorObj M N)
                    (l ⊗ₜ[DualC] LeftR.mk (RightR.mk m.val ⊗ₜ[DualC] n))) = _
              congr 1
              change RightR.mk (iLHom (sndR u) • l.val) ⊗ₜ[DualC]
                LeftR.mk (yA • (RightR.mk m.val ⊗ₜ[DualC] n) : bimodTensorObj M N) = _
              congr 1
              apply congrArg LeftR.mk
              change actLBT M N 0 (RightR.mk m.val ⊗ₜ[DualC] n) +
                actLBT M N 1 (actYBT M N (RightR.mk m.val ⊗ₜ[DualC] n)) = _
              rw [actLBT_zero, zero_add, actLBT_one]
              rfl
            have hval : (rawMap (RightR.mk (l ⊗ₜ[DualC] m) ⊗ₜ[DualC] n)).val =
                l ⊗ₜ[DualC] LeftR.mk (RightR.mk m.val ⊗ₜ[DualC] n) := rfl
            change (rawMap (u • (RightR.mk (l ⊗ₜ[DualC] m) ⊗ₜ[DualC] n) :
                bimodTensorObj (bimodTensorObj L M) N)).val =
              (u • (rawMap (RightR.mk (l ⊗ₜ[DualC] m) ⊗ₜ[DualC] n)).val :
                bimodTensorObj L (bimodTensorObj M N))
            rw [hlhs, map_add, MidR.val_add, hval, hrhs]
            rfl
          | add x y hx hy =>
            have hsplit : RightR.mk (x + y) ⊗ₜ[DualC] n =
                RightR.mk x ⊗ₜ[DualC] n + RightR.mk y ⊗ₜ[DualC] n :=
              TensorProduct.add_tmul (RightR.mk x) (RightR.mk y) n
            change (rawMap (u • (RightR.mk (x + y) ⊗ₜ[DualC] n) :
                bimodTensorObj (bimodTensorObj L M) N)).val =
              (u • (rawMap (RightR.mk (x + y) ⊗ₜ[DualC] n)).val :
                bimodTensorObj L (bimodTensorObj M N))
            rw [hsplit, smul_add, map_add, map_add, MidR.val_add, MidR.val_add, smul_add]
            exact congrArg₂ (· + ·) hx hy
        | add x y hx hy =>
          change (rawMap (u • (x + y) : bimodTensorObj (bimodTensorObj L M) N)).val =
            (u • (rawMap (x + y)).val : bimodTensorObj L (bimodTensorObj M N))
          rw [smul_add, map_add, map_add, MidR.val_add, MidR.val_add, smul_add]
          exact congrArg₂ (· + ·) hx hy }

private lemma bimodAssocHom_tmul (L M N : ModuleCat.{0} Dual2C) (l : L) (m : M) (n : N) :
    (bimodAssocHom L M N).hom
      (RightR.mk (RightR.mk l ⊗ₜ[DualC] LeftR.mk m) ⊗ₜ[DualC] LeftR.mk n) =
      RightR.mk l ⊗ₜ[DualC] LeftR.mk (RightR.mk m ⊗ₜ[DualC] LeftR.mk n) := rfl

private def bimodAssocInv (L M N : ModuleCat.{0} Dual2C) :
    bimodTensorObj L (bimodTensorObj M N) ⟶ bimodTensorObj (bimodTensorObj L M) N := by
  let inner (l : RightR L) : RightR M →ₗ[DualC] LeftR N →ₗ[DualC]
      BimodTensor (bimodTensorObj L M) N :=
    { toFun := fun m =>
        { toFun := fun n => RightR.mk (l ⊗ₜ[DualC] LeftR.mk m.val) ⊗ₜ[DualC] n
          map_add' := fun n₁ n₂ => TensorProduct.tmul_add _ _ _
          map_smul' := fun s n => TensorProduct.tmul_smul _ _ _ }
      map_add' := fun m₁ m₂ => by
        ext n
        change RightR.mk (l ⊗ₜ[DualC] LeftR.mk (m₁.val + m₂.val)) ⊗ₜ[DualC] n =
          RightR.mk (l ⊗ₜ[DualC] LeftR.mk m₁.val) ⊗ₜ[DualC] n +
          RightR.mk (l ⊗ₜ[DualC] LeftR.mk m₂.val) ⊗ₜ[DualC] n
        rw [← TensorProduct.add_tmul]; congr 1
        change RightR.mk (l ⊗ₜ[DualC] (LeftR.mk m₁.val + LeftR.mk m₂.val)) =
          RightR.mk (l ⊗ₜ[DualC] LeftR.mk m₁.val + l ⊗ₜ[DualC] LeftR.mk m₂.val)
        exact congrArg RightR.mk (TensorProduct.tmul_add l (LeftR.mk m₁.val) (LeftR.mk m₂.val))
      map_smul' := fun s m => by
        ext n
        change RightR.mk (l ⊗ₜ[DualC] LeftR.mk (iRHom s • m.val)) ⊗ₜ[DualC] n =
          s • (RightR.mk (l ⊗ₜ[DualC] LeftR.mk m.val) ⊗ₜ[DualC] n)
        rw [TensorProduct.smul_tmul']
        congr 1
        apply congrArg RightR.mk
        exact (bimodTensor_iR_smul L M s l (LeftR.mk m.val)).symm }
  let outer : RightR L →ₗ[DualC] LeftR (bimodTensorObj M N) →ₗ[DualC] MidL L M N :=
    { toFun := fun l =>
        { toFun := fun mn => ⟨TensorProduct.lift (inner l) mn.val⟩
          map_add' := fun mn₁ mn₂ =>
            congrArg MidL.mk (map_add (TensorProduct.lift (inner l)) mn₁.val mn₂.val)
          map_smul' := fun s mn => congrArg MidL.mk (by
            change TensorProduct.lift (inner l) (iLHom s • mn.val : bimodTensorObj M N) =
              TensorProduct.map (midSmulLM L M s) LinearMap.id
                (TensorProduct.lift (inner l) mn.val)
            induction mn.val using TensorProduct.induction_on with
            | zero => simp
            | tmul m n =>
              rw [bimodTensor_iL_smul, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
              change RightR.mk (l ⊗ₜ[DualC] (s • LeftR.mk m.val)) ⊗ₜ[DualC] n =
                TensorProduct.map (midSmulLM L M s) LinearMap.id
                  (RightR.mk (l ⊗ₜ[DualC] LeftR.mk m.val) ⊗ₜ[DualC] n)
              rw [TensorProduct.map_tmul]
              exact congrArg (· ⊗ₜ[DualC] n)
                (congrArg RightR.mk (TensorProduct.tmul_smul s l (LeftR.mk m.val)))
            | add x y hx hy =>
              rw [smul_add, map_add, map_add, map_add, hx, hy]) }
      map_add' := fun l₁ l₂ => by
        ext mn
        cases mn with | mk mnv =>
        apply congrArg MidL.mk
        change TensorProduct.lift (inner (l₁ + l₂)) mnv =
          TensorProduct.lift (inner l₁) mnv + TensorProduct.lift (inner l₂) mnv
        induction mnv using TensorProduct.induction_on with
        | zero => simp
        | tmul m n =>
          simp only [TensorProduct.lift.tmul]
          change RightR.mk ((l₁ + l₂) ⊗ₜ[DualC] LeftR.mk m.val) ⊗ₜ[DualC] n =
            RightR.mk (l₁ ⊗ₜ[DualC] LeftR.mk m.val) ⊗ₜ[DualC] n +
            RightR.mk (l₂ ⊗ₜ[DualC] LeftR.mk m.val) ⊗ₜ[DualC] n
          rw [← TensorProduct.add_tmul]; congr 1
          change RightR.mk ((l₁ + l₂) ⊗ₜ[DualC] LeftR.mk m.val) =
            RightR.mk (l₁ ⊗ₜ[DualC] LeftR.mk m.val + l₂ ⊗ₜ[DualC] LeftR.mk m.val)
          exact congrArg RightR.mk (TensorProduct.add_tmul l₁ l₂ (LeftR.mk m.val))
        | add x y hx hy =>
          rw [map_add, map_add, map_add, hx, hy]; abel
      map_smul' := fun s l => by
        ext mn
        cases mn with | mk mnv =>
        apply congrArg MidL.mk
        change TensorProduct.lift (inner (s • l)) mnv =
          TensorProduct.map (midSmulLM L M s) LinearMap.id (TensorProduct.lift (inner l) mnv)
        induction mnv using TensorProduct.induction_on with
        | zero => simp
        | tmul m n =>
          simp only [TensorProduct.lift.tmul]
          change RightR.mk ((s • l) ⊗ₜ[DualC] LeftR.mk m.val) ⊗ₜ[DualC] n =
            TensorProduct.map (midSmulLM L M s) LinearMap.id
              (RightR.mk (l ⊗ₜ[DualC] LeftR.mk m.val) ⊗ₜ[DualC] n)
          rw [TensorProduct.map_tmul]
          exact congrArg (· ⊗ₜ[DualC] n)
            (congrArg RightR.mk (TensorProduct.smul_tmul' s l (LeftR.mk m.val)).symm)
        | add x y hx hy =>
          rw [map_add, map_add, map_add, hx, hy] }
  let rawMap : BimodTensor L (bimodTensorObj M N) →ₗ[DualC] MidL L M N :=
    TensorProduct.lift outer
  refine ModuleCat.ofHom
    { toFun := fun t => (rawMap t).val
      map_add' := fun t₁ t₂ => congrArg MidL.val (map_add rawMap t₁ t₂)
      map_smul' := fun u t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul l mn =>
          cases mn with | mk mnv =>
          induction mnv using TensorProduct.induction_on with
          | zero =>
            change (rawMap (u • (l ⊗ₜ[DualC] LeftR.mk (0 : BimodTensor M N)) :
                bimodTensorObj L (bimodTensorObj M N))).val =
              (u • (rawMap (l ⊗ₜ[DualC] LeftR.mk (0 : BimodTensor M N))).val :
                bimodTensorObj (bimodTensorObj L M) N)
            have h0 : (l ⊗ₜ[DualC] LeftR.mk (0 : BimodTensor M N)) = 0 :=
              TensorProduct.tmul_zero _ _
            rw [h0, smul_zero, map_zero, MidL.val_zero, smul_zero]
          | tmul m n =>
            have hlhs : (u • (l ⊗ₜ[DualC] LeftR.mk (m ⊗ₜ[DualC] n)) :
                bimodTensorObj L (bimodTensorObj M N)) =
                RightR.mk (iLHom (fstR u) • l.val) ⊗ₜ[DualC] LeftR.mk (m ⊗ₜ[DualC] n) +
                RightR.mk (iLHom (sndR u) • l.val) ⊗ₜ[DualC]
                  LeftR.mk (m ⊗ₜ[DualC] LeftR.mk (yA • n.val)) := by
              change actLBT L (bimodTensorObj M N) (fstR u)
                  (l ⊗ₜ[DualC] LeftR.mk (m ⊗ₜ[DualC] n)) +
                actLBT L (bimodTensorObj M N) (sndR u)
                  (actYBT L (bimodTensorObj M N) (l ⊗ₜ[DualC] LeftR.mk (m ⊗ₜ[DualC] n))) = _
              congr 1
              change RightR.mk (iLHom (sndR u) • l.val) ⊗ₜ[DualC]
                LeftR.mk (yA • (m ⊗ₜ[DualC] n) : bimodTensorObj M N) = _
              congr 1
              apply congrArg LeftR.mk
              change actLBT M N 0 (m ⊗ₜ[DualC] n) + actLBT M N 1 (actYBT M N (m ⊗ₜ[DualC] n)) = _
              rw [actLBT_zero, zero_add, actLBT_one]
              rfl
            have hrhs : (u • (RightR.mk (l ⊗ₜ[DualC] LeftR.mk m.val) ⊗ₜ[DualC] n) :
                bimodTensorObj (bimodTensorObj L M) N) =
                RightR.mk (RightR.mk (iLHom (fstR u) • l.val) ⊗ₜ[DualC] LeftR.mk m.val) ⊗ₜ[DualC] n +
                RightR.mk (RightR.mk (iLHom (sndR u) • l.val) ⊗ₜ[DualC] LeftR.mk m.val) ⊗ₜ[DualC]
                  LeftR.mk (yA • n.val) := by
              change actLBT (bimodTensorObj L M) N (fstR u)
                  (RightR.mk (l ⊗ₜ[DualC] LeftR.mk m.val) ⊗ₜ[DualC] n) +
                actLBT (bimodTensorObj L M) N (sndR u)
                  (actYBT (bimodTensorObj L M) N
                    (RightR.mk (l ⊗ₜ[DualC] LeftR.mk m.val) ⊗ₜ[DualC] n)) = _
              congr 1
              · change RightR.mk (iLHom (fstR u) • (l ⊗ₜ[DualC] LeftR.mk m.val) :
                    bimodTensorObj L M) ⊗ₜ[DualC] n = _
                rw [bimodTensor_iL_smul]
              · change RightR.mk (iLHom (sndR u) • (l ⊗ₜ[DualC] LeftR.mk m.val) :
                    bimodTensorObj L M) ⊗ₜ[DualC] LeftR.mk (yA • n.val) = _
                rw [bimodTensor_iL_smul]
            have hval : (rawMap (l ⊗ₜ[DualC] LeftR.mk (m ⊗ₜ[DualC] n))).val =
                RightR.mk (l ⊗ₜ[DualC] LeftR.mk m.val) ⊗ₜ[DualC] n := rfl
            change (rawMap (u • (l ⊗ₜ[DualC] LeftR.mk (m ⊗ₜ[DualC] n)) :
                bimodTensorObj L (bimodTensorObj M N))).val =
              (u • (rawMap (l ⊗ₜ[DualC] LeftR.mk (m ⊗ₜ[DualC] n))).val :
                bimodTensorObj (bimodTensorObj L M) N)
            rw [hlhs, map_add, MidL.val_add, hval, hrhs]
            rfl
          | add x y hx hy =>
            have hsplit : l ⊗ₜ[DualC] LeftR.mk (x + y) =
                l ⊗ₜ[DualC] LeftR.mk x + l ⊗ₜ[DualC] LeftR.mk y :=
              TensorProduct.tmul_add l (LeftR.mk x) (LeftR.mk y)
            change (rawMap (u • (l ⊗ₜ[DualC] LeftR.mk (x + y)) :
                bimodTensorObj L (bimodTensorObj M N))).val =
              (u • (rawMap (l ⊗ₜ[DualC] LeftR.mk (x + y))).val :
                bimodTensorObj (bimodTensorObj L M) N)
            rw [hsplit, smul_add, map_add, map_add, MidL.val_add, MidL.val_add, smul_add]
            exact congrArg₂ (· + ·) hx hy
        | add x y hx hy =>
          change (rawMap (u • (x + y) : bimodTensorObj L (bimodTensorObj M N))).val =
            (u • (rawMap (x + y)).val : bimodTensorObj (bimodTensorObj L M) N)
          rw [smul_add, map_add, map_add, MidL.val_add, MidL.val_add, smul_add]
          exact congrArg₂ (· + ·) hx hy }

private lemma bimodAssocInv_tmul (L M N : ModuleCat.{0} Dual2C) (l : L) (m : M) (n : N) :
    (bimodAssocInv L M N).hom
      (RightR.mk l ⊗ₜ[DualC] LeftR.mk (RightR.mk m ⊗ₜ[DualC] LeftR.mk n)) =
      RightR.mk (RightR.mk l ⊗ₜ[DualC] LeftR.mk m) ⊗ₜ[DualC] LeftR.mk n := rfl

private lemma bimodTripleLeft_ext {L M N P : ModuleCat.{0} Dual2C}
    {f g : bimodTensorObj (bimodTensorObj L M) N ⟶ P}
    (h : ∀ (l : L) (m : M) (n : N),
      f.hom (RightR.mk (RightR.mk l ⊗ₜ[DualC] LeftR.mk m) ⊗ₜ[DualC] LeftR.mk n) =
      g.hom (RightR.mk (RightR.mk l ⊗ₜ[DualC] LeftR.mk m) ⊗ₜ[DualC] LeftR.mk n)) :
    f = g := by
  apply bimodTensor_hom_ext
  intro lm n
  induction lm using TensorProduct.induction_on with
  | zero =>
    have h0 : RightR.mk (0 : BimodTensor L M) ⊗ₜ[DualC] LeftR.mk n = 0 :=
      TensorProduct.zero_tmul _ _
    rw [h0, map_zero, map_zero]
  | tmul l m => exact h l.val m.val n
  | add x y hx hy =>
    have hsplit : RightR.mk (x + y) ⊗ₜ[DualC] LeftR.mk n =
        RightR.mk x ⊗ₜ[DualC] LeftR.mk n + RightR.mk y ⊗ₜ[DualC] LeftR.mk n :=
      TensorProduct.add_tmul (RightR.mk x) (RightR.mk y) (LeftR.mk n)
    rw [hsplit, map_add, map_add, hx, hy]

private lemma bimodTripleRight_ext {L M N P : ModuleCat.{0} Dual2C}
    {f g : bimodTensorObj L (bimodTensorObj M N) ⟶ P}
    (h : ∀ (l : L) (m : M) (n : N),
      f.hom (RightR.mk l ⊗ₜ[DualC] LeftR.mk (RightR.mk m ⊗ₜ[DualC] LeftR.mk n)) =
      g.hom (RightR.mk l ⊗ₜ[DualC] LeftR.mk (RightR.mk m ⊗ₜ[DualC] LeftR.mk n))) :
    f = g := by
  apply bimodTensor_hom_ext
  intro l mn
  induction mn using TensorProduct.induction_on with
  | zero =>
    have h0 : RightR.mk l ⊗ₜ[DualC] LeftR.mk (0 : BimodTensor M N) = 0 :=
      TensorProduct.tmul_zero _ _
    rw [h0, map_zero, map_zero]
  | tmul m n => exact h l m.val n.val
  | add x y hx hy =>
    have hsplit : RightR.mk l ⊗ₜ[DualC] LeftR.mk (x + y) =
        RightR.mk l ⊗ₜ[DualC] LeftR.mk x + RightR.mk l ⊗ₜ[DualC] LeftR.mk y :=
      TensorProduct.tmul_add (RightR.mk l) (LeftR.mk x) (LeftR.mk y)
    rw [hsplit, map_add, map_add, hx, hy]

private def bimodAssociator (L M N : ModuleCat.{0} Dual2C) :
    bimodTensorObj (bimodTensorObj L M) N ≅ bimodTensorObj L (bimodTensorObj M N) where
  hom := bimodAssocHom L M N
  inv := bimodAssocInv L M N
  hom_inv_id := by
    apply bimodTripleLeft_ext
    intro l m n
    rfl
  inv_hom_id := by
    apply bimodTripleRight_ext
    intro l m n
    rfl

/-- Full MonoidalCategory, MonoidalPreadditive, and MonoidalLinear C structure on
ModuleCat Dual2C (representing (R, R)-bimodules with ⊗ = ⊗_R and 1 = R). -/
private def bimodMonoidalCategory : MonoidalCategory (ModuleCat.{0} Dual2C) where
  tensorObj := bimodTensorObj
  whiskerLeft X _ _ f := bimodTensorHom (𝟙 X) f
  whiskerRight f Y := bimodTensorHom f (𝟙 Y)
  tensorHom f g := bimodTensorHom f g
  tensorUnit := regRObj
  associator := bimodAssociator
  leftUnitor := bimodLeftUnitor
  rightUnitor := bimodRightUnitor
  tensorHom_def f g := by
    apply bimodTensor_hom_ext; intro m n; rfl
  id_tensorHom_id M N := by
    apply bimodTensor_hom_ext; intro m n; rfl
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    apply bimodTensor_hom_ext; intro m n; rfl
  whiskerLeft_id X Y := by
    apply bimodTensor_hom_ext; intro x y; rfl
  id_whiskerRight X Y := by
    apply bimodTensor_hom_ext; intro x y; rfl
  associator_naturality f₁ f₂ f₃ := by
    apply bimodTripleLeft_ext; intro l m n; rfl
  leftUnitor_naturality f := by
    apply bimodTensor_hom_ext; intro r m
    change iLHom r.val • f.hom m = f.hom (iLHom r.val • m)
    exact (f.hom.map_smul (iLHom r.val) m).symm
  rightUnitor_naturality f := by
    apply bimodTensor_hom_ext; intro m r
    change iRHom r.val • f.hom m = f.hom (iRHom r.val • m)
    exact (f.hom.map_smul (iRHom r.val) m).symm
  pentagon W X Y Z := by
    apply bimodTensor_hom_ext
    intro wxy z
    induction wxy using TensorProduct.induction_on with
    | zero =>
      have h0 : RightR.mk (0 : BimodTensor (bimodTensorObj W X) Y) ⊗ₜ[DualC] LeftR.mk z = 0 :=
        TensorProduct.zero_tmul _ _
      rw [h0, map_zero, map_zero]
    | tmul wx y =>
      cases wx with | mk wxv =>
      induction wxv using TensorProduct.induction_on with
      | zero =>
        have h0 : RightR.mk (RightR.mk (0 : BimodTensor W X) ⊗ₜ[DualC] y) ⊗ₜ[DualC] LeftR.mk z = 0 := by
          have h00 : RightR.mk (0 : BimodTensor W X) ⊗ₜ[DualC] y = 0 := TensorProduct.zero_tmul _ _
          rw [h00]
          exact TensorProduct.zero_tmul _ _
        rw [h0, map_zero, map_zero]
      | tmul w x => rfl
      | add a b ha hb =>
        have h1 : RightR.mk (a + b) ⊗ₜ[DualC] y =
            RightR.mk a ⊗ₜ[DualC] y + RightR.mk b ⊗ₜ[DualC] y :=
          TensorProduct.add_tmul _ _ _
        have h2 : RightR.mk (RightR.mk (a + b) ⊗ₜ[DualC] y) ⊗ₜ[DualC] LeftR.mk z =
            RightR.mk (RightR.mk a ⊗ₜ[DualC] y) ⊗ₜ[DualC] LeftR.mk z +
            RightR.mk (RightR.mk b ⊗ₜ[DualC] y) ⊗ₜ[DualC] LeftR.mk z := by
          rw [h1]; exact TensorProduct.add_tmul _ _ _
        change ((bimodTensorHom (bimodAssocHom W X Y) (𝟙 Z) ≫
            bimodAssocHom W (bimodTensorObj X Y) Z ≫
            bimodTensorHom (𝟙 W) (bimodAssocHom X Y Z)).hom
            (RightR.mk (RightR.mk (a + b) ⊗ₜ[DualC] y) ⊗ₜ[DualC] LeftR.mk z)) =
          ((bimodAssocHom (bimodTensorObj W X) Y Z ≫
            bimodAssocHom W X (bimodTensorObj Y Z)).hom
            (RightR.mk (RightR.mk (a + b) ⊗ₜ[DualC] y) ⊗ₜ[DualC] LeftR.mk z))
        rw [h2, map_add, map_add]
        exact congrArg₂ (· + ·) ha hb
    | add a b ha hb =>
      have h2 : RightR.mk (a + b) ⊗ₜ[DualC] LeftR.mk z =
          RightR.mk a ⊗ₜ[DualC] LeftR.mk z + RightR.mk b ⊗ₜ[DualC] LeftR.mk z :=
        TensorProduct.add_tmul _ _ _
      rw [h2, map_add, map_add, ha, hb]
  triangle X Y := by
    apply bimodTripleLeft_ext
    intro x r y
    change RightR.mk x ⊗ₜ[DualC] (r.val • LeftR.mk y) =
      (r.val • RightR.mk x) ⊗ₜ[DualC] LeftR.mk y
    exact (TensorProduct.smul_tmul r.val (RightR.mk x) (LeftR.mk y)).symm

private def bimodMonoidalPreadditive :
    @MonoidalPreadditive (ModuleCat.{0} Dual2C) _ _ bimodMonoidalCategory := by
  letI : MonoidalCategory (ModuleCat.{0} Dual2C) := bimodMonoidalCategory
  refine {
    whiskerLeft_zero := fun X {Y Z} => by
      apply bimodTensor_hom_ext; intro x y
      change RightR.mk x ⊗ₜ[DualC] LeftR.mk (0 : Z) = 0
      exact TensorProduct.tmul_zero _ _
    zero_whiskerRight := by
      intros
      apply bimodTensor_hom_ext; intro x y
      exact TensorProduct.zero_tmul _ _
    whiskerLeft_add := fun X {Y Z} f g => by
      apply bimodTensor_hom_ext; intro x y
      change RightR.mk x ⊗ₜ[DualC] LeftR.mk (f.hom y + g.hom y) =
        RightR.mk x ⊗ₜ[DualC] LeftR.mk (f.hom y) + RightR.mk x ⊗ₜ[DualC] LeftR.mk (g.hom y)
      exact TensorProduct.tmul_add _ _ _
    add_whiskerRight := by
      intros
      apply bimodTensor_hom_ext; intro x z
      exact TensorProduct.add_tmul _ _ _
  }

private def bimodMonoidalLinear :
    @MonoidalLinear ℂ _ (ModuleCat.{0} Dual2C) _ _ _ bimodMonoidalCategory
      bimodMonoidalPreadditive := by
  letI : MonoidalCategory (ModuleCat.{0} Dual2C) := bimodMonoidalCategory
  letI : MonoidalPreadditive (ModuleCat.{0} Dual2C) := bimodMonoidalPreadditive
  have hsm : ∀ {A B : ModuleCat.{0} Dual2C} (z : ℂ) (g : A ⟶ B) (a : A),
      (z • g).hom a = iLHom (inlC z) • g.hom a := fun z g a => by
    change z • g.hom a = _
    rw [← algebraMap_smul Dual2C z (g.hom a), algebraMap_eq_iL_inlC]
  refine {
    whiskerLeft_smul := fun X {Y Z} z f => by
      apply bimodTensor_hom_ext; intro x y
      change RightR.mk x ⊗ₜ[DualC] LeftR.mk ((z • f).hom y) =
        (z • bimodTensorHom (𝟙 X) f).hom (RightR.mk x ⊗ₜ[DualC] LeftR.mk y)
      rw [hsm z f y, hsm z (bimodTensorHom (𝟙 X) f)]
      change RightR.mk x ⊗ₜ[DualC] LeftR.mk (iLHom (inlC z) • f.hom y) =
        iLHom (inlC z) • (RightR.mk x ⊗ₜ[DualC] LeftR.mk (f.hom y))
      rw [bimodTensor_iL_smul, iL_inlC_eq_iR_inlC]
      exact (TensorProduct.smul_tmul (inlC z) (RightR.mk x) (LeftR.mk (f.hom y))).symm
    smul_whiskerRight := fun z {Y Z} f X => by
      apply bimodTensor_hom_ext; intro y x
      change RightR.mk ((z • f).hom y) ⊗ₜ[DualC] LeftR.mk x =
        (z • bimodTensorHom f (𝟙 X)).hom (RightR.mk y ⊗ₜ[DualC] LeftR.mk x)
      rw [hsm z f y, hsm z (bimodTensorHom f (𝟙 X))]
      change RightR.mk (iLHom (inlC z) • f.hom y) ⊗ₜ[DualC] LeftR.mk x =
        iLHom (inlC z) • (RightR.mk (f.hom y) ⊗ₜ[DualC] LeftR.mk x)
      rw [bimodTensor_iL_smul]
  }

/-! ## Rigid Bimodule M0 = {}_f R_1 and its Right Dual M0v = {}_1 R_f -/

private structure M0Type where
  val : DualC

private instance : AddCommGroup M0Type where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul n a := ⟨n • a.val⟩
  add_assoc a b c := congrArg M0Type.mk (add_assoc _ _ _)
  zero_add a := congrArg M0Type.mk (zero_add _)
  add_zero a := congrArg M0Type.mk (add_zero _)
  nsmul_zero a := congrArg M0Type.mk (AddMonoid.nsmul_zero a.val)
  nsmul_succ n a := congrArg M0Type.mk (AddMonoid.nsmul_succ n a.val)
  zsmul_zero' a := congrArg M0Type.mk (SubNegMonoid.zsmul_zero' a.val)
  zsmul_succ' n a := congrArg M0Type.mk (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := congrArg M0Type.mk (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := congrArg M0Type.mk (neg_add_cancel _)
  add_comm a b := congrArg M0Type.mk (add_comm _ _)
  sub_eq_add_neg a b := congrArg M0Type.mk (SubNegMonoid.sub_eq_add_neg a.val b.val)
@[simp] private lemma M0Type.val_zero : (0 : M0Type).val = 0 := rfl
@[simp] private lemma M0Type.val_add (a b : M0Type) : (a + b).val = a.val + b.val := rfl

private instance m0Module : Module Dual2C M0Type where
  smul u m := ⟨projR (fstR u) * m.val + projR (sndR u) * (epsR * m.val)⟩
  one_smul m := by
    cases m
    exact congrArg M0Type.mk (DualC.ext' (by simp [dualCMul, dual2CMul, projR, fstR, sndR, epsR]; all_goals ring)
      (by simp [dualCMul, dual2CMul, projR, fstR, sndR, epsR]; all_goals ring))
  mul_smul u v m := congrArg M0Type.mk (by
    change projR (fstR (u * v)) * m.val + projR (sndR (u * v)) * (epsR * m.val) =
      projR (fstR u) * (projR (fstR v) * m.val + projR (sndR v) * (epsR * m.val)) +
      projR (sndR u) * (epsR * (projR (fstR v) * m.val + projR (sndR v) * (epsR * m.val)))
    exact DualC.ext' (by simp [dualCMul, dual2CMul, projR, fstR, sndR, epsR]; all_goals ring)
      (by simp [dualCMul, dual2CMul, projR, fstR, sndR, epsR]; all_goals ring))
  smul_zero u := congrArg M0Type.mk (by
    change projR (fstR u) * 0 + projR (sndR u) * (epsR * 0) = 0; ring)
  smul_add u m₁ m₂ := congrArg M0Type.mk (by
    change projR (fstR u) * (m₁.val + m₂.val) + projR (sndR u) * (epsR * (m₁.val + m₂.val)) =
      (projR (fstR u) * m₁.val + projR (sndR u) * (epsR * m₁.val)) +
      (projR (fstR u) * m₂.val + projR (sndR u) * (epsR * m₂.val))
    ring)
  add_smul u v m := congrArg M0Type.mk (by
    change projR (fstR (u + v)) * m.val + projR (sndR (u + v)) * (epsR * m.val) =
      (projR (fstR u) * m.val + projR (sndR u) * (epsR * m.val)) +
      (projR (fstR v) * m.val + projR (sndR v) * (epsR * m.val))
    exact DualC.ext' (by simp [dualCMul, dual2CMul, projR, fstR, sndR, epsR]; all_goals ring)
      (by simp [dualCMul, dual2CMul, projR, fstR, sndR, epsR]; all_goals ring))
  zero_smul m := congrArg M0Type.mk (DualC.ext' (by simp [dualCMul, dual2CMul, projR, fstR, sndR, epsR]; all_goals ring)
    (by simp [dualCMul, dual2CMul, projR, fstR, sndR, epsR]; all_goals ring))

private abbrev m0Obj : ModuleCat.{0} Dual2C :=
  ModuleCat.of Dual2C M0Type

private lemma m0_iL_smul (r : DualC) (m : M0Type) :
    (iLHom r • m : m0Obj) = ⟨projR r * m.val⟩ :=
  congrArg M0Type.mk (DualC.ext' (by simp [dualCMul, dual2CMul, iLHom, projR, fstR, sndR, epsR]; all_goals ring)
    (by simp [dualCMul, dual2CMul, iLHom, projR, fstR, sndR, epsR]; all_goals ring))

private lemma m0_iR_smul (r : DualC) (m : M0Type) :
    (iRHom r • m : m0Obj) = ⟨r * m.val⟩ :=
  congrArg M0Type.mk (DualC.ext' (by simp [dualCMul, dual2CMul, iRHom, projR, fstR, sndR, epsR]; all_goals ring)
    (by simp [dualCMul, dual2CMul, iRHom, projR, fstR, sndR, epsR]; all_goals ring))

private lemma m0_yA_smul (m : M0Type) :
    (yA • m : m0Obj) = ⟨epsR * m.val⟩ :=
  congrArg M0Type.mk (DualC.ext' (by simp [dualCMul, dual2CMul, yA, projR, fstR, sndR, epsR]; all_goals ring)
    (by simp [dualCMul, dual2CMul, yA, projR, fstR, sndR, epsR]; all_goals ring))

private structure M0vType where
  val : DualC

private instance : AddCommGroup M0vType where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul n a := ⟨n • a.val⟩
  add_assoc a b c := congrArg M0vType.mk (add_assoc _ _ _)
  zero_add a := congrArg M0vType.mk (zero_add _)
  add_zero a := congrArg M0vType.mk (add_zero _)
  nsmul_zero a := congrArg M0vType.mk (AddMonoid.nsmul_zero a.val)
  nsmul_succ n a := congrArg M0vType.mk (AddMonoid.nsmul_succ n a.val)
  zsmul_zero' a := congrArg M0vType.mk (SubNegMonoid.zsmul_zero' a.val)
  zsmul_succ' n a := congrArg M0vType.mk (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := congrArg M0vType.mk (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := congrArg M0vType.mk (neg_add_cancel _)
  add_comm a b := congrArg M0vType.mk (add_comm _ _)
  sub_eq_add_neg a b := congrArg M0vType.mk (SubNegMonoid.sub_eq_add_neg a.val b.val)
@[simp] private lemma M0vType.val_zero : (0 : M0vType).val = 0 := rfl
@[simp] private lemma M0vType.val_add (a b : M0vType) : (a + b).val = a.val + b.val := rfl

private instance m0vModule : Module Dual2C M0vType where
  smul u x := ⟨fstR u * x.val⟩
  one_smul x := by cases x; exact congrArg M0vType.mk (by change 1 * _ = _; ring)
  mul_smul u v x := congrArg M0vType.mk (by
    change fstR (u * v) * x.val = fstR u * (fstR v * x.val); rw [fstR_mul]; ring)
  smul_zero u := congrArg M0vType.mk (by change fstR u * 0 = 0; ring)
  smul_add u x y := congrArg M0vType.mk (by
    change fstR u * (x.val + y.val) = fstR u * x.val + fstR u * y.val; ring)
  add_smul u v x := congrArg M0vType.mk (by
    change fstR (u + v) * x.val = fstR u * x.val + fstR v * x.val; rw [fstR_add]; ring)
  zero_smul x := congrArg M0vType.mk (by change 0 * x.val = 0; ring)

private abbrev m0vObj : ModuleCat.{0} Dual2C :=
  ModuleCat.of Dual2C M0vType

private lemma m0v_iL_smul (r : DualC) (x : M0vType) :
    (iLHom r • x : m0vObj) = ⟨r * x.val⟩ := rfl

private lemma m0v_iR_smul (r : DualC) (x : M0vType) :
    (iRHom r • x : m0vObj) = ⟨projR r * x.val⟩ := rfl

private lemma m0v_yA_smul (x : M0vType) :
    (yA • x : m0vObj) = 0 :=
  congrArg M0vType.mk (by change 0 * x.val = 0; ring)

/-- Wrapper around RegRType with DualC acting via projR (used to lift the evaluation bilinear map). -/
private structure ProjRegR where
  val : RegRType

private instance : AddCommGroup ProjRegR where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul n a := ⟨n • a.val⟩
  add_assoc a b c := congrArg ProjRegR.mk (add_assoc _ _ _)
  zero_add a := congrArg ProjRegR.mk (zero_add _)
  add_zero a := congrArg ProjRegR.mk (add_zero _)
  nsmul_zero a := congrArg ProjRegR.mk (AddMonoid.nsmul_zero a.val)
  nsmul_succ n a := congrArg ProjRegR.mk (AddMonoid.nsmul_succ n a.val)
  zsmul_zero' a := congrArg ProjRegR.mk (SubNegMonoid.zsmul_zero' a.val)
  zsmul_succ' n a := congrArg ProjRegR.mk (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := congrArg ProjRegR.mk (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := congrArg ProjRegR.mk (neg_add_cancel _)
  add_comm a b := congrArg ProjRegR.mk (add_comm _ _)
  sub_eq_add_neg a b := congrArg ProjRegR.mk (SubNegMonoid.sub_eq_add_neg a.val b.val)
@[simp] private lemma ProjRegR.val_zero : (0 : ProjRegR).val = 0 := rfl
@[simp] private lemma ProjRegR.val_add (a b : ProjRegR) : (a + b).val = a.val + b.val := rfl

private instance : Module DualC ProjRegR where
  smul s u := ⟨⟨projR s * u.val.val⟩⟩
  one_smul u := by
    cases u with | mk v => cases v with | mk w =>
    change ProjRegR.mk ⟨projR 1 * w⟩ = ProjRegR.mk ⟨w⟩
    exact congrArg (fun z => ProjRegR.mk ⟨z⟩) (DualC.ext' (by simp [dualCMul, dual2CMul, projR]; all_goals ring) (by simp [dualCMul, dual2CMul, projR]; all_goals ring))
  mul_smul r s u := congrArg (fun z => ProjRegR.mk ⟨z⟩) (by
    change projR (r * s) * u.val.val = projR r * (projR s * u.val.val)
    exact DualC.ext' (by simp [dualCMul, dual2CMul, projR]; all_goals ring) (by simp [dualCMul, dual2CMul, projR]; all_goals ring))
  smul_zero s := congrArg (fun z => ProjRegR.mk ⟨z⟩) (by change projR s * 0 = 0; ring)
  smul_add s a b := congrArg (fun z => ProjRegR.mk ⟨z⟩) (by
    change projR s * (a.val.val + b.val.val) = projR s * a.val.val + projR s * b.val.val; ring)
  add_smul r s u := congrArg (fun z => ProjRegR.mk ⟨z⟩) (by
    change projR (r + s) * u.val.val = projR r * u.val.val + projR s * u.val.val
    exact DualC.ext' (by simp [dualCMul, dual2CMul, projR]; all_goals ring) (by simp [dualCMul, dual2CMul, projR]; all_goals ring))
  zero_smul u := by
    change ProjRegR.mk ⟨projR 0 * u.val.val⟩ = ProjRegR.mk ⟨0⟩
    exact congrArg (fun z => ProjRegR.mk ⟨z⟩) (DualC.ext' (by simp [dualCMul, dual2CMul, projR]; all_goals ring) (by simp [dualCMul, dual2CMul, projR]; all_goals ring))

/-- ExactPairing M0 M0v in (ModuleCat Dual2C, bimodMonoidalCategory). -/
private def m0ExactPairing :
    @ExactPairing (ModuleCat.{0} Dual2C) _ bimodMonoidalCategory m0Obj m0vObj := by
  letI : MonoidalCategory (ModuleCat.{0} Dual2C) := bimodMonoidalCategory
  let evalBil : RightR m0vObj →ₗ[DualC] LeftR m0Obj →ₗ[DualC] ProjRegR :=
    { toFun := fun x =>
        { toFun := fun m => ⟨⟨x.val.val * m.val.val⟩⟩
          map_add' := fun a b => congrArg (fun z => ProjRegR.mk ⟨z⟩) (by change x.val.val * (a.val.val + b.val.val) = x.val.val * a.val.val + x.val.val * b.val.val; ring)
          map_smul' := fun s m => congrArg (fun z => ProjRegR.mk ⟨z⟩) (by
            change x.val.val * (iLHom s • m.val : m0Obj).val =
              projR s * (x.val.val * m.val.val)
            rw [m0_iL_smul]; ring) }
      map_add' := fun x₁ x₂ => by
        ext m; exact congrArg (fun z => ProjRegR.mk ⟨z⟩) (by change (x₁.val.val + x₂.val.val) * m.val.val = x₁.val.val * m.val.val + x₂.val.val * m.val.val; ring)
      map_smul' := fun s x => by
        ext m
        exact congrArg (fun z => ProjRegR.mk ⟨z⟩) (by
          change (iRHom s • x.val : m0vObj).val * m.val.val =
            projR s * (x.val.val * m.val.val)
          rw [m0v_iR_smul]; ring) }
  let evalRaw : BimodTensor m0vObj m0Obj →ₗ[DualC] ProjRegR := TensorProduct.lift evalBil
  let evalHom : bimodTensorObj m0vObj m0Obj ⟶ regRObj :=
    ModuleCat.ofHom
      { toFun := fun t => (evalRaw t).val
        map_add' := fun a b => congrArg ProjRegR.val (map_add evalRaw a b)
        map_smul' := fun u t => by
          induction t using TensorProduct.induction_on with
          | zero => simp
          | tmul x m =>
            have h1 : (u • (x ⊗ₜ[DualC] m) : bimodTensorObj m0vObj m0Obj) =
                RightR.mk ⟨fstR u * x.val.val⟩ ⊗ₜ[DualC] m +
                RightR.mk ⟨sndR u * x.val.val⟩ ⊗ₜ[DualC] LeftR.mk ⟨epsR * m.val.val⟩ := by
              change actLBT m0vObj m0Obj (fstR u) (x ⊗ₜ[DualC] m) +
                actLBT m0vObj m0Obj (sndR u) (actYBT m0vObj m0Obj (x ⊗ₜ[DualC] m)) = _
              congr 1
              change RightR.mk (iLHom (sndR u) • x.val) ⊗ₜ[DualC] LeftR.mk (yA • m.val) = _
              rw [m0_yA_smul]
              rfl
            change (evalRaw (u • (x ⊗ₜ[DualC] m) : bimodTensorObj m0vObj m0Obj)).val =
              (u • (evalRaw (x ⊗ₜ[DualC] m)).val : regRObj)
            rw [h1, map_add]
            apply congrArg RegRType.mk
            change (fstR u * x.val.val) * m.val.val + (sndR u * x.val.val) * (epsR * m.val.val) =
              fstR u * (x.val.val * m.val.val) + sndR u * (epsR * (x.val.val * m.val.val))
            ring
          | add v w hv hw =>
            change (evalRaw (u • (v + w) : bimodTensorObj m0vObj m0Obj)).val =
              (u • (evalRaw (v + w)).val : regRObj)
            rw [smul_add, map_add, map_add, ProjRegR.val_add, ProjRegR.val_add, smul_add]
            exact congrArg₂ (· + ·) hv hw }
  let coevalHom : regRObj ⟶ bimodTensorObj m0Obj m0vObj :=
    ModuleCat.ofHom
      { toFun := fun r => RightR.mk (⟨projR r.val⟩ : M0Type) ⊗ₜ[DualC] LeftR.mk (⟨1⟩ : M0vType)
        map_add' := fun r₁ r₂ => by
          rw [← TensorProduct.add_tmul]
          congr 1
          exact congrArg RightR.mk (congrArg M0Type.mk
            (DualC.ext' (by simp [dualCMul, dual2CMul, projR]; all_goals ring) (by simp [dualCMul, dual2CMul, projR]; all_goals ring)))
        map_smul' := fun u r => by
          change RightR.mk (⟨projR (fstR u * r.val + sndR u * (epsR * r.val))⟩ : M0Type) ⊗ₜ[DualC]
              LeftR.mk (⟨1⟩ : M0vType) =
            actLBT m0Obj m0vObj (fstR u) (RightR.mk (⟨projR r.val⟩ : M0Type) ⊗ₜ[DualC] LeftR.mk (⟨1⟩ : M0vType)) +
            actLBT m0Obj m0vObj (sndR u)
              (actYBT m0Obj m0vObj (RightR.mk (⟨projR r.val⟩ : M0Type) ⊗ₜ[DualC] LeftR.mk (⟨1⟩ : M0vType)))
          have hy0 : actYBT m0Obj m0vObj (RightR.mk (⟨projR r.val⟩ : M0Type) ⊗ₜ[DualC] LeftR.mk (⟨1⟩ : M0vType)) = 0 := by
            change RightR.mk (⟨projR r.val⟩ : M0Type) ⊗ₜ[DualC] LeftR.mk (yA • (⟨1⟩ : M0vType)) = 0
            rw [m0v_yA_smul]
            exact TensorProduct.tmul_zero _ _
          rw [hy0, map_zero, add_zero]
          change _ = RightR.mk (iLHom (fstR u) • (⟨projR r.val⟩ : M0Type)) ⊗ₜ[DualC] LeftR.mk (⟨1⟩ : M0vType)
          rw [m0_iL_smul]
          congr 1
          exact congrArg RightR.mk (congrArg M0Type.mk
            (DualC.ext' (by simp [dualCMul, dual2CMul, projR, fstR, sndR, epsR]; all_goals ring)
              (by simp [dualCMul, dual2CMul, projR, fstR, sndR, epsR]; all_goals ring))) }
  refine {
    coevaluation' := coevalHom
    evaluation' := evalHom
    coevaluation_evaluation' := by
      apply bimodTensor_hom_ext
      intro x r
      change RightR.mk (⟨x.val * projR r.val⟩ : RegRType) ⊗ₜ[DualC] LeftR.mk (⟨1⟩ : M0vType) =
        RightR.mk (⟨1⟩ : RegRType) ⊗ₜ[DualC] LeftR.mk (⟨projR r.val * x.val⟩ : M0vType)
      have hsm : RightR.mk (⟨x.val * projR r.val⟩ : RegRType) =
          (x.val * projR r.val) • RightR.mk (⟨1⟩ : RegRType) := by
        apply congrArg RightR.mk
        change (⟨x.val * projR r.val⟩ : RegRType) = iRHom (x.val * projR r.val) • (⟨1⟩ : RegRType)
        rw [regR_iR_smul, mul_one]
      rw [hsm, TensorProduct.smul_tmul]
      congr 1
      apply congrArg LeftR.mk
      change (⟨(x.val * projR r.val) * 1⟩ : M0vType) = ⟨projR r.val * x.val⟩
      exact congrArg M0vType.mk (by ring)
    evaluation_coevaluation' := by
      apply bimodTensor_hom_ext
      intro r m
      change RightR.mk (⟨projR r.val⟩ : M0Type) ⊗ₜ[DualC] LeftR.mk (⟨1 * m.val⟩ : RegRType) =
        RightR.mk (iLHom r.val • m) ⊗ₜ[DualC] LeftR.mk (⟨1⟩ : RegRType)
      rw [one_mul, m0_iL_smul]
      have hsm : LeftR.mk (⟨m.val⟩ : RegRType) = m.val • LeftR.mk (⟨1⟩ : RegRType) := by
        apply congrArg LeftR.mk
        change (⟨m.val⟩ : RegRType) = iLHom m.val • (⟨1⟩ : RegRType)
        rw [regR_iL_smul, mul_one]
      rw [hsm, ← TensorProduct.smul_tmul]
      congr 1
      apply congrArg RightR.mk
      change (iRHom m.val • (⟨projR r.val⟩ : M0Type) : m0Obj) = ⟨projR r.val * m.val⟩
      rw [m0_iR_smul, mul_comm]
  }

/-! ## Proof of refute_claim_1 (Proposition 19(1) is false as printed) -/

/-- Simple (R, R)-bimodule S0 = C where both x and y act by 0. -/
private structure S0Type where
  val : ℂ

private instance : AddCommGroup S0Type where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul n a := ⟨n • a.val⟩
  add_assoc a b c := congrArg S0Type.mk (add_assoc _ _ _)
  zero_add a := congrArg S0Type.mk (zero_add _)
  add_zero a := congrArg S0Type.mk (add_zero _)
  nsmul_zero a := congrArg S0Type.mk (AddMonoid.nsmul_zero a.val)
  nsmul_succ n a := congrArg S0Type.mk (AddMonoid.nsmul_succ n a.val)
  zsmul_zero' a := congrArg S0Type.mk (SubNegMonoid.zsmul_zero' a.val)
  zsmul_succ' n a := congrArg S0Type.mk (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := congrArg S0Type.mk (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := congrArg S0Type.mk (neg_add_cancel _)
  add_comm a b := congrArg S0Type.mk (add_comm _ _)
  sub_eq_add_neg a b := congrArg S0Type.mk (SubNegMonoid.sub_eq_add_neg a.val b.val)
@[simp] private lemma S0Type.val_zero : (0 : S0Type).val = 0 := rfl
@[simp] private lemma S0Type.val_add (a b : S0Type) : (a + b).val = a.val + b.val := rfl

private instance s0Module : Module Dual2C S0Type where
  smul u c := ⟨u.a * c.val⟩
  one_smul c := by cases c; exact congrArg S0Type.mk (by change 1 * _ = _; ring)
  mul_smul u v c := congrArg S0Type.mk (by change (u.a * v.a) * c.val = u.a * (v.a * c.val); ring)
  smul_zero u := congrArg S0Type.mk (by change u.a * 0 = 0; ring)
  smul_add u c₁ c₂ := congrArg S0Type.mk (by
    change u.a * (c₁.val + c₂.val) = u.a * c₁.val + u.a * c₂.val; ring)
  add_smul u v c := congrArg S0Type.mk (by
    change (u.a + v.a) * c.val = u.a * c.val + v.a * c.val; ring)
  zero_smul c := congrArg S0Type.mk (by change 0 * c.val = 0; ring)

private abbrev s0Obj : ModuleCat.{0} Dual2C :=
  ModuleCat.of Dual2C S0Type

private def s0Incl : s0Obj ⟶ regRObj :=
  ModuleCat.ofHom
    { toFun := fun c => ⟨⟨0, c.val⟩⟩
      map_add' := fun a b => congrArg RegRType.mk (DualC.ext' (by simp) rfl)
      map_smul' := fun u c => by
        change (⟨⟨0, u.a * c.val⟩⟩ : RegRType) =
          ⟨fstR u * ⟨0, c.val⟩ + sndR u * (epsR * ⟨0, c.val⟩)⟩
        exact congrArg RegRType.mk
          (DualC.ext' (by simp [dualCMul, dual2CMul, fstR, sndR, epsR]; all_goals ring)
            (by simp [dualCMul, dual2CMul, fstR, sndR, epsR]; all_goals ring)) }

private def s0Proj : regRObj ⟶ s0Obj :=
  ModuleCat.ofHom
    { toFun := fun r => ⟨r.val.re⟩
      map_add' := fun a b => rfl
      map_smul' := fun u r => by
        change (⟨(fstR u * r.val + sndR u * (epsR * r.val)).re⟩ : S0Type) = ⟨u.a * r.val.re⟩
        exact congrArg S0Type.mk (by simp [dualCMul, dual2CMul, fstR, sndR, epsR]; all_goals ring) }

theorem refute_claim_1 : ¬ claim_1 := by
  intro hclaim
  letI : MonoidalCategory (ModuleCat.{0} Dual2C) := bimodMonoidalCategory
  letI : MonoidalPreadditive (ModuleCat.{0} Dual2C) := bimodMonoidalPreadditive
  letI : MonoidalLinear ℂ (ModuleCat.{0} Dual2C) := bimodMonoidalLinear
  have h1 := hclaim (ModuleCat.{0} Dual2C) m0Obj m0vObj ⟨m0ExactPairing⟩
  let S : ShortComplex (ModuleCat.{0} Dual2C) :=
    ShortComplex.mk s0Incl s0Proj (by ext c; rfl)
  have hS_mono : Mono S.f := by
    rw [ModuleCat.mono_iff_injective]
    intro a b hab
    exact congrArg S0Type.mk (congrArg (fun r : RegRType => r.val.im) hab)
  have hS_epi : Epi S.g := by
    rw [ModuleCat.epi_iff_surjective]
    intro c
    exact ⟨⟨⟨c.val, 0⟩⟩, rfl⟩
  have hS_exact : S.Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro r hr
    have hre : r.val.re = 0 := congrArg S0Type.val hr
    exact ⟨⟨r.val.im⟩, congrArg RegRType.mk (DualC.ext' hre.symm rfl)⟩
  have hS_short : S.ShortExact := ShortComplex.ShortExact.mk' hS_exact hS_mono hS_epi
  have hmap_short : (S.map (tensorRight m0Obj)).ShortExact := h1.2 S hS_short
  have hmono_map : Mono (bimodTensorHom s0Incl (𝟙 m0Obj)) := hmap_short.mono_f
  rw [ModuleCat.mono_iff_injective] at hmono_map
  let t0 : bimodTensorObj s0Obj m0Obj := RightR.mk (⟨1⟩ : S0Type) ⊗ₜ[DualC] LeftR.mk (⟨1⟩ : M0Type)
  have hkill : (bimodTensorHom s0Incl (𝟙 m0Obj)).hom t0 = 0 := by
    change RightR.mk (⟨epsR⟩ : RegRType) ⊗ₜ[DualC] LeftR.mk (⟨1⟩ : M0Type) = 0
    have hsm : RightR.mk (⟨epsR⟩ : RegRType) = epsR • RightR.mk (⟨1⟩ : RegRType) := by
      apply congrArg RightR.mk
      change (⟨epsR⟩ : RegRType) = iRHom epsR • (⟨1⟩ : RegRType)
      rw [regR_iR_smul, mul_one]
    rw [hsm, TensorProduct.smul_tmul]
    have h0 : (epsR • LeftR.mk (⟨1⟩ : M0Type) : LeftR m0Obj) = 0 := by
      apply congrArg LeftR.mk
      change (iLHom epsR • (⟨1⟩ : M0Type) : m0Obj) = 0
      rw [m0_iL_smul]
      exact congrArg M0Type.mk (DualC.ext' (by simp [dualCMul, dual2CMul, projR, epsR]; all_goals ring) (by simp [dualCMul, dual2CMul, projR, epsR]; all_goals ring))
    rw [h0, TensorProduct.tmul_zero]
  have ht0_eq0 : t0 = 0 := hmono_map (by change (bimodTensorHom s0Incl (𝟙 m0Obj)).hom t0 = (bimodTensorHom s0Incl (𝟙 m0Obj)).hom 0; rw [hkill, map_zero])
  let CMod : Module DualC ℂ :=
    { smul := fun r z => r.re * z
      one_smul := fun z => by change 1 * z = z; ring
      mul_smul := fun r s z => by change (r.re * s.re) * z = r.re * (s.re * z); ring
      smul_zero := fun r => by change r.re * 0 = 0; ring
      smul_add := fun r a b => by change r.re * (a + b) = r.re * a + r.re * b; ring
      add_smul := fun r s z => by change (r.re + s.re) * z = r.re * z + s.re * z; ring
      zero_smul := fun z => by change 0 * z = 0; ring }
  letI : Module DualC ℂ := CMod
  let evalC : RightR s0Obj →ₗ[DualC] LeftR m0Obj →ₗ[DualC] ℂ :=
    { toFun := fun c =>
        { toFun := fun m => c.val.val * m.val.val.re
          map_add' := fun a b => by change c.val.val * (a.val.val.re + b.val.val.re) = _; ring
          map_smul' := fun r m => by
            change c.val.val * (iLHom r • m.val : m0Obj).val.re = r.re * (c.val.val * m.val.val.re)
            rw [m0_iL_smul]
            change c.val.val * (r.re * m.val.val.re) = _; ring }
      map_add' := fun a b => by
        ext m
        change (a.val.val + b.val.val) * m.val.val.re =
          a.val.val * m.val.val.re + b.val.val * m.val.val.re
        ring
      map_smul' := fun r c => by
        ext m
        change (r.re * c.val.val) * m.val.val.re = r.re * (c.val.val * m.val.val.re)
        ring }
  have h10 : TensorProduct.lift evalC t0 = (1 : ℂ) := by
    change (1 : ℂ) * (1 : ℂ) = 1; ring
  have h00 : TensorProduct.lift evalC t0 = (0 : ℂ) := by rw [ht0_eq0, map_zero]
  exact one_ne_zero (h10.symm.trans h00)

/-! ## Proof of refute_claim_3 (Proposition 19(3) is false as printed) -/

/-- ExactPairing passes to the opposite monoidal category Cᵒᵖ, swapping X and Y. -/
private def exactPairingOp {C : Type*} [Category C] [MonoidalCategory C]
    {X Y : C} (h : ExactPairing X Y) : ExactPairing (op Y) (op X) := by
  letI : ExactPairing X Y := h
  refine {
    coevaluation' := (ε_ X Y).op
    evaluation' := (η_ X Y).op
    coevaluation_evaluation' := by
      apply Quiver.Hom.unop_inj
      simpa using ExactPairing.evaluation_coevaluation X Y
    evaluation_coevaluation' := by
      apply Quiver.Hom.unop_inj
      simpa using ExactPairing.coevaluation_evaluation X Y
  }

/-- MonoidalPreadditive passes to the opposite category Cᵒᵖ. -/
private def monoidalPreadditiveOp {C : Type*} [Category C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] : MonoidalPreadditive Cᵒᵖ where
  whiskerLeft_zero := by intros; exact Quiver.Hom.unop_inj (by simp)
  zero_whiskerRight := by intros; exact Quiver.Hom.unop_inj (by simp)
  whiskerLeft_add := by intros; exact Quiver.Hom.unop_inj (by simp)
  add_whiskerRight := by intros; exact Quiver.Hom.unop_inj (by simp)

/-- MonoidalLinear C passes to the opposite category Cᵒᵖ. -/
private def monoidalLinearOp {C : Type*} [Category C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] :
    @MonoidalLinear ℂ _ Cᵒᵖ _ _ _ _ monoidalPreadditiveOp := by
  letI : MonoidalPreadditive Cᵒᵖ := monoidalPreadditiveOp
  exact {
    whiskerLeft_smul := fun X {Y Z} c f => Quiver.Hom.unop_inj (by simp)
    smul_whiskerRight := fun c {Y Z} f X => Quiver.Hom.unop_inj (by simp)
  }

/-- Coinduced dual A →ₗ[ℂ] ℂ with (a • φ)(b) = φ(a * b) is injective in ModuleCat Dual2C. -/
private def dual2CDualMod : Module Dual2C (Dual2C →ₗ[ℂ] ℂ) where
  smul u φ :=
    { toFun := fun v => φ (u * v)
      map_add' := fun x y => by rw [mul_add, map_add]
      map_smul' := fun z x => by
        change φ (u * (z • x)) = z • φ (u * x)
        rw [mul_smul_comm, map_smul] }
  one_smul φ := by ext v; change φ (1 * v) = φ v; rw [one_mul]
  mul_smul u₁ u₂ φ := by
    ext v; change φ ((u₁ * u₂) * v) = φ (u₂ * (u₁ * v)); rw [mul_comm u₁ u₂, mul_assoc]
  smul_zero u := by ext v; rfl
  smul_add u φ ψ := by ext v; rfl
  add_smul u₁ u₂ φ := by
    ext v; change φ ((u₁ + u₂) * v) = φ (u₁ * v) + φ (u₂ * v); rw [add_mul, map_add]
  zero_smul φ := by ext v; change φ (0 * v) = 0; rw [zero_mul, map_zero]

private lemma dual2C_self_injective : Injective (ModuleCat.of Dual2C Dual2C) := by
  letI : Module Dual2C (Dual2C →ₗ[ℂ] ℂ) := dual2CDualMod
  let e00 : Dual2C := ⟨1, 0, 0, 0⟩
  let e10 : Dual2C := ⟨0, 1, 0, 0⟩
  let e01 : Dual2C := ⟨0, 0, 1, 0⟩
  let e11 : Dual2C := ⟨0, 0, 0, 1⟩
  let trace : Dual2C →ₗ[ℂ] ℂ :=
    { toFun := fun u => u.d
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let frobTo : Dual2C →ₗ[Dual2C] (Dual2C →ₗ[ℂ] ℂ) :=
    { toFun := fun u =>
        { toFun := fun v => trace (u * v)
          map_add' := fun x y => by rw [mul_add, map_add]
          map_smul' := fun z x => by
            change trace (u * (z • x)) = z • trace (u * x)
            rw [mul_smul_comm, map_smul] }
      map_add' := fun u₁ u₂ => by
        ext v; change trace ((u₁ + u₂) * v) = trace (u₁ * v) + trace (u₂ * v)
        rw [add_mul, map_add]
      map_smul' := fun r u => by
        ext v; change trace ((r * u) * v) = trace (u * (r * v))
        rw [mul_comm r u, mul_assoc] }
  let frobInv : (Dual2C →ₗ[ℂ] ℂ) → Dual2C := fun φ =>
    ⟨φ e11, φ e01, φ e10, φ e00⟩
  have hleft : ∀ u : Dual2C, frobInv (frobTo u) = u := fun u =>
    Dual2C.ext' (by simp [dualCMul, dual2CMul, frobInv, frobTo, trace, e11]; all_goals ring)
      (by simp [dualCMul, dual2CMul, frobInv, frobTo, trace, e01]; all_goals ring)
      (by simp [dualCMul, dual2CMul, frobInv, frobTo, trace, e10]; all_goals ring)
      (by simp [dualCMul, dual2CMul, frobInv, frobTo, trace, e00]; all_goals ring)
  have hright : ∀ φ : Dual2C →ₗ[ℂ] ℂ, frobTo (frobInv φ) = φ := by
    intro φ
    ext v
    have hv : v = v.a • e00 + v.b • e10 + v.c • e01 + v.d • e11 :=
      Dual2C.ext' (by simp [dualCMul, dual2CMul, e00, e10, e01, e11]; all_goals ring) (by simp [dualCMul, dual2CMul, e00, e10, e01, e11]; all_goals ring)
        (by simp [dualCMul, dual2CMul, e00, e10, e01, e11]; all_goals ring) (by simp [dualCMul, dual2CMul, e00, e10, e01, e11]; all_goals ring)
    have hphi : φ v = v.a * φ e00 + v.b * φ e10 + v.c * φ e01 + v.d * φ e11 := by
      conv_lhs => rw [hv]
      simp [map_add, map_smul, smul_eq_mul]
    rw [hphi]
    change (frobInv φ * v).d = _
    dsimp [dualCMul, dual2CMul, frobInv]
    ring
  refine ⟨fun {U V} g f hf => ?_⟩
  rw [ModuleCat.mono_iff_injective] at hf
  let fC : U →ₗ[ℂ] V := f.hom.restrictScalars ℂ
  have hfC : Function.Injective fC := hf
  let g1 : U →ₗ[ℂ] ℂ :=
    { toFun := fun u => frobTo (g.hom u) 1
      map_add' := fun u₁ u₂ => by simp
      map_smul' := fun z u => by
        have hz : (z • u : U) = algebraMap ℂ Dual2C z • u := (algebraMap_smul Dual2C z u).symm
        change frobTo (g.hom (z • u)) 1 = z * frobTo (g.hom u) 1
        rw [hz, map_smul]
        change trace ((algebraMap ℂ Dual2C z * g.hom u) * 1) = z * trace (g.hom u * 1)
        rw [mul_one, mul_one, ← Algebra.smul_def, map_smul, smul_eq_mul] }
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl (LinearMap.range fC)
  let equivRange : U ≃ₗ[ℂ] LinearMap.range fC := LinearEquiv.ofInjective fC hfC
  let projRange : V →ₗ[ℂ] LinearMap.range fC := Submodule.linearProjOfIsCompl _ _ hK
  let ψ : V →ₗ[ℂ] ℂ := g1.comp (equivRange.symm.toLinearMap.comp projRange)
  have hψ : ∀ u : U, ψ (f.hom u) = frobTo (g.hom u) 1 := by
    intro u
    change g1 (equivRange.symm (projRange (fC u))) = g1 u
    have hmem : projRange (fC u) = equivRange u :=
      Submodule.linearProjOfIsCompl_apply_left hK ⟨fC u, ⟨u, rfl⟩⟩
    rw [hmem, LinearEquiv.symm_apply_apply]
  let Gdual : V →ₗ[Dual2C] (Dual2C →ₗ[ℂ] ℂ) :=
    { toFun := fun v =>
        { toFun := fun u => ψ (u • v)
          map_add' := fun u₁ u₂ => by rw [add_smul, map_add]
          map_smul' := fun z u => by
            change ψ ((z • u) • v) = z • ψ (u • v)
            rw [Algebra.smul_def, mul_smul, algebraMap_smul, map_smul] }
      map_add' := fun v₁ v₂ => by
        ext u; change ψ (u • (v₁ + v₂)) = ψ (u • v₁) + ψ (u • v₂); rw [smul_add, map_add]
      map_smul' := fun r v => by
        ext u; change ψ (u • (r • v)) = ψ ((r * u) • v); rw [← mul_smul, mul_comm] }
  let G : V →ₗ[Dual2C] Dual2C :=
    { toFun := fun v => frobInv (Gdual v)
      map_add' := fun v₁ v₂ => by
        rw [map_add]
        have h1 : frobTo (frobInv (Gdual v₁ + Gdual v₂)) =
            frobTo (frobInv (Gdual v₁) + frobInv (Gdual v₂)) := by
          rw [map_add, hright, hright, hright]
        have h2 := congrArg frobInv h1
        rwa [hleft, hleft] at h2
      map_smul' := fun r v => by
        rw [map_smul]
        have h1 : frobTo (frobInv (r • Gdual v)) = frobTo (r • frobInv (Gdual v)) := by
          rw [map_smul, hright, hright]
        have h2 := congrArg frobInv h1
        rwa [hleft, hleft] at h2 }
  refine ⟨ModuleCat.ofHom G, ?_⟩
  ext u
  change frobInv (Gdual (f.hom u)) = g.hom u
  have hGd : Gdual (f.hom u) = frobTo (g.hom u) := by
    ext v
    change ψ (v • f.hom u) = frobTo (g.hom u) v
    rw [← f.hom.map_smul v u, hψ (v • u), g.hom.map_smul v u]
    change trace ((v * g.hom u) * 1) = trace (g.hom u * v)
    rw [mul_one, mul_comm]
  rw [hGd, hleft]

/-- Ideal-quotient module U = A/(xA) ≅ DualC, embedding into Dual2C as xA · Dual2C. -/
private structure UXType where
  val : DualC

private instance : AddCommGroup UXType where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul n a := ⟨n • a.val⟩
  add_assoc a b c := congrArg UXType.mk (add_assoc _ _ _)
  zero_add a := congrArg UXType.mk (zero_add _)
  add_zero a := congrArg UXType.mk (add_zero _)
  nsmul_zero a := congrArg UXType.mk (AddMonoid.nsmul_zero a.val)
  nsmul_succ n a := congrArg UXType.mk (AddMonoid.nsmul_succ n a.val)
  zsmul_zero' a := congrArg UXType.mk (SubNegMonoid.zsmul_zero' a.val)
  zsmul_succ' n a := congrArg UXType.mk (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := congrArg UXType.mk (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := congrArg UXType.mk (neg_add_cancel _)
  add_comm a b := congrArg UXType.mk (add_comm _ _)
  sub_eq_add_neg a b := congrArg UXType.mk (SubNegMonoid.sub_eq_add_neg a.val b.val)
@[simp] private lemma UXType.val_zero : (0 : UXType).val = 0 := rfl
@[simp] private lemma UXType.val_add (a b : UXType) : (a + b).val = a.val + b.val := rfl

private instance uxModule : Module Dual2C UXType where
  smul u x := ⟨⟨u.a * x.val.re, u.a * x.val.im + u.c * x.val.re⟩⟩
  one_smul x := by
    cases x with | mk v => cases v with | mk re im =>
    change UXType.mk ⟨1 * re, 1 * im + 0 * re⟩ = UXType.mk ⟨re, im⟩
    exact congrArg UXType.mk (DualC.ext' (by ring) (by ring))
  mul_smul u v x := congrArg UXType.mk (by
    change (⟨(u * v).a * x.val.re, (u * v).a * x.val.im + (u * v).c * x.val.re⟩ : DualC) =
      ⟨u.a * (v.a * x.val.re), u.a * (v.a * x.val.im + v.c * x.val.re) + u.c * (v.a * x.val.re)⟩
    exact DualC.ext' (by simp; all_goals ring) (by simp; all_goals ring))
  smul_zero u := by
    change UXType.mk ⟨u.a * 0, u.a * 0 + u.c * 0⟩ = UXType.mk ⟨0, 0⟩
    exact congrArg UXType.mk (DualC.ext' (by ring) (by ring))
  smul_add u x₁ x₂ := congrArg UXType.mk (by
    change (⟨u.a * (x₁.val.re + x₂.val.re),
      u.a * (x₁.val.im + x₂.val.im) + u.c * (x₁.val.re + x₂.val.re)⟩ : DualC) =
      ⟨u.a * x₁.val.re + u.a * x₂.val.re,
      (u.a * x₁.val.im + u.c * x₁.val.re) + (u.a * x₂.val.im + u.c * x₂.val.re)⟩
    exact DualC.ext' (by ring) (by ring))
  add_smul u v x := congrArg UXType.mk (by
    change (⟨(u.a + v.a) * x.val.re, (u.a + v.a) * x.val.im + (u.c + v.c) * x.val.re⟩ : DualC) =
      ⟨u.a * x.val.re + v.a * x.val.re,
      (u.a * x.val.im + u.c * x.val.re) + (v.a * x.val.im + v.c * x.val.re)⟩
    exact DualC.ext' (by ring) (by ring))
  zero_smul x := by
    change UXType.mk ⟨0 * x.val.re, 0 * x.val.im + 0 * x.val.re⟩ = UXType.mk ⟨0, 0⟩
    exact congrArg UXType.mk (DualC.ext' (by ring) (by ring))

private abbrev uxObj : ModuleCat.{0} Dual2C :=
  ModuleCat.of Dual2C UXType

private def uxIncl : uxObj ⟶ ModuleCat.of Dual2C Dual2C :=
  ModuleCat.ofHom
    { toFun := fun x => ⟨0, x.val.re, 0, x.val.im⟩
      map_add' := fun a b => Dual2C.ext' (by simp) rfl (by simp) rfl
      map_smul' := fun u x => by
        change (⟨0, u.a * x.val.re, 0, u.a * x.val.im + u.c * x.val.re⟩ : Dual2C) =
          u * ⟨0, x.val.re, 0, x.val.im⟩
        exact Dual2C.ext' (by simp; all_goals ring) (by simp; all_goals ring)
          (by simp; all_goals ring) (by simp; all_goals ring) }

theorem refute_claim_3 : ¬ claim_3 := by
  intro hclaim
  letI : MonoidalCategory (ModuleCat.{0} Dual2C) := bimodMonoidalCategory
  letI : MonoidalPreadditive (ModuleCat.{0} Dual2C) := bimodMonoidalPreadditive
  letI : MonoidalLinear ℂ (ModuleCat.{0} Dual2C) := bimodMonoidalLinear
  letI : MonoidalPreadditive (ModuleCat.{0} Dual2C)ᵒᵖ := monoidalPreadditiveOp
  letI : MonoidalLinear ℂ (ModuleCat.{0} Dual2C)ᵒᵖ := monoidalLinearOp
  have hP_inj : Injective (ModuleCat.of Dual2C Dual2C) := dual2C_self_injective
  have hP_proj : Projective (op (ModuleCat.of Dual2C Dual2C)) := by
    haveI : Injective (ModuleCat.of Dual2C Dual2C) := hP_inj
    refine ⟨fun {E X} f e he => ?_⟩
    haveI : Mono e.unop := ⟨fun {Z} g₁ g₂ h =>
      Quiver.Hom.op_inj ((cancel_epi e).mp (congrArg Quiver.Hom.op h))⟩
    exact ⟨(Injective.factorThru f.unop e.unop).op,
      Quiver.Hom.unop_inj (Injective.comp_factorThru f.unop e.unop)⟩
  have hpair_op : ExactPairing (op m0vObj) (op m0Obj) := exactPairingOp m0ExactPairing
  have h3 := (hclaim (ModuleCat.{0} Dual2C)ᵒᵖ (op m0vObj) (op m0Obj) ⟨hpair_op⟩).1
    (op (ModuleCat.of Dual2C Dual2C)) hP_proj
  have hQ_inj : Injective (bimodTensorObj m0Obj (ModuleCat.of Dual2C Dual2C)) := by
    haveI : Projective (op (bimodTensorObj m0Obj (ModuleCat.of Dual2C Dual2C))) := h3
    refine ⟨fun {U V} g f hf => ?_⟩
    haveI : Epi f.op := ⟨fun {Z} h₁ h₂ h =>
      Quiver.Hom.unop_inj ((cancel_mono f).mp (congrArg Quiver.Hom.unop h))⟩
    exact ⟨(Projective.factorThru g.op f.op).unop,
      Quiver.Hom.op_inj (Projective.factorThru_comp g.op f.op)⟩
  let Q : ModuleCat.{0} Dual2C := bimodTensorObj m0Obj (ModuleCat.of Dual2C Dual2C)
  have hxA_kill : ∀ q : Q, (xA • q : Q) = 0 := by
    intro q
    induction q using TensorProduct.induction_on with
    | zero => simp
    | tmul m u =>
      change (iLHom epsR • (m ⊗ₜ[DualC] u) : Q) = 0
      rw [bimodTensor_iL_smul]
      have h0 : (iLHom epsR • m.val : m0Obj) = 0 := by
        rw [m0_iL_smul]
        exact congrArg M0Type.mk (DualC.ext' (by simp [dualCMul, dual2CMul, projR, epsR]; all_goals ring)
          (by simp [dualCMul, dual2CMul, projR, epsR]; all_goals ring))
      rw [h0]
      exact TensorProduct.zero_tmul _ _
    | add u v hu hv => rw [smul_add, hu, hv, add_zero]
  let q0 : Q := RightR.mk ⟨1⟩ ⊗ₜ[DualC] LeftR.mk (1 : Dual2C)
  have hq0_ne : q0 ≠ 0 := by
    intro h0
    let evalQ : RightR m0Obj →ₗ[DualC] LeftR (ModuleCat.of Dual2C Dual2C) →ₗ[DualC] DualC :=
      { toFun := fun m =>
          { toFun := fun u => m.val.val * fstR u.val
            map_add' := fun u₁ u₂ => by
              change m.val.val * fstR (u₁.val + u₂.val) = _; rw [fstR_add]; ring
            map_smul' := fun r u => by
              change m.val.val * fstR (iLHom r * u.val) = r * (m.val.val * fstR u.val)
              rw [fstR_mul]; change m.val.val * (r * fstR u.val) = _; ring }
        map_add' := fun m₁ m₂ => by
          ext u
          change (m₁.val.val + m₂.val.val) * fstR u.val =
            m₁.val.val * fstR u.val + m₂.val.val * fstR u.val
          ring
        map_smul' := fun r m => by
          ext u
          change (iRHom r • m.val : m0Obj).val * fstR u.val = r * (m.val.val * fstR u.val)
          rw [m0_iR_smul]; ring }
    have h1 : TensorProduct.lift evalQ q0 = (1 : DualC) := by
      change (1 : DualC) * 1 = 1; ring
    have h2 : TensorProduct.lift evalQ q0 = (0 : DualC) := by rw [h0, map_zero]
    have hne : (1 : DualC) ≠ 0 := fun h => one_ne_zero (congrArg DualC.re h)
    exact hne (h1.symm.trans h2)
  let gHom : uxObj ⟶ Q :=
    ModuleCat.ofHom
      { toFun := fun x => (⟨x.val.re, 0, x.val.im, 0⟩ : Dual2C) • q0
        map_add' := fun x₁ x₂ => by
          rw [← add_smul]
          congr 1
          exact Dual2C.ext' rfl (by simp) rfl (by simp)
        map_smul' := fun u x => by
          rw [← mul_smul]
          have hdiff : (⟨u.a * x.val.re, 0, u.a * x.val.im + u.c * x.val.re, 0⟩ : Dual2C) -
              u * ⟨x.val.re, 0, x.val.im, 0⟩ =
              xA * ⟨-(u.b * x.val.re), 0, -(u.b * x.val.im + u.d * x.val.re), 0⟩ :=
            Dual2C.ext' (by simp [dualCMul, dual2CMul, xA]; all_goals ring) (by simp [dualCMul, dual2CMul, xA]; all_goals ring)
              (by simp [dualCMul, dual2CMul, xA]; all_goals ring) (by simp [dualCMul, dual2CMul, xA]; all_goals ring)
          have hsub0 : ((⟨u.a * x.val.re, 0, u.a * x.val.im + u.c * x.val.re, 0⟩ : Dual2C) -
              u * ⟨x.val.re, 0, x.val.im, 0⟩) • q0 = 0 := by
            rw [hdiff, mul_comm xA, mul_smul, hxA_kill, smul_zero]
          exact sub_eq_zero.mp (by rwa [sub_smul] at hsub0) }
  have hux_mono : Mono uxIncl := by
    rw [ModuleCat.mono_iff_injective]
    intro x₁ x₂ h
    exact congrArg UXType.mk (DualC.ext' (congrArg Dual2C.b h) (congrArg Dual2C.d h))
  haveI : Injective Q := hQ_inj
  haveI : Mono uxIncl := hux_mono
  let G : ModuleCat.of Dual2C Dual2C ⟶ Q := Injective.factorThru gHom uxIncl
  have hcomp : uxIncl ≫ G = gHom := Injective.comp_factorThru gHom uxIncl
  have heval : G.hom (uxIncl.hom ⟨1⟩) = gHom.hom ⟨1⟩ :=
    congrArg (fun φ : uxObj ⟶ Q => φ.hom ⟨1⟩) hcomp
  have hux1 : uxIncl.hom ⟨1⟩ = xA := rfl
  have hg1 : gHom.hom ⟨1⟩ = q0 := by
    change (1 : Dual2C) • q0 = q0
    rw [one_smul]
  rw [hux1, hg1] at heval
  have hGx : G.hom xA = 0 := by
    have hx1 : xA = xA • (1 : Dual2C) := (mul_one xA).symm
    rw [hx1, G.hom.map_smul xA 1, hxA_kill]
  exact hq0_ne (heval.symm.trans hGx)

end Audit.A3236
