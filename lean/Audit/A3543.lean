import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.Subobject
import Mathlib.CategoryTheory.Abelian.TorsionTheory.Basic
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
import Mathlib.CategoryTheory.Abelian.SerreClass.Bousfield
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.Pushout
import Mathlib.Algebra.Homology.ShortComplex.Pullback
import Mathlib.RingTheory.TwoSidedIdeal.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.RingTheory.TwoSidedIdeal.Lattice
import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3543

open CategoryTheory Limits

/- ===================== SHARED DEFINITIONS ===================== -/

/-- A torsion pair (X, Y) of strict full subcategories in an abelian category A (Section 2.1). -/
def IsTorsionPair {A : Type*} [Category* A] [Abelian A] (X Y : ObjectProperty A) : Prop :=
  X.IsClosedUnderIsomorphisms ∧ Y.IsClosedUnderIsomorphisms ∧
  (∀ M N : A, X M → Y N → ∀ f : M ⟶ N, f = 0) ∧
  (∀ M : A, ∃ S : ShortComplex A, S.X₂ = M ∧ S.ShortExact ∧ X S.X₁ ∧ Y S.X₃)

/-- Strict full subcategory X is a torsion class. -/
def IsTorsionClassDef {A : Type*} [Category* A] [Abelian A] (X : ObjectProperty A) : Prop :=
  ∃ Y : ObjectProperty A, IsTorsionPair X Y

/-- Strict full subcategory Y is a torsion-free class. -/
def IsTorsionFreeClassDef {A : Type*} [Category* A] [Abelian A] (Y : ObjectProperty A) : Prop :=
  ∃ X : ObjectProperty A, IsTorsionPair X Y

/-- A TTF-triple (X, Y, Z) in an abelian category A (Definition 2.2). -/
def IsTTFTriple {A : Type*} [Category* A] [Abelian A] (X Y Z : ObjectProperty A) : Prop :=
  IsTorsionPair X Y ∧ IsTorsionPair Y Z

/-- Type of TTF-triples in A. -/
abbrev TTFTripleType (A : Type*) [Category* A] [Abelian A] :=
  { t : ObjectProperty A × ObjectProperty A × ObjectProperty A // IsTTFTriple t.1 t.2.1 t.2.2 }

/-- Product I * J of two-sided ideals in a unital ring R. -/
def twoSidedIdealMul {R : Type*} [Ring R] (I J : TwoSidedIdeal R) : TwoSidedIdeal R :=
  TwoSidedIdeal.span { z : R | ∃ x ∈ I, ∃ y ∈ J, z = x * y }

/-- Type of idempotent two-sided ideals of a unital ring R. -/
abbrev IdempotentIdeal (R : Type*) [Ring R] :=
  { I : TwoSidedIdeal R // twoSidedIdealMul I I = I }

/-- Vanishing of Yoneda Ext^1(X, Y): every short exact sequence 0 -> Y -> E -> X -> 0 splits. -/
def Ext1Vanishes {A : Type*} [Category* A] [Abelian A] (X Y : A) : Prop :=
  ∀ S : ShortComplex A, S.ShortExact → S.X₁ = Y → S.X₃ = X → Nonempty S.Splitting

/-- Right perpendicular category Y^perp = { M | Hom(Y, M) = 0 and Ext^1(Y, M) = 0 }. -/
def rightPerp {A : Type*} [Category* A] [Abelian A] (Y : ObjectProperty A) : ObjectProperty A :=
  fun M => ∀ N : A, Y N → (∀ f : N ⟶ M, f = 0) ∧ Ext1Vanishes N M

/-- Left perpendicular category ^perp Y = { M | Hom(M, Y) = 0 and Ext^1(M, Y) = 0 }. -/
def leftPerp {A : Type*} [Category* A] [Abelian A] (Y : ObjectProperty A) : ObjectProperty A :=
  fun M => ∀ N : A, Y N → (∀ f : M ⟶ N, f = 0) ∧ Ext1Vanishes M N

/-- A Serre subcategory Y is localising if the quotient functor j^* : A -> A/Y admits a right adjoint. -/
def IsLocalising {A : Type*} [Category* A] [Abelian A] (Y : ObjectProperty A) [Y.IsSerreClass] : Prop :=
  ∃ jR : Y.isoModSerre.Localization ⥤ A, Nonempty (Y.isoModSerre.Q ⊣ jR)

/-- A Serre subcategory Y is colocalising if the quotient functor j^* : A -> A/Y admits a left adjoint. -/
def IsColocalising {A : Type*} [Category* A] [Abelian A] (Y : ObjectProperty A) [Y.IsSerreClass] : Prop :=
  ∃ jL : Y.isoModSerre.Localization ⥤ A, Nonempty (jL ⊣ Y.isoModSerre.Q)

/-- A Serre subcategory Y is bilocalising if it is both localising and colocalising. -/
def IsBilocalising {A : Type*} [Category* A] [Abelian A] (Y : ObjectProperty A) [Y.IsSerreClass] : Prop :=
  IsLocalising Y ∧ IsColocalising Y

/-- X-divisible object M: Hom(-, M) is exact on short exact sequences 0 -> K -> E -> N -> 0 with N in X. -/
def IsDivisible {A : Type*} [Category* A] [Abelian A] (X : ObjectProperty A) (M : A) : Prop :=
  ∀ S : ShortComplex A, S.ShortExact → X S.X₃ → ∀ f : S.X₁ ⟶ M, ∃ g : S.X₂ ⟶ M, S.f ≫ g = f

/-- Y-codivisible object M: Hom(M, -) is exact on short exact sequences 0 -> K -> E -> N -> 0 with K in Y. -/
def IsCodivisible {A : Type*} [Category* A] [Abelian A] (Y : ObjectProperty A) (M : A) : Prop :=
  ∀ S : ShortComplex A, S.ShortExact → Y S.X₁ → ∀ f : M ⟶ S.X₃, ∃ g : M ⟶ S.X₂, g ≫ S.g = f

/-- A torsion pair (X, Y) is strongly hereditary (Section 2.2). -/
def IsStronglyHereditary {A : Type*} [Category* A] [Abelian A] (X Y : ObjectProperty A) : Prop :=
  IsTorsionPair X Y ∧
  ∃ (L : A ⥤ A) (φ : 𝟭 A ⟶ L),
    ∀ M : A, X (kernel (φ.app M)) ∧ X (cokernel (φ.app M)) ∧ Y (L.obj M) ∧ IsDivisible X (L.obj M)

/-- A torsion pair (X, Y) is strongly cohereditary (Section 2.2). -/
def IsStronglyCohereditary {A : Type*} [Category* A] [Abelian A] (X Y : ObjectProperty A) : Prop :=
  IsTorsionPair X Y ∧
  ∃ (C : A ⥤ A) (ψ : C ⟶ 𝟭 A),
    ∀ M : A, Y (kernel (ψ.app M)) ∧ Y (cokernel (ψ.app M)) ∧ X (C.obj M) ∧ IsCodivisible Y (C.obj M)

/-- A TTF-triple (X, Y, Z) is strong (Definition 2.5). -/
def IsStrongTTFTriple {A : Type*} [Category* A] [Abelian A] (X Y Z : ObjectProperty A) : Prop :=
  IsStronglyCohereditary X Y ∧ IsStronglyHereditary Y Z

/-- Type of strong TTF-triples in A. -/
abbrev StrongTTFTripleType (A : Type*) [Category* A] [Abelian A] :=
  { t : ObjectProperty A × ObjectProperty A × ObjectProperty A // IsStrongTTFTriple t.1 t.2.1 t.2.2 }

/-- Type of bilocalising TTF-classes in A. -/
abbrev BilocalisingTTFClassType (A : Type*) [Category* A] [Abelian A] :=
  { Y : ObjectProperty A // (∃ X Z, IsTTFTriple X Y Z) ∧ ∃ (_ : Y.IsSerreClass), IsBilocalising Y }

/-- Type of bilocalising Serre subcategories of A. -/
abbrev BilocalisingSerreType (A : Type*) [Category* A] [Abelian A] :=
  { Y : ObjectProperty A // ∃ (_ : Y.IsSerreClass), IsBilocalising Y }

/-- A recollement R(B, A, C) of abelian categories (Definition 2.6). -/
structure Recollement (B : Type*) (A : Type*) (C : Type*)
    [Category* B] [Category* A] [Category* C] [Abelian B] [Abelian A] [Abelian C] where
  iStar : A ⥤ B
  iLowerStar : B ⥤ A
  iShriek : A ⥤ B
  jShriek : C ⥤ A
  jStar : A ⥤ C
  jLowerStar : C ⥤ A
  iStar_additive : iStar.Additive
  iLowerStar_additive : iLowerStar.Additive
  iShriek_additive : iShriek.Additive
  jShriek_additive : jShriek.Additive
  jStar_additive : jStar.Additive
  jLowerStar_additive : jLowerStar.Additive
  adjJLeft : jShriek ⊣ jStar
  adjJRight : jStar ⊣ jLowerStar
  adjILeft : iStar ⊣ iLowerStar
  adjIRight : iLowerStar ⊣ iShriek
  iLowerStar_full : iLowerStar.Full
  iLowerStar_faithful : iLowerStar.Faithful
  jShriek_full : jShriek.Full
  jShriek_faithful : jShriek.Faithful
  jLowerStar_full : jLowerStar.Full
  jLowerStar_faithful : jLowerStar.Faithful
  essImage_eq_kernel : iLowerStar.essImage = jStar.kernel

/-- Bundled recollement of a fixed abelian category A (with B, C in the same universe as A). -/
structure RecollementOf (A : Type 1) [Category.{0} A] [Abelian A] where
  B : Type 1
  catB : Category.{0} B
  abB : Abelian B
  C : Type 1
  catC : Category.{0} C
  abC : Abelian C
  data : @Recollement B A C catB _ catC abB _ abC

/-- Equivalence of recollements as in Definition 4.1. -/
def RecollementEquiv {B A C B' A' C' : Type*}
    [Category* B] [Category* A] [Category* C] [Abelian B] [Abelian A] [Abelian C]
    [Category* B'] [Category* A'] [Category* C'] [Abelian B'] [Abelian A'] [Abelian C']
    (R : Recollement B A C) (R' : Recollement B' A' C') : Prop :=
  ∃ (Φ : A ≌ A') (Θ : C ≌ C'), Nonempty (R.jStar ⋙ Θ.functor ≅ Φ.functor ⋙ R'.jStar)

lemma recollementEquiv_refl {B A C : Type*}
    [Category* B] [Category* A] [Category* C] [Abelian B] [Abelian A] [Abelian C]
    (R : Recollement B A C) : RecollementEquiv R R :=
  ⟨CategoryTheory.Equivalence.refl, CategoryTheory.Equivalence.refl,
    ⟨Functor.rightUnitor R.jStar ≪≫ (Functor.leftUnitor R.jStar).symm⟩⟩

lemma recollementEquiv_symm {B A C B' A' C' : Type*}
    [Category* B] [Category* A] [Category* C] [Abelian B] [Abelian A] [Abelian C]
    [Category* B'] [Category* A'] [Category* C'] [Abelian B'] [Abelian A'] [Abelian C']
    {R : Recollement B A C} {R' : Recollement B' A' C'} (h : RecollementEquiv R R') :
    RecollementEquiv R' R := by
  rcases h with ⟨Φ, Θ, ⟨e⟩⟩
  refine ⟨Φ.symm, Θ.symm, ⟨?_⟩⟩
  calc R'.jStar ⋙ Θ.inverse
      ≅ (Φ.inverse ⋙ Φ.functor) ⋙ R'.jStar ⋙ Θ.inverse :=
        Functor.isoWhiskerRight Φ.counitIso.symm (R'.jStar ⋙ Θ.inverse)
    _ ≅ Φ.inverse ⋙ (Φ.functor ⋙ R'.jStar) ⋙ Θ.inverse := Functor.associator _ _ _
    _ ≅ Φ.inverse ⋙ (R.jStar ⋙ Θ.functor) ⋙ Θ.inverse :=
        Functor.isoWhiskerLeft Φ.inverse (Functor.isoWhiskerRight e.symm Θ.inverse)
    _ ≅ Φ.inverse ⋙ R.jStar ⋙ (Θ.functor ⋙ Θ.inverse) :=
        Functor.isoWhiskerLeft Φ.inverse (Functor.associator _ _ _)
    _ ≅ Φ.inverse ⋙ R.jStar :=
        Functor.isoWhiskerLeft Φ.inverse
          (Functor.isoWhiskerLeft R.jStar Θ.unitIso.symm ≪≫ Functor.rightUnitor R.jStar)

lemma recollementEquiv_trans {B A C B' A' C' B'' A'' C'' : Type*}
    [Category* B] [Category* A] [Category* C] [Abelian B] [Abelian A] [Abelian C]
    [Category* B'] [Category* A'] [Category* C'] [Abelian B'] [Abelian A'] [Abelian C']
    [Category* B''] [Category* A''] [Category* C''] [Abelian B''] [Abelian A''] [Abelian C'']
    {R : Recollement B A C} {R' : Recollement B' A' C'} {R'' : Recollement B'' A'' C''}
    (h1 : RecollementEquiv R R') (h2 : RecollementEquiv R' R'') :
    RecollementEquiv R R'' := by
  rcases h1 with ⟨Φ1, Θ1, ⟨e1⟩⟩
  rcases h2 with ⟨Φ2, Θ2, ⟨e2⟩⟩
  refine ⟨Φ1.trans Φ2, Θ1.trans Θ2, ⟨?_⟩⟩
  calc R.jStar ⋙ (Θ1.functor ⋙ Θ2.functor)
      ≅ (R.jStar ⋙ Θ1.functor) ⋙ Θ2.functor := (Functor.associator _ _ _).symm
    _ ≅ (Φ1.functor ⋙ R'.jStar) ⋙ Θ2.functor := Functor.isoWhiskerRight e1 Θ2.functor
    _ ≅ Φ1.functor ⋙ (R'.jStar ⋙ Θ2.functor) := Functor.associator _ _ _
    _ ≅ Φ1.functor ⋙ (Φ2.functor ⋙ R''.jStar) := Functor.isoWhiskerLeft Φ1.functor e2
    _ ≅ (Φ1.functor ⋙ Φ2.functor) ⋙ R''.jStar := (Functor.associator _ _ _).symm

/-- Setoid of equivalence of recollements of A under Definition 4.1. -/
def recollementSetoid (A : Type 1) [Category.{0} A] [Abelian A] : Setoid (RecollementOf A) where
  r R1 R2 := @RecollementEquiv R1.B A R1.C R2.B A R2.C R1.catB _ R1.catC R1.abB _ R1.abC
    R2.catB _ R2.catC R2.abB _ R2.abC R1.data R2.data
  iseqv :=
    ⟨fun R => @recollementEquiv_refl R.B A R.C R.catB _ R.catC R.abB _ R.abC R.data,
     fun {R1 R2} h => @recollementEquiv_symm R1.B A R1.C R2.B A R2.C R1.catB _ R1.catC R1.abB _ R1.abC
       R2.catB _ R2.catC R2.abB _ R2.abC R1.data R2.data h,
     fun {R1 R2 R3} h1 h2 => @recollementEquiv_trans R1.B A R1.C R2.B A R2.C R3.B A R3.C
       R1.catB _ R1.catC R1.abB _ R1.abC R2.catB _ R2.catC R2.abB _ R2.abC
       R3.catB _ R3.catC R3.abB _ R3.abC R1.data R2.data R3.data h1 h2⟩

/-- Equivalence classes of recollements of A (under Definition 4.1). -/
abbrev RecollementClasses (A : Type 1) [Category.{0} A] [Abelian A] :=
  Quotient (recollementSetoid A)

/-- Left exact product-preserving radical functor (up to iso over Id_A, Proposition 3.1). -/
structure LeftExactProdRadicalData (A : Type 1) [Category.{0} A] [Abelian A] where
  F : A ⥤ A
  μ : F ⟶ 𝟭 A
  mono_μ : ∀ X : A, Mono (μ.app X)
  rad : ∀ X : A, IsZero (F.obj (cokernel (μ.app X)))
  leftExact : PreservesFiniteLimits F
  presProd : ∀ J : Type 0, PreservesLimitsOfShape (Discrete J) F

def radicalSetoid (A : Type 1) [Category.{0} A] [Abelian A] : Setoid (LeftExactProdRadicalData A) where
  r R1 R2 := ∃ e : R1.F ≅ R2.F, e.hom ≫ R2.μ = R1.μ
  iseqv :=
    ⟨fun R => ⟨Iso.refl _, by simp⟩,
     fun ⟨e, h⟩ => ⟨e.symm, by rw [← h]; simp⟩,
     fun ⟨e1, h1⟩ ⟨e2, h2⟩ => ⟨e1 ≪≫ e2, by simp [h2, h1]⟩⟩

abbrev LeftExactProdRadicalType (A : Type 1) [Category.{0} A] [Abelian A] :=
  Quotient (radicalSetoid A)

/-- Right exact coproduct-preserving coradical functor (up to iso under Id_A, Proposition 3.1). -/
structure RightExactCoprodCoradicalData (A : Type 1) [Category.{0} A] [Abelian A] where
  G : A ⥤ A
  ν : 𝟭 A ⟶ G
  epi_ν : ∀ X : A, Epi (ν.app X)
  corad : ∀ X : A, IsZero (G.obj (kernel (ν.app X)))
  rightExact : PreservesFiniteColimits G
  presCoprod : ∀ J : Type 0, PreservesColimitsOfShape (Discrete J) G

def coradicalSetoid (A : Type 1) [Category.{0} A] [Abelian A] : Setoid (RightExactCoprodCoradicalData A) where
  r C1 C2 := ∃ e : C1.G ≅ C2.G, C1.ν ≫ e.hom = C2.ν
  iseqv :=
    ⟨fun C => ⟨Iso.refl _, by simp⟩,
     fun ⟨e, h⟩ => ⟨e.symm, by rw [← h]; simp⟩,
     fun ⟨e1, h1⟩ ⟨e2, h2⟩ => ⟨e1 ≪≫ e2, by simp [← Category.assoc, h1, h2]⟩⟩

abbrev RightExactCoprodCoradicalType (A : Type 1) [Category.{0} A] [Abelian A] :=
  Quotient (coradicalSetoid A)

/-- Corner ring e S e of a unital ring S at an idempotent e. -/
structure CornerRing (S : Type) [Ring S] (e : S) (he : e * e = e) where
  val : S
  prop : e * val * e = val

lemma CornerRing.ext {S : Type} [Ring S] {e : S} {he : e * e = e}
    {x y : CornerRing S e he} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp at h; subst h; rfl

lemma CornerRing.left_mul_e {S : Type} [Ring S] {e : S} {he : e * e = e}
    (x : CornerRing S e he) : e * x.val = x.val := by
  calc e * x.val = e * (e * x.val * e) := by rw [x.prop]
    _ = (e * e) * x.val * e := by simp [mul_assoc]
    _ = e * x.val * e := by rw [he]
    _ = x.val := x.prop

lemma CornerRing.right_mul_e {S : Type} [Ring S] {e : S} {he : e * e = e}
    (x : CornerRing S e he) : x.val * e = x.val := by
  calc x.val * e = (e * x.val * e) * e := by rw [x.prop]
    _ = e * x.val * (e * e) := by simp [mul_assoc]
    _ = e * x.val * e := by rw [he]
    _ = x.val := x.prop

instance cornerRingInst (S : Type) [Ring S] (e : S) (he : e * e = e) : Ring (CornerRing S e he) where
  zero := ⟨0, by simp⟩
  one := ⟨e, by simp [he]⟩
  add x y := ⟨x.val + y.val, by simp [mul_add, add_mul, x.prop, y.prop]⟩
  neg x := ⟨-x.val, by simp [x.prop]⟩
  sub x y := ⟨x.val - y.val, by simp [mul_sub, sub_mul, x.prop, y.prop]⟩
  mul x y := ⟨x.val * y.val, by
    calc e * (x.val * y.val) * e = (e * x.val) * (y.val * e) := by simp [mul_assoc]
      _ = x.val * y.val := by rw [x.left_mul_e, y.right_mul_e]⟩
  add_assoc a b c := CornerRing.ext (add_assoc a.val b.val c.val)
  zero_add a := CornerRing.ext (zero_add a.val)
  add_zero a := CornerRing.ext (add_zero a.val)
  add_comm a b := CornerRing.ext (add_comm a.val b.val)
  neg_add_cancel a := CornerRing.ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := CornerRing.ext (sub_eq_add_neg a.val b.val)
  nsmul n x := ⟨n • x.val, by rw [mul_smul_comm, smul_mul_assoc, x.prop]⟩
  nsmul_zero x := CornerRing.ext (zero_nsmul x.val)
  nsmul_succ n x := CornerRing.ext (succ_nsmul x.val n)
  zsmul n x := ⟨n • x.val, by rw [mul_smul_comm, smul_mul_assoc, x.prop]⟩
  zsmul_zero' x := CornerRing.ext (zero_zsmul x.val)
  zsmul_succ' n x := CornerRing.ext (by
    change ((n.succ : ℤ) • x.val) = ((n : ℤ) • x.val) + x.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := CornerRing.ext (by
    change (Int.negSucc n • x.val) = -((n.succ : ℤ) • x.val)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ])
  mul_assoc a b c := CornerRing.ext (mul_assoc a.val b.val c.val)
  one_mul a := CornerRing.ext (a.left_mul_e)
  mul_one a := CornerRing.ext (a.right_mul_e)
  left_distrib a b c := CornerRing.ext (left_distrib a.val b.val c.val)
  right_distrib a b c := CornerRing.ext (right_distrib a.val b.val c.val)
  zero_mul a := CornerRing.ext (zero_mul a.val)
  mul_zero a := CornerRing.ext (mul_zero a.val)

/-- Quotient ring S / I by a two-sided ideal I. -/
abbrev QuotByIdeal (S : Type) [Ring S] (I : TwoSidedIdeal S) := I.ringCon.Quotient

/-- Right S-modules annihilated by a two-sided ideal I of S. -/
def annihilatedByIdeal (S : Type) [Ring S] (I : TwoSidedIdeal S) :
    ObjectProperty (ModuleCat.{0} Sᵐᵒᵖ) :=
  fun M => ∀ (m : M) (x : S), x ∈ I → MulOpposite.op x • m = 0

/-- Underlying module M e for the restriction functor M |-> M e : Mod-S -> Mod-(eSe). -/
structure CornerMod {S : Type} [Ring S] (e : S) (he : e * e = e) (M : ModuleCat.{0} Sᵐᵒᵖ) where
  val : M
  prop : MulOpposite.op e • val = val

lemma CornerMod.ext {S : Type} [Ring S] {e : S} {he : e * e = e} {M : ModuleCat.{0} Sᵐᵒᵖ}
    {x y : CornerMod e he M} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp at h; subst h; rfl

instance cornerModAddCommGroup {S : Type} [Ring S] (e : S) (he : e * e = e)
    (M : ModuleCat.{0} Sᵐᵒᵖ) : AddCommGroup (CornerMod e he M) where
  zero := ⟨0, by simp⟩
  add x y := ⟨x.val + y.val, by simp [smul_add, x.prop, y.prop]⟩
  neg x := ⟨-x.val, by simp [x.prop]⟩
  sub x y := ⟨x.val - y.val, by simp [smul_sub, x.prop, y.prop]⟩
  add_assoc a b c := CornerMod.ext (add_assoc a.val b.val c.val)
  zero_add a := CornerMod.ext (zero_add a.val)
  add_zero a := CornerMod.ext (add_zero a.val)
  add_comm a b := CornerMod.ext (add_comm a.val b.val)
  neg_add_cancel a := CornerMod.ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := CornerMod.ext (sub_eq_add_neg a.val b.val)
  nsmul n x := ⟨n • x.val, by rw [smul_comm, x.prop]⟩
  nsmul_zero x := CornerMod.ext (zero_nsmul x.val)
  nsmul_succ n x := CornerMod.ext (succ_nsmul x.val n)
  zsmul n x := ⟨n • x.val, by rw [smul_comm, x.prop]⟩
  zsmul_zero' x := CornerMod.ext (zero_zsmul x.val)
  zsmul_succ' n x := CornerMod.ext (by
    change ((n.succ : ℤ) • x.val) = ((n : ℤ) • x.val) + x.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := CornerMod.ext (by
    change (Int.negSucc n • x.val) = -((n.succ : ℤ) • x.val)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ])

instance cornerModModule {S : Type} [Ring S] (e : S) (he : e * e = e)
    (M : ModuleCat.{0} Sᵐᵒᵖ) : Module (CornerRing S e he)ᵐᵒᵖ (CornerMod e he M) where
  smul r x := ⟨MulOpposite.op r.unop.val • x.val, by
    rw [← mul_smul, ← MulOpposite.op_mul, r.unop.right_mul_e]⟩
  one_smul x := CornerMod.ext x.prop
  mul_smul r s x := CornerMod.ext (by
    change MulOpposite.op (s.unop.val * r.unop.val) • x.val =
      MulOpposite.op r.unop.val • (MulOpposite.op s.unop.val • x.val)
    rw [MulOpposite.op_mul, mul_smul])
  smul_zero r := CornerMod.ext (smul_zero _)
  smul_add r x y := CornerMod.ext (smul_add _ _ _)
  add_smul r s x := CornerMod.ext (by
    change MulOpposite.op (r.unop.val + s.unop.val) • x.val =
      MulOpposite.op r.unop.val • x.val + MulOpposite.op s.unop.val • x.val
    rw [MulOpposite.op_add, add_smul])
  zero_smul x := CornerMod.ext (by
    change MulOpposite.op (0 : S) • x.val = 0
    simp)

def cornerRestrictionFunctor (S : Type) [Ring S] (e : S) (he : e * e = e) :
    ModuleCat.{0} Sᵐᵒᵖ ⥤ ModuleCat.{0} (CornerRing S e he)ᵐᵒᵖ where
  obj M := ModuleCat.of (CornerRing S e he)ᵐᵒᵖ (CornerMod e he M)
  map {M N} f := ModuleCat.ofHom
    { toFun x := ⟨f.hom x.val, by rw [← map_smul, x.prop]⟩
      map_add' x y := CornerMod.ext (map_add f.hom x.val y.val)
      map_smul' r x := CornerMod.ext (map_smul f.hom (MulOpposite.op r.unop.val) x.val) }
  map_id M := by ext x; rfl
  map_comp f g := by ext x; rfl

/-- A recollement of Mod-A is a recollement by module categories (Section 5). -/
def IsRecollementByMod {B C : Type 1} [Category.{0} B] [Category.{0} C] [Abelian B] [Abelian C]
    {A : Type} [Ring A] (R : Recollement B (ModuleCat.{0} Aᵐᵒᵖ) C) : Prop :=
  ∃ (B_ring A'_ring C_ring : Type) (_ : Ring B_ring) (_ : Ring A'_ring) (_ : Ring C_ring)
    (R' : Recollement (ModuleCat.{0} B_ringᵐᵒᵖ) (ModuleCat.{0} A'_ringᵐᵒᵖ) (ModuleCat.{0} C_ringᵐᵒᵖ)),
    RecollementEquiv R R'

/-- A recollement R of Mod-A is equivalent to the recollement induced by an idempotent e in S (Example 2.9). -/
def EquivToIdempotentRecollement {B C : Type 1} [Category.{0} B] [Category.{0} C] [Abelian B] [Abelian C]
    {A : Type} [Ring A] (R : Recollement B (ModuleCat.{0} Aᵐᵒᵖ) C)
    (S : Type) [Ring S] (e : S) (he : e * e = e) : Prop :=
  ∃ (Φ : ModuleCat.{0} Aᵐᵒᵖ ≌ ModuleCat.{0} Sᵐᵒᵖ)
    (Θ : C ≌ ModuleCat.{0} (CornerRing S e he)ᵐᵒᵖ),
    Nonempty (R.jStar ⋙ Θ.functor ≅ Φ.functor ⋙ cornerRestrictionFunctor S e he)

/-- A unital ring A is semiperfect if A / J(A) is semisimple and idempotents lift modulo J(A). -/
def IsSemiperfectRing (A : Type) [Ring A] : Prop :=
  IsSemisimpleRing (A ⧸ Ring.jacobson A) ∧
  ∀ x : A ⧸ Ring.jacobson A, x * x = x →
    ∃ e : A, e * e = e ∧ Ideal.Quotient.mk (Ring.jacobson A) e = x

/- ===================== CLAIM STATEMENTS ===================== -/

/-- Proposition 2.1 (Dickson): Characterization of torsion and torsion-free classes. -/
def claim_1 : Prop :=
  ∀ (A : Type 1) [Category.{0} A] [Abelian A] [WellPowered.{0} A]
    [HasLimits A] [HasColimits A] (X : ObjectProperty A),
    X.IsClosedUnderIsomorphisms →
    (IsTorsionClassDef X ↔
      X.IsClosedUnderQuotients ∧ X.IsClosedUnderExtensions ∧
        ∀ J : Type 0, X.IsClosedUnderColimitsOfShape (Discrete J)) ∧
    (IsTorsionFreeClassDef X ↔
      X.IsClosedUnderSubobjects ∧ X.IsClosedUnderExtensions ∧
        ∀ J : Type 0, X.IsClosedUnderLimitsOfShape (Discrete J))

/-- Theorem 2.3 (Jans): Bijection between TTF-triples in Mod-A and idempotent ideals of A. -/
def claim_2 : Prop :=
  ∀ (A : Type) [Ring A], Nonempty (TTFTripleType (ModuleCat.{0} Aᵐᵒᵖ) ≃ IdempotentIdeal A)

/-- Theorem 2.4 (Geigle-Lenzing): Perpendicular categories and localising/colocalising Serre subcategories. -/
def claim_3 : Prop :=
  ∀ (A : Type 1) [Category.{0} A] [Abelian A] (Y : ObjectProperty A) [Y.IsSerreClass],
    ((rightPerp Y).ι ⋙ Y.isoModSerre.Q).Full ∧
    ((rightPerp Y).ι ⋙ Y.isoModSerre.Q).Faithful ∧
    ((leftPerp Y).ι ⋙ Y.isoModSerre.Q).Full ∧
    ((leftPerp Y).ι ⋙ Y.isoModSerre.Q).Faithful ∧
    (((rightPerp Y).ι ⋙ Y.isoModSerre.Q).IsEquivalence ↔ IsLocalising Y) ∧
    (∀ (jR : Y.isoModSerre.Localization ⥤ A), Nonempty (Y.isoModSerre.Q ⊣ jR) →
      ∃ jR' : Y.isoModSerre.Localization ⥤ (rightPerp Y).FullSubcategory,
        Nonempty (jR' ⋙ (rightPerp Y).ι ≅ jR) ∧
        Nonempty (jR' ⋙ (rightPerp Y).ι ⋙ Y.isoModSerre.Q ≅ 𝟭 _) ∧
        Nonempty (((rightPerp Y).ι ⋙ Y.isoModSerre.Q) ⋙ jR' ≅ 𝟭 _)) ∧
    (((leftPerp Y).ι ⋙ Y.isoModSerre.Q).IsEquivalence ↔ IsColocalising Y) ∧
    (∀ (jL : Y.isoModSerre.Localization ⥤ A), Nonempty (jL ⊣ Y.isoModSerre.Q) →
      ∃ jL' : Y.isoModSerre.Localization ⥤ (leftPerp Y).FullSubcategory,
        Nonempty (jL' ⋙ (leftPerp Y).ι ≅ jL) ∧
        Nonempty (jL' ⋙ (leftPerp Y).ι ⋙ Y.isoModSerre.Q ≅ 𝟭 _) ∧
        Nonempty (((leftPerp Y).ι ⋙ Y.isoModSerre.Q) ⋙ jL' ≅ 𝟭 _))

/-- Proposition 2.7: Fundamental properties (i)-(iv) of a recollement R(B, A, C). -/
def claim_4 : Prop :=
  ∀ (B A C : Type 1) [Category.{0} B] [Category.{0} A] [Category.{0} C]
    [Abelian B] [Abelian A] [Abelian C] (R : Recollement B A C),
    (PreservesFiniteLimits R.iLowerStar ∧ PreservesFiniteColimits R.iLowerStar ∧
     PreservesFiniteLimits R.jStar ∧ PreservesFiniteColimits R.jStar) ∧
    ((∀ X : C, IsZero (R.iStar.obj (R.jShriek.obj X))) ∧
     (∀ X : C, IsZero (R.iShriek.obj (R.jLowerStar.obj X))) ∧
     Nonempty (R.jShriek ⋙ R.jStar ≅ 𝟭 C) ∧
     Nonempty (R.jLowerStar ⋙ R.jStar ≅ 𝟭 C) ∧
     Nonempty (R.iLowerStar ⋙ R.iShriek ≅ 𝟭 B) ∧
     Nonempty (R.iLowerStar ⋙ R.iStar ≅ 𝟭 B)) ∧
    (∃ (_ : R.iLowerStar.essImage.IsSerreClass),
      R.jStar.IsLocalization R.iLowerStar.essImage.isoModSerre ∧
      Nonempty (C ≌ R.iLowerStar.essImage.isoModSerre.Localization) ∧
      IsBilocalising R.iLowerStar.essImage) ∧
    (∀ M : A,
      (∃ (B1 : B) (f1 : R.iLowerStar.obj B1 ⟶ R.jShriek.obj (R.jStar.obj M))
         (h1 : f1 ≫ R.adjJLeft.counit.app M = 0)
         (h2 : R.adjJLeft.counit.app M ≫ R.adjILeft.unit.app M = 0),
        Mono f1 ∧
        (ShortComplex.mk f1 (R.adjJLeft.counit.app M) h1).Exact ∧
        (ShortComplex.mk (R.adjJLeft.counit.app M) (R.adjILeft.unit.app M) h2).Exact ∧
        Epi (R.adjILeft.unit.app M)) ∧
      (∃ (B2 : B) (g2 : R.jLowerStar.obj (R.jStar.obj M) ⟶ R.iLowerStar.obj B2)
         (h1 : R.adjIRight.counit.app M ≫ R.adjJRight.unit.app M = 0)
         (h2 : R.adjJRight.unit.app M ≫ g2 = 0),
        Mono (R.adjIRight.counit.app M) ∧
        (ShortComplex.mk (R.adjIRight.counit.app M) (R.adjJRight.unit.app M) h1).Exact ∧
        (ShortComplex.mk (R.adjJRight.unit.app M) g2 h2).Exact ∧
        Epi g2))

/-- Proposition 3.1: Bijections between TTF-triples, left exact product-preserving radicals, and right exact coproduct-preserving coradicals. -/
def claim_5 : Prop :=
  ∀ (A : Type 1) [Category.{0} A] [Abelian A] [WellPowered.{0} A]
    [HasLimits A] [HasColimits A],
    Nonempty (TTFTripleType A ≃ LeftExactProdRadicalType A) ∧
    Nonempty (TTFTripleType A ≃ RightExactCoprodCoradicalType A)

/-- Lemma 3.2: Localising/colocalising TTF-classes vs strongly hereditary/cohereditary torsion pairs. -/
def claim_6 : Prop :=
  ∀ (A : Type 1) [Category.{0} A] [Abelian A] (X Y Z : ObjectProperty A),
    IsTTFTriple X Y Z →
    ∃ (_ : Y.IsSerreClass),
      (IsLocalising Y ↔ IsStronglyHereditary Y Z) ∧
      (IsColocalising Y ↔ IsStronglyCohereditary X Y)

/-- Lemma 4.2: Equivalence of recollements iff exact equivalences (Phi, Psi, Theta) commuting with all six functors. -/
def claim_7 : Prop :=
  ∀ (B A C B' A' C' : Type 1)
    [Category.{0} B] [Category.{0} A] [Category.{0} C] [Abelian B] [Abelian A] [Abelian C]
    [Category.{0} B'] [Category.{0} A'] [Category.{0} C'] [Abelian B'] [Abelian A'] [Abelian C']
    (R : Recollement B A C) (R' : Recollement B' A' C'),
    RecollementEquiv R R' ↔
      ∃ (Φ : A ≌ A') (Ψ : B ≌ B') (Θ : C ≌ C'),
        PreservesFiniteLimits Φ.functor ∧ PreservesFiniteColimits Φ.functor ∧
        PreservesFiniteLimits Ψ.functor ∧ PreservesFiniteColimits Ψ.functor ∧
        PreservesFiniteLimits Θ.functor ∧ PreservesFiniteColimits Θ.functor ∧
        Nonempty (R.iStar ⋙ Ψ.functor ≅ Φ.functor ⋙ R'.iStar) ∧
        Nonempty (R.iLowerStar ⋙ Φ.functor ≅ Ψ.functor ⋙ R'.iLowerStar) ∧
        Nonempty (R.iShriek ⋙ Ψ.functor ≅ Φ.functor ⋙ R'.iShriek) ∧
        Nonempty (R.jShriek ⋙ Φ.functor ≅ Θ.functor ⋙ R'.jShriek) ∧
        Nonempty (R.jStar ⋙ Θ.functor ≅ Φ.functor ⋙ R'.jStar) ∧
        Nonempty (R.jLowerStar ⋙ Φ.functor ≅ Θ.functor ⋙ R'.jLowerStar)

/-- Theorem 4.3 (as printed with Definition 4.1): Bijections between recollement equivalence classes, strong TTF-triples, bilocalising TTF-classes, and bilocalising Serre subcategories. -/
def claim_8 : Prop :=
  ∀ (A : Type 1) [Category.{0} A] [Abelian A],
    Nonempty (RecollementClasses A ≃ StrongTTFTripleType A) ∧
    Nonempty (RecollementClasses A ≃ BilocalisingTTFClassType A) ∧
    Nonempty (RecollementClasses A ≃ BilocalisingSerreType A)

/-- Corollary 4.4 (as printed with Definition 4.1): For A with enough projectives and injectives, recollement equivalence classes are in bijection with TTF-triples. -/
def claim_9 : Prop :=
  ∀ (A : Type 1) [Category.{0} A] [Abelian A] [EnoughProjectives A] [EnoughInjectives A],
    Nonempty (RecollementClasses A ≃ TTFTripleType A)

/-- Corollary 4.5: Equivalences induced by j^* on Giraud, Co-Giraud, and Ker i^* cap Ker i^! subcategories. -/
def claim_10 : Prop :=
  ∀ (B A C : Type 1) [Category.{0} B] [Category.{0} A] [Category.{0} C]
    [Abelian B] [Abelian A] [Abelian C] (R : Recollement B A C),
    ∃ (_ : R.iLowerStar.essImage.IsSerreClass),
      let Y := R.iLowerStar.essImage
      let G : ObjectProperty A := fun M => R.iShriek.kernel M ∧ IsDivisible Y M
      let H : ObjectProperty A := fun M => R.iStar.kernel M ∧ IsCodivisible Y M
      let K : ObjectProperty A := fun M => R.iStar.kernel M ∧ R.iShriek.kernel M
      (rightPerp Y = G ∧ G = R.jLowerStar.essImage ∧
        ((rightPerp Y).ι ⋙ Y.isoModSerre.Q).IsEquivalence) ∧
      (leftPerp Y = H ∧ H = R.jShriek.essImage ∧
        ((leftPerp Y).ι ⋙ Y.isoModSerre.Q).IsEquivalence) ∧
      (K.ι ⋙ Y.isoModSerre.Q).IsEquivalence

/-- Proposition 5.1: Every bireflective Serre subcategory of Mod-A is Im f_* for f : A -> A/I with I^2 = I. -/
def claim_11 : Prop :=
  ∀ (A : Type) [Ring A] (Y : ObjectProperty (ModuleCat.{0} Aᵐᵒᵖ)) [Y.IsSerreClass],
    Y.ι.IsRightAdjoint → Y.ι.IsLeftAdjoint →
    ∃ (I : TwoSidedIdeal A), twoSidedIdealMul I I = I ∧
      Y = (ModuleCat.restrictScalars (RingHom.op I.ringCon.mk')).essImage

/-- Proposition 5.2 (as printed with Definition 4.1): Bijection between recollement equivalence classes of Mod-A, TTF-triples in Mod-A, and idempotent ideals of A. -/
def claim_12 : Prop :=
  ∀ (A : Type) [Ring A],
    Nonempty (RecollementClasses (ModuleCat.{0} Aᵐᵒᵖ) ≃ TTFTripleType (ModuleCat.{0} Aᵐᵒᵖ)) ∧
    Nonempty (TTFTripleType (ModuleCat.{0} Aᵐᵒᵖ) ≃ IdempotentIdeal A)

/-- Theorem 5.3: Recollement of Mod-A is by module categories iff equivalent to one induced by an idempotent of a Morita equivalent ring S. -/
def claim_13 : Prop :=
  ∀ (A : Type) [Ring A] (B C : Type 1) [Category.{0} B] [Category.{0} C] [Abelian B] [Abelian C]
    (R : Recollement B (ModuleCat.{0} Aᵐᵒᵖ) C),
    IsRecollementByMod R ↔
      ∃ (S : Type) (_ : Ring S) (e : S) (he : e * e = e),
        Nonempty (ModuleCat.{0} Aᵐᵒᵖ ≌ ModuleCat.{0} Sᵐᵒᵖ) ∧
        EquivToIdempotentRecollement R S e he

/-- Corollary 5.4: For a semiperfect ring A, a recollement of Mod-A is by module categories iff its associated idempotent ideal I is generated by an idempotent element. -/
def claim_14 : Prop :=
  ∀ (A : Type) [Ring A], IsSemiperfectRing A →
    ∀ (B C : Type 1) [Category.{0} B] [Category.{0} C] [Abelian B] [Abelian C]
      (R : Recollement B (ModuleCat.{0} Aᵐᵒᵖ) C)
      (I : TwoSidedIdeal A), twoSidedIdealMul I I = I →
      R.jStar.kernel = annihilatedByIdeal A I →
      (IsRecollementByMod R ↔ ∃ e : A, e * e = e ∧ I = TwoSidedIdeal.span {e})

/-- Corollary 5.5: For a semiprimary ring A, every recollement of Mod-A is equivalent to one induced by an idempotent element of A (and hence by module categories). -/
def claim_15 : Prop :=
  ∀ (A : Type) [Ring A] [IsSemiprimaryRing A]
    (B C : Type 1) [Category.{0} B] [Category.{0} C] [Abelian B] [Abelian C]
    (R : Recollement B (ModuleCat.{0} Aᵐᵒᵖ) C),
    (∃ (e : A) (he : e * e = e), EquivToIdempotentRecollement R A e he) ∧
    IsRecollementByMod R

/- ===================== PROOFS: BATCH 1 (claims 1, 2, 11) ===================== -/

lemma torsionTheory_of_isTorsionPair {A : Type*} [Category* A] [Abelian A]
    {X Y : ObjectProperty A} (h : IsTorsionPair X Y) : Abelian.TorsionTheory X Y := by
  rcases h with ⟨hXiso, hYiso, hhom, hses⟩
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · intro M hM
    obtain ⟨S, rfl, hS, h1, h3⟩ := hses M
    have hg0 : S.g = 0 := hM S.g h3
    have : Epi S.g := hS.epi_g
    have hzero3 : IsZero S.X₃ := IsZero.of_epi_eq_zero S.g hg0
    have : IsIso S.f := by
      have : Mono S.f := hS.mono_f
      have : Epi S.f := by
        rw [Preadditive.epi_iff_cancel_zero]
        intro Z k hk
        obtain ⟨l, hl⟩ := Cofork.IsColimit.desc' hS.gIsCokernel k (by simpa using hk)
        rw [← hl, hzero3.eq_zero_of_src l, comp_zero]
      exact isIso_of_mono_of_epi S.f
    exact hXiso.of_iso (asIso S.f) h1
  · intro M hM N f hN
    exact hhom M N hM hN f
  · intro M hM
    obtain ⟨S, rfl, hS, h1, h3⟩ := hses M
    have hf0 : S.f = 0 := hM S.f h1
    have : Mono S.f := hS.mono_f
    have hzero1 : IsZero S.X₁ := IsZero.of_mono_eq_zero S.f hf0
    have : IsIso S.g := by
      have : Epi S.g := hS.epi_g
      have : Mono S.g := by
        rw [Preadditive.mono_iff_cancel_zero]
        intro Z k hk
        obtain ⟨l, hl⟩ := Fork.IsLimit.lift' hS.fIsKernel k (by simpa using hk)
        rw [← hl, hzero1.eq_zero_of_tgt l, zero_comp]
      exact isIso_of_mono_of_epi S.g
    exact hYiso.of_iso (asIso S.g).symm h3
  · intro N hN M f hM
    exact hhom M N hM hN f

lemma isTorsionPair_rightOrthogonal_of_isTorsionClass {A : Type 1} [Category.{0} A] [Abelian A]
    [WellPowered.{0} A] [HasLimits A] [HasColimits A]
    (X : ObjectProperty A) [Abelian.IsTorsionClass X] :
    IsTorsionPair X X.rightOrthogonal := by
  refine ⟨inferInstance, inferInstance, fun M N hM hN f => hN f hM, fun M => ?_⟩
  let Sset : Set (Subobject M) := {C : Subobject M | X (C : A)}
  let B : Subobject M := Subobject.sSup.{0} Sset
  refine ⟨ShortComplex.mk B.arrow (cokernel.π B.arrow) (cokernel.condition B.arrow), rfl,
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }, ?_, ?_⟩
  · exact X.prop_subobjectSSup.{0} Sset (fun _ hC => hC)
  · exact ObjectProperty.rightOrthogonal_cokernel_sSup.{0} X M

lemma isTorsionPair_leftOrthogonal_of_isTorsionFreeClass {A : Type 1} [Category.{0} A] [Abelian A]
    [WellPowered.{0} A] [HasLimits A] [HasColimits A]
    (Y : ObjectProperty A) [Abelian.IsTorsionFreeClass Y] :
    IsTorsionPair Y.leftOrthogonal Y := by
  have : Abelian.IsTorsionClass Y.op := inferInstance
  have : WellPowered.{0} Aᵒᵖ := inferInstance
  refine ⟨inferInstance, inferInstance, fun M N hM hN f => hM f hN, fun M => ?_⟩
  let Sset : Set (Subobject (Opposite.op M)) := {C : Subobject (Opposite.op M) | Y.op (C : Aᵒᵖ)}
  let B : Subobject (Opposite.op M) := Subobject.sSup.{0} Sset
  let Sop : ShortComplex Aᵒᵖ := ShortComplex.mk B.arrow (cokernel.π B.arrow) (cokernel.condition B.arrow)
  have hSop : Sop.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
  have hB : Y.op (B : Aᵒᵖ) :=
    Y.op.prop_subobjectSSup.{0} Sset (fun _ hC => hC)
  have hCok : Y.op.rightOrthogonal (cokernel B.arrow) :=
    ObjectProperty.rightOrthogonal_cokernel_sSup.{0} Y.op (Opposite.op M)
  refine ⟨Sop.unop, rfl, hSop.unop, ?_, hB⟩
  have hEq : Y.op.rightOrthogonal.unop = Y.leftOrthogonal := (ObjectProperty.leftOrthogonal_unop Y.op).symm
  rw [← hEq]
  exact hCok

theorem prove_claim_1 : claim_1 := by
  intro A _ _ _ _ _ X hXiso
  constructor
  · constructor
    · rintro ⟨Y, hXY⟩
      have : Abelian.IsTorsionClass X := (torsionTheory_of_isTorsionPair hXY).isTorsionClass
      exact (Abelian.isTorsionClass_iff_of_wellPowered.{0} X).mp inferInstance
    · intro hcl
      have : Abelian.IsTorsionClass X := (Abelian.isTorsionClass_iff_of_wellPowered.{0} X).mpr hcl
      exact ⟨X.rightOrthogonal, isTorsionPair_rightOrthogonal_of_isTorsionClass X⟩
  · constructor
    · rintro ⟨X', hXY⟩
      have : Abelian.IsTorsionFreeClass X := (torsionTheory_of_isTorsionPair hXY).isTorsionFreeClass
      exact (Abelian.isTorsionFreeClass_iff_of_wellPowered.{0} X).mp inferInstance
    · intro hcl
      have : Abelian.IsTorsionFreeClass X := (Abelian.isTorsionFreeClass_iff_of_wellPowered.{0} X).mpr hcl
      exact ⟨X.leftOrthogonal, isTorsionPair_leftOrthogonal_of_isTorsionFreeClass X⟩

/- -------- Helpers for Theorem 2.3 (Jans) and Proposition 5.1 -------- -/

lemma twoSidedIdealMul_le_left {R : Type*} [Ring R] (I J : TwoSidedIdeal R) :
    twoSidedIdealMul I J ≤ I := by
  rw [twoSidedIdealMul, TwoSidedIdeal.span_le]
  rintro z ⟨x, hx, y, _, rfl⟩
  exact I.mul_mem_right x y hx

lemma twoSidedIdealMul_le_right {R : Type*} [Ring R] (I J : TwoSidedIdeal R) :
    twoSidedIdealMul I J ≤ J := by
  rw [twoSidedIdealMul, TwoSidedIdeal.span_le]
  rintro z ⟨x, _, y, hy, rfl⟩
  exact J.mul_mem_left x y hy

lemma mul_mem_twoSidedIdealMul {R : Type*} [Ring R] {I J : TwoSidedIdeal R}
    {x y : R} (hx : x ∈ I) (hy : y ∈ J) : x * y ∈ twoSidedIdealMul I J :=
  TwoSidedIdeal.subset_span ⟨x, hx, y, hy, rfl⟩

/-- Submodule M * I of a right A-module M for a two-sided ideal I of A. -/
def smulIdealSubmodule {A : Type} [Ring A] (I : TwoSidedIdeal A) (M : ModuleCat.{0} Aᵐᵒᵖ) :
    Submodule Aᵐᵒᵖ M :=
  Submodule.span Aᵐᵒᵖ { z : M | ∃ x ∈ I, ∃ m : M, z = MulOpposite.op x • m }

/-- Submodule { m in M | m * I = 0 } of a right A-module M. -/
def annIdealSubmodule {A : Type} [Ring A] (I : TwoSidedIdeal A) (M : ModuleCat.{0} Aᵐᵒᵖ) :
    Submodule Aᵐᵒᵖ M where
  carrier := { m : M | ∀ x ∈ I, MulOpposite.op x • m = 0 }
  add_mem' ha hb x hx := by rw [smul_add, ha x hx, hb x hx, add_zero]
  zero_mem' x _ := smul_zero _
  smul_mem' r m hm x hx := by
    rw [← MulOpposite.op_unop r, ← mul_smul, ← MulOpposite.op_mul]
    exact hm (r.unop * x) (I.mul_mem_left r.unop x hx)

lemma shortExact_submodule_quotient {R : Type} [Ring R] (M : ModuleCat.{0} R) (N : Submodule R M) :
    (ShortComplex.mk (ModuleCat.ofHom N.subtype) (ModuleCat.ofHom N.mkQ)
      (by ext x; exact Submodule.Quotient.mk_eq_zero N |>.mpr x.2)).ShortExact := by
  refine
    { exact := by
        rw [ShortComplex.moduleCat_exact_iff]
        intro x hx
        have hx' : x ∈ N := (Submodule.Quotient.mk_eq_zero N).mp hx
        exact ⟨⟨x, hx'⟩, rfl⟩
      mono_f := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
      epi_g := (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective N) }

def idealToX {A : Type} [Ring A] (I : TwoSidedIdeal A) : ObjectProperty (ModuleCat.{0} Aᵐᵒᵖ) :=
  fun M => smulIdealSubmodule I M = ⊤

def idealToZ {A : Type} [Ring A] (I : TwoSidedIdeal A) : ObjectProperty (ModuleCat.{0} Aᵐᵒᵖ) :=
  fun M => annIdealSubmodule I M = ⊥

lemma idealToX_closedIso {A : Type} [Ring A] (I : TwoSidedIdeal A) :
    (idealToX I).IsClosedUnderIsomorphisms where
  of_iso {M N} e hM := by
    rw [idealToX, eq_top_iff] at hM ⊢
    intro n _
    have hm : e.inv.hom n ∈ smulIdealSubmodule I M := hM trivial
    have hmap : Submodule.map e.hom.hom (smulIdealSubmodule I M) ≤ smulIdealSubmodule I N := by
      rw [Submodule.map_le_iff_le_comap, smulIdealSubmodule, Submodule.span_le]
      rintro z ⟨x, hx, m, rfl⟩
      change e.hom.hom (MulOpposite.op x • m) ∈ smulIdealSubmodule I N
      rw [map_smul]
      exact Submodule.subset_span ⟨x, hx, e.hom.hom m, rfl⟩
    have heq : e.hom.hom (e.inv.hom n) = n := by
      have := congrArg (fun f : N ⟶ N => f.hom n) e.inv_hom_id
      simpa using this
    rw [← heq]
    exact hmap (Submodule.mem_map_of_mem hm)

lemma annihilatedByIdeal_closedIso {A : Type} [Ring A] (I : TwoSidedIdeal A) :
    (annihilatedByIdeal A I).IsClosedUnderIsomorphisms where
  of_iso {M N} e hM n x hx := by
    have h1 : MulOpposite.op x • e.inv.hom n = 0 := hM (e.inv.hom n) x hx
    have h2 : e.hom.hom (MulOpposite.op x • e.inv.hom n) = 0 := by rw [h1, map_zero]
    rw [map_smul] at h2
    have heq : e.hom.hom (e.inv.hom n) = n := by
      have := congrArg (fun f : N ⟶ N => f.hom n) e.inv_hom_id
      simpa using this
    rwa [heq] at h2

lemma idealToZ_closedIso {A : Type} [Ring A] (I : TwoSidedIdeal A) :
    (idealToZ I).IsClosedUnderIsomorphisms where
  of_iso {M N} e hM := by
    rw [idealToZ, eq_bot_iff] at hM ⊢
    intro n hn
    have hm : e.inv.hom n ∈ annIdealSubmodule I M := by
      intro x hx
      rw [← map_smul, hn x hx, map_zero]
    have hm0 : e.inv.hom n = 0 := hM hm
    have heq : e.hom.hom (e.inv.hom n) = n := by
      have := congrArg (fun f : N ⟶ N => f.hom n) e.inv_hom_id
      simpa using this
    rw [← heq, hm0, map_zero]
    rfl

lemma isTTFTriple_of_idempotentIdeal {A : Type} [Ring A] (I : IdempotentIdeal A) :
    IsTTFTriple (idealToX I.1) (annihilatedByIdeal A I.1) (idealToZ I.1) := by
  constructor
  · refine ⟨idealToX_closedIso I.1, annihilatedByIdeal_closedIso I.1, ?_, ?_⟩
    · intro M N hM hN f
      ext m
      have hm : m ∈ smulIdealSubmodule I.1 M := by rw [hM]; trivial
      have hle : smulIdealSubmodule I.1 M ≤ LinearMap.ker f.hom := by
        rw [smulIdealSubmodule, Submodule.span_le]
        rintro z ⟨x, hx, m', rfl⟩
        change f.hom (MulOpposite.op x • m') = 0
        rw [map_smul]
        exact hN (f.hom m') x hx
      exact hle hm
    · intro M
      let MI := smulIdealSubmodule I.1 M
      refine ⟨ShortComplex.mk (ModuleCat.ofHom MI.subtype) (ModuleCat.ofHom MI.mkQ)
        (by ext x; exact (Submodule.Quotient.mk_eq_zero MI).mpr x.2),
        rfl, shortExact_submodule_quotient M MI, ?_, ?_⟩
      · -- Show smulIdealSubmodule I.1 (ModuleCat.of Aᵐᵒᵖ MI) = ⊤
        rw [idealToX, eq_top_iff]
        rintro ⟨m, hm⟩ _
        -- Prove every element of MI lies in the image of smulIdealSubmodule I.1 MI under MI.subtype
        have hsub : MI ≤ Submodule.map MI.subtype (smulIdealSubmodule I.1 (ModuleCat.of Aᵐᵒᵖ MI)) := by
          change Submodule.span Aᵐᵒᵖ _ ≤ _
          rw [Submodule.span_le]
          rintro z ⟨x, hx, n, rfl⟩
          have hx2 : x ∈ twoSidedIdealMul I.1 I.1 := by rw [I.2]; exact hx
          change MulOpposite.op x • n ∈ Submodule.map MI.subtype (smulIdealSubmodule I.1 (ModuleCat.of Aᵐᵒᵖ MI))
          refine TwoSidedIdeal.span_induction
            (p := fun w _ => ∀ u : M, MulOpposite.op w • u ∈
              Submodule.map MI.subtype (smulIdealSubmodule I.1 (ModuleCat.of Aᵐᵒᵖ MI)))
            ?_ ?_ ?_ ?_ ?_ ?_ hx2 n
          · rintro w ⟨a, ha, b, hb, rfl⟩ u
            have hau : MulOpposite.op a • u ∈ MI := Submodule.subset_span ⟨a, ha, u, rfl⟩
            refine ⟨⟨MulOpposite.op b • (MulOpposite.op a • u),
              MI.smul_mem (MulOpposite.op b) hau⟩, ?_, ?_⟩
            · exact Submodule.subset_span ⟨b, hb, ⟨MulOpposite.op a • u, hau⟩, rfl⟩
            · simp [MulOpposite.op_mul, mul_smul]
          · intro u; simp
          · intro w1 w2 _ _ h1 h2 u
            rw [MulOpposite.op_add, add_smul]
            exact Submodule.add_mem _ (h1 u) (h2 u)
          · intro w _ hw u
            rw [MulOpposite.op_neg, neg_smul]
            exact Submodule.neg_mem _ (hw u)
          · intro r w _ hw u
            rw [MulOpposite.op_mul, mul_smul]
            exact hw (MulOpposite.op r • u)
          · intro r w _ hw u
            rw [MulOpposite.op_mul, mul_smul]
            exact Submodule.smul_mem _ (MulOpposite.op r) (hw u)
        obtain ⟨y, hy, hyeq⟩ := hsub hm
        have : y = ⟨m, hm⟩ := Subtype.ext hyeq
        rwa [← this]
      · intro q x hx
        induction q using Submodule.Quotient.induction_on with
        | H m =>
          change Submodule.Quotient.mk (MulOpposite.op x • m) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact Submodule.subset_span ⟨x, hx, m, rfl⟩
  · refine ⟨annihilatedByIdeal_closedIso I.1, idealToZ_closedIso I.1, ?_, ?_⟩
    · intro M N hM hN f
      ext m
      have hmem : f.hom m ∈ annIdealSubmodule I.1 N := by
        intro x hx
        rw [← map_smul, hM m x hx, map_zero]
      rw [idealToZ, eq_bot_iff] at hN
      exact hN hmem
    · intro M
      let YM := annIdealSubmodule I.1 M
      refine ⟨ShortComplex.mk (ModuleCat.ofHom YM.subtype) (ModuleCat.ofHom YM.mkQ)
        (by ext x; exact (Submodule.Quotient.mk_eq_zero YM).mpr x.2),
        rfl, shortExact_submodule_quotient M YM, ?_, ?_⟩
      · rintro ⟨m, hm⟩ x hx
        exact Subtype.ext (hm x hx)
      · rw [idealToZ, eq_bot_iff]
        intro q hq
        induction q using Submodule.Quotient.induction_on with
        | H m =>
          change Submodule.Quotient.mk m = 0
          rw [Submodule.Quotient.mk_eq_zero]
          intro z hz
          have hz2 : z ∈ twoSidedIdealMul I.1 I.1 := by rw [I.2]; exact hz
          refine TwoSidedIdeal.span_induction
            (p := fun w _ => ∀ u : M, (∀ x ∈ I.1, MulOpposite.op x • u ∈ YM) → MulOpposite.op w • u = 0)
            ?_ ?_ ?_ ?_ ?_ ?_ hz2 m (fun x hx => (Submodule.Quotient.mk_eq_zero YM).mp (hq x hx))
          · rintro w ⟨a, ha, b, hb, rfl⟩ u hu
            rw [MulOpposite.op_mul, mul_smul]
            exact hu a ha b hb
          · intro u _; simp
          · intro w1 w2 _ _ h1 h2 u hu
            rw [MulOpposite.op_add, add_smul, h1 u hu, h2 u hu, add_zero]
          · intro w _ hw u hu
            rw [MulOpposite.op_neg, neg_smul, hw u hu, neg_zero]
          · intro r w _ hw u hu
            rw [MulOpposite.op_mul, mul_smul]
            refine hw (MulOpposite.op r • u) (fun x hx => ?_)
            rw [← mul_smul, ← MulOpposite.op_mul]
            exact hu (r * x) (I.1.mul_mem_left r x hx)
          · intro r w _ hw u hu
            rw [MulOpposite.op_mul, mul_smul, hw u hu, smul_zero]

lemma exists_idempotentIdeal_of_ttfTriple {A : Type} [Ring A]
    {X Y Z : ObjectProperty (ModuleCat.{0} Aᵐᵒᵖ)} (h : IsTTFTriple X Y Z) :
    ∃ I : IdempotentIdeal A, Y = annihilatedByIdeal A I.1 := by
  have hXY := torsionTheory_of_isTorsionPair h.1
  have hYZ := torsionTheory_of_isTorsionPair h.2
  let Rmod : ModuleCat.{0} Aᵐᵒᵖ := ModuleCat.of Aᵐᵒᵖ A
  obtain ⟨S, hSX2, hS, hX1, hY3⟩ := h.1.2.2.2 Rmod
  -- S.X₂ = Rmod; transfer along eqToIso if needed, or subst hSX2
  let e2 : S.X₂ ≅ Rmod := eqToIso hSX2
  let f : S.X₁ ⟶ Rmod := S.f ≫ e2.hom
  let g : Rmod ⟶ S.X₃ := e2.inv ≫ S.g
  have hfg : f ≫ g = 0 := by simp [f, g]
  have hker_eq_range : ∀ a : A, g.hom a = 0 ↔ ∃ x : S.X₁, f.hom x = a := by
    intro a
    constructor
    · intro ha
      have ha' : S.g.hom (e2.inv.hom a) = 0 := ha
      obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff S).mp hS.exact (e2.inv.hom a) ha'
      refine ⟨x, ?_⟩
      change e2.hom.hom (S.f.hom x) = a
      rw [hx]
      have := congrArg (fun k : Rmod ⟶ Rmod => k.hom a) e2.inv_hom_id
      simpa using this
    · rintro ⟨x, rfl⟩
      have := congrArg (fun k : S.X₁ ⟶ S.X₃ => k.hom x) hfg
      simpa using this
  have hker_left : ∀ (r a : A), g.hom a = 0 → g.hom (r * a) = 0 := by
    intro r a ha
    obtain ⟨x, rfl⟩ := (hker_eq_range a).mp ha
    let Lr : Rmod ⟶ Rmod := ModuleCat.ofHom
      { toFun := fun b => r * b
        map_add' := fun b c => mul_add r b c
        map_smul' := fun s b => by
          change r * (b * s.unop) = (r * b) * s.unop
          exact (mul_assoc r b s.unop).symm }
    have h0 : f ≫ Lr ≫ g = 0 := h.1.2.2.1 S.X₁ S.X₃ hX1 hY3 (f ≫ Lr ≫ g)
    have := congrArg (fun k : S.X₁ ⟶ S.X₃ => k.hom x) h0
    simpa [Lr] using this
  have hker_right : ∀ (a r : A), g.hom a = 0 → g.hom (a * r) = 0 := by
    intro a r ha
    change g.hom (MulOpposite.op r • a) = 0
    rw [map_smul, ha, smul_zero]
  let I : TwoSidedIdeal A := TwoSidedIdeal.mk'
    { a : A | g.hom a = 0 }
    (map_zero g.hom)
    (fun {x y} hx hy => by change g.hom (x + y) = 0; rw [map_add, hx, hy, add_zero])
    (fun {x} hx => by change g.hom (-x) = 0; rw [map_neg, hx, neg_zero])
    (fun {r a} ha => hker_left r a ha)
    (fun {a r} ha => hker_right a r ha)
  have hmemI : ∀ a : A, a ∈ I ↔ g.hom a = 0 := fun a => TwoSidedIdeal.mem_mk' _ _ _ _ _ _ a
  have hY_eq : Y = annihilatedByIdeal A I := by
    ext M
    constructor
    · intro hM m a ha
      obtain ⟨x, rfl⟩ := (hker_eq_range a).mp ((hmemI a).mp ha)
      let ev : Rmod ⟶ M := ModuleCat.ofHom
        { toFun := fun b => MulOpposite.op b • m
          map_add' := fun b c => by rw [MulOpposite.op_add, add_smul]
          map_smul' := fun s b => by
            change MulOpposite.op (b * s.unop) • m = s • (MulOpposite.op b • m)
            rw [MulOpposite.op_mul, mul_smul]; rfl }
      have h0 : f ≫ ev = 0 := h.1.2.2.1 S.X₁ M hX1 hM (f ≫ ev)
      have := congrArg (fun k : S.X₁ ⟶ M => k.hom x) h0
      simpa [ev] using this
    · intro hM
      rw [← hYZ.leftOrthogonal_eq, ObjectProperty.leftOrthogonal_iff]
      intro N k hN
      have hsurj : Function.Surjective g.hom := by
        have : Epi S.g := hS.epi_g
        have : Epi g := epi_comp e2.inv S.g
        exact (ModuleCat.epi_iff_surjective g).mp inferInstance
      ext m
      have hm_kill : ∀ a : A, g.hom a = 0 → MulOpposite.op a • m = 0 :=
        fun a ha => hM m a ((hmemI a).mpr ha)
      have hwell : ∀ a b : A, g.hom a = g.hom b → MulOpposite.op a • m = MulOpposite.op b • m := by
        intro a b hab
        have hsub : g.hom (a - b) = 0 := by rw [map_sub, hab, sub_self]
        have h0 := hm_kill (a - b) hsub
        rw [MulOpposite.op_sub, sub_smul, sub_eq_zero] at h0
        exact h0
      let φ : S.X₃ ⟶ M := ModuleCat.ofHom
        { toFun := fun y => MulOpposite.op (hsurj y).choose • m
          map_add' := fun y1 y2 => by
            rw [← add_smul, ← MulOpposite.op_add]
            apply hwell
            rw [map_add, (hsurj y1).choose_spec, (hsurj y2).choose_spec, (hsurj (y1 + y2)).choose_spec]
          map_smul' := fun r y => by
            change MulOpposite.op (hsurj (r • y)).choose • m = r • (MulOpposite.op (hsurj y).choose • m)
            have hr : r • (MulOpposite.op (hsurj y).choose • m) =
                MulOpposite.op ((hsurj y).choose * r.unop) • m := by
              rw [← mul_smul, MulOpposite.op_mul, MulOpposite.op_unop]
            rw [hr]
            apply hwell
            have h1 : g.hom ((hsurj y).choose * r.unop) = r • g.hom (hsurj y).choose := by
              change g.hom (r • (hsurj y).choose) = r • g.hom (hsurj y).choose
              exact map_smul g.hom r (hsurj y).choose
            rw [(hsurj (r • y)).choose_spec, h1, (hsurj y).choose_spec] }
      have hφk : φ ≫ k = 0 := h.2.2.2.1 S.X₃ N hY3 hN (φ ≫ k)
      have h1 := congrArg (fun l : S.X₃ ⟶ N => l.hom (g.hom 1)) hφk
      have hφ1 : φ.hom (g.hom 1) = m := by
        change MulOpposite.op (hsurj (g.hom 1)).choose • m = m
        rw [hwell (hsurj (g.hom 1)).choose 1 (hsurj (g.hom 1)).choose_spec]
        simp
      simpa [hφ1] using h1
  have hI2 : twoSidedIdealMul I I = I := by
    refine le_antisymm (twoSidedIdealMul_le_left I I) ?_
    intro a ha
    let I2 := twoSidedIdealMul I I
    let Isub : Submodule Aᵐᵒᵖ Rmod :=
      { carrier := { x : A | x ∈ I }
        add_mem' := fun hx hy => I.add_mem hx hy
        zero_mem' := I.zero_mem
        smul_mem' := fun r x hx => I.mul_mem_right x r.unop hx }
    let I2sub : Submodule Aᵐᵒᵖ Isub :=
      { carrier := { x : Isub | x.1 ∈ I2 }
        add_mem' := fun hx hy => I2.add_mem hx hy
        zero_mem' := I2.zero_mem
        smul_mem' := fun r x hx => I2.mul_mem_right x.1 r.unop hx }
    let Qmod : ModuleCat.{0} Aᵐᵒᵖ := ModuleCat.of Aᵐᵒᵖ (Isub ⧸ I2sub)
    have hQann : annihilatedByIdeal A I Qmod := by
      intro q b hb
      induction q using Submodule.Quotient.induction_on with
      | H x =>
        change (Submodule.Quotient.mk (⟨x.1 * b, I.mul_mem_right x.1 b x.2⟩ : Isub) : Isub ⧸ I2sub) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact mul_mem_twoSidedIdealMul x.2 hb
    have hQY : Y Qmod := by rw [hY_eq]; exact hQann
    let ψ : S.X₁ ⟶ Qmod := ModuleCat.ofHom
      { toFun := fun x => Submodule.Quotient.mk (⟨f.hom x, (hmemI (f.hom x)).mpr ((hker_eq_range (f.hom x)).mpr ⟨x, rfl⟩)⟩ : Isub)
        map_add' := fun x y => by
          change Submodule.Quotient.mk (⟨f.hom (x + y), _⟩ : Isub) =
            Submodule.Quotient.mk (⟨f.hom x, _⟩ : Isub) + Submodule.Quotient.mk (⟨f.hom y, _⟩ : Isub)
          rw [← Submodule.Quotient.mk_add]
          congr 1; exact Subtype.ext (map_add f.hom x y)
        map_smul' := fun r x => by
          change Submodule.Quotient.mk (⟨f.hom (r • x), _⟩ : Isub) =
            r • Submodule.Quotient.mk (⟨f.hom x, _⟩ : Isub)
          rw [← Submodule.Quotient.mk_smul]
          congr 1; exact Subtype.ext (map_smul f.hom r x) }
    have hψ0 : ψ = 0 := h.1.2.2.1 S.X₁ Qmod hX1 hQY ψ
    obtain ⟨x, hx⟩ := (hker_eq_range a).mp ((hmemI a).mp ha)
    have h0 := congrArg (fun l : S.X₁ ⟶ Qmod => l.hom x) hψ0
    change Submodule.Quotient.mk (⟨f.hom x, _⟩ : Isub) = (0 : Isub ⧸ I2sub) at h0
    rw [Submodule.Quotient.mk_eq_zero] at h0
    change f.hom x ∈ I2 at h0
    rwa [hx] at h0
  exact ⟨⟨I, hI2⟩, hY_eq⟩

lemma ideal_eq_of_annihilatedByIdeal_eq {A : Type} [Ring A] {I J : TwoSidedIdeal A}
    (h : annihilatedByIdeal A I = annihilatedByIdeal A J) : I = J := by
  have hle : ∀ (K L : TwoSidedIdeal A), annihilatedByIdeal A K = annihilatedByIdeal A L → L ≤ K := by
    intro K L hKL a ha
    let QM : ModuleCat.{0} Aᵐᵒᵖ :=
      (ModuleCat.restrictScalars (RingHom.op K.ringCon.mk')).obj (ModuleCat.of (QuotByIdeal A K)ᵐᵒᵖ (QuotByIdeal A K))
    have hK : annihilatedByIdeal A K QM := by
      intro q x hx
      change MulOpposite.op (K.ringCon.mk' x) • (q : QuotByIdeal A K) = 0
      have hx0 : K.ringCon.mk' x = 0 := Quotient.sound hx
      rw [hx0]
      simp
    have hL : annihilatedByIdeal A L QM := by rw [← hKL]; exact hK
    let oneQ : QM := (1 : QuotByIdeal A K)
    have ha0 : MulOpposite.op a • oneQ = 0 := hL oneQ a ha
    change (1 : QuotByIdeal A K) * K.ringCon.mk' a = 0 at ha0
    rw [one_mul] at ha0
    exact Quotient.exact ha0
  exact le_antisymm (hle J I h.symm) (hle I J h)

theorem prove_claim_2 : claim_2 := by
  intro A _
  refine ⟨⟨fun t => (exists_idempotentIdeal_of_ttfTriple t.2).choose,
           fun I => ⟨(idealToX I.1, annihilatedByIdeal A I.1, idealToZ I.1),
             isTTFTriple_of_idempotentIdeal I⟩, ?_, ?_⟩⟩
  · intro t
    apply Subtype.ext
    have hY := (exists_idempotentIdeal_of_ttfTriple t.2).choose_spec
    set I := (exists_idempotentIdeal_of_ttfTriple t.2).choose
    have hT1 := torsionTheory_of_isTorsionPair t.2.1
    have hT2 := torsionTheory_of_isTorsionPair t.2.2
    have hI1 := torsionTheory_of_isTorsionPair (isTTFTriple_of_idempotentIdeal I).1
    have hI2 := torsionTheory_of_isTorsionPair (isTTFTriple_of_idempotentIdeal I).2
    have hXeq : idealToX I.1 = t.1.1 := by rw [← hI1.leftOrthogonal_eq, ← hY, hT1.leftOrthogonal_eq]
    have hZeq : idealToZ I.1 = t.1.2.2 := by rw [← hI2.rightOrthogonal_eq, ← hY, hT2.rightOrthogonal_eq]
    exact Prod.ext hXeq (Prod.ext hY.symm hZeq)
  · intro I
    apply Subtype.ext
    have hY := (exists_idempotentIdeal_of_ttfTriple (isTTFTriple_of_idempotentIdeal I)).choose_spec
    exact (ideal_eq_of_annihilatedByIdeal_eq hY).symm

lemma annihilatedByIdeal_eq_restrictScalars_essImage {A : Type} [Ring A] (I : TwoSidedIdeal A) :
    annihilatedByIdeal A I = (ModuleCat.restrictScalars (RingHom.op I.ringCon.mk')).essImage := by
  ext M
  constructor
  · intro hM
    -- Equip M with a (QuotByIdeal A I)ᵐᵒᵖ-module structure
    let qsmul : (QuotByIdeal A I)ᵐᵒᵖ → M → M := fun r m =>
      Quotient.liftOn r.unop (fun a => MulOpposite.op a • m) (fun a b hab => by
        have hsub : a - b ∈ I := by
          rw [TwoSidedIdeal.mem_iff]
          have := I.ringCon.sub hab (I.ringCon.refl b)
          simpa using this
        have h0 := hM m (a - b) hsub
        rw [MulOpposite.op_sub, sub_smul, sub_eq_zero] at h0
        exact h0)
    letI : Module (QuotByIdeal A I)ᵐᵒᵖ M :=
      { smul := qsmul
        one_smul := fun m => by change MulOpposite.op (1 : A) • m = m; simp
        mul_smul := fun r s m => by
          rcases r with ⟨r⟩; rcases s with ⟨s⟩
          induction r using Quotient.inductionOn with
          | h a =>
            induction s using Quotient.inductionOn with
            | h b =>
              change MulOpposite.op (b * a) • m = MulOpposite.op a • (MulOpposite.op b • m)
              rw [MulOpposite.op_mul, mul_smul]
        smul_zero := fun r => by
          rcases r with ⟨r⟩
          induction r using Quotient.inductionOn with
          | h a => exact smul_zero _
        smul_add := fun r m1 m2 => by
          rcases r with ⟨r⟩
          induction r using Quotient.inductionOn with
          | h a => exact smul_add _ _ _
        add_smul := fun r s m => by
          rcases r with ⟨r⟩; rcases s with ⟨s⟩
          induction r using Quotient.inductionOn with
          | h a =>
            induction s using Quotient.inductionOn with
            | h b =>
              change MulOpposite.op (a + b) • m = MulOpposite.op a • m + MulOpposite.op b • m
              rw [MulOpposite.op_add, add_smul]
        zero_smul := fun m => by change MulOpposite.op (0 : A) • m = 0; simp }
    refine ⟨ModuleCat.of (QuotByIdeal A I)ᵐᵒᵖ M, ⟨?_⟩⟩
    exact LinearEquiv.toModuleIso
      { toFun := id
        invFun := id
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  · rintro ⟨N, ⟨e⟩⟩
    apply (annihilatedByIdeal_closedIso I).of_iso e
    intro n x hx
    change (RingHom.op I.ringCon.mk' (MulOpposite.op x)) • n = 0
    have hx0 : I.ringCon.mk' x = 0 := Quotient.sound hx
    change MulOpposite.op (I.ringCon.mk' x) • n = 0
    rw [hx0]
    simp

lemma isTorsionPair_left_of_reflective_serre {A : Type*} [Category* A] [Abelian A]
    (Y : ObjectProperty A) [Y.IsSerreClass] (L : A ⥤ Y.FullSubcategory) (adjL : L ⊣ Y.ι) :
    IsTorsionPair Y.leftOrthogonal Y := by
  refine ⟨inferInstance, inferInstance, fun M N hM hN f => hM f hN, fun M => ?_⟩
  let η : M ⟶ Y.ι.obj (L.obj M) := adjL.unit.app M
  have hI : Y (Abelian.image η) :=
    Y.prop_of_mono (Abelian.image.ι η) (L.obj M).property
  let I' : Y.FullSubcategory := ⟨Abelian.image η, hI⟩
  let q : L.obj M ⟶ I' := (adjL.homEquiv M I').symm (Abelian.factorThruImage η)
  have hq : η ≫ Y.ι.map q = Abelian.factorThruImage η := by
    have h1 := (adjL.homEquiv M I').apply_symm_apply (Abelian.factorThruImage η)
    rw [Adjunction.homEquiv_unit] at h1
    exact h1
  let ιI' : I' ⟶ L.obj M := ObjectProperty.homMk (Abelian.image.ι η)
  have hqι : q ≫ ιI' = 𝟙 (L.obj M) := by
    apply (adjL.homEquiv M (L.obj M)).injective
    simp only [Adjunction.homEquiv_unit]
    change η ≫ Y.ι.map (q ≫ ιI') = η ≫ Y.ι.map (𝟙 (L.obj M))
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc, hq, CategoryTheory.Functor.map_id, Category.comp_id]
    exact Abelian.image.fac η
  have hι_epi : Epi (Abelian.image.ι η) := by
    have : Y.ι.map q ≫ Abelian.image.ι η = 𝟙 (Y.ι.obj (L.obj M)) := by
      change Y.ι.map q ≫ Y.ι.map ιI' = 𝟙 _
      rw [← CategoryTheory.Functor.map_comp, hqι, CategoryTheory.Functor.map_id]
    exact epi_of_epi_fac this
  have : IsIso (Abelian.image.ι η) := isIso_of_mono_of_epi (Abelian.image.ι η)
  have hη_epi : Epi η := by
    rw [← Abelian.image.fac η]
    exact epi_comp _ _
  let S : ShortComplex A := ShortComplex.mk (kernel.ι η) η (kernel.condition η)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel S (kernelIsKernel η)
      mono_f := inferInstance
      epi_g := hη_epi }
  refine ⟨S, rfl, hS, ?_, (L.obj M).property⟩
  rw [ObjectProperty.leftOrthogonal_iff]
  intro N f hN
  have hSP_exact : (S.push f).ShortExact := hS.push f
  have hPY : Y (pushout (kernel.ι η) f) := Y.prop_X₂_of_shortExact hSP_exact hN (L.obj M).property
  let P' : Y.FullSubcategory := ⟨pushout (kernel.ι η) f, hPY⟩
  let u : L.obj M ⟶ P' := (adjL.homEquiv M P').symm (pushout.inl (kernel.ι η) f)
  have hu : η ≫ Y.ι.map u = pushout.inl (kernel.ι η) f := by
    have h1 := (adjL.homEquiv M P').apply_symm_apply (pushout.inl (kernel.ι η) f)
    rw [Adjunction.homEquiv_unit] at h1
    exact h1
  have : Mono (pushout.inr (kernel.ι η) f) := hSP_exact.mono_f
  rw [← cancel_mono (pushout.inr (kernel.ι η) f), zero_comp, ← pushout.condition, ← hu,
      ← Category.assoc, kernel.condition, zero_comp]

lemma isTorsionPair_right_of_coreflective_serre {A : Type*} [Category* A] [Abelian A]
    (Y : ObjectProperty A) [Y.IsSerreClass] (R : A ⥤ Y.FullSubcategory) (adjR : Y.ι ⊣ R) :
    IsTorsionPair Y Y.rightOrthogonal := by
  refine ⟨inferInstance, inferInstance, fun M N hM hN f => hN f hM, fun M => ?_⟩
  let ε : Y.ι.obj (R.obj M) ⟶ M := adjR.counit.app M
  have hI : Y (Abelian.image ε) :=
    Y.prop_of_epi (Abelian.factorThruImage ε) (R.obj M).property
  let I' : Y.FullSubcategory := ⟨Abelian.image ε, hI⟩
  let q : I' ⟶ R.obj M := adjR.homEquiv I' M (Abelian.image.ι ε)
  have hq : Y.ι.map q ≫ ε = Abelian.image.ι ε := by
    have h1 := (adjR.homEquiv I' M).symm_apply_apply (Abelian.image.ι ε)
    rw [Adjunction.homEquiv_counit] at h1
    exact h1
  let pI' : R.obj M ⟶ I' := ObjectProperty.homMk (Abelian.factorThruImage ε)
  have hpq : pI' ≫ q = 𝟙 (R.obj M) := by
    apply (adjR.homEquiv (R.obj M) M).symm.injective
    simp only [Adjunction.homEquiv_counit]
    change Y.ι.map (pI' ≫ q) ≫ ε = Y.ι.map (𝟙 (R.obj M)) ≫ ε
    rw [CategoryTheory.Functor.map_comp, Category.assoc, hq, CategoryTheory.Functor.map_id, Category.id_comp]
    exact Abelian.image.fac ε
  have hp_mono : Mono (Abelian.factorThruImage ε) := by
    have : Abelian.factorThruImage ε ≫ Y.ι.map q = 𝟙 (Y.ι.obj (R.obj M)) := by
      change Y.ι.map pI' ≫ Y.ι.map q = 𝟙 _
      rw [← CategoryTheory.Functor.map_comp, hpq, CategoryTheory.Functor.map_id]
    exact mono_of_mono_fac this
  have : IsIso (Abelian.factorThruImage ε) := isIso_of_mono_of_epi (Abelian.factorThruImage ε)
  have hε_mono : Mono ε := by
    rw [← Abelian.image.fac ε]
    exact mono_comp _ _
  let S : ShortComplex A := ShortComplex.mk ε (cokernel.π ε) (cokernel.condition ε)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel ε)
      mono_f := hε_mono
      epi_g := inferInstance }
  refine ⟨S, rfl, hS, (R.obj M).property, ?_⟩
  rw [ObjectProperty.rightOrthogonal_iff]
  intro N f hN
  have hSP_exact : (S.pull f).ShortExact := hS.pull f
  have hPY : Y (pullback f (cokernel.π ε)) := Y.prop_X₂_of_shortExact hSP_exact (R.obj M).property hN
  let P' : Y.FullSubcategory := ⟨pullback f (cokernel.π ε), hPY⟩
  let u : P' ⟶ R.obj M := adjR.homEquiv P' M (pullback.snd f (cokernel.π ε))
  have hu : Y.ι.map u ≫ ε = pullback.snd f (cokernel.π ε) := by
    have h1 := (adjR.homEquiv P' M).symm_apply_apply (pullback.snd f (cokernel.π ε))
    rw [Adjunction.homEquiv_counit] at h1
    exact h1
  have : Epi (pullback.fst f (cokernel.π ε)) := hSP_exact.epi_g
  rw [← cancel_epi (pullback.fst f (cokernel.π ε)), comp_zero, pullback.condition, ← hu,
      Category.assoc, cokernel.condition, comp_zero]

theorem prove_claim_11 : claim_11 := by
  intro A _ Y hSerre hR hL
  obtain ⟨L, ⟨adjL⟩⟩ := hR
  obtain ⟨R, ⟨adjR⟩⟩ := hL
  have hXY := isTorsionPair_left_of_reflective_serre Y L adjL
  have hYZ := isTorsionPair_right_of_coreflective_serre Y R adjR
  obtain ⟨I, hYeq⟩ := exists_idempotentIdeal_of_ttfTriple ⟨hXY, hYZ⟩
  exact ⟨I.1, I.2, by rw [hYeq, annihilatedByIdeal_eq_restrictScalars_essImage]⟩

/- ===================== PROOFS: BATCH 2 (claims 3, 4, 6, 7, 10) ===================== -/

lemma splitting_of_retraction {A : Type*} [Category* A] [Abelian A]
    {S : ShortComplex A} (hS : S.ShortExact) (r : S.X₂ ⟶ S.X₁) (hr : S.f ≫ r = 𝟙 S.X₁) :
    Nonempty S.Splitting := by
  have : Mono S.f := hS.mono_f
  have : Epi S.g := hS.epi_g
  have h1 : S.f ≫ (𝟙 S.X₂ - r ≫ S.f) = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hr, Category.id_comp, sub_self]
  obtain ⟨s, hs⟩ := Cofork.IsColimit.desc' hS.gIsCokernel (𝟙 S.X₂ - r ≫ S.f) (by simpa using h1)
  have hgs : S.g ≫ s = 𝟙 S.X₂ - r ≫ S.f := hs
  have hsg : s ≫ S.g = 𝟙 S.X₃ := by
    rw [← cancel_epi S.g, ← Category.assoc, hgs, Preadditive.sub_comp, Category.id_comp,
        Category.assoc, S.zero, comp_zero, sub_zero, Category.comp_id]
  exact ⟨{ r := r, s := s, f_r := hr, s_g := hsg, id := by rw [hgs]; abel }⟩

lemma splitting_of_section {A : Type*} [Category* A] [Abelian A]
    {S : ShortComplex A} (hS : S.ShortExact) (s : S.X₃ ⟶ S.X₂) (hs : s ≫ S.g = 𝟙 S.X₃) :
    Nonempty S.Splitting := by
  have : Mono S.f := hS.mono_f
  have : Epi S.g := hS.epi_g
  have h1 : (𝟙 S.X₂ - S.g ≫ s) ≫ S.g = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hs, Category.comp_id, sub_self]
  obtain ⟨r, hr⟩ := Fork.IsLimit.lift' hS.fIsKernel (𝟙 S.X₂ - S.g ≫ s) (by simpa using h1)
  have hrf : r ≫ S.f = 𝟙 S.X₂ - S.g ≫ s := hr
  have hfr : S.f ≫ r = 𝟙 S.X₁ := by
    rw [← cancel_mono S.f, Category.assoc, hrf, Preadditive.comp_sub, Category.comp_id,
        ← Category.assoc, S.zero, zero_comp, sub_zero, Category.id_comp]
  exact ⟨{ r := r, s := s, f_r := hfr, s_g := hs, id := by rw [hrf]; abel }⟩

lemma splitting_of_iso_shortComplex {A : Type*} [Category* A] [Abelian A]
    {S S' : ShortComplex A} (e : S ≅ S') (hS' : S'.ShortExact) (sp : S.Splitting) :
    Nonempty S'.Splitting := by
  refine splitting_of_retraction hS' (e.inv.τ₂ ≫ sp.r ≫ e.hom.τ₁) ?_
  calc S'.f ≫ e.inv.τ₂ ≫ sp.r ≫ e.hom.τ₁
      = (S'.f ≫ e.inv.τ₂) ≫ sp.r ≫ e.hom.τ₁ := by simp only [Category.assoc]
    _ = (e.inv.τ₁ ≫ S.f) ≫ sp.r ≫ e.hom.τ₁ := by rw [e.inv.comm₁₂]
    _ = e.inv.τ₁ ≫ (S.f ≫ sp.r) ≫ e.hom.τ₁ := by simp only [Category.assoc]
    _ = e.inv.τ₁ ≫ e.hom.τ₁ := by rw [sp.f_r, Category.id_comp]
    _ = 𝟙 S'.X₁ := by change (e.inv ≫ e.hom).τ₁ = 𝟙 _; rw [e.inv_hom_id]; rfl

lemma rightPerp_closedIso {A : Type*} [Category* A] [Abelian A] (Y : ObjectProperty A) :
    (rightPerp Y).IsClosedUnderIsomorphisms where
  of_iso {M N} e hM K hK := by
    refine ⟨fun f => ?_, fun S hS hX1 hX3 => ?_⟩
    · have h0 : f ≫ e.inv = 0 := (hM K hK).1 (f ≫ e.inv)
      rw [← cancel_mono e.inv, h0, zero_comp]
    · let e1 : M ≅ S.X₁ := e ≪≫ eqToIso hX1.symm
      let e3 : S.X₃ ≅ K := eqToIso hX3
      let S' : ShortComplex A := ShortComplex.mk (e1.hom ≫ S.f) (S.g ≫ e3.hom) (by simp)
      have eS : S' ≅ S :=
        ShortComplex.isoMk e1 (Iso.refl _) e3.symm (by simp [S']) (by simp [S'])
      have hS' : S'.ShortExact := (ShortComplex.shortExact_iff_of_iso eS).mpr hS
      obtain ⟨sp⟩ := (hM K hK).2 S' hS' rfl rfl
      exact splitting_of_iso_shortComplex eS hS sp

lemma leftPerp_closedIso {A : Type*} [Category* A] [Abelian A] (Y : ObjectProperty A) :
    (leftPerp Y).IsClosedUnderIsomorphisms where
  of_iso {M N} e hM K hK := by
    refine ⟨fun f => ?_, fun S hS hX1 hX3 => ?_⟩
    · have h0 : e.hom ≫ f = 0 := (hM K hK).1 (e.hom ≫ f)
      rw [← cancel_epi e.hom, h0, comp_zero]
    · let e1 : K ≅ S.X₁ := eqToIso hX1.symm
      let e3 : S.X₃ ≅ M := eqToIso hX3 ≪≫ e.symm
      let S' : ShortComplex A := ShortComplex.mk (e1.hom ≫ S.f) (S.g ≫ e3.hom) (by simp)
      have eS : S' ≅ S :=
        ShortComplex.isoMk e1 (Iso.refl _) e3.symm (by simp [S']) (by simp [S'])
      have hS' : S'.ShortExact := (ShortComplex.shortExact_iff_of_iso eS).mpr hS
      obtain ⟨sp⟩ := (hM K hK).2 S' hS' rfl rfl
      exact splitting_of_iso_shortComplex eS hS sp

lemma serreQ_map_bijective_of_rightPerp {A : Type 1} [Category.{0} A] [Abelian A]
    (Y : ObjectProperty A) [Y.IsSerreClass] (X N : A) (hN : rightPerp Y N) :
    Function.Bijective (fun f : X ⟶ N => Y.isoModSerre.Q.map f) := by
  let Q := Y.isoModSerre.Q
  constructor
  · intro f1 f2 h
    dsimp only at h
    have h0 : Q.map (f1 - f2) = 0 := by rw [Q.map_sub, h, sub_self]
    have him : Y (Abelian.image (f1 - f2)) :=
      (ObjectProperty.SerreClassLocalization.map_eq_zero_iff Q Y (f1 - f2)).mp h0
    have hι0 : Abelian.image.ι (f1 - f2) = 0 := (hN _ him).1 (Abelian.image.ι (f1 - f2))
    have hsub : f1 - f2 = 0 := by rw [← Abelian.image.fac (f1 - f2), hι0, comp_zero]
    exact sub_eq_zero.mp hsub
  · intro g
    obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction Q Y.isoModSerre g
    have hkerY : Y (kernel φ.s) := φ.hs.1
    have hcokY : Y (cokernel φ.s) := φ.hs.2
    have hkf : kernel.ι φ.s ≫ φ.f = 0 := (hN _ hkerY).1 (kernel.ι φ.s ≫ φ.f)
    let S1 : ShortComplex A := ShortComplex.mk (kernel.ι φ.s) (Abelian.factorThruImage φ.s) (by
      rw [← cancel_mono (Abelian.image.ι φ.s), Category.assoc, Abelian.image.fac, kernel.condition, zero_comp])
    have hS1 : S1.ShortExact :=
      { exact := ShortComplex.exact_of_f_is_kernel S1 (KernelFork.IsLimit.ofι' (kernel.ι φ.s) S1.zero
          (fun {W} k hk => ⟨kernel.lift φ.s k (by
            rw [← Abelian.image.fac φ.s, ← Category.assoc, hk, zero_comp]), kernel.lift_ι _ _ _⟩))
        mono_f := inferInstance
        epi_g := inferInstance }
    obtain ⟨f1, hf1⟩ := Cofork.IsColimit.desc' hS1.gIsCokernel φ.f (by simpa using hkf)
    let S2 : ShortComplex A := ShortComplex.mk (Abelian.image.ι φ.s) (cokernel.π (Abelian.image.ι φ.s))
      (cokernel.condition _)
    have hS2 : S2.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel S2 (cokernelIsCokernel _)
        mono_f := inferInstance
        epi_g := inferInstance }
    have hcokIso : cokernel (Abelian.image.ι φ.s) ≅ cokernel φ.s :=
      { hom := cokernel.desc _ (cokernel.π φ.s) (by
          rw [← cancel_epi (Abelian.factorThruImage φ.s), ← Category.assoc, Abelian.image.fac,
              cokernel.condition, comp_zero])
        inv := cokernel.desc _ (cokernel.π (Abelian.image.ι φ.s)) (by
          calc φ.s ≫ cokernel.π (Abelian.image.ι φ.s)
              = Abelian.factorThruImage φ.s ≫ Abelian.image.ι φ.s ≫ cokernel.π (Abelian.image.ι φ.s) := by
                rw [← Category.assoc, Abelian.image.fac]
            _ = 0 := by rw [cokernel.condition, comp_zero])
        hom_inv_id := by apply coequalizer.hom_ext; simp
        inv_hom_id := by apply coequalizer.hom_ext; simp }
    have hS2X3 : Y S2.X₃ := Y.prop_of_iso hcokIso.symm hcokY
    obtain ⟨sp⟩ := (hN S2.X₃ hS2X3).2 (S2.push f1) (hS2.push f1) rfl rfl
    let h : X ⟶ N := pushout.inl (Abelian.image.ι φ.s) f1 ≫ sp.r
    have hsh : φ.s ≫ h = φ.f := by
      have hfac : Abelian.image.ι φ.s ≫ h = f1 := by
        dsimp [h]
        rw [← Category.assoc, pushout.condition, Category.assoc]
        change f1 ≫ (S2.push f1).f ≫ sp.r = f1
        rw [sp.f_r]; exact Category.comp_id f1
      calc φ.s ≫ h
          = (Abelian.factorThruImage φ.s ≫ Abelian.image.ι φ.s) ≫ h := by rw [Abelian.image.fac]
        _ = Abelian.factorThruImage φ.s ≫ (Abelian.image.ι φ.s ≫ h) := Category.assoc _ _ _
        _ = Abelian.factorThruImage φ.s ≫ f1 := by rw [hfac]
        _ = φ.f := hf1
    refine ⟨h, ?_⟩
    have : IsIso (Q.map φ.s) := Localization.inverts Q Y.isoModSerre φ.s φ.hs
    rw [← cancel_epi (Q.map φ.s), ← Q.map_comp, hsh, hφ, MorphismProperty.RightFraction.map_s_comp_map]

lemma serreQ_map_bijective_of_leftPerp {A : Type 1} [Category.{0} A] [Abelian A]
    (Y : ObjectProperty A) [Y.IsSerreClass] (M X : A) (hM : leftPerp Y M) :
    Function.Bijective (fun f : M ⟶ X => Y.isoModSerre.Q.map f) := by
  let Q := Y.isoModSerre.Q
  constructor
  · intro f1 f2 h
    dsimp only at h
    have h0 : Q.map (f1 - f2) = 0 := by rw [Q.map_sub, h, sub_self]
    have him : Y (Abelian.image (f1 - f2)) :=
      (ObjectProperty.SerreClassLocalization.map_eq_zero_iff Q Y (f1 - f2)).mp h0
    have hp0 : Abelian.factorThruImage (f1 - f2) = 0 := (hM _ him).1 (Abelian.factorThruImage (f1 - f2))
    have hsub : f1 - f2 = 0 := by rw [← Abelian.image.fac (f1 - f2), hp0, zero_comp]
    exact sub_eq_zero.mp hsub
  · intro g
    obtain ⟨φ, hφ⟩ := Localization.exists_leftFraction Q Y.isoModSerre g
    have hkerY : Y (kernel φ.s) := φ.hs.1
    have hcokY : Y (cokernel φ.s) := φ.hs.2
    have hfc : φ.f ≫ cokernel.π φ.s = 0 := (hM _ hcokY).1 (φ.f ≫ cokernel.π φ.s)
    let S1 : ShortComplex A := ShortComplex.mk (Abelian.image.ι φ.s) (cokernel.π φ.s) (by
      rw [← cancel_epi (Abelian.factorThruImage φ.s), ← Category.assoc, Abelian.image.fac,
          cokernel.condition, comp_zero])
    have hS1 : S1.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel S1 (CokernelCofork.IsColimit.ofπ' (cokernel.π φ.s) S1.zero
          (fun {W} k hk => ⟨cokernel.desc φ.s k (by
            rw [← Abelian.image.fac φ.s, Category.assoc, hk, comp_zero]), cokernel.π_desc _ _ _⟩))
        mono_f := inferInstance
        epi_g := inferInstance }
    obtain ⟨f1, hf1⟩ := Fork.IsLimit.lift' hS1.fIsKernel φ.f (by simpa using hfc)
    let S2 : ShortComplex A := ShortComplex.mk (kernel.ι (Abelian.factorThruImage φ.s))
      (Abelian.factorThruImage φ.s) (kernel.condition _)
    have hS2 : S2.ShortExact :=
      { exact := ShortComplex.exact_of_f_is_kernel S2 (kernelIsKernel _)
        mono_f := inferInstance
        epi_g := inferInstance }
    have hkerIso : kernel (Abelian.factorThruImage φ.s) ≅ kernel φ.s :=
      { hom := kernel.lift φ.s (kernel.ι _) (by
          calc kernel.ι (Abelian.factorThruImage φ.s) ≫ φ.s
              = (kernel.ι (Abelian.factorThruImage φ.s) ≫ Abelian.factorThruImage φ.s) ≫ Abelian.image.ι φ.s := by
                rw [Category.assoc, Abelian.image.fac]
            _ = 0 := by rw [kernel.condition, zero_comp])
        inv := kernel.lift _ (kernel.ι φ.s) (by
          rw [← cancel_mono (Abelian.image.ι φ.s), Category.assoc, Abelian.image.fac,
              kernel.condition, zero_comp])
        hom_inv_id := by apply equalizer.hom_ext; simp
        inv_hom_id := by apply equalizer.hom_ext; simp }
    have hS2X1 : Y S2.X₁ := Y.prop_of_iso hkerIso.symm hkerY
    obtain ⟨sp⟩ := (hM S2.X₁ hS2X1).2 (S2.pull f1) (hS2.pull f1) rfl rfl
    let h : M ⟶ X := sp.s ≫ pullback.snd f1 (Abelian.factorThruImage φ.s)
    have hhs : h ≫ φ.s = φ.f := by
      have hfac : h ≫ Abelian.factorThruImage φ.s = f1 := by
        dsimp [h]
        rw [Category.assoc, ← pullback.condition, ← Category.assoc]
        change (sp.s ≫ (S2.pull f1).g) ≫ f1 = f1
        rw [sp.s_g]; exact Category.id_comp f1
      calc h ≫ φ.s
          = h ≫ Abelian.factorThruImage φ.s ≫ Abelian.image.ι φ.s := by rw [Abelian.image.fac]
        _ = (h ≫ Abelian.factorThruImage φ.s) ≫ Abelian.image.ι φ.s := (Category.assoc _ _ _).symm
        _ = f1 ≫ Abelian.image.ι φ.s := by rw [hfac]
        _ = φ.f := hf1
    refine ⟨h, ?_⟩
    have : IsIso (Q.map φ.s) := Localization.inverts Q Y.isoModSerre φ.s φ.hs
    rw [← cancel_mono (Q.map φ.s), ← Q.map_comp, hhs, hφ, MorphismProperty.LeftFraction.map_comp_map_s]

lemma rightPerp_of_rightAdjoint_serreQ {A : Type 1} [Category.{0} A] [Abelian A]
    (Y : ObjectProperty A) [Y.IsSerreClass]
    (jR : Y.isoModSerre.Localization ⥤ A) (adj : Y.isoModSerre.Q ⊣ jR) (C : Y.isoModSerre.Localization) :
    rightPerp Y (jR.obj C) := by
  let Q := Y.isoModSerre.Q
  intro N hN
  refine ⟨fun f => ?_, fun S hS hX1 hX3 => ?_⟩
  · apply (adj.homEquiv N C).symm.injective
    have hz : IsZero (Q.obj N) := (ObjectProperty.SerreClassLocalization.isZero_obj_iff Q Y N).mpr hN
    exact (hz.eq_zero_of_src _).trans (hz.eq_zero_of_src _).symm
  · have hsf : Y.isoModSerre S.f := by
      have : Mono S.f := hS.mono_f
      rw [ObjectProperty.isoModSerre_iff_of_mono]
      have hN3 : Y S.X₃ := hX3 ▸ hN
      exact Y.prop_of_iso (IsColimit.coconePointUniqueUpToIso hS.gIsCokernel (colimit.isColimit _)) hN3
    have : IsIso (Q.map S.f) := Localization.inverts Q Y.isoModSerre S.f hsf
    let e1 : S.X₁ ≅ jR.obj C := eqToIso hX1
    let r : S.X₂ ⟶ S.X₁ := adj.homEquiv S.X₂ C (inv (Q.map S.f) ≫ Q.map e1.hom ≫ adj.counit.app C) ≫ e1.inv
    refine splitting_of_retraction hS r ?_
    rw [← cancel_mono e1.hom, Category.assoc, Category.assoc, e1.inv_hom_id, Category.comp_id, Category.id_comp]
    apply (adj.homEquiv S.X₁ C).symm.injective
    rw [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply, IsIso.hom_inv_id_assoc]
    simp [Q, Adjunction.homEquiv_counit]

lemma leftPerp_of_leftAdjoint_serreQ {A : Type 1} [Category.{0} A] [Abelian A]
    (Y : ObjectProperty A) [Y.IsSerreClass]
    (jL : Y.isoModSerre.Localization ⥤ A) (adj : jL ⊣ Y.isoModSerre.Q) (C : Y.isoModSerre.Localization) :
    leftPerp Y (jL.obj C) := by
  let Q := Y.isoModSerre.Q
  intro N hN
  refine ⟨fun f => ?_, fun S hS hX1 hX3 => ?_⟩
  · apply (adj.homEquiv C N).injective
    have hz : IsZero (Q.obj N) := (ObjectProperty.SerreClassLocalization.isZero_obj_iff Q Y N).mpr hN
    exact (hz.eq_zero_of_tgt _).trans (hz.eq_zero_of_tgt _).symm
  · have hsg : Y.isoModSerre S.g := by
      have : Epi S.g := hS.epi_g
      rw [ObjectProperty.isoModSerre_iff_of_epi]
      have hN1 : Y S.X₁ := hX1 ▸ hN
      exact Y.prop_of_iso (IsLimit.conePointUniqueUpToIso hS.fIsKernel (limit.isLimit _)) hN1
    have : IsIso (Q.map S.g) := Localization.inverts Q Y.isoModSerre S.g hsg
    let e3 : S.X₃ ≅ jL.obj C := eqToIso hX3
    let s : S.X₃ ⟶ S.X₂ := e3.hom ≫ (adj.homEquiv C S.X₂).symm (adj.unit.app C ≫ Q.map e3.inv ≫ inv (Q.map S.g))
    refine splitting_of_section hS s ?_
    rw [← cancel_epi e3.inv, ← Category.assoc, ← Category.assoc, e3.inv_hom_id, Category.id_comp, Category.comp_id]
    apply (adj.homEquiv C S.X₃).injective
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, Category.assoc, Category.assoc,
        IsIso.inv_hom_id, Category.comp_id]
    simp [Q, Adjunction.homEquiv_unit]

lemma isIso_counit_of_rightAdjoint_serreQ {A : Type 1} [Category.{0} A] [Abelian A]
    (Y : ObjectProperty A) [Y.IsSerreClass]
    (jR : Y.isoModSerre.Localization ⥤ A) (adj : Y.isoModSerre.Q ⊣ jR) :
    IsIso adj.counit := by
  let Q := Y.isoModSerre.Q
  have : Q.EssSurj := Localization.essSurj Q Y.isoModSerre
  rw [NatTrans.isIso_iff_isIso_app]
  intro C
  have hbij : ∀ D : Y.isoModSerre.Localization,
      Function.Bijective (fun f : D ⟶ Q.obj (jR.obj C) => f ≫ adj.counit.app C) := by
    intro D
    let eD : Q.obj (Q.objPreimage D) ≅ D := Q.objObjPreimageIso D
    have h1 := serreQ_map_bijective_of_rightPerp Y (Q.objPreimage D) (jR.obj C)
      (rightPerp_of_rightAdjoint_serreQ Y jR adj C)
    have h2 : Function.Bijective (adj.homEquiv (Q.objPreimage D) C).symm := (adj.homEquiv _ _).symm.bijective
    have hcomp : (fun f : Q.obj (Q.objPreimage D) ⟶ Q.obj (jR.obj C) => f ≫ adj.counit.app C) ∘
        (fun g : Q.objPreimage D ⟶ jR.obj C => Y.isoModSerre.Q.map g) =
        (adj.homEquiv (Q.objPreimage D) C).symm := by
      funext g; simp [Adjunction.homEquiv_counit]
    have hbij0 : Function.Bijective (fun f : Q.obj (Q.objPreimage D) ⟶ Q.obj (jR.obj C) => f ≫ adj.counit.app C) := by
      rw [← hcomp] at h2
      exact (Function.Bijective.of_comp_iff _ h1).mp h2
    constructor
    · intro f1 f2 heq
      have := hbij0.1 (show (eD.hom ≫ f1) ≫ adj.counit.app C = (eD.hom ≫ f2) ≫ adj.counit.app C by
        simp [Category.assoc, heq])
      rwa [cancel_epi] at this
    · intro k
      obtain ⟨f, hf⟩ := hbij0.2 (eD.hom ≫ k)
      exact ⟨eD.inv ≫ f, by dsimp only at hf ⊢; rw [Category.assoc, hf, eD.inv_hom_id_assoc]⟩
  obtain ⟨v, hv⟩ := (hbij C).2 (𝟙 C)
  dsimp only at hv
  refine ⟨⟨v, ?_, hv⟩⟩
  apply (hbij (Q.obj (jR.obj C))).1
  dsimp only
  rw [Category.assoc, hv]
  simp [Q]

lemma isIso_unit_of_leftAdjoint_serreQ {A : Type 1} [Category.{0} A] [Abelian A]
    (Y : ObjectProperty A) [Y.IsSerreClass]
    (jL : Y.isoModSerre.Localization ⥤ A) (adj : jL ⊣ Y.isoModSerre.Q) :
    IsIso adj.unit := by
  let Q := Y.isoModSerre.Q
  have : Q.EssSurj := Localization.essSurj Q Y.isoModSerre
  rw [NatTrans.isIso_iff_isIso_app]
  intro C
  have hbij : ∀ D : Y.isoModSerre.Localization,
      Function.Bijective (fun f : Q.obj (jL.obj C) ⟶ D => adj.unit.app C ≫ f) := by
    intro D
    let eD : Q.obj (Q.objPreimage D) ≅ D := Q.objObjPreimageIso D
    have h1 := serreQ_map_bijective_of_leftPerp Y (jL.obj C) (Q.objPreimage D)
      (leftPerp_of_leftAdjoint_serreQ Y jL adj C)
    have h2 : Function.Bijective (adj.homEquiv C (Q.objPreimage D)) := (adj.homEquiv _ _).bijective
    have hcomp : (fun f : Q.obj (jL.obj C) ⟶ Q.obj (Q.objPreimage D) => adj.unit.app C ≫ f) ∘
        (fun g : jL.obj C ⟶ Q.objPreimage D => Y.isoModSerre.Q.map g) =
        adj.homEquiv C (Q.objPreimage D) := by
      funext g; simp [Adjunction.homEquiv_unit]
    have hbij0 : Function.Bijective (fun f : Q.obj (jL.obj C) ⟶ Q.obj (Q.objPreimage D) => adj.unit.app C ≫ f) := by
      rw [← hcomp] at h2
      exact (Function.Bijective.of_comp_iff _ h1).mp h2
    constructor
    · intro f1 f2 heq
      have := hbij0.1 (show adj.unit.app C ≫ (f1 ≫ eD.inv) = adj.unit.app C ≫ (f2 ≫ eD.inv) by
        simp [← Category.assoc, heq])
      rwa [cancel_mono] at this
    · intro k
      obtain ⟨f, hf⟩ := hbij0.2 (k ≫ eD.inv)
      exact ⟨f ≫ eD.hom, by dsimp only at hf ⊢; rw [← Category.assoc, hf, Category.assoc, eD.inv_hom_id, Category.comp_id]⟩
  obtain ⟨v, hv⟩ := (hbij C).2 (𝟙 C)
  dsimp only at hv
  refine ⟨⟨v, hv, ?_⟩⟩
  apply (hbij (Q.obj (jL.obj C))).1
  dsimp only
  rw [← Category.assoc, hv]
  simp

theorem prove_claim_3 : claim_3 := by
  intro A _ _ Y hSerre
  let Q := Y.isoModSerre.Q
  let FR : (rightPerp Y).FullSubcategory ⥤ Y.isoModSerre.Localization := (rightPerp Y).ι ⋙ Q
  let FL : (leftPerp Y).FullSubcategory ⥤ Y.isoModSerre.Localization := (leftPerp Y).ι ⋙ Q
  have hFR_ff : FR.FullyFaithful :=
    { preimage := fun {X N} g => ObjectProperty.homMk
        ((serreQ_map_bijective_of_rightPerp Y X.obj N.obj N.property).2 g).choose
      map_preimage := fun {X N} g =>
        ((serreQ_map_bijective_of_rightPerp Y X.obj N.obj N.property).2 g).choose_spec
      preimage_map := fun {X N} f => by
        apply ObjectProperty.hom_ext
        apply (serreQ_map_bijective_of_rightPerp Y X.obj N.obj N.property).1
        exact ((serreQ_map_bijective_of_rightPerp Y X.obj N.obj N.property).2 (FR.map f)).choose_spec }
  have hFL_ff : FL.FullyFaithful :=
    { preimage := fun {M X} g => ObjectProperty.homMk
        ((serreQ_map_bijective_of_leftPerp Y M.obj X.obj M.property).2 g).choose
      map_preimage := fun {M X} g =>
        ((serreQ_map_bijective_of_leftPerp Y M.obj X.obj M.property).2 g).choose_spec
      preimage_map := fun {M X} f => by
        apply ObjectProperty.hom_ext
        apply (serreQ_map_bijective_of_leftPerp Y M.obj X.obj M.property).1
        exact ((serreQ_map_bijective_of_leftPerp Y M.obj X.obj M.property).2 (FL.map f)).choose_spec }
  have hFR_full : FR.Full := hFR_ff.full
  have hFR_faith : FR.Faithful := hFR_ff.faithful
  have hFL_full : FL.Full := hFL_ff.full
  have hFL_faith : FL.Faithful := hFL_ff.faithful
  have hR_quasi : ∀ (jR : Y.isoModSerre.Localization ⥤ A), Nonempty (Q ⊣ jR) →
      ∃ jR' : Y.isoModSerre.Localization ⥤ (rightPerp Y).FullSubcategory,
        Nonempty (jR' ⋙ (rightPerp Y).ι ≅ jR) ∧
        Nonempty (jR' ⋙ FR ≅ 𝟭 _) ∧
        Nonempty (FR ⋙ jR' ≅ 𝟭 _) := by
    rintro jR ⟨adj⟩
    have hmem : ∀ C, rightPerp Y (jR.obj C) := rightPerp_of_rightAdjoint_serreQ Y jR adj
    let jR' : Y.isoModSerre.Localization ⥤ (rightPerp Y).FullSubcategory :=
      ObjectProperty.lift (rightPerp Y) jR hmem
    have : IsIso adj.counit := isIso_counit_of_rightAdjoint_serreQ Y jR adj
    have hcounitIso : jR' ⋙ FR ≅ 𝟭 _ := asIso adj.counit
    let hunitIso : 𝟭 _ ≅ FR ⋙ jR' :=
      NatIso.ofComponents (fun M => by
        let u : M ⟶ jR'.obj (FR.obj M) := ObjectProperty.homMk (adj.unit.app M.obj)
        have hQiso : IsIso (FR.map u) := by
          have htri := adj.left_triangle_components M.obj
          have : IsIso (Q.map (adj.unit.app M.obj) ≫ adj.counit.app (Q.obj M.obj)) := by
            rw [htri]; exact IsIso.id _
          exact IsIso.of_isIso_comp_right (Q.map (adj.unit.app M.obj)) (adj.counit.app (Q.obj M.obj))
        have : IsIso u := hFR_ff.isIso_of_isIso_map u
        exact asIso u)
        (fun {M1 M2} f => by apply ObjectProperty.hom_ext; exact adj.unit.naturality f.hom)
    exact ⟨jR', ⟨Iso.refl _⟩, ⟨hcounitIso⟩, ⟨hunitIso.symm⟩⟩
  have hL_quasi : ∀ (jL : Y.isoModSerre.Localization ⥤ A), Nonempty (jL ⊣ Q) →
      ∃ jL' : Y.isoModSerre.Localization ⥤ (leftPerp Y).FullSubcategory,
        Nonempty (jL' ⋙ (leftPerp Y).ι ≅ jL) ∧
        Nonempty (jL' ⋙ FL ≅ 𝟭 _) ∧
        Nonempty (FL ⋙ jL' ≅ 𝟭 _) := by
    rintro jL ⟨adj⟩
    have hmem : ∀ C, leftPerp Y (jL.obj C) := leftPerp_of_leftAdjoint_serreQ Y jL adj
    let jL' : Y.isoModSerre.Localization ⥤ (leftPerp Y).FullSubcategory :=
      ObjectProperty.lift (leftPerp Y) jL hmem
    have : IsIso adj.unit := isIso_unit_of_leftAdjoint_serreQ Y jL adj
    have hunitIso : jL' ⋙ FL ≅ 𝟭 _ := (asIso adj.unit).symm
    let hcounitIso : FL ⋙ jL' ≅ 𝟭 _ :=
      NatIso.ofComponents (fun M => by
        let c : jL'.obj (FL.obj M) ⟶ M := ObjectProperty.homMk (adj.counit.app M.obj)
        have hQiso : IsIso (FL.map c) := by
          have htri := adj.right_triangle_components M.obj
          have : IsIso (adj.unit.app (Q.obj M.obj) ≫ Q.map (adj.counit.app M.obj)) := by
            rw [htri]; exact IsIso.id _
          exact IsIso.of_isIso_comp_left (adj.unit.app (Q.obj M.obj)) (Q.map (adj.counit.app M.obj))
        have : IsIso c := hFL_ff.isIso_of_isIso_map c
        exact asIso c)
        (fun {M1 M2} f => by apply ObjectProperty.hom_ext; exact adj.counit.naturality f.hom)
    exact ⟨jL', ⟨Iso.refl _⟩, ⟨hunitIso⟩, ⟨hcounitIso⟩⟩
  refine ⟨hFR_full, hFR_faith, hFL_full, hFL_faith, ?_, hR_quasi, ?_, hL_quasi⟩
  · constructor
    · intro hEq
      let eR : (rightPerp Y).FullSubcategory ≌ Y.isoModSerre.Localization := FR.asEquivalence
      let jR : Y.isoModSerre.Localization ⥤ A := eR.inverse ⋙ (rightPerp Y).ι
      let bij := fun X C =>
        Equiv.ofBijective _ (serreQ_map_bijective_of_rightPerp Y X (jR.obj C) (eR.inverse.obj C).property)
      refine ⟨jR, ⟨Adjunction.mkOfHomEquiv
        { homEquiv := fun X C =>
            { toFun := fun g => (bij X C).symm (g ≫ eR.counitIso.inv.app C)
              invFun := fun f => Q.map f ≫ eR.counitIso.hom.app C
              left_inv := fun g => by
                dsimp only
                have h1 : Q.map ((bij X C).symm (g ≫ eR.counitIso.inv.app C)) = g ≫ eR.counitIso.inv.app C :=
                  (bij X C).apply_symm_apply _
                rw [h1, Category.assoc, Iso.inv_hom_id_app]
                simp
              right_inv := fun f => by
                dsimp only
                apply (bij X C).injective
                have h1 : bij X C ((bij X C).symm (Q.map f ≫ eR.counitIso.hom.app C ≫ eR.counitIso.inv.app C)) =
                    Q.map f ≫ eR.counitIso.hom.app C ≫ eR.counitIso.inv.app C := (bij X C).apply_symm_apply _
                rw [Category.assoc, h1, Iso.hom_inv_id_app]
                exact Category.comp_id _ }
          homEquiv_naturality_left_symm := fun {X' X C} f g => by
            change Q.map (f ≫ g) ≫ eR.counitIso.hom.app C = Q.map f ≫ Q.map g ≫ eR.counitIso.hom.app C
            rw [Q.map_comp, Category.assoc]
          homEquiv_naturality_right := fun {X C C'} f g => by
            apply (bij X C').injective
            have h1 : bij X C' ((bij X C').symm ((f ≫ g) ≫ eR.counitIso.inv.app C')) =
                (f ≫ g) ≫ eR.counitIso.inv.app C' := (bij X C').apply_symm_apply _
            have h2 : Q.map ((bij X C).symm (f ≫ eR.counitIso.inv.app C)) =
                f ≫ eR.counitIso.inv.app C := (bij X C).apply_symm_apply _
            change Q.map ((bij X C').symm ((f ≫ g) ≫ eR.counitIso.inv.app C')) =
              Q.map ((bij X C).symm (f ≫ eR.counitIso.inv.app C) ≫ jR.map g)
            rw [Q.map_comp, h2]
            change Q.map ((bij X C').symm ((f ≫ g) ≫ eR.counitIso.inv.app C')) = (f ≫ g) ≫ eR.counitIso.inv.app C' at h1
            rw [h1, Category.assoc]
            have hnat := eR.counitIso.inv.naturality g
            change g ≫ eR.counitIso.inv.app C' = eR.counitIso.inv.app C ≫ FR.map (eR.inverse.map g) at hnat
            rw [Category.assoc]
            change f ≫ g ≫ eR.counitIso.inv.app C' = f ≫ eR.counitIso.inv.app C ≫ FR.map (eR.inverse.map g)
            rw [hnat] }⟩⟩
    · rintro ⟨jR, ⟨adj⟩⟩
      obtain ⟨jR', _, ⟨e1⟩, ⟨e2⟩⟩ := hR_quasi jR ⟨adj⟩
      exact (CategoryTheory.Equivalence.mk FR jR' e2.symm e1).isEquivalence_functor
  · constructor
    · intro hEq
      let eL : (leftPerp Y).FullSubcategory ≌ Y.isoModSerre.Localization := FL.asEquivalence
      let jL : Y.isoModSerre.Localization ⥤ A := eL.inverse ⋙ (leftPerp Y).ι
      let bij := fun C X =>
        Equiv.ofBijective _ (serreQ_map_bijective_of_leftPerp Y (jL.obj C) X (eL.inverse.obj C).property)
      refine ⟨jL, ⟨Adjunction.mkOfHomEquiv
        { homEquiv := fun C X =>
            { toFun := fun f => eL.counitIso.inv.app C ≫ Q.map f
              invFun := fun g => (bij C X).symm (eL.counitIso.hom.app C ≫ g)
              left_inv := fun f => by
                dsimp only
                apply (bij C X).injective
                have h1 : bij C X ((bij C X).symm (eL.counitIso.hom.app C ≫ eL.counitIso.inv.app C ≫ Q.map f)) =
                    eL.counitIso.hom.app C ≫ eL.counitIso.inv.app C ≫ Q.map f := (bij C X).apply_symm_apply _
                rw [h1, Iso.hom_inv_id_app_assoc]
                rfl
              right_inv := fun g => by
                dsimp only
                have h1 : Q.map ((bij C X).symm (eL.counitIso.hom.app C ≫ g)) =
                    eL.counitIso.hom.app C ≫ g := (bij C X).apply_symm_apply _
                rw [h1, Iso.inv_hom_id_app_assoc] }
          homEquiv_naturality_left_symm := fun {C' C X} f g => by
            apply (bij C' X).injective
            have h1 : Q.map ((bij C X).symm (eL.counitIso.hom.app C ≫ g)) =
                eL.counitIso.hom.app C ≫ g := (bij C X).apply_symm_apply _
            have h2 : Q.map ((bij C' X).symm (eL.counitIso.hom.app C' ≫ f ≫ g)) =
                eL.counitIso.hom.app C' ≫ f ≫ g := (bij C' X).apply_symm_apply _
            change Q.map ((bij C' X).symm (eL.counitIso.hom.app C' ≫ f ≫ g)) =
              Q.map (jL.map f ≫ (bij C X).symm (eL.counitIso.hom.app C ≫ g))
            rw [Q.map_comp, h1, h2]
            have hnat := eL.counitIso.hom.naturality f
            change FL.map (eL.inverse.map f) ≫ eL.counitIso.hom.app C = eL.counitIso.hom.app C' ≫ f at hnat
            change eL.counitIso.hom.app C' ≫ f ≫ g = FL.map (eL.inverse.map f) ≫ eL.counitIso.hom.app C ≫ g
            symm
            rw [← Category.assoc, hnat, Category.assoc]
          homEquiv_naturality_right := fun {C X X'} f g => by
            change eL.counitIso.inv.app C ≫ Q.map (f ≫ g) = (eL.counitIso.inv.app C ≫ Q.map f) ≫ Q.map g
            rw [Q.map_comp, Category.assoc] }⟩⟩
    · rintro ⟨jL, ⟨adj⟩⟩
      obtain ⟨jL', _, ⟨e1⟩, ⟨e2⟩⟩ := hL_quasi jL ⟨adj⟩
      exact (CategoryTheory.Equivalence.mk FL jL' e2.symm e1).isEquivalence_functor

/- -------- Proposition 2.7 (claim_4) -------- -/

lemma recollement_iStar_jShriek_zero {B A C : Type*}
    [Category* B] [Category* A] [Category* C] [Abelian B] [Abelian A] [Abelian C]
    (R : Recollement B A C) (X : C) : IsZero (R.iStar.obj (R.jShriek.obj X)) := by
  rw [IsZero.iff_id_eq_zero]
  apply (R.adjILeft.homEquiv (R.jShriek.obj X) _).injective
  apply (R.adjJLeft.homEquiv X _).injective
  have hmem : R.jStar.kernel (R.iLowerStar.obj (R.iStar.obj (R.jShriek.obj X))) := by
    rw [← R.essImage_eq_kernel]
    exact R.iLowerStar.obj_mem_essImage _
  exact (hmem.eq_zero_of_tgt _).trans (hmem.eq_zero_of_tgt _).symm

lemma recollement_iShriek_jLowerStar_zero {B A C : Type*}
    [Category* B] [Category* A] [Category* C] [Abelian B] [Abelian A] [Abelian C]
    (R : Recollement B A C) (X : C) : IsZero (R.iShriek.obj (R.jLowerStar.obj X)) := by
  rw [IsZero.iff_id_eq_zero]
  apply (R.adjIRight.homEquiv _ (R.jLowerStar.obj X)).symm.injective
  apply (R.adjJRight.homEquiv _ X).symm.injective
  have hmem : R.jStar.kernel (R.iLowerStar.obj (R.iShriek.obj (R.jLowerStar.obj X))) := by
    rw [← R.essImage_eq_kernel]
    exact R.iLowerStar.obj_mem_essImage _
  exact (hmem.eq_zero_of_src _).trans (hmem.eq_zero_of_src _).symm

theorem prove_claim_4 : claim_4 := by
  intro B A C _ _ _ _ _ _ R
  have : R.iStar.Additive := R.iStar_additive
  have : R.iLowerStar.Additive := R.iLowerStar_additive
  have : R.iShriek.Additive := R.iShriek_additive
  have : R.jShriek.Additive := R.jShriek_additive
  have : R.jStar.Additive := R.jStar_additive
  have : R.jLowerStar.Additive := R.jLowerStar_additive
  have : R.iLowerStar.Full := R.iLowerStar_full
  have : R.iLowerStar.Faithful := R.iLowerStar_faithful
  have : R.jShriek.Full := R.jShriek_full
  have : R.jShriek.Faithful := R.jShriek_faithful
  have : R.jLowerStar.Full := R.jLowerStar_full
  have : R.jLowerStar.Faithful := R.jLowerStar_faithful
  have h_iLim : PreservesLimits R.iLowerStar := R.adjILeft.rightAdjoint_preservesLimits
  have h_iColim : PreservesColimits R.iLowerStar := R.adjIRight.leftAdjoint_preservesColimits
  have h_jLim : PreservesLimits R.jStar := R.adjJLeft.rightAdjoint_preservesLimits
  have h_jColim : PreservesColimits R.jStar := R.adjJRight.leftAdjoint_preservesColimits
  have h_iFinLim : PreservesFiniteLimits R.iLowerStar := inferInstance
  have h_iFinColim : PreservesFiniteColimits R.iLowerStar := inferInstance
  have h_jFinLim : PreservesFiniteLimits R.jStar := inferInstance
  have h_jFinColim : PreservesFiniteColimits R.jStar := inferInstance
  have h_jL_unit : IsIso R.adjJLeft.unit := R.adjJLeft.unit_isIso_of_L_fully_faithful
  have h_jR_counit : IsIso R.adjJRight.counit := R.adjJRight.counit_isIso_of_R_fully_faithful
  have h_iR_unit : IsIso R.adjIRight.unit := R.adjIRight.unit_isIso_of_L_fully_faithful
  have h_iL_counit : IsIso R.adjILeft.counit := R.adjILeft.counit_isIso_of_R_fully_faithful
  have hSerre_ker : R.jStar.kernel.IsSerreClass :=
    inferInstanceAs ((ObjectProperty.inverseImage (IsZero (C := C)) R.jStar).IsSerreClass)
  have hSerre : R.iLowerStar.essImage.IsSerreClass := by
    rw [R.essImage_eq_kernel]; exact hSerre_ker
  have hLoc : R.jStar.IsLocalization R.iLowerStar.essImage.isoModSerre := by
    have h1 := Abelian.isLocalization_isoModSerre_kernel_of_leftAdjoint R.adjJRight
    have hW : R.iLowerStar.essImage.isoModSerre = R.jStar.kernel.isoModSerre := by
      ext X Y f; simp [ObjectProperty.isoModSerre, R.essImage_eq_kernel]
    rw [hW]; exact h1
  let eC : C ≌ R.iLowerStar.essImage.isoModSerre.Localization :=
    Localization.uniq R.jStar R.iLowerStar.essImage.isoModSerre.Q R.iLowerStar.essImage.isoModSerre
  have heC_iso : R.jStar ⋙ eC.functor ≅ R.iLowerStar.essImage.isoModSerre.Q :=
    Localization.compUniqFunctor R.jStar R.iLowerStar.essImage.isoModSerre.Q R.iLowerStar.essImage.isoModSerre
  have hBiloc : IsBilocalising R.iLowerStar.essImage := by
    constructor
    · refine ⟨eC.inverse ⋙ R.jLowerStar, ⟨?_⟩⟩
      exact (R.adjJRight.comp eC.toAdjunction).ofNatIsoLeft heC_iso
    · refine ⟨eC.inverse ⋙ R.jShriek, ⟨?_⟩⟩
      exact (eC.symm.toAdjunction.comp R.adjJLeft).ofNatIsoRight heC_iso
  refine ⟨⟨h_iFinLim, h_iFinColim, h_jFinLim, h_jFinColim⟩,
    ⟨recollement_iStar_jShriek_zero R, recollement_iShriek_jLowerStar_zero R,
     ⟨(asIso R.adjJLeft.unit).symm⟩, ⟨asIso R.adjJRight.counit⟩,
     ⟨(asIso R.adjIRight.unit).symm⟩, ⟨asIso R.adjILeft.counit⟩⟩,
    ⟨hSerre, hLoc, ⟨eC⟩, hBiloc⟩, fun M => ?_⟩
  constructor
  · let ε := R.adjJLeft.counit.app M
    let η := R.adjILeft.unit.app M
    have hε_jStar_iso : IsIso (R.jStar.map ε) := by
      have htri := R.adjJLeft.right_triangle_components M
      have : IsIso (R.adjJLeft.unit.app (R.jStar.obj M) ≫ R.jStar.map ε) := by
        rw [htri]; exact IsIso.id _
      exact IsIso.of_isIso_comp_left (R.adjJLeft.unit.app (R.jStar.obj M)) (R.jStar.map ε)
    have hker_in : R.iLowerStar.essImage (kernel ε) := by
      rw [R.essImage_eq_kernel]
      change IsZero (R.jStar.obj (kernel ε))
      have hlim : IsLimit (R.jStar.mapCone (KernelFork.ofι (kernel.ι ε) (kernel.condition ε))) :=
        isLimitOfPreserves R.jStar (kernelIsKernel ε)
      exact KernelFork.IsLimit.isZero_of_mono ((KernelFork.isLimitMapConeEquiv _ R.jStar).1 hlim)
    have hcok_in : R.iLowerStar.essImage (cokernel ε) := by
      rw [R.essImage_eq_kernel]
      change IsZero (R.jStar.obj (cokernel ε))
      have hcolim : IsColimit (R.jStar.mapCocone (CokernelCofork.ofπ (cokernel.π ε) (cokernel.condition ε))) :=
        isColimitOfPreserves R.jStar (cokernelIsCokernel ε)
      exact CokernelCofork.IsColimit.isZero_of_epi ((CokernelCofork.isColimitMapCoconeEquiv _ R.jStar).1 hcolim)
    obtain ⟨B1, ⟨eB1⟩⟩ := hker_in
    obtain ⟨B0, ⟨eB0⟩⟩ := hcok_in
    have hεη : ε ≫ η = 0 := by
      have hz := recollement_iStar_jShriek_zero R (R.jStar.obj M)
      have hnat := R.adjILeft.unit.naturality ε
      change ε ≫ η = R.adjILeft.unit.app _ ≫ R.iLowerStar.map (R.iStar.map ε) at hnat
      have hz0 : R.iLowerStar.map (R.iStar.map ε) = 0 :=
        (Functor.map_isZero R.iLowerStar hz).eq_zero_of_src _
      rw [hnat, hz0, comp_zero]
    let α : cokernel ε ⟶ R.iLowerStar.obj (R.iStar.obj M) := cokernel.desc ε η hεη
    let β_pre : R.iStar.obj M ⟶ B0 := (R.adjILeft.homEquiv M B0).symm (cokernel.π ε ≫ eB0.inv)
    let β : R.iLowerStar.obj (R.iStar.obj M) ⟶ cokernel ε := R.iLowerStar.map β_pre ≫ eB0.hom
    have hηβ : η ≫ β = cokernel.π ε := by
      have h1 : η ≫ R.iLowerStar.map β_pre = cokernel.π ε ≫ eB0.inv := by
        have h2 := (R.adjILeft.homEquiv M B0).apply_symm_apply (cokernel.π ε ≫ eB0.inv)
        rw [Adjunction.homEquiv_unit] at h2
        exact h2
      rw [← Category.assoc, h1, Category.assoc, eB0.inv_hom_id, Category.comp_id]
    have hαβ : α ≫ β = 𝟙 (cokernel ε) := by
      apply coequalizer.hom_ext
      rw [Category.comp_id, ← Category.assoc, cokernel.π_desc, hηβ]
    have hβα : β ≫ α = 𝟙 (R.iLowerStar.obj (R.iStar.obj M)) := by
      have hη_fac : η ≫ (β ≫ α) = η ≫ 𝟙 _ := by
        rw [← Category.assoc, hηβ, cokernel.π_desc, Category.comp_id]
      let g1 : R.iStar.obj M ⟶ R.iStar.obj M := R.iLowerStar.preimage (β ≫ α)
      have hg1 : R.iLowerStar.map g1 = β ≫ α := R.iLowerStar.map_preimage _
      have hg1_eq : g1 = 𝟙 (R.iStar.obj M) := by
        apply (R.adjILeft.homEquiv M (R.iStar.obj M)).injective
        simp only [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id, hg1]
        exact hη_fac
      rw [← hg1, hg1_eq, CategoryTheory.Functor.map_id]
    have hα_iso : IsIso α := ⟨⟨β, hαβ, hβα⟩⟩
    have hη_epi : Epi η := by
      rw [show η = cokernel.π ε ≫ α from (cokernel.π_desc ε η hεη).symm]
      exact epi_comp _ _
    let f1 : R.iLowerStar.obj B1 ⟶ R.jShriek.obj (R.jStar.obj M) := eB1.hom ≫ kernel.ι ε
    have hf1ε : f1 ≫ ε = 0 := by simp [f1]
    have hf1_mono : Mono f1 := mono_comp eB1.hom (kernel.ι ε)
    refine ⟨B1, f1, hf1ε, hεη, hf1_mono, ?_, ?_, hη_epi⟩
    · refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' f1 hf1ε
        (fun {W} k hk => ⟨kernel.lift ε k hk ≫ eB1.inv, by simp [f1]⟩))
    · refine ShortComplex.exact_of_g_is_cokernel _ (CokernelCofork.IsColimit.ofπ' η hεη
        (fun {W} k hk => ⟨β ≫ cokernel.desc ε k hk, by rw [← Category.assoc, hηβ, cokernel.π_desc]⟩))
  · let ε := R.adjIRight.counit.app M
    let η := R.adjJRight.unit.app M
    have hη_jStar_iso : IsIso (R.jStar.map η) := by
      have htri := R.adjJRight.left_triangle_components M
      have : IsIso (R.jStar.map η ≫ R.adjJRight.counit.app (R.jStar.obj M)) := by
        rw [htri]; exact IsIso.id _
      exact IsIso.of_isIso_comp_right (R.jStar.map η) (R.adjJRight.counit.app (R.jStar.obj M))
    have hker_in : R.iLowerStar.essImage (kernel η) := by
      rw [R.essImage_eq_kernel]
      change IsZero (R.jStar.obj (kernel η))
      have hlim : IsLimit (R.jStar.mapCone (KernelFork.ofι (kernel.ι η) (kernel.condition η))) :=
        isLimitOfPreserves R.jStar (kernelIsKernel η)
      exact KernelFork.IsLimit.isZero_of_mono ((KernelFork.isLimitMapConeEquiv _ R.jStar).1 hlim)
    have hcok_in : R.iLowerStar.essImage (cokernel η) := by
      rw [R.essImage_eq_kernel]
      change IsZero (R.jStar.obj (cokernel η))
      have hcolim : IsColimit (R.jStar.mapCocone (CokernelCofork.ofπ (cokernel.π η) (cokernel.condition η))) :=
        isColimitOfPreserves R.jStar (cokernelIsCokernel η)
      exact CokernelCofork.IsColimit.isZero_of_epi ((CokernelCofork.isColimitMapCoconeEquiv _ R.jStar).1 hcolim)
    obtain ⟨B0, ⟨eB0⟩⟩ := hker_in
    obtain ⟨B2, ⟨eB2⟩⟩ := hcok_in
    have hεη : ε ≫ η = 0 := by
      have hz := recollement_iShriek_jLowerStar_zero R (R.jStar.obj M)
      have hnat := R.adjIRight.counit.naturality η
      change R.iLowerStar.map (R.iShriek.map η) ≫ R.adjIRight.counit.app _ = ε ≫ η at hnat
      have hz0 : R.iLowerStar.map (R.iShriek.map η) = 0 :=
        (Functor.map_isZero R.iLowerStar hz).eq_zero_of_tgt _
      rw [← hnat, hz0, zero_comp]
    let α : R.iLowerStar.obj (R.iShriek.obj M) ⟶ kernel η := kernel.lift η ε hεη
    let β_pre : B0 ⟶ R.iShriek.obj M := R.adjIRight.homEquiv B0 M (eB0.hom ≫ kernel.ι η)
    let β : kernel η ⟶ R.iLowerStar.obj (R.iShriek.obj M) := eB0.inv ≫ R.iLowerStar.map β_pre
    have hβε : β ≫ ε = kernel.ι η := by
      have h1 : R.iLowerStar.map β_pre ≫ ε = eB0.hom ≫ kernel.ι η := by
        have h2 := (R.adjIRight.homEquiv B0 M).symm_apply_apply (eB0.hom ≫ kernel.ι η)
        rw [Adjunction.homEquiv_counit] at h2
        exact h2
      rw [Category.assoc, h1, eB0.inv_hom_id_assoc]
    have hβα : β ≫ α = 𝟙 (kernel η) := by
      apply equalizer.hom_ext
      rw [Category.id_comp, Category.assoc, kernel.lift_ι, hβε]
    have hαβ : α ≫ β = 𝟙 (R.iLowerStar.obj (R.iShriek.obj M)) := by
      have hε_fac : (α ≫ β) ≫ ε = 𝟙 _ ≫ ε := by
        rw [Category.assoc, hβε, kernel.lift_ι, Category.id_comp]
      let g1 : R.iShriek.obj M ⟶ R.iShriek.obj M := R.iLowerStar.preimage (α ≫ β)
      have hg1 : R.iLowerStar.map g1 = α ≫ β := R.iLowerStar.map_preimage _
      have hg1_eq : g1 = 𝟙 (R.iShriek.obj M) := by
        apply (R.adjIRight.homEquiv (R.iShriek.obj M) M).symm.injective
        simp only [Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, hg1]
        exact hε_fac
      rw [← hg1, hg1_eq, CategoryTheory.Functor.map_id]
    have hα_iso : IsIso α := ⟨⟨β, hαβ, hβα⟩⟩
    have hε_mono : Mono ε := by
      rw [show ε = α ≫ kernel.ι η from (kernel.lift_ι η ε hεη).symm]
      exact mono_comp _ _
    let g2 : R.jLowerStar.obj (R.jStar.obj M) ⟶ R.iLowerStar.obj B2 := cokernel.π η ≫ eB2.inv
    have hηg2 : η ≫ g2 = 0 := by simp [g2]
    have hg2_epi : Epi g2 := epi_comp (cokernel.π η) eB2.inv
    refine ⟨B2, g2, hεη, hηg2, hε_mono, ?_, ?_, hg2_epi⟩
    · refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' ε hεη
        (fun {W} k hk => ⟨kernel.lift η k hk ≫ β, by rw [Category.assoc, hβε, kernel.lift_ι]⟩))
    · refine ShortComplex.exact_of_g_is_cokernel _ (CokernelCofork.IsColimit.ofπ' g2 hηg2
        (fun {W} k hk => ⟨eB2.hom ≫ cokernel.desc η k hk, by simp [g2]⟩))

/- -------- Lemma 3.2 (claim_6) -------- -/

lemma rightPerp_eq_rightOrthogonal_and_divisible {A : Type*} [Category* A] [Abelian A]
    (Y : ObjectProperty A) :
    rightPerp Y = fun M => Y.rightOrthogonal M ∧ IsDivisible Y M := by
  ext M
  constructor
  · intro hM
    refine ⟨fun N f hN => (hM N hN).1 f, fun S hS h3 f => ?_⟩
    obtain ⟨sp⟩ := (hM S.X₃ h3).2 (S.push f) (hS.push f) rfl rfl
    refine ⟨pushout.inl S.f f ≫ sp.r, ?_⟩
    rw [← Category.assoc, pushout.condition, Category.assoc]
    change f ≫ (S.push f).f ≫ sp.r = f
    rw [sp.f_r]; exact Category.comp_id f
  · rintro ⟨hZ, hDiv⟩ N hN
    refine ⟨fun f => hZ f hN, fun S hS h1 h3 => ?_⟩
    have hN3 : Y S.X₃ := h3 ▸ hN
    let e1 : S.X₁ ≅ M := eqToIso h1
    obtain ⟨g0, hg0⟩ := hDiv S hS hN3 e1.hom
    exact splitting_of_retraction hS (g0 ≫ e1.inv) (by rw [← Category.assoc, hg0, e1.hom_inv_id])

lemma leftPerp_eq_leftOrthogonal_and_codivisible {A : Type*} [Category* A] [Abelian A]
    (Y : ObjectProperty A) :
    leftPerp Y = fun M => Y.leftOrthogonal M ∧ IsCodivisible Y M := by
  ext M
  constructor
  · intro hM
    refine ⟨fun N f hN => (hM N hN).1 f, fun S hS h1 f => ?_⟩
    obtain ⟨sp⟩ := (hM S.X₁ h1).2 (S.pull f) (hS.pull f) rfl rfl
    refine ⟨sp.s ≫ pullback.snd f S.g, ?_⟩
    rw [Category.assoc, ← pullback.condition, ← Category.assoc]
    change (sp.s ≫ (S.pull f).g) ≫ f = f
    rw [sp.s_g]; exact Category.id_comp f
  · rintro ⟨hX, hCodiv⟩ N hN
    refine ⟨fun f => hX f hN, fun S hS h1 h3 => ?_⟩
    have hN1 : Y S.X₁ := h1 ▸ hN
    let e3 : M ≅ S.X₃ := eqToIso h3.symm
    obtain ⟨g0, hg0⟩ := hCodiv S hS hN1 e3.hom
    exact splitting_of_section hS (e3.inv ≫ g0) (by rw [Category.assoc, hg0, e3.inv_hom_id])

lemma isSerreClass_of_isTTFTriple {A : Type*} [Category* A] [Abelian A]
    {X Y Z : ObjectProperty A} (h : IsTTFTriple X Y Z) : Y.IsSerreClass := by
  have : Abelian.IsTorsionClass Y := (torsionTheory_of_isTorsionPair h.2).isTorsionClass
  have : Abelian.IsTorsionFreeClass Y := (torsionTheory_of_isTorsionPair h.1).isTorsionFreeClass
  obtain ⟨Z0, hZ0⟩ := (inferInstance : HasZeroObject A).zero
  have : Y.ContainsZero := ⟨⟨Z0, hZ0, by
    rw [← (torsionTheory_of_isTorsionPair h.2).leftOrthogonal_eq, ObjectProperty.leftOrthogonal_iff]
    intro _ f _; exact hZ0.eq_zero_of_src f⟩⟩
  exact {}

theorem prove_claim_6 : claim_6 := by
  intro A _ _ X Y Z hTTF
  have hSerre : Y.IsSerreClass := isSerreClass_of_isTTFTriple hTTF
  have hXY := torsionTheory_of_isTorsionPair hTTF.1
  have hYZ := torsionTheory_of_isTorsionPair hTTF.2
  have h3 := prove_claim_3 A Y
  refine ⟨hSerre, ?_, ?_⟩
  · constructor
    · rintro ⟨jR, ⟨adj⟩⟩
      refine ⟨hTTF.2, Y.isoModSerre.Q ⋙ jR, adj.unit, fun M => ?_⟩
      have hRP : rightPerp Y (jR.obj (Y.isoModSerre.Q.obj M)) :=
        rightPerp_of_rightAdjoint_serreQ Y jR adj (Y.isoModSerre.Q.obj M)
      rw [rightPerp_eq_rightOrthogonal_and_divisible, hYZ.rightOrthogonal_eq] at hRP
      have : IsIso adj.counit := isIso_counit_of_rightAdjoint_serreQ Y jR adj
      have hQiso : IsIso (Y.isoModSerre.Q.map (adj.unit.app M)) := by
        have htri := adj.left_triangle_components M
        have : IsIso (Y.isoModSerre.Q.map (adj.unit.app M) ≫ adj.counit.app (Y.isoModSerre.Q.obj M)) := by
          rw [htri]; exact IsIso.id _
        exact IsIso.of_isIso_comp_right (Y.isoModSerre.Q.map (adj.unit.app M)) (adj.counit.app (Y.isoModSerre.Q.obj M))
      have hisoS : Y.isoModSerre (adj.unit.app M) :=
        (ObjectProperty.SerreClassLocalization.isIso_map_iff Y.isoModSerre.Q Y _).mp hQiso
      exact ⟨hisoS.1, hisoS.2, hRP.1, hRP.2⟩
    · rintro ⟨_, L, φ, hL⟩
      rw [← h3.2.2.2.2.1]
      have : ((rightPerp Y).ι ⋙ Y.isoModSerre.Q).Full := h3.1
      have : ((rightPerp Y).ι ⋙ Y.isoModSerre.Q).Faithful := h3.2.1
      have : ((rightPerp Y).ι ⋙ Y.isoModSerre.Q).EssSurj := by
        have : Y.isoModSerre.Q.EssSurj := Localization.essSurj Y.isoModSerre.Q Y.isoModSerre
        refine ⟨fun C => ?_⟩
        let M := Y.isoModSerre.Q.objPreimage C
        have hLM : rightPerp Y (L.obj M) := by
          rw [rightPerp_eq_rightOrthogonal_and_divisible, hYZ.rightOrthogonal_eq]
          exact ⟨(hL M).2.2.1, (hL M).2.2.2⟩
        have hφS : Y.isoModSerre (φ.app M) := ⟨(hL M).1, (hL M).2.1⟩
        have : IsIso (Y.isoModSerre.Q.map (φ.app M)) :=
          Localization.inverts Y.isoModSerre.Q Y.isoModSerre _ hφS
        exact ⟨⟨L.obj M, hLM⟩, ⟨(asIso (Y.isoModSerre.Q.map (φ.app M))).symm ≪≫
          Y.isoModSerre.Q.objObjPreimageIso C⟩⟩
      exact {}
  · constructor
    · rintro ⟨jL, ⟨adj⟩⟩
      refine ⟨hTTF.1, Y.isoModSerre.Q ⋙ jL, adj.counit, fun M => ?_⟩
      have hLP : leftPerp Y (jL.obj (Y.isoModSerre.Q.obj M)) :=
        leftPerp_of_leftAdjoint_serreQ Y jL adj (Y.isoModSerre.Q.obj M)
      rw [leftPerp_eq_leftOrthogonal_and_codivisible, hXY.leftOrthogonal_eq] at hLP
      have : IsIso adj.unit := isIso_unit_of_leftAdjoint_serreQ Y jL adj
      have hQiso : IsIso (Y.isoModSerre.Q.map (adj.counit.app M)) := by
        have htri := adj.right_triangle_components M
        have : IsIso (adj.unit.app (Y.isoModSerre.Q.obj M) ≫ Y.isoModSerre.Q.map (adj.counit.app M)) := by
          rw [htri]; exact IsIso.id _
        exact IsIso.of_isIso_comp_left (adj.unit.app (Y.isoModSerre.Q.obj M)) (Y.isoModSerre.Q.map (adj.counit.app M))
      have hisoS : Y.isoModSerre (adj.counit.app M) :=
        (ObjectProperty.SerreClassLocalization.isIso_map_iff Y.isoModSerre.Q Y _).mp hQiso
      exact ⟨hisoS.1, hisoS.2, hLP.1, hLP.2⟩
    · rintro ⟨_, C, ψ, hC⟩
      rw [← h3.2.2.2.2.2.2.1]
      have : ((leftPerp Y).ι ⋙ Y.isoModSerre.Q).Full := h3.2.2.1
      have : ((leftPerp Y).ι ⋙ Y.isoModSerre.Q).Faithful := h3.2.2.2.1
      have : ((leftPerp Y).ι ⋙ Y.isoModSerre.Q).EssSurj := by
        have : Y.isoModSerre.Q.EssSurj := Localization.essSurj Y.isoModSerre.Q Y.isoModSerre
        refine ⟨fun D => ?_⟩
        let M := Y.isoModSerre.Q.objPreimage D
        have hCM : leftPerp Y (C.obj M) := by
          rw [leftPerp_eq_leftOrthogonal_and_codivisible, hXY.leftOrthogonal_eq]
          exact ⟨(hC M).2.2.1, (hC M).2.2.2⟩
        have hψS : Y.isoModSerre (ψ.app M) := ⟨(hC M).1, (hC M).2.1⟩
        have : IsIso (Y.isoModSerre.Q.map (ψ.app M)) :=
          Localization.inverts Y.isoModSerre.Q Y.isoModSerre _ hψS
        exact ⟨⟨C.obj M, hCM⟩, ⟨asIso (Y.isoModSerre.Q.map (ψ.app M)) ≪≫
          Y.isoModSerre.Q.objObjPreimageIso D⟩⟩
      exact {}

/- -------- Lemma 4.2 (claim_7) -------- -/

theorem prove_claim_7 : claim_7 := by
  intro B A C B' A' C' _ _ _ _ _ _ _ _ _ _ _ _ R R'
  constructor
  · rintro ⟨Φ, Θ, ⟨e⟩⟩
    have : R.iLowerStar.Full := R.iLowerStar_full
    have : R.iLowerStar.Faithful := R.iLowerStar_faithful
    have : R'.iLowerStar.Full := R'.iLowerStar_full
    have : R'.iLowerStar.Faithful := R'.iLowerStar_faithful
    have : IsIso R.adjILeft.counit := R.adjILeft.counit_isIso_of_R_fully_faithful
    have : IsIso R'.adjILeft.counit := R'.adjILeft.counit_isIso_of_R_fully_faithful
    have adjL1 : Θ.inverse ⋙ R.jShriek ⊣ R.jStar ⋙ Θ.functor := Θ.symm.toAdjunction.comp R.adjJLeft
    have adjL2 : R'.jShriek ⋙ Φ.inverse ⊣ Φ.functor ⋙ R'.jStar := R'.adjJLeft.comp Φ.symm.toAdjunction
    have eL0 : Θ.inverse ⋙ R.jShriek ≅ R'.jShriek ⋙ Φ.inverse := adjL1.leftAdjointUniq (adjL2.ofNatIsoRight e.symm)
    have ejShriek : R.jShriek ⋙ Φ.functor ≅ Θ.functor ⋙ R'.jShriek :=
      (Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight Θ.unitIso _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft Θ.functor (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerLeft Θ.functor (Functor.isoWhiskerRight eL0 Φ.functor) ≪≫
      Functor.isoWhiskerLeft Θ.functor (Functor.associator _ _ _) ≪≫
      Functor.isoWhiskerLeft Θ.functor (Functor.isoWhiskerLeft R'.jShriek Φ.counitIso) ≪≫
      Functor.isoWhiskerLeft Θ.functor (Functor.rightUnitor _)
    have adjR1 : R.jStar ⋙ Θ.functor ⊣ Θ.inverse ⋙ R.jLowerStar := R.adjJRight.comp Θ.toAdjunction
    have adjR2 : Φ.functor ⋙ R'.jStar ⊣ R'.jLowerStar ⋙ Φ.inverse := Φ.toAdjunction.comp R'.adjJRight
    have eR0 : Θ.inverse ⋙ R.jLowerStar ≅ R'.jLowerStar ⋙ Φ.inverse :=
      adjR1.rightAdjointUniq (adjR2.ofNatIsoLeft e.symm)
    have ejLowerStar : R.jLowerStar ⋙ Φ.functor ≅ Θ.functor ⋙ R'.jLowerStar :=
      (Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight Θ.unitIso _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft Θ.functor (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerLeft Θ.functor (Functor.isoWhiskerRight eR0 Φ.functor) ≪≫
      Functor.isoWhiskerLeft Θ.functor (Functor.associator _ _ _) ≪≫
      Functor.isoWhiskerLeft Θ.functor (Functor.isoWhiskerLeft R'.jLowerStar Φ.counitIso) ≪≫
      Functor.isoWhiskerLeft Θ.functor (Functor.rightUnitor _)
    have hunit_iso_R' : ∀ X' : A', R'.iLowerStar.essImage X' → IsIso (R'.adjILeft.unit.app X') := by
      intro X' hX'
      exact (R'.adjILeft.isIso_unit_app_iff_mem_essImage).mpr hX'
    have hunit_iso_R : ∀ X : A, R.iLowerStar.essImage X → IsIso (R.adjILeft.unit.app X) := by
      intro X hX
      exact (R.adjILeft.isIso_unit_app_iff_mem_essImage).mpr hX
    have hΦ_ess : ∀ X : B, R'.iLowerStar.essImage (Φ.functor.obj (R.iLowerStar.obj X)) := by
      intro X
      rw [R'.essImage_eq_kernel]
      change IsZero (R'.jStar.obj (Φ.functor.obj (R.iLowerStar.obj X)))
      have h0 : IsZero (R.jStar.obj (R.iLowerStar.obj X)) := by
        change R.jStar.kernel (R.iLowerStar.obj X)
        rw [← R.essImage_eq_kernel]; exact R.iLowerStar.obj_mem_essImage X
      exact IsZero.of_iso (Functor.map_isZero Θ.functor h0) (e.app (R.iLowerStar.obj X)).symm
    have hΦinv_ess : ∀ Y : B', R.iLowerStar.essImage (Φ.inverse.obj (R'.iLowerStar.obj Y)) := by
      intro Y
      rw [R.essImage_eq_kernel]
      change IsZero (R.jStar.obj (Φ.inverse.obj (R'.iLowerStar.obj Y)))
      have h0 : IsZero (R'.jStar.obj (R'.iLowerStar.obj Y)) := by
        change R'.jStar.kernel (R'.iLowerStar.obj Y)
        rw [← R'.essImage_eq_kernel]; exact R'.iLowerStar.obj_mem_essImage Y
      have e_inv : R'.jStar ⋙ Θ.inverse ≅ Φ.inverse ⋙ R.jStar := by
        calc R'.jStar ⋙ Θ.inverse
            ≅ (Φ.inverse ⋙ Φ.functor) ⋙ R'.jStar ⋙ Θ.inverse :=
              (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight Φ.counitIso.symm _
          _ ≅ Φ.inverse ⋙ (Φ.functor ⋙ R'.jStar) ⋙ Θ.inverse := Functor.associator _ _ _
          _ ≅ Φ.inverse ⋙ (R.jStar ⋙ Θ.functor) ⋙ Θ.inverse :=
              Functor.isoWhiskerLeft Φ.inverse (Functor.isoWhiskerRight e.symm _)
          _ ≅ Φ.inverse ⋙ R.jStar ⋙ (Θ.functor ⋙ Θ.inverse) :=
              Functor.isoWhiskerLeft Φ.inverse (Functor.associator _ _ _)
          _ ≅ Φ.inverse ⋙ R.jStar :=
              Functor.isoWhiskerLeft Φ.inverse (Functor.isoWhiskerLeft R.jStar Θ.unitIso.symm ≪≫ Functor.rightUnitor _)
      exact IsZero.of_iso (Functor.map_isZero Θ.inverse h0) (e_inv.app (R'.iLowerStar.obj Y)).symm
    let Ψfun : B ⥤ B' := R.iLowerStar ⋙ Φ.functor ⋙ R'.iStar
    let Ψinv : B' ⥤ B := R'.iLowerStar ⋙ Φ.inverse ⋙ R.iStar
    have eiLowerStar : R.iLowerStar ⋙ Φ.functor ≅ Ψfun ⋙ R'.iLowerStar :=
      NatIso.ofComponents (fun X => by
        have := hunit_iso_R' _ (hΦ_ess X)
        exact asIso (R'.adjILeft.unit.app (Φ.functor.obj (R.iLowerStar.obj X))))
        (fun {X1 X2} f => by exact R'.adjILeft.unit.naturality (Φ.functor.map (R.iLowerStar.map f)))
    have eiLowerStar_inv : R'.iLowerStar ⋙ Φ.inverse ≅ Ψinv ⋙ R.iLowerStar :=
      NatIso.ofComponents (fun Y => by
        have := hunit_iso_R _ (hΦinv_ess Y)
        exact asIso (R.adjILeft.unit.app (Φ.inverse.obj (R'.iLowerStar.obj Y))))
        (fun {Y1 Y2} f => by exact R.adjILeft.unit.naturality (Φ.inverse.map (R'.iLowerStar.map f)))
    have hΨunit : 𝟭 B ≅ Ψfun ⋙ Ψinv :=
      (asIso R.adjILeft.counit).symm ≪≫
      Functor.isoWhiskerRight ((Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft R.iLowerStar Φ.unitIso) R.iStar ≪≫
      Functor.isoWhiskerRight (Functor.associator _ _ _).symm R.iStar ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerRight eiLowerStar Φ.inverse) R.iStar ≪≫
      Functor.isoWhiskerRight (Functor.associator _ _ _) R.iStar ≪≫
      Functor.associator _ _ _
    have hΨcounit : Ψinv ⋙ Ψfun ≅ 𝟭 B' :=
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.associator _ _ _).symm R'.iStar ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerRight eiLowerStar_inv.symm Φ.functor) R'.iStar ≪≫
      Functor.isoWhiskerRight (Functor.associator _ _ _) R'.iStar ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerLeft R'.iLowerStar Φ.counitIso ≪≫ Functor.rightUnitor _) R'.iStar ≪≫
      asIso R'.adjILeft.counit
    let Ψ : B ≌ B' := CategoryTheory.Equivalence.mk Ψfun Ψinv hΨunit hΨcounit
    have adjIL1 : Φ.inverse ⋙ R.iStar ⊣ R.iLowerStar ⋙ Φ.functor := Φ.symm.toAdjunction.comp R.adjILeft
    have adjIL2 : R'.iStar ⋙ Ψ.inverse ⊣ Ψ.functor ⋙ R'.iLowerStar := R'.adjILeft.comp Ψ.symm.toAdjunction
    have eiL0 : Φ.inverse ⋙ R.iStar ≅ R'.iStar ⋙ Ψ.inverse :=
      adjIL1.leftAdjointUniq (adjIL2.ofNatIsoRight eiLowerStar.symm)
    have eiStar : R.iStar ⋙ Ψ.functor ≅ Φ.functor ⋙ R'.iStar :=
      (Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight Φ.unitIso _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft Φ.functor (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerLeft Φ.functor (Functor.isoWhiskerRight eiL0 Ψ.functor) ≪≫
      Functor.isoWhiskerLeft Φ.functor (Functor.associator _ _ _) ≪≫
      Functor.isoWhiskerLeft Φ.functor (Functor.isoWhiskerLeft R'.iStar Ψ.counitIso) ≪≫
      Functor.isoWhiskerLeft Φ.functor (Functor.rightUnitor _)
    have adjIR1 : R.iLowerStar ⋙ Φ.functor ⊣ Φ.inverse ⋙ R.iShriek := R.adjIRight.comp Φ.toAdjunction
    have adjIR2 : Ψ.functor ⋙ R'.iLowerStar ⊣ R'.iShriek ⋙ Ψ.inverse := Ψ.toAdjunction.comp R'.adjIRight
    have eiR0 : Φ.inverse ⋙ R.iShriek ≅ R'.iShriek ⋙ Ψ.inverse :=
      adjIR1.rightAdjointUniq (adjIR2.ofNatIsoLeft eiLowerStar.symm)
    have eiShriek : R.iShriek ⋙ Ψ.functor ≅ Φ.functor ⋙ R'.iShriek :=
      (Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight Φ.unitIso _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft Φ.functor (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerLeft Φ.functor (Functor.isoWhiskerRight eiR0 Ψ.functor) ≪≫
      Functor.isoWhiskerLeft Φ.functor (Functor.associator _ _ _) ≪≫
      Functor.isoWhiskerLeft Φ.functor (Functor.isoWhiskerLeft R'.iShriek Ψ.counitIso) ≪≫
      Functor.isoWhiskerLeft Φ.functor (Functor.rightUnitor _)
    exact ⟨Φ, Ψ, Θ, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, ⟨eiStar⟩, ⟨eiLowerStar⟩, ⟨eiShriek⟩, ⟨ejShriek⟩, ⟨e⟩, ⟨ejLowerStar⟩⟩
  · rintro ⟨Φ, _, Θ, _, _, _, _, _, _, _, _, _, _, ⟨e⟩, _⟩
    exact ⟨Φ, Θ, ⟨e⟩⟩

/- -------- Corollary 4.5 (claim_10) -------- -/

theorem prove_claim_10 : claim_10 := by
  intro B A C _ _ _ _ _ _ R
  have h4 := prove_claim_4 B A C R
  obtain ⟨hSerre, hLoc, _, hBiloc⟩ := h4.2.2.1
  let Y := R.iLowerStar.essImage
  let eC : C ≌ Y.isoModSerre.Localization := Localization.uniq R.jStar Y.isoModSerre.Q Y.isoModSerre
  have heC_iso : R.jStar ⋙ eC.functor ≅ Y.isoModSerre.Q :=
    Localization.compUniqFunctor R.jStar Y.isoModSerre.Q Y.isoModSerre
  have h3 := prove_claim_3 A Y
  have hiShriek_ker : R.iShriek.kernel = Y.rightOrthogonal := by
    ext M
    constructor
    · intro hM N f ⟨X, ⟨eX⟩⟩
      let h1 : R.iLowerStar.obj X ⟶ M := eX.hom ≫ f
      let h2 : X ⟶ R.iShriek.obj M := R.adjIRight.homEquiv X M h1
      have h2_0 : h2 = 0 := hM.eq_zero_of_tgt h2
      have h1_0 : h1 = 0 := (R.adjIRight.homEquiv X M).injective (by
        have : PreservesLimits R.iShriek := R.adjIRight.rightAdjoint_preservesLimits
        have : PreservesFiniteLimits R.iShriek := inferInstance
        change h2 = R.adjIRight.homEquiv X M 0
        rw [h2_0, Adjunction.homEquiv_unit]
        simp)
      rw [← cancel_epi eX.hom, comp_zero]; exact h1_0
    · intro hM
      change IsZero (R.iShriek.obj M)
      rw [IsZero.iff_id_eq_zero]
      apply (R.adjIRight.homEquiv (R.iShriek.obj M) M).symm.injective
      have h0 : R.adjIRight.counit.app M = 0 := hM _ (R.iLowerStar.obj_mem_essImage _)
      simp [Adjunction.homEquiv_counit, h0]
  have hiStar_ker : R.iStar.kernel = Y.leftOrthogonal := by
    ext M
    constructor
    · intro hM N f ⟨X, ⟨eX⟩⟩
      let h1 : M ⟶ R.iLowerStar.obj X := f ≫ eX.inv
      let h2 : R.iStar.obj M ⟶ X := (R.adjILeft.homEquiv M X).symm h1
      have h2_0 : h2 = 0 := hM.eq_zero_of_src h2
      have h1_0 : h1 = 0 := (R.adjILeft.homEquiv M X).symm.injective (by
        have : PreservesColimits R.iStar := R.adjILeft.leftAdjoint_preservesColimits
        have : PreservesFiniteColimits R.iStar := inferInstance
        change h2 = (R.adjILeft.homEquiv M X).symm 0
        rw [h2_0, Adjunction.homEquiv_counit]
        simp)
      rw [← cancel_mono eX.inv, zero_comp]; exact h1_0
    · intro hM
      change IsZero (R.iStar.obj M)
      rw [IsZero.iff_id_eq_zero]
      apply (R.adjILeft.homEquiv M (R.iStar.obj M)).injective
      have h0 : R.adjILeft.unit.app M = 0 := hM _ (R.iLowerStar.obj_mem_essImage _)
      simp [Adjunction.homEquiv_unit, h0]
  have hRG : rightPerp Y = fun M => R.iShriek.kernel M ∧ IsDivisible Y M := by
    rw [rightPerp_eq_rightOrthogonal_and_divisible, hiShriek_ker]
  have hLH : leftPerp Y = fun M => R.iStar.kernel M ∧ IsCodivisible Y M := by
    rw [leftPerp_eq_leftOrthogonal_and_codivisible, hiStar_ker]
  let jR : Y.isoModSerre.Localization ⥤ A := eC.inverse ⋙ R.jLowerStar
  let adjR : Y.isoModSerre.Q ⊣ jR := (R.adjJRight.comp eC.toAdjunction).ofNatIsoLeft heC_iso
  let jL : Y.isoModSerre.Localization ⥤ A := eC.inverse ⋙ R.jShriek
  let adjL : jL ⊣ Y.isoModSerre.Q := (eC.symm.toAdjunction.comp R.adjJLeft).ofNatIsoRight heC_iso
  have hR_ess : rightPerp Y = R.jLowerStar.essImage := by
    obtain ⟨jR', ⟨ejR'⟩, _, ⟨e2⟩⟩ := h3.2.2.2.2.2.1 jR ⟨adjR⟩
    ext M
    constructor
    · intro hM
      let M' : (rightPerp Y).FullSubcategory := ⟨M, hM⟩
      have h1 : jR.obj (Y.isoModSerre.Q.obj M) ≅ M :=
        (ejR'.app _).symm ≪≫ (rightPerp Y).ι.mapIso (e2.app M')
      exact ⟨eC.inverse.obj (Y.isoModSerre.Q.obj M), ⟨h1⟩⟩
    · rintro ⟨X, ⟨eX⟩⟩
      have hmem : rightPerp Y (jR.obj (eC.functor.obj X)) :=
        rightPerp_of_rightAdjoint_serreQ Y jR adjR (eC.functor.obj X)
      have hiso : jR.obj (eC.functor.obj X) ≅ M :=
        R.jLowerStar.mapIso (eC.unitIso.app X).symm ≪≫ eX
      exact (rightPerp_closedIso Y).of_iso hiso hmem
  have hL_ess : leftPerp Y = R.jShriek.essImage := by
    obtain ⟨jL', ⟨ejL'⟩, _, ⟨e2⟩⟩ := h3.2.2.2.2.2.2.2 jL ⟨adjL⟩
    ext M
    constructor
    · intro hM
      let M' : (leftPerp Y).FullSubcategory := ⟨M, hM⟩
      have h1 : jL.obj (Y.isoModSerre.Q.obj M) ≅ M :=
        (ejL'.app _).symm ≪≫ (leftPerp Y).ι.mapIso (e2.app M')
      exact ⟨eC.inverse.obj (Y.isoModSerre.Q.obj M), ⟨h1⟩⟩
    · rintro ⟨X, ⟨eX⟩⟩
      have hmem : leftPerp Y (jL.obj (eC.functor.obj X)) :=
        leftPerp_of_leftAdjoint_serreQ Y jL adjL (eC.functor.obj X)
      have hiso : jL.obj (eC.functor.obj X) ≅ M :=
        R.jShriek.mapIso (eC.unitIso.app X).symm ≪≫ eX
      exact (leftPerp_closedIso Y).of_iso hiso hmem
  let K : ObjectProperty A := fun M => R.iStar.kernel M ∧ R.iShriek.kernel M
  have hK_eq_jStar : (K.ι ⋙ R.jStar).IsEquivalence := by
    have : R.jStar.Additive := R.jStar_additive
    have : R.jShriek.Full := R.jShriek_full
    have : R.jShriek.Faithful := R.jShriek_faithful
    have : R.jLowerStar.Full := R.jLowerStar_full
    have : R.jLowerStar.Faithful := R.jLowerStar_faithful
    have : IsIso R.adjJLeft.unit := R.adjJLeft.unit_isIso_of_L_fully_faithful
    have : IsIso R.adjJRight.counit := R.adjJRight.counit_isIso_of_R_fully_faithful
    have : PreservesFiniteLimits R.jStar := h4.1.2.2.1
    have : PreservesFiniteColimits R.jStar := h4.1.2.2.2
    have hFaith : (K.ι ⋙ R.jStar).Faithful := by
      constructor
      intro M N f1 f2 heq
      apply ObjectProperty.hom_ext
      have h0 : R.jStar.map (f1.hom - f2.hom) = 0 := by
        rw [R.jStar.map_sub]; exact sub_eq_zero.mpr heq
      have him_ker : R.jStar.kernel (Abelian.image (f1.hom - f2.hom)) := by
        change IsZero (R.jStar.obj (Abelian.image (f1.hom - f2.hom)))
        have h1 : IsZero (Abelian.image (R.jStar.map (f1.hom - f2.hom))) := by
          have hfac : Abelian.factorThruImage (R.jStar.map (f1.hom - f2.hom)) ≫
              Abelian.image.ι (R.jStar.map (f1.hom - f2.hom)) = 0 :=
            (Abelian.image.fac _).trans h0
          have hι0 : Abelian.image.ι (R.jStar.map (f1.hom - f2.hom)) = 0 := by
            rw [← cancel_epi (Abelian.factorThruImage (R.jStar.map (f1.hom - f2.hom))), hfac, comp_zero]
          exact IsZero.of_mono_eq_zero _ hι0
        exact IsZero.of_iso h1 (Abelian.PreservesImage.iso R.jStar (f1.hom - f2.hom))
      have him_Y : Y (Abelian.image (f1.hom - f2.hom)) := by
        change R.iLowerStar.essImage _; rw [R.essImage_eq_kernel]; exact him_ker
      have hM_lo : Y.leftOrthogonal M.obj := by rw [← hiStar_ker]; exact M.property.1
      have hp0 : Abelian.factorThruImage (f1.hom - f2.hom) = 0 := hM_lo _ him_Y
      have hsub : f1.hom - f2.hom = 0 := by rw [← Abelian.image.fac (f1.hom - f2.hom), hp0, zero_comp]
      exact sub_eq_zero.mp hsub
    have hFull : (K.ι ⋙ R.jStar).Full := by
      constructor
      intro M N g
      obtain ⟨B1, f1, hf1ε, hεη, hf1_mono, hEx1, hEx2, hη_epi⟩ := (h4.2.2.2 M.obj).1
      have : R.iLowerStar.Additive := R.iLowerStar_additive
      have hzero : IsZero (R.iLowerStar.obj (R.iStar.obj M.obj)) := Functor.map_isZero R.iLowerStar M.property.1
      have hε_epi : Epi (R.adjJLeft.counit.app M.obj) := by
        have hS2 : (ShortComplex.mk (R.adjJLeft.counit.app M.obj) (R.adjILeft.unit.app M.obj) hεη).Exact := hEx2
        exact hS2.epi_f (hzero.eq_zero_of_tgt _)
      let h : R.jShriek.obj (R.jStar.obj M.obj) ⟶ N.obj := R.jShriek.map g ≫ R.adjJLeft.counit.app N.obj
      have hN_ro : Y.rightOrthogonal N.obj := by rw [← hiShriek_ker]; exact N.property.2
      have hf1h : f1 ≫ h = 0 := hN_ro _ (R.iLowerStar.obj_mem_essImage B1)
      have hS1 : (ShortComplex.mk f1 (R.adjJLeft.counit.app M.obj) hf1ε).ShortExact :=
        { exact := hEx1, mono_f := hf1_mono, epi_g := hε_epi }
      obtain ⟨f, hf⟩ := Cofork.IsColimit.desc' hS1.gIsCokernel h (by simpa using hf1h)
      refine ⟨ObjectProperty.homMk f, ?_⟩
      change R.jStar.map f = g
      have hε_iso_M : IsIso (R.jStar.map (R.adjJLeft.counit.app M.obj)) := by
        have htri := R.adjJLeft.right_triangle_components M.obj
        have : IsIso (R.adjJLeft.unit.app (R.jStar.obj M.obj) ≫ R.jStar.map (R.adjJLeft.counit.app M.obj)) := by
          rw [htri]; exact IsIso.id _
        exact IsIso.of_isIso_comp_left (R.adjJLeft.unit.app (R.jStar.obj M.obj)) (R.jStar.map (R.adjJLeft.counit.app M.obj))
      have hf' : R.adjJLeft.counit.app M.obj ≫ f = h := hf
      rw [← cancel_epi (R.jStar.map (R.adjJLeft.counit.app M.obj)), ← R.jStar.map_comp, hf']
      change R.jStar.map (R.jShriek.map g ≫ R.adjJLeft.counit.app N.obj) = _
      have hnat := R.adjJLeft.unit.naturality g
      dsimp at hnat
      rw [R.jStar.map_comp, ← cancel_epi (R.adjJLeft.unit.app (R.jStar.obj M.obj)),
          ← Category.assoc, ← Category.assoc, ← hnat, Category.assoc,
          R.adjJLeft.right_triangle_components N.obj, Category.comp_id,
          R.adjJLeft.right_triangle_components M.obj]
      exact (Category.id_comp g).symm
    have hEss : (K.ι ⋙ R.jStar).EssSurj := by
      refine ⟨fun X => ?_⟩
      let t : R.jShriek.obj X ⟶ R.jLowerStar.obj X :=
        R.adjJRight.unit.app (R.jShriek.obj X) ≫ R.jLowerStar.map (inv (R.adjJLeft.unit.app X))
      let M := Abelian.image t
      have hM_lo : R.iStar.kernel M := by
        rw [hiStar_ker, ObjectProperty.leftOrthogonal_iff]
        intro N k hN
        rw [← cancel_epi (Abelian.factorThruImage t), comp_zero]
        have h0 : R.iStar.kernel (R.jShriek.obj X) := recollement_iStar_jShriek_zero R X
        rw [hiStar_ker] at h0
        exact h0 _ hN
      have hM_ro : R.iShriek.kernel M := by
        rw [hiShriek_ker, ObjectProperty.rightOrthogonal_iff]
        intro N k hN
        rw [← cancel_mono (Abelian.image.ι t), zero_comp]
        have h0 : R.iShriek.kernel (R.jLowerStar.obj X) := recollement_iShriek_jLowerStar_zero R X
        rw [hiShriek_ker] at h0
        exact h0 _ hN
      have ht_iso : IsIso (R.jStar.map t) := by
        have ht_eq : R.jStar.map t = inv (R.adjJLeft.unit.app X) ≫ inv (R.adjJRight.counit.app X) := by
          rw [← cancel_mono (R.adjJRight.counit.app X), Category.assoc, IsIso.inv_hom_id, Category.comp_id]
          calc R.jStar.map t ≫ R.adjJRight.counit.app X
              = R.jStar.map (R.adjJRight.unit.app (R.jShriek.obj X)) ≫
                  (R.jStar.map (R.jLowerStar.map (inv (R.adjJLeft.unit.app X))) ≫ R.adjJRight.counit.app X) := by
                simp only [t, R.jStar.map_comp, Category.assoc]
            _ = (R.jStar.map (R.adjJRight.unit.app (R.jShriek.obj X)) ≫
                  R.adjJRight.counit.app (R.jStar.obj (R.jShriek.obj X))) ≫ inv (R.adjJLeft.unit.app X) := by
                have hnat := R.adjJRight.counit.naturality (inv (R.adjJLeft.unit.app X))
                dsimp at hnat
                rw [hnat, ← Category.assoc]
            _ = inv (R.adjJLeft.unit.app X) := by
                have htri := R.adjJRight.left_triangle_components (R.jShriek.obj X)
                erw [htri, Category.id_comp]
        rw [ht_eq]; infer_instance
      have him_iso : R.jStar.obj M ≅ R.jStar.obj (R.jLowerStar.obj X) := by
        have h1 := Abelian.PreservesImage.iso R.jStar t
        have : Epi (Abelian.image.ι (R.jStar.map t)) := by
          have : Abelian.factorThruImage (R.jStar.map t) ≫ Abelian.image.ι (R.jStar.map t) = R.jStar.map t :=
            Abelian.image.fac _
          exact epi_of_epi_fac this
        have : IsIso (Abelian.image.ι (R.jStar.map t)) := isIso_of_mono_of_epi _
        exact h1 ≪≫ asIso (Abelian.image.ι (R.jStar.map t))
      exact ⟨⟨M, hM_lo, hM_ro⟩, ⟨him_iso ≪≫ asIso (R.adjJRight.counit.app X)⟩⟩
    exact {}
  have hK_eq_Q : (K.ι ⋙ Y.isoModSerre.Q).IsEquivalence := by
    have : ((K.ι ⋙ R.jStar) ⋙ eC.functor).IsEquivalence := inferInstance
    exact CategoryTheory.Functor.isEquivalence_of_iso
      (Functor.associator K.ι R.jStar eC.functor ≪≫ Functor.isoWhiskerLeft K.ι heC_iso)
  refine ⟨hSerre, ⟨hRG, hRG.symm.trans hR_ess, h3.2.2.2.2.1.mpr hBiloc.1⟩,
    ⟨hLH, hLH.symm.trans hL_ess, h3.2.2.2.2.2.2.1.mpr hBiloc.2⟩, hK_eq_Q⟩


/- ===================== PROOFS: BATCH 3 (claim 5: Proposition 3.1) ===================== -/

lemma ttfTriple_ext {A : Type*} [Category* A] [Abelian A]
    {t1 t2 : TTFTripleType A} (hY : t1.1.2.1 = t2.1.2.1) : t1 = t2 := by
  rcases t1 with ⟨⟨X1, Y1, Z1⟩, hXY1, hYZ1⟩
  rcases t2 with ⟨⟨X2, Y2, Z2⟩, hXY2, hYZ2⟩
  dsimp at hY
  subst hY
  have hX : X1 = X2 := by
    have h1 := (torsionTheory_of_isTorsionPair hXY1).1
    have h2 := (torsionTheory_of_isTorsionPair hXY2).1
    exact h1.symm.trans h2
  have hZ : Z1 = Z2 := by
    have h1 := (torsionTheory_of_isTorsionPair hYZ1).2
    have h2 := (torsionTheory_of_isTorsionPair hYZ2).2
    exact h1.symm.trans h2
  subst hX; subst hZ; rfl

lemma ttf_exists_right_adjoint_of_torsionPair {A : Type 1} [Category.{0} A] [Abelian A]
    [WellPowered.{0} A] [HasLimits A] [HasColimits A]
    {Y Z : ObjectProperty A} (hYZ : IsTorsionPair Y Z) :
    ∃ (R_Y : A ⥤ Y.FullSubcategory) (adj : Y.ι ⊣ R_Y),
      (∀ M : A, Mono (adj.counit.app M)) ∧
      (∀ M : A, Z (cokernel (adj.counit.app M))) := by
  have hTY : Abelian.TorsionTheory Y Z := torsionTheory_of_isTorsionPair hYZ
  have : Abelian.IsTorsionClass Y := hTY.isTorsionClass
  have hZeq : Z = Y.rightOrthogonal := hTY.2.symm
  let tY : ∀ M : A, Subobject M := fun M => Subobject.sSup.{0} {C : Subobject M | Y (C : A)}
  have hY_obj : ∀ M : A, Y (tY M : A) := fun M => Y.prop_subobjectSSup.{0} _ (fun _ h => h)
  have hZ_cok : ∀ M : A, Z (cokernel (tY M).arrow) := fun M => by
    rw [hZeq]; exact ObjectProperty.rightOrthogonal_cokernel_sSup.{0} Y M
  have hS : ∀ M : A, (ShortComplex.mk (tY M).arrow (cokernel.π (tY M).arrow)
      (cokernel.condition _)).ShortExact := fun M =>
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
  have hLift : ∀ {W M : A}, Y W → ∀ g : W ⟶ M, ∃ u : W ⟶ (tY M : A), u ≫ (tY M).arrow = g := by
    intro W M hW g
    have h0 : g ≫ cokernel.π (tY M).arrow = 0 := hYZ.2.2.1 _ _ hW (hZ_cok M) _
    obtain ⟨u, hu⟩ := Fork.IsLimit.lift' (hS M).fIsKernel g (by simpa using h0)
    exact ⟨u, hu⟩
  let liftHom : ∀ {W M : A}, Y W → (W ⟶ M) → (W ⟶ (tY M : A)) :=
    fun hW g => Classical.choose (hLift hW g)
  have liftHom_fac : ∀ {W M : A} (hW : Y W) (g : W ⟶ M),
      liftHom hW g ≫ (tY M).arrow = g :=
    fun hW g => Classical.choose_spec (hLift hW g)
  let R_Y : A ⥤ Y.FullSubcategory :=
    { obj := fun M => ⟨(tY M : A), hY_obj M⟩
      map := fun {M N} f => ObjectProperty.homMk (liftHom (hY_obj M) ((tY M).arrow ≫ f))
      map_id := fun M => by
        apply ObjectProperty.hom_ext
        rw [← cancel_mono (tY M).arrow]
        change liftHom (hY_obj M) ((tY M).arrow ≫ 𝟙 M) ≫ (tY M).arrow = 𝟙 _ ≫ (tY M).arrow
        rw [liftHom_fac (hY_obj M) ((tY M).arrow ≫ 𝟙 M), Category.comp_id, Category.id_comp]
      map_comp := fun {M N P} f g => by
        apply ObjectProperty.hom_ext
        rw [← cancel_mono (tY P).arrow]
        change liftHom (hY_obj M) ((tY M).arrow ≫ f ≫ g) ≫ (tY P).arrow =
          (liftHom (hY_obj M) ((tY M).arrow ≫ f) ≫ liftHom (hY_obj N) ((tY N).arrow ≫ g)) ≫ (tY P).arrow
        rw [liftHom_fac (hY_obj M) ((tY M).arrow ≫ f ≫ g), Category.assoc,
            liftHom_fac (hY_obj N) ((tY N).arrow ≫ g)]
        symm
        rw [← Category.assoc, liftHom_fac (hY_obj M) ((tY M).arrow ≫ f), Category.assoc] }
  let adj : Y.ι ⊣ R_Y := Adjunction.mkOfHomEquiv
    { homEquiv := fun W M =>
        { toFun := fun g => ObjectProperty.homMk (liftHom W.property g)
          invFun := fun u => u.hom ≫ (tY M).arrow
          left_inv := fun g => liftHom_fac W.property g
          right_inv := fun u => by
            apply ObjectProperty.hom_ext
            rw [← cancel_mono (tY M).arrow]
            exact liftHom_fac W.property (u.hom ≫ (tY M).arrow) }
      homEquiv_naturality_left_symm := fun f u => by
        change (f.hom ≫ u.hom) ≫ (tY _).arrow = f.hom ≫ u.hom ≫ (tY _).arrow
        rw [Category.assoc]
      homEquiv_naturality_right := fun {W M N} g f => by
        apply ObjectProperty.hom_ext
        rw [← cancel_mono (tY N).arrow]
        change liftHom W.property (g ≫ f) ≫ (tY N).arrow =
          (liftHom W.property g ≫ liftHom (hY_obj M) ((tY M).arrow ≫ f)) ≫ (tY N).arrow
        rw [liftHom_fac W.property (g ≫ f), Category.assoc,
            liftHom_fac (hY_obj M) ((tY M).arrow ≫ f), ← Category.assoc,
            liftHom_fac W.property g] }
  have hcounit : ∀ M : A, adj.counit.app M = (tY M).arrow := fun M => by
    change 𝟙 ((tY M : A)) ≫ (tY M).arrow = (tY M).arrow
    exact Category.id_comp _
  refine ⟨R_Y, adj, fun M => ?_, fun M => ?_⟩
  · rw [hcounit M]; infer_instance
  · rw [hcounit M]; exact hZ_cok M

lemma ttf_exists_left_adjoint_of_torsionPair {A : Type 1} [Category.{0} A] [Abelian A]
    {X Y : ObjectProperty A} (hXY : IsTorsionPair X Y) :
    ∃ (L_Y : A ⥤ Y.FullSubcategory), Nonempty (L_Y ⊣ Y.ι) := by
  let ses : ∀ M : A, { S : ShortComplex A // S.X₂ = M ∧ S.ShortExact ∧ X S.X₁ ∧ Y S.X₃ } :=
    fun M => ⟨Classical.choose (hXY.2.2.2 M), Classical.choose_spec (hXY.2.2.2 M)⟩
  let π : ∀ M : A, M ⟶ (ses M).1.X₃ := fun M => (eqToIso (ses M).2.1.symm).hom ≫ (ses M).1.g
  have hπ_epi : ∀ M : A, Epi (π M) := fun M => by
    have : Epi (ses M).1.g := (ses M).2.2.1.epi_g
    exact epi_comp _ _
  have hDesc : ∀ {M W : A}, Y W → ∀ g : M ⟶ W, ∃ u : (ses M).1.X₃ ⟶ W, π M ≫ u = g := by
    intro M W hW g
    let g' : (ses M).1.X₂ ⟶ W := (eqToIso (ses M).2.1).hom ≫ g
    have h0 : (ses M).1.f ≫ g' = 0 := hXY.2.2.1 _ _ (ses M).2.2.2.1 hW _
    obtain ⟨u, hu⟩ := Cofork.IsColimit.desc' (ses M).2.2.1.gIsCokernel g' (by simpa using h0)
    refine ⟨u, ?_⟩
    change ((eqToIso (ses M).2.1.symm).hom ≫ (ses M).1.g) ≫ u = g
    rw [Category.assoc]
    have hu' : (ses M).1.g ≫ u = g' := hu
    rw [hu']
    simp [g']
  let descHom : ∀ {M W : A}, Y W → (M ⟶ W) → ((ses M).1.X₃ ⟶ W) :=
    fun hW g => Classical.choose (hDesc hW g)
  have descHom_fac : ∀ {M W : A} (hW : Y W) (g : M ⟶ W),
      π M ≫ descHom hW g = g :=
    fun hW g => Classical.choose_spec (hDesc hW g)
  let L_Y : A ⥤ Y.FullSubcategory :=
    { obj := fun M => ⟨(ses M).1.X₃, (ses M).2.2.2.2⟩
      map := fun {M N} f => ObjectProperty.homMk (descHom (ses N).2.2.2.2 (f ≫ π N))
      map_id := fun M => by
        apply ObjectProperty.hom_ext
        have := hπ_epi M
        rw [← cancel_epi (π M)]
        change π M ≫ descHom (ses M).2.2.2.2 (𝟙 M ≫ π M) = π M ≫ 𝟙 _
        rw [descHom_fac (ses M).2.2.2.2 (𝟙 M ≫ π M), Category.id_comp, Category.comp_id]
      map_comp := fun {M N P} f g => by
        apply ObjectProperty.hom_ext
        have := hπ_epi M
        rw [← cancel_epi (π M)]
        change π M ≫ descHom (ses P).2.2.2.2 ((f ≫ g) ≫ π P) =
          π M ≫ (descHom (ses N).2.2.2.2 (f ≫ π N) ≫ descHom (ses P).2.2.2.2 (g ≫ π P))
        rw [descHom_fac (ses P).2.2.2.2 ((f ≫ g) ≫ π P)]
        symm
        rw [← Category.assoc, descHom_fac (ses N).2.2.2.2 (f ≫ π N), Category.assoc,
            descHom_fac (ses P).2.2.2.2 (g ≫ π P), Category.assoc] }
  let adj : L_Y ⊣ Y.ι := Adjunction.mkOfHomEquiv
    { homEquiv := fun M W =>
        { toFun := fun u => π M ≫ u.hom
          invFun := fun g => ObjectProperty.homMk (descHom W.property g)
          left_inv := fun u => by
            apply ObjectProperty.hom_ext
            have := hπ_epi M
            rw [← cancel_epi (π M)]
            exact descHom_fac W.property (π M ≫ u.hom)
          right_inv := fun g => descHom_fac W.property g }
      homEquiv_naturality_left_symm := fun {M N W} f g => by
        apply ObjectProperty.hom_ext
        have := hπ_epi M
        rw [← cancel_epi (π M)]
        change π M ≫ descHom W.property (f ≫ g) =
          π M ≫ (descHom (ses N).2.2.2.2 (f ≫ π N) ≫ descHom W.property g)
        rw [descHom_fac W.property (f ≫ g)]
        symm
        rw [← Category.assoc, descHom_fac (ses N).2.2.2.2 (f ≫ π N), Category.assoc,
            descHom_fac W.property g]
      homEquiv_naturality_right := fun {M W W'} u k => by
        change π M ≫ (u.hom ≫ k.hom) = (π M ≫ u.hom) ≫ k.hom
        exact (Category.assoc (π M) u.hom k.hom).symm }
  exact ⟨L_Y, ⟨adj⟩⟩

noncomputable def ttfToRadicalData {A : Type 1} [Category.{0} A] [Abelian A]
    [WellPowered.{0} A] [HasLimits A] [HasColimits A]
    (t : TTFTripleType A) : LeftExactProdRadicalData A := by
  let X := t.1.1
  let Y := t.1.2.1
  let Z := t.1.2.2
  have hXY : IsTorsionPair X Y := t.2.1
  have hYZ : IsTorsionPair Y Z := t.2.2
  have hR := ttf_exists_right_adjoint_of_torsionPair hYZ
  let R_Y := Classical.choose hR
  have hR' := Classical.choose_spec hR
  let adjR : Y.ι ⊣ R_Y := Classical.choose hR'
  have hR_spec := Classical.choose_spec hR'
  have hL := ttf_exists_left_adjoint_of_torsionPair hXY
  let L_Y := Classical.choose hL
  let adjL : L_Y ⊣ Y.ι := Classical.choice (Classical.choose_spec hL)
  have : PreservesLimits R_Y := adjR.rightAdjoint_preservesLimits
  have : PreservesLimits Y.ι := adjL.rightAdjoint_preservesLimits
  have : PreservesLimits (R_Y ⋙ Y.ι) := inferInstance
  refine
    { F := R_Y ⋙ Y.ι
      μ := adjR.counit
      mono_μ := hR_spec.1
      rad := fun M => ?_
      leftExact := inferInstance
      presProd := fun J => inferInstance }
  have hmono : Mono (adjR.counit.app (cokernel (adjR.counit.app M))) := hR_spec.1 _
  have h0 : adjR.counit.app (cokernel (adjR.counit.app M)) = 0 :=
    hYZ.2.2.1 _ _ (R_Y.obj (cokernel (adjR.counit.app M))).property (hR_spec.2 M) _
  exact IsZero.of_mono_eq_zero _ h0

lemma radical_μ_app_F_isIso {A : Type 1} [Category.{0} A] [Abelian A]
    (R : LeftExactProdRadicalData A) (M : A) :
    IsIso (R.μ.app (R.F.obj M)) := by
  haveI : PreservesFiniteLimits R.F := R.leftExact
  haveI : Mono (R.μ.app M) := R.mono_μ M
  let S : ShortComplex A := ShortComplex.mk (R.μ.app M) (cokernel.π (R.μ.app M)) (cokernel.condition _)
  have hS : S.ShortExact := { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
  have hKer : IsLimit (KernelFork.ofι (R.F.map (R.μ.app M)) (by
      rw [← R.F.map_comp, cokernel.condition, R.F.map_zero])) :=
    (KernelFork.isLimitMapConeEquiv _ R.F).1 (isLimitOfPreserves R.F hS.fIsKernel)
  have h0 : 𝟙 (R.F.obj M) ≫ R.F.map (cokernel.π (R.μ.app M)) = 0 :=
    (R.rad M).eq_zero_of_tgt _
  obtain ⟨s, hs⟩ := Fork.IsLimit.lift' hKer (𝟙 (R.F.obj M)) (by simpa using h0)
  have hmonoF : Mono (R.F.map (R.μ.app M)) := R.F.map_mono (R.μ.app M)
  have hs' : s ≫ R.F.map (R.μ.app M) = 𝟙 (R.F.obj M) := hs
  have hFiso : IsIso (R.F.map (R.μ.app M)) :=
    ⟨⟨s, by rw [← cancel_mono (R.F.map (R.μ.app M))]; simp [Category.assoc, hs'], hs'⟩⟩
  have hnat : R.F.map (R.μ.app M) ≫ R.μ.app M = R.μ.app (R.F.obj M) ≫ R.μ.app M :=
    R.μ.naturality (R.μ.app M)
  have heq : R.μ.app (R.F.obj M) = R.F.map (R.μ.app M) :=
    (cancel_mono (R.μ.app M)).mp hnat.symm
  rw [heq]; exact hFiso

lemma radical_isZero_iff_rightOrthogonal {A : Type 1} [Category.{0} A] [Abelian A]
    (R : LeftExactProdRadicalData A) (M : A) :
    IsZero (R.F.obj M) ↔ ObjectProperty.rightOrthogonal (fun X : A => IsIso (R.μ.app X)) M := by
  constructor
  · intro h0 W g hW
    haveI : IsIso (R.μ.app W) := hW
    have hnat : R.F.map g ≫ R.μ.app M = R.μ.app W ≫ g := R.μ.naturality g
    rw [← cancel_epi (R.μ.app W), comp_zero, ← hnat, h0.eq_zero_of_tgt (R.F.map g), zero_comp]
  · intro hro
    haveI : Mono (R.μ.app M) := R.mono_μ M
    have h0 : R.μ.app M = 0 := hro (R.μ.app M) (radical_μ_app_F_isIso R M)
    exact IsZero.of_mono_eq_zero _ h0

noncomputable def radicalDataToTTF {A : Type 1} [Category.{0} A] [Abelian A]
    [WellPowered.{0} A] [HasLimits A] [HasColimits A]
    (R : LeftExactProdRadicalData A) : TTFTripleType A := by
  let Y : ObjectProperty A := fun M => IsIso (R.μ.app M)
  haveI : PreservesFiniteLimits R.F := R.leftExact
  have hYiso : Y.IsClosedUnderIsomorphisms :=
    { of_iso := fun {M N} e hM => by
        haveI : IsIso (R.μ.app M) := hM
        have hnat : R.F.map e.hom ≫ R.μ.app N = R.μ.app M ≫ e.hom := R.μ.naturality e.hom
        have : IsIso (R.F.map e.hom ≫ R.μ.app N) := by rw [hnat]; infer_instance
        exact IsIso.of_isIso_comp_left (R.F.map e.hom) (R.μ.app N) }
  have hSub : Y.IsClosedUnderSubobjects := by
    refine ⟨fun {M N} i hi hN => ?_⟩
    haveI : Mono i := hi
    haveI : IsIso (R.μ.app N) := hN
    haveI : Mono (R.μ.app M) := R.mono_μ M
    haveI : Mono (R.μ.app (cokernel i)) := R.mono_μ _
    let S : ShortComplex A := ShortComplex.mk i (cokernel.π i) (cokernel.condition _)
    have hS : S.ShortExact := { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
    have hKer : IsLimit (KernelFork.ofι (R.F.map i) (by rw [← R.F.map_comp, cokernel.condition, R.F.map_zero])) :=
      (KernelFork.isLimitMapConeEquiv _ R.F).1 (isLimitOfPreserves R.F hS.fIsKernel)
    let g : M ⟶ R.F.obj N := i ≫ inv (R.μ.app N)
    have hg0 : g ≫ R.F.map (cokernel.π i) = 0 := by
      rw [← cancel_mono (R.μ.app (cokernel i)), zero_comp, Category.assoc]
      have hnat : R.F.map (cokernel.π i) ≫ R.μ.app (cokernel i) = R.μ.app N ≫ cokernel.π i :=
        R.μ.naturality (cokernel.π i)
      rw [hnat]
      simp [g]
    obtain ⟨s, hs⟩ := Fork.IsLimit.lift' hKer g (by simpa using hg0)
    have hs' : s ≫ R.F.map i = g := hs
    have hsec : s ≫ R.μ.app M = 𝟙 M := by
      have hnat : R.F.map i ≫ R.μ.app N = R.μ.app M ≫ i := R.μ.naturality i
      rw [← cancel_mono i, Category.assoc, ← hnat, ← Category.assoc, hs']
      simp [g]
    exact ⟨⟨s, by rw [← cancel_mono (R.μ.app M)]; simp [Category.assoc, hsec], hsec⟩⟩
  have hQuot : Y.IsClosedUnderQuotients := by
    refine ⟨fun {M N} p hp hM => ?_⟩
    haveI : Epi p := hp
    haveI : IsIso (R.μ.app M) := hM
    haveI : Mono (R.μ.app N) := R.mono_μ N
    have hnat : R.F.map p ≫ R.μ.app N = R.μ.app M ≫ p := R.μ.naturality p
    have : Epi (R.F.map p ≫ R.μ.app N) := by rw [hnat]; infer_instance
    have : Epi (R.μ.app N) := epi_of_epi (R.F.map p) (R.μ.app N)
    exact isIso_of_mono_of_epi (R.μ.app N)
  have hExt : Y.IsClosedUnderExtensions := by
    refine ⟨fun {S} hS h1 h3 => ?_⟩
    haveI : Mono (R.μ.app S.X₂) := R.mono_μ S.X₂
    have hro : Y.rightOrthogonal (cokernel (R.μ.app S.X₂)) :=
      (radical_isZero_iff_rightOrthogonal R _).mp (R.rad S.X₂)
    have hf0 : S.f ≫ cokernel.π (R.μ.app S.X₂) = 0 := hro _ h1
    obtain ⟨h, hh⟩ := Cofork.IsColimit.desc' hS.gIsCokernel (cokernel.π (R.μ.app S.X₂)) (by simpa using hf0)
    have hh0 : h = 0 := hro _ h3
    have hπ0 : cokernel.π (R.μ.app S.X₂) = 0 := by
      have hh' : S.g ≫ h = cokernel.π (R.μ.app S.X₂) := hh
      rw [← hh', hh0, comp_zero]
    have : Epi (R.μ.app S.X₂) := by
      rw [Preadditive.epi_iff_cancel_zero]
      intro W k hk
      rw [← cokernel.π_desc (R.μ.app S.X₂) k hk, hπ0, zero_comp]
    exact isIso_of_mono_of_epi (R.μ.app S.X₂)
  have hCoprod : ∀ J : Type 0, Y.IsClosedUnderColimitsOfShape (Discrete J) := by
    intro J
    refine ObjectProperty.IsClosedUnderColimitsOfShape.mk' ?_
    rintro _ ⟨F, hF⟩
    let c := colimit.cocone F
    let hc := colimit.isColimit F
    haveI : Mono (R.μ.app c.pt) := R.mono_μ c.pt
    have hro : Y.rightOrthogonal (cokernel (R.μ.app c.pt)) :=
      (radical_isZero_iff_rightOrthogonal R _).mp (R.rad c.pt)
    have hπ0 : cokernel.π (R.μ.app c.pt) = 0 := by
      apply hc.hom_ext
      intro j
      rw [comp_zero]
      exact hro _ (hF j)
    have : Epi (R.μ.app c.pt) := by
      rw [Preadditive.epi_iff_cancel_zero]
      intro W k hk
      rw [← cokernel.π_desc (R.μ.app c.pt) k hk, hπ0, zero_comp]
    exact isIso_of_mono_of_epi (R.μ.app c.pt)
  have hProd : ∀ J : Type 0, Y.IsClosedUnderLimitsOfShape (Discrete J) := by
    intro J
    haveI : PreservesLimitsOfShape (Discrete J) R.F := R.presProd J
    refine ObjectProperty.IsClosedUnderLimitsOfShape.mk' ?_
    rintro _ ⟨F, hF⟩
    let c := limit.cone F
    let hc := limit.isLimit F
    haveI : Mono (R.μ.app c.pt) := R.mono_μ c.pt
    have hcF : IsLimit (R.F.mapCone c) := isLimitOfPreserves R.F hc
    let d : Cone (F ⋙ R.F) :=
      { pt := c.pt
        π :=
          { app := fun j => c.π.app j ≫ @inv _ _ _ _ (R.μ.app (F.obj j)) (hF j)
            naturality := fun {i j} f => by
              cases i; cases j
              have heq := Discrete.eq_of_hom f
              subst heq
              have hf : f = 𝟙 _ := Subsingleton.elim f (𝟙 _)
              subst hf
              simp } }
    let s : c.pt ⟶ R.F.obj c.pt := hcF.lift d
    have hs_fac : ∀ j : Discrete J, s ≫ R.F.map (c.π.app j) =
        c.π.app j ≫ @inv _ _ _ _ (R.μ.app (F.obj j)) (hF j) :=
      fun j => hcF.fac d j
    have hsec : s ≫ R.μ.app c.pt = 𝟙 c.pt := by
      apply hc.hom_ext
      intro j
      have hnat : R.F.map (c.π.app j) ≫ R.μ.app (F.obj j) = R.μ.app c.pt ≫ c.π.app j :=
        R.μ.naturality (c.π.app j)
      rw [Category.id_comp, Category.assoc, ← hnat, ← Category.assoc, hs_fac j, Category.assoc]
      haveI : IsIso (R.μ.app (F.obj j)) := hF j
      rw [IsIso.inv_hom_id, Category.comp_id]
    exact ⟨⟨s, by
      have : Mono (R.μ.app (limit F)) := R.mono_μ (limit F)
      have hsec' : s ≫ R.μ.app (limit F) = 𝟙 (limit F) := hsec
      rw [← cancel_mono (R.μ.app (limit F)), Category.assoc, hsec']
      simp, hsec⟩⟩
  have hTor : Abelian.IsTorsionClass Y :=
    (Abelian.isTorsionClass_iff_of_wellPowered.{0} Y).mpr ⟨hQuot, hExt, hCoprod⟩
  have hTorFree : Abelian.IsTorsionFreeClass Y :=
    (Abelian.isTorsionFreeClass_iff_of_wellPowered.{0} Y).mpr ⟨hSub, hExt, hProd⟩
  exact ⟨(Y.leftOrthogonal, Y, Y.rightOrthogonal),
    isTorsionPair_leftOrthogonal_of_isTorsionFreeClass Y,
    isTorsionPair_rightOrthogonal_of_isTorsionClass Y⟩

noncomputable def ttfEquivRadical (A : Type 1) [Category.{0} A] [Abelian A]
    [WellPowered.{0} A] [HasLimits A] [HasColimits A] :
    TTFTripleType A ≃ LeftExactProdRadicalType A where
  toFun t := Quotient.mk (radicalSetoid A) (ttfToRadicalData t)
  invFun := Quotient.lift radicalDataToTTF (by
    intro R1 R2 ⟨e, he⟩
    apply ttfTriple_ext
    funext M
    apply propext
    change IsIso (R1.μ.app M) ↔ IsIso (R2.μ.app M)
    have hM : e.hom.app M ≫ R2.μ.app M = R1.μ.app M := congrArg (fun η => η.app M) he
    rw [← hM]
    constructor
    · intro h; exact IsIso.of_isIso_comp_left (e.hom.app M) (R2.μ.app M)
    · intro h; infer_instance)
  left_inv t := by
    apply ttfTriple_ext
    funext M
    apply propext
    change IsIso ((ttfToRadicalData t).μ.app M) ↔ t.1.2.1 M
    let Y := t.1.2.1
    let Z := t.1.2.2
    have hYZ : IsTorsionPair Y Z := t.2.2
    let R := ttfToRadicalData t
    haveI : Mono (R.μ.app M) := R.mono_μ M
    have hR_Y : Y (R.F.obj M) := by
      dsimp [R, ttfToRadicalData]
      exact (Classical.choose (ttf_exists_right_adjoint_of_torsionPair hYZ) |>.obj M).property
    have hR_Z : Z (cokernel (R.μ.app M)) := by
      dsimp [R, ttfToRadicalData]
      exact (Classical.choose_spec (Classical.choose_spec (ttf_exists_right_adjoint_of_torsionPair hYZ))).2 M
    constructor
    · intro hIso
      exact hYZ.1.of_iso (asIso (R.μ.app M)) hR_Y
    · intro hM
      have h0 : cokernel.π (R.μ.app M) = 0 := hYZ.2.2.1 _ _ hM hR_Z _
      have : Epi (R.μ.app M) := by
        rw [Preadditive.epi_iff_cancel_zero]
        intro W k hk
        rw [← cokernel.π_desc (R.μ.app M) k hk, h0, zero_comp]
      exact isIso_of_mono_of_epi (R.μ.app M)
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h R =>
      apply Quotient.sound
      let t := radicalDataToTTF R
      let R' := ttfToRadicalData t
      let Y : ObjectProperty A := fun M => IsIso (R.μ.app M)
      have hR'_Y : ∀ M : A, Y (R'.F.obj M) := fun M => by
        dsimp [R', ttfToRadicalData]
        exact (Classical.choose (ttf_exists_right_adjoint_of_torsionPair t.2.2) |>.obj M).property
      have hR'_Z : ∀ M : A, Y.rightOrthogonal (cokernel (R'.μ.app M)) := fun M => by
        dsimp [R', ttfToRadicalData]
        exact (Classical.choose_spec (Classical.choose_spec (ttf_exists_right_adjoint_of_torsionPair t.2.2))).2 M
      have hR_Y : ∀ M : A, Y (R.F.obj M) := radical_μ_app_F_isIso R
      have hR_Z : ∀ M : A, Y.rightOrthogonal (cokernel (R.μ.app M)) := fun M =>
        (radical_isZero_iff_rightOrthogonal R _).mp (R.rad M)
      have hS_R : ∀ M : A, (ShortComplex.mk (R.μ.app M) (cokernel.π (R.μ.app M))
          (cokernel.condition _)).ShortExact := fun M =>
        haveI := R.mono_μ M
        { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
      have hS_R' : ∀ M : A, (ShortComplex.mk (R'.μ.app M) (cokernel.π (R'.μ.app M))
          (cokernel.condition _)).ShortExact := fun M =>
        haveI := R'.mono_μ M
        { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
      have hTo : ∀ M : A, ∃ u : R'.F.obj M ⟶ R.F.obj M, u ≫ R.μ.app M = R'.μ.app M := fun M => by
        have h0 : R'.μ.app M ≫ cokernel.π (R.μ.app M) = 0 := hR_Z M _ (hR'_Y M)
        obtain ⟨u, hu⟩ := Fork.IsLimit.lift' (hS_R M).fIsKernel (R'.μ.app M) (by simpa using h0)
        exact ⟨u, hu⟩
      have hInv : ∀ M : A, ∃ v : R.F.obj M ⟶ R'.F.obj M, v ≫ R'.μ.app M = R.μ.app M := fun M => by
        have h0 : R.μ.app M ≫ cokernel.π (R'.μ.app M) = 0 := hR'_Z M _ (hR_Y M)
        obtain ⟨v, hv⟩ := Fork.IsLimit.lift' (hS_R' M).fIsKernel (R.μ.app M) (by simpa using h0)
        exact ⟨v, hv⟩
      let u : ∀ M : A, R'.F.obj M ⟶ R.F.obj M := fun M => Classical.choose (hTo M)
      let v : ∀ M : A, R.F.obj M ⟶ R'.F.obj M := fun M => Classical.choose (hInv M)
      have hu : ∀ M : A, u M ≫ R.μ.app M = R'.μ.app M := fun M => Classical.choose_spec (hTo M)
      have hv : ∀ M : A, v M ≫ R'.μ.app M = R.μ.app M := fun M => Classical.choose_spec (hInv M)
      let e : R'.F ≅ R.F := NatIso.ofComponents
        (fun M =>
          { hom := u M
            inv := v M
            hom_inv_id := by
              haveI := R'.mono_μ M
              rw [← cancel_mono (R'.μ.app M), Category.assoc, hv, hu, Category.id_comp]
            inv_hom_id := by
              haveI := R.mono_μ M
              rw [← cancel_mono (R.μ.app M), Category.assoc, hu, hv, Category.id_comp] })
        (fun {M N} f => by
          haveI := R.mono_μ N
          dsimp
          rw [← cancel_mono (R.μ.app N), Category.assoc, Category.assoc, hu N,
              R'.μ.naturality f, ← hu M, Category.assoc, R.μ.naturality f])
      exact ⟨e, by ext M; exact hu M⟩

/- Duality between TTF-triples / radicals in A^op and TTF-triples / coradicals in A -/

lemma isTorsionPair_op_iff {A : Type*} [Category* A] [Abelian A]
    (X Y : ObjectProperty A) :
    IsTorsionPair X Y ↔ IsTorsionPair Y.op X.op := by
  constructor
  · rintro ⟨hXiso, hYiso, hhom, hses⟩
    refine ⟨inferInstance, inferInstance, ?_, ?_⟩
    · intro M N hM hN f
      have h0 : f.unop = 0 := hhom N.unop M.unop hN hM f.unop
      exact Quiver.Hom.unop_inj h0
    · intro M
      obtain ⟨S, hS2, hSex, h1, h3⟩ := hses M.unop
      refine ⟨S.op, ?_, hSex.op, h3, h1⟩
      change Opposite.op S.X₂ = M
      rw [hS2, Opposite.op_unop]
  · rintro ⟨hYiso, hXiso, hhom, hses⟩
    refine ⟨⟨fun {M N} e hM => hXiso.of_iso e.op.symm hM⟩,
            ⟨fun {M N} e hM => hYiso.of_iso e.op.symm hM⟩, ?_, ?_⟩
    · intro M N hM hN f
      have h0 : f.op = 0 := hhom (Opposite.op N) (Opposite.op M) hN hM f.op
      exact Quiver.Hom.op_inj h0
    · intro M
      obtain ⟨S, hS2, hSex, h1, h3⟩ := hses (Opposite.op M)
      refine ⟨S.unop, ?_, hSex.unop, h3, h1⟩
      change S.X₂.unop = M
      rw [hS2]

def ttfTripleOpEquiv (A : Type*) [Category* A] [Abelian A] :
    TTFTripleType A ≃ TTFTripleType Aᵒᵖ where
  toFun t := ⟨(t.1.2.2.op, t.1.2.1.op, t.1.1.op),
    (isTorsionPair_op_iff _ _).mp t.2.2, (isTorsionPair_op_iff _ _).mp t.2.1⟩
  invFun t := ⟨(t.1.2.2.unop, t.1.2.1.unop, t.1.1.unop),
    (isTorsionPair_op_iff _ _).mpr (by simpa using t.2.2),
    (isTorsionPair_op_iff _ _).mpr (by simpa using t.2.1)⟩
  left_inv t := by
    rcases t with ⟨⟨X, Y, Z⟩, h1, h2⟩
    rfl
  right_inv t := by
    rcases t with ⟨⟨X, Y, Z⟩, h1, h2⟩
    rfl

lemma isZero_op_cokernel_of_kernel {A : Type 1} [Category.{0} A] [Abelian A]
    {X Y : A} (f : X ⟶ Y) :
    Nonempty (Opposite.op (kernel f) ≅ cokernel f.op) := by
  have hcolim : IsColimit (CokernelCofork.ofπ (kernel.ι f).op (by rw [← op_comp, kernel.condition]; rfl)) :=
    CokernelCofork.IsColimit.ofπ' _ _ (fun {W} k hk => by
      have hk' : k.unop ≫ f = 0 := Quiver.Hom.op_inj (by simpa using hk)
      refine ⟨(kernel.lift f k.unop hk').op, ?_⟩
      exact Quiver.Hom.unop_inj (by simpa using kernel.lift_ι f k.unop hk'))
  exact ⟨IsColimit.coconePointUniqueUpToIso hcolim (colimit.isColimit _)⟩

lemma isZero_unop_kernel_of_cokernel {A : Type 1} [Category.{0} A] [Abelian A]
    {X Y : Aᵒᵖ} (f : X ⟶ Y) :
    Nonempty ((cokernel f).unop ≅ kernel f.unop) := by
  have hlim : IsLimit (KernelFork.ofι (cokernel.π f).unop (by rw [← unop_comp, cokernel.condition]; rfl)) :=
    KernelFork.IsLimit.ofι' _ _ (fun {W} k hk => by
      have hk' : f ≫ k.op = 0 := Quiver.Hom.unop_inj (by simpa using hk)
      refine ⟨(cokernel.desc f k.op hk').unop, ?_⟩
      exact Quiver.Hom.op_inj (by simpa using cokernel.π_desc f k.op hk'))
  exact ⟨IsLimit.conePointUniqueUpToIso hlim (limit.isLimit _)⟩

noncomputable def radicalOpToCoradicalData {A : Type 1} [Category.{0} A] [Abelian A]
    (R : LeftExactProdRadicalData Aᵒᵖ) : RightExactCoprodCoradicalData A where
  G := R.F.unop
  ν :=
    { app := fun X => (R.μ.app (Opposite.op X)).unop
      naturality := fun {X Y} f => by
        have hnat := R.μ.naturality f.op
        exact Quiver.Hom.op_inj (by simpa using hnat.symm) }
  epi_ν := fun X => by
    have : Mono (R.μ.app (Opposite.op X)) := R.mono_μ (Opposite.op X)
    refine ⟨fun {Z} g h eq => Quiver.Hom.op_inj ?_⟩
    exact (cancel_mono (R.μ.app (Opposite.op X))).mp (by
      have := congrArg Quiver.Hom.op eq
      simpa using this)
  corad := fun X => by
    have : PreservesFiniteLimits R.F := R.leftExact
    obtain ⟨e⟩ := isZero_op_cokernel_of_kernel (R.μ.app (Opposite.op X)).unop
    have h0 : IsZero (R.F.obj (cokernel (R.μ.app (Opposite.op X)))) := R.rad (Opposite.op X)
    have h0' : IsZero (R.F.obj (Opposite.op (kernel (R.μ.app (Opposite.op X)).unop))) :=
      IsZero.of_iso h0 (R.F.mapIso e)
    exact IsZero.of_mono_eq_zero (𝟙 _) (Quiver.Hom.op_inj (h0'.eq_of_src _ _))
  rightExact := by
    haveI : PreservesFiniteLimits R.F := R.leftExact
    refine ⟨fun J _ _ => ?_⟩
    haveI : PreservesLimitsOfShape Jᵒᵖ R.F := PreservesFiniteLimits.preservesFiniteLimits Jᵒᵖ
    exact preservesColimitsOfShape_unop J R.F
  presCoprod := fun J => by
    have : PreservesLimitsOfShape (Discrete J) R.F := R.presProd J
    have : PreservesLimitsOfShape (Discrete J)ᵒᵖ R.F :=
      preservesLimitsOfShape_of_equiv (Discrete.opposite J).symm R.F
    exact preservesColimitsOfShape_unop (Discrete J) R.F

noncomputable def coradicalToRadicalOpData {A : Type 1} [Category.{0} A] [Abelian A]
    (C : RightExactCoprodCoradicalData A) : LeftExactProdRadicalData Aᵒᵖ where
  F := C.G.op
  μ :=
    { app := fun X => (C.ν.app X.unop).op
      naturality := fun {X Y} f => by
        have hnat := C.ν.naturality f.unop
        exact Quiver.Hom.unop_inj (by simpa using hnat.symm) }
  mono_μ := fun X => by
    haveI : Epi (C.ν.app X.unop) := C.epi_ν X.unop
    exact inferInstance
  rad := fun X => by
    obtain ⟨e⟩ := isZero_unop_kernel_of_cokernel (C.ν.app X.unop).op
    have h0 : IsZero (C.G.obj (kernel (C.ν.app X.unop))) := C.corad X.unop
    have h0' : IsZero (C.G.obj (cokernel (C.ν.app X.unop).op).unop) :=
      IsZero.of_iso h0 (C.G.mapIso e)
    exact IsZero.of_mono_eq_zero (𝟙 _) (Quiver.Hom.unop_inj (h0'.eq_of_src _ _))
  leftExact := by
    haveI : PreservesFiniteColimits C.G := C.rightExact
    refine ⟨fun J _ _ => ?_⟩
    haveI : PreservesColimitsOfShape Jᵒᵖ C.G := PreservesFiniteColimits.preservesFiniteColimits Jᵒᵖ
    exact preservesLimitsOfShape_op J C.G
  presProd := fun J => by
    have : PreservesColimitsOfShape (Discrete J) C.G := C.presCoprod J
    have : PreservesColimitsOfShape (Discrete J)ᵒᵖ C.G :=
      preservesColimitsOfShape_of_equiv (Discrete.opposite J).symm C.G
    exact preservesLimitsOfShape_op (Discrete J) C.G

noncomputable def radicalOpEquivCoradical (A : Type 1) [Category.{0} A] [Abelian A] :
    LeftExactProdRadicalType Aᵒᵖ ≃ RightExactCoprodCoradicalType A where
  toFun := Quotient.lift (fun R => Quotient.mk (coradicalSetoid A) (radicalOpToCoradicalData R)) (by
    intro R1 R2 ⟨e, he⟩
    apply Quotient.sound
    let eu : R1.F.unop ≅ R2.F.unop := NatIso.ofComponents
      (fun X => (e.app (Opposite.op X)).unop.symm)
      (fun {X Y} f => by
        have hnat := e.inv.naturality f.op
        exact Quiver.Hom.op_inj (by simpa using hnat.symm))
    refine ⟨eu, ?_⟩
    ext X
    have hX : e.hom.app (Opposite.op X) ≫ R2.μ.app (Opposite.op X) = R1.μ.app (Opposite.op X) :=
      congrArg (fun η => η.app (Opposite.op X)) he
    have hX' : R2.μ.app (Opposite.op X) = e.inv.app (Opposite.op X) ≫ R1.μ.app (Opposite.op X) := by
      rw [← hX, Iso.inv_hom_id_app_assoc]
    exact Quiver.Hom.op_inj (by simpa [eu, radicalOpToCoradicalData] using hX'.symm))
  invFun := Quotient.lift (fun C => Quotient.mk (radicalSetoid Aᵒᵖ) (coradicalToRadicalOpData C)) (by
    intro C1 C2 ⟨e, he⟩
    apply Quotient.sound
    let eo : C1.G.op ≅ C2.G.op := NatIso.ofComponents
      (fun X => (e.app X.unop).op.symm)
      (fun {X Y} f => by
        have hnat := e.inv.naturality f.unop
        exact Quiver.Hom.unop_inj (by simpa using hnat.symm))
    refine ⟨eo, ?_⟩
    ext X
    have hX : C1.ν.app X.unop ≫ e.hom.app X.unop = C2.ν.app X.unop :=
      congrArg (fun η => η.app X.unop) he
    have hX' : C2.ν.app X.unop ≫ e.inv.app X.unop = C1.ν.app X.unop := by
      rw [← hX, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
    exact hX')
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h R =>
      apply Quotient.sound
      exact ⟨NatIso.ofComponents (fun _ => Iso.refl _) (by
        intro X Y f; dsimp [coradicalToRadicalOpData, radicalOpToCoradicalData]; simp),
        by ext X; simp [coradicalToRadicalOpData, radicalOpToCoradicalData]⟩
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h C =>
      apply Quotient.sound
      exact ⟨NatIso.ofComponents (fun _ => Iso.refl _) (by
        intro X Y f; dsimp [coradicalToRadicalOpData, radicalOpToCoradicalData]; simp),
        by ext X; simp [coradicalToRadicalOpData, radicalOpToCoradicalData]⟩

theorem prove_claim_5 : claim_5 := by
  intro A _ _ _ _ _
  refine ⟨⟨ttfEquivRadical A⟩, ⟨?_⟩⟩
  haveI : WellPowered.{0} Aᵒᵖ := inferInstance
  exact (ttfTripleOpEquiv A).trans ((ttfEquivRadical Aᵒᵖ).trans (radicalOpEquivCoradical A))


/- ===================== PROOFS: BATCH 4 (idempotentRecollement & refutations 8, 9, 12) ===================== -/

lemma recollementEquiv_of_map_kernel {B1 A1 C1 B2 A2 C2 : Type 1}
    [Category.{0} B1] [Category.{0} A1] [Category.{0} C1] [Abelian B1] [Abelian A1] [Abelian C1]
    [Category.{0} B2] [Category.{0} A2] [Category.{0} C2] [Abelian B2] [Abelian A2] [Abelian C2]
    (R1 : Recollement B1 A1 C1) (R2 : Recollement B2 A2 C2)
    (Φ : A1 ≌ A2)
    (hker : ∀ X : A1, R1.jStar.kernel X ↔ R2.jStar.kernel (Φ.functor.obj X)) :
    RecollementEquiv R1 R2 := by
  have h4_1 := prove_claim_4 B1 A1 C1 R1
  have h4_2 := prove_claim_4 B2 A2 C2 R2
  obtain ⟨hSerre1, hLoc1, _, _⟩ := h4_1.2.2.1
  obtain ⟨hSerre2, hLoc2, _, _⟩ := h4_2.2.2.1
  haveI : R1.jLowerStar.Full := R1.jLowerStar_full
  haveI : R1.jLowerStar.Faithful := R1.jLowerStar_faithful
  haveI : R2.jLowerStar.Full := R2.jLowerStar_full
  haveI : R2.jLowerStar.Faithful := R2.jLowerStar_faithful
  haveI : IsIso R1.adjJRight.counit := R1.adjJRight.counit_isIso_of_R_fully_faithful
  haveI : IsIso R2.adjJRight.counit := R2.adjJRight.counit_isIso_of_R_fully_faithful
  haveI : PreservesFiniteLimits R1.jStar := h4_1.1.2.2.1
  haveI : PreservesFiniteColimits R1.jStar := h4_1.1.2.2.2
  haveI : PreservesFiniteLimits R2.jStar := h4_2.1.2.2.1
  haveI : PreservesFiniteColimits R2.jStar := h4_2.1.2.2.2
  haveI : R1.jStar.Additive := R1.jStar_additive
  haveI : R2.jStar.Additive := R2.jStar_additive
  have hker_inv : ∀ Y : A2, R2.jStar.kernel Y ↔ R1.jStar.kernel (Φ.inverse.obj Y) := by
    intro Y
    rw [hker (Φ.inverse.obj Y)]
    exact ⟨fun h => IsZero.of_iso h (R2.jStar.mapIso (Φ.counitIso.app Y)),
           fun h => IsZero.of_iso h (R2.jStar.mapIso (Φ.counitIso.app Y)).symm⟩
  have hR1_unit_iso : ∀ X : A1, IsIso (R2.jStar.map (Φ.functor.map (R1.adjJRight.unit.app X))) := by
    intro X
    have h1 : IsIso (R1.jStar.map (R1.adjJRight.unit.app X)) := by
      have htri := R1.adjJRight.left_triangle_components X
      have : IsIso (R1.jStar.map (R1.adjJRight.unit.app X) ≫ R1.adjJRight.counit.app (R1.jStar.obj X)) := by
        rw [htri]; exact IsIso.id _
      exact IsIso.of_isIso_comp_right (R1.jStar.map (R1.adjJRight.unit.app X)) (R1.adjJRight.counit.app (R1.jStar.obj X))
    have hS1 : R1.iLowerStar.essImage.isoModSerre (R1.adjJRight.unit.app X) :=
      (ObjectProperty.SerreClassLocalization.isIso_map_iff R1.jStar R1.iLowerStar.essImage _).mp h1
    have hker1 : R1.jStar.kernel (kernel (R1.adjJRight.unit.app X)) := by
      rw [← R1.essImage_eq_kernel]; exact hS1.1
    have hcok1 : R1.jStar.kernel (cokernel (R1.adjJRight.unit.app X)) := by
      rw [← R1.essImage_eq_kernel]; exact hS1.2
    have hker2 : R2.iLowerStar.essImage (kernel (Φ.functor.map (R1.adjJRight.unit.app X))) := by
      rw [R2.essImage_eq_kernel]
      have hΦk : kernel (Φ.functor.map (R1.adjJRight.unit.app X)) ≅ Φ.functor.obj (kernel (R1.adjJRight.unit.app X)) :=
        (PreservesKernel.iso Φ.functor (R1.adjJRight.unit.app X)).symm
      exact IsZero.of_iso ((hker _).mp hker1) (R2.jStar.mapIso hΦk)
    have hcok2 : R2.iLowerStar.essImage (cokernel (Φ.functor.map (R1.adjJRight.unit.app X))) := by
      rw [R2.essImage_eq_kernel]
      have hΦc : cokernel (Φ.functor.map (R1.adjJRight.unit.app X)) ≅ Φ.functor.obj (cokernel (R1.adjJRight.unit.app X)) :=
        (PreservesCokernel.iso Φ.functor (R1.adjJRight.unit.app X)).symm
      exact IsZero.of_iso ((hker _).mp hcok1) (R2.jStar.mapIso hΦc)
    exact Localization.inverts R2.jStar R2.iLowerStar.essImage.isoModSerre _ ⟨hker2, hcok2⟩
  have hR2_unit_iso : ∀ Y : A2, IsIso (R1.jStar.map (Φ.inverse.map (R2.adjJRight.unit.app Y))) := by
    intro Y
    have h1 : IsIso (R2.jStar.map (R2.adjJRight.unit.app Y)) := by
      have htri := R2.adjJRight.left_triangle_components Y
      have : IsIso (R2.jStar.map (R2.adjJRight.unit.app Y) ≫ R2.adjJRight.counit.app (R2.jStar.obj Y)) := by
        rw [htri]; exact IsIso.id _
      exact IsIso.of_isIso_comp_right (R2.jStar.map (R2.adjJRight.unit.app Y)) (R2.adjJRight.counit.app (R2.jStar.obj Y))
    have hS2 : R2.iLowerStar.essImage.isoModSerre (R2.adjJRight.unit.app Y) :=
      (ObjectProperty.SerreClassLocalization.isIso_map_iff R2.jStar R2.iLowerStar.essImage _).mp h1
    have hker2 : R2.jStar.kernel (kernel (R2.adjJRight.unit.app Y)) := by
      rw [← R2.essImage_eq_kernel]; exact hS2.1
    have hcok2 : R2.jStar.kernel (cokernel (R2.adjJRight.unit.app Y)) := by
      rw [← R2.essImage_eq_kernel]; exact hS2.2
    have hker1 : R1.iLowerStar.essImage (kernel (Φ.inverse.map (R2.adjJRight.unit.app Y))) := by
      rw [R1.essImage_eq_kernel]
      have hΦk : kernel (Φ.inverse.map (R2.adjJRight.unit.app Y)) ≅ Φ.inverse.obj (kernel (R2.adjJRight.unit.app Y)) :=
        (PreservesKernel.iso Φ.inverse (R2.adjJRight.unit.app Y)).symm
      exact IsZero.of_iso ((hker_inv _).mp hker2) (R1.jStar.mapIso hΦk)
    have hcok1 : R1.iLowerStar.essImage (cokernel (Φ.inverse.map (R2.adjJRight.unit.app Y))) := by
      rw [R1.essImage_eq_kernel]
      have hΦc : cokernel (Φ.inverse.map (R2.adjJRight.unit.app Y)) ≅ Φ.inverse.obj (cokernel (R2.adjJRight.unit.app Y)) :=
        (PreservesCokernel.iso Φ.inverse (R2.adjJRight.unit.app Y)).symm
      exact IsZero.of_iso ((hker_inv _).mp hcok2) (R1.jStar.mapIso hΦc)
    exact Localization.inverts R1.jStar R1.iLowerStar.essImage.isoModSerre _ ⟨hker1, hcok1⟩
  let Θfun : C1 ⥤ C2 := R1.jLowerStar ⋙ Φ.functor ⋙ R2.jStar
  let Θinv : C2 ⥤ C1 := R2.jLowerStar ⋙ Φ.inverse ⋙ R1.jStar
  let e : Φ.functor ⋙ R2.jStar ≅ R1.jStar ⋙ Θfun :=
    NatIso.ofComponents (fun X => by
      have := hR1_unit_iso X
      exact asIso (R2.jStar.map (Φ.functor.map (R1.adjJRight.unit.app X))))
      (fun {X1 X2} f => by
        dsimp [Θfun]
        rw [← R2.jStar.map_comp, ← R2.jStar.map_comp, ← Φ.functor.map_comp, ← Φ.functor.map_comp]
        congr 2
        exact R1.adjJRight.unit.naturality f)
  let e' : Φ.inverse ⋙ R1.jStar ≅ R2.jStar ⋙ Θinv :=
    NatIso.ofComponents (fun Y => by
      have := hR2_unit_iso Y
      exact asIso (R1.jStar.map (Φ.inverse.map (R2.adjJRight.unit.app Y))))
      (fun {Y1 Y2} f => by
        dsimp [Θinv]
        rw [← R1.jStar.map_comp, ← R1.jStar.map_comp, ← Φ.inverse.map_comp, ← Φ.inverse.map_comp]
        congr 2
        exact R2.adjJRight.unit.naturality f)
  have hUnit : 𝟭 C1 ≅ Θfun ⋙ Θinv :=
    (asIso R1.adjJRight.counit).symm ≪≫
    Functor.isoWhiskerRight ((Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft R1.jLowerStar Φ.unitIso) R1.jStar ≪≫
    Functor.isoWhiskerRight (Functor.associator _ _ _).symm R1.jStar ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (R1.jLowerStar ⋙ Φ.functor) e' ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.associator _ _ _) Θinv
  have hCounit : Θinv ⋙ Θfun ≅ 𝟭 C2 :=
    (Functor.isoWhiskerRight (Functor.associator _ _ _) Θfun).symm ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (R2.jLowerStar ⋙ Φ.inverse) e.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.associator _ _ _) R2.jStar ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft R2.jLowerStar Φ.counitIso ≪≫ Functor.rightUnitor _) R2.jStar ≪≫
    asIso R2.adjJRight.counit
  let Θ : C1 ≌ C2 := CategoryTheory.Equivalence.mk Θfun Θinv hUnit hCounit
  exact ⟨Φ, Θ, ⟨e.symm⟩⟩

/- -------- Construction of idempotentRecollement (Example 2.9) -------- -/

/-- Left ideal S e as a right (eSe)-module. -/
structure LeftIdealSe (S : Type) [Ring S] (e : S) (he : e * e = e) where
  val : S
  prop : val * e = val

lemma LeftIdealSe.ext {S : Type} [Ring S] {e : S} {he : e * e = e}
    {x y : LeftIdealSe S e he} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp at h; subst h; rfl

instance leftIdealSeAddCommGroup (S : Type) [Ring S] (e : S) (he : e * e = e) :
    AddCommGroup (LeftIdealSe S e he) where
  zero := ⟨0, by simp⟩
  add x y := ⟨x.val + y.val, by simp [add_mul, x.prop, y.prop]⟩
  neg x := ⟨-x.val, by simp [x.prop]⟩
  sub x y := ⟨x.val - y.val, by simp [sub_mul, x.prop, y.prop]⟩
  add_assoc a b c := LeftIdealSe.ext (add_assoc a.val b.val c.val)
  zero_add a := LeftIdealSe.ext (zero_add a.val)
  add_zero a := LeftIdealSe.ext (add_zero a.val)
  add_comm a b := LeftIdealSe.ext (add_comm a.val b.val)
  neg_add_cancel a := LeftIdealSe.ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := LeftIdealSe.ext (sub_eq_add_neg a.val b.val)
  nsmul n x := ⟨n • x.val, by rw [smul_mul_assoc, x.prop]⟩
  nsmul_zero x := LeftIdealSe.ext (zero_nsmul x.val)
  nsmul_succ n x := LeftIdealSe.ext (succ_nsmul x.val n)
  zsmul n x := ⟨n • x.val, by rw [smul_mul_assoc, x.prop]⟩
  zsmul_zero' x := LeftIdealSe.ext (zero_zsmul x.val)
  zsmul_succ' n x := LeftIdealSe.ext (by
    change ((n.succ : ℤ) • x.val) = ((n : ℤ) • x.val) + x.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := LeftIdealSe.ext (by
    change (Int.negSucc n • x.val) = -((n.succ : ℤ) • x.val)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ])

instance leftIdealSeModule (S : Type) [Ring S] (e : S) (he : e * e = e) :
    Module (CornerRing S e he)ᵐᵒᵖ (LeftIdealSe S e he) where
  smul r x := ⟨x.val * r.unop.val, by rw [mul_assoc, r.unop.right_mul_e]⟩
  one_smul x := LeftIdealSe.ext x.prop
  mul_smul r s x := LeftIdealSe.ext (by
    change x.val * (s.unop.val * r.unop.val) = (x.val * s.unop.val) * r.unop.val
    rw [mul_assoc])
  smul_zero r := LeftIdealSe.ext (zero_mul _)
  smul_add r x y := LeftIdealSe.ext (add_mul _ _ _)
  add_smul r s x := LeftIdealSe.ext (mul_add _ _ _)
  zero_smul x := LeftIdealSe.ext (mul_zero _)

/-- Coinduction module Hom_{eSe}(Se, N) as a right S-module. -/
abbrev CornerCoind (S : Type) [Ring S] (e : S) (he : e * e = e)
    (N : ModuleCat.{0} (CornerRing S e he)ᵐᵒᵖ) :=
  LeftIdealSe S e he →ₗ[(CornerRing S e he)ᵐᵒᵖ] N

def cornerCoindSmul {S : Type} [Ring S] {e : S} {he : e * e = e}
    {N : ModuleCat.{0} (CornerRing S e he)ᵐᵒᵖ} (s : Sᵐᵒᵖ) (φ : CornerCoind S e he N) :
    CornerCoind S e he N where
  toFun x := φ ⟨s.unop * x.val, by rw [mul_assoc, x.prop]⟩
  map_add' x y := by
    have h : (⟨s.unop * (x + y).val, by rw [mul_assoc, (x + y).prop]⟩ : LeftIdealSe S e he) =
        ⟨s.unop * x.val, by rw [mul_assoc, x.prop]⟩ + ⟨s.unop * y.val, by rw [mul_assoc, y.prop]⟩ :=
      LeftIdealSe.ext (mul_add s.unop x.val y.val)
    rw [h, map_add]
  map_smul' r x := by
    have h : (⟨s.unop * (r • x).val, by rw [mul_assoc, (r • x).prop]⟩ : LeftIdealSe S e he) =
        r • (⟨s.unop * x.val, by rw [mul_assoc, x.prop]⟩ : LeftIdealSe S e he) :=
      LeftIdealSe.ext (mul_assoc s.unop x.val r.unop.val).symm
    change φ _ = r • φ _
    rw [h, map_smul]

instance cornerCoindModule (S : Type) [Ring S] (e : S) (he : e * e = e)
    (N : ModuleCat.{0} (CornerRing S e he)ᵐᵒᵖ) :
    Module Sᵐᵒᵖ (CornerCoind S e he N) where
  smul := cornerCoindSmul
  one_smul φ := by ext x; change φ ⟨1 * x.val, _⟩ = φ x; congr 1; exact LeftIdealSe.ext (one_mul _)
  mul_smul r s φ := by
    ext x
    change φ ⟨(s.unop * r.unop) * x.val, _⟩ = φ ⟨s.unop * (r.unop * x.val), _⟩
    congr 1; exact LeftIdealSe.ext (mul_assoc _ _ _)
  smul_zero r := by ext x; rfl
  smul_add r φ ψ := by ext x; rfl
  add_smul r s φ := by
    ext x
    change φ ⟨(r.unop + s.unop) * x.val, _⟩ = φ ⟨r.unop * x.val, _⟩ + φ ⟨s.unop * x.val, _⟩
    have h : (⟨(r.unop + s.unop) * x.val, by rw [mul_assoc, x.prop]⟩ : LeftIdealSe S e he) =
        ⟨r.unop * x.val, by rw [mul_assoc, x.prop]⟩ + ⟨s.unop * x.val, by rw [mul_assoc, x.prop]⟩ :=
      LeftIdealSe.ext (add_mul _ _ _)
    rw [h, map_add]
  zero_smul φ := by
    ext x
    change φ ⟨0 * x.val, _⟩ = 0
    have h : (⟨0 * x.val, by simp⟩ : LeftIdealSe S e he) = 0 := LeftIdealSe.ext (zero_mul _)
    rw [h, map_zero]

def cornerCoindFunctor (S : Type) [Ring S] (e : S) (he : e * e = e) :
    ModuleCat.{0} (CornerRing S e he)ᵐᵒᵖ ⥤ ModuleCat.{0} Sᵐᵒᵖ where
  obj N := ModuleCat.of Sᵐᵒᵖ (CornerCoind S e he N)
  map {N1 N2} f := ModuleCat.ofHom
    { toFun := fun φ => f.hom.comp φ
      map_add' := fun φ ψ => by ext x; exact map_add f.hom (φ x) (ψ x)
      map_smul' := fun s φ => by ext x; rfl }
  map_id N := by ext φ x; rfl
  map_comp f g := by ext φ x; rfl

lemma cornerCoind_ext {S : Type} [Ring S] {e : S} {he : e * e = e}
    {N : ModuleCat.{0} (CornerRing S e he)ᵐᵒᵖ}
    {a b : (cornerCoindFunctor S e he).obj N}
    (h : ∀ x : LeftIdealSe S e he, (id a : CornerCoind S e he N) x = (id b : CornerCoind S e he N) x) :
    a = b :=
  LinearMap.ext (f := (id a : CornerCoind S e he N)) (g := (id b : CornerCoind S e he N)) h

def cornerAdjRight (S : Type) [Ring S] (e : S) (he : e * e = e) :
    cornerRestrictionFunctor S e he ⊣ cornerCoindFunctor S e he :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M N =>
        let ev : (cornerCoindFunctor S e he).obj N → CornerCoind S e he N := id
        { toFun := fun f => ModuleCat.ofHom
            { toFun := fun m =>
                ({ toFun := fun x => f.hom ⟨MulOpposite.op x.val • m, by
                    rw [← mul_smul, ← MulOpposite.op_mul, x.prop]⟩
                   map_add' := fun x y => by
                    have hadd := f.hom.map_add
                      (⟨MulOpposite.op x.val • m, by rw [← mul_smul, ← MulOpposite.op_mul, x.prop]⟩ : CornerMod e he M)
                      (⟨MulOpposite.op y.val • m, by rw [← mul_smul, ← MulOpposite.op_mul, y.prop]⟩ : CornerMod e he M)
                    refine Eq.trans ?_ hadd
                    congr 1; apply CornerMod.ext
                    change MulOpposite.op (x.val + y.val) • m = MulOpposite.op x.val • m + MulOpposite.op y.val • m
                    rw [MulOpposite.op_add, add_smul]
                   map_smul' := fun r x => by
                    have hsm := f.hom.map_smul r
                      (⟨MulOpposite.op x.val • m, by rw [← mul_smul, ← MulOpposite.op_mul, x.prop]⟩ : CornerMod e he M)
                    refine Eq.trans ?_ hsm
                    congr 1; apply CornerMod.ext
                    change MulOpposite.op (x.val * r.unop.val) • m = MulOpposite.op r.unop.val • (MulOpposite.op x.val • m)
                    rw [MulOpposite.op_mul, mul_smul] } : CornerCoind S e he N)
              map_add' := fun m1 m2 => by
                apply LinearMap.ext; intro x
                have hadd := f.hom.map_add
                  (⟨MulOpposite.op x.val • m1, by rw [← mul_smul, ← MulOpposite.op_mul, x.prop]⟩ : CornerMod e he M)
                  (⟨MulOpposite.op x.val • m2, by rw [← mul_smul, ← MulOpposite.op_mul, x.prop]⟩ : CornerMod e he M)
                refine Eq.trans ?_ hadd
                apply congrArg f.hom
                apply CornerMod.ext
                exact smul_add _ _ _
              map_smul' := fun s m => by
                apply LinearMap.ext; intro x
                change f.hom ⟨MulOpposite.op x.val • (s • m), _⟩ = f.hom ⟨MulOpposite.op (s.unop * x.val) • m, _⟩
                congr 1; apply CornerMod.ext
                change MulOpposite.op x.val • (s • m) = MulOpposite.op (s.unop * x.val) • m
                rw [← mul_smul, MulOpposite.op_mul, MulOpposite.op_unop] }
          invFun := fun g => ModuleCat.ofHom
            { toFun := fun x => ev (g.hom x.val) ⟨e, he⟩
              map_add' := fun x y => by
                change ev (g.hom (x.val + y.val)) ⟨e, he⟩ = _
                rw [g.hom.map_add]; rfl
              map_smul' := fun r x => by
                change ev (g.hom (MulOpposite.op r.unop.val • x.val)) ⟨e, he⟩ =
                  r • ev (g.hom x.val) ⟨e, he⟩
                rw [g.hom.map_smul]
                change ev (g.hom x.val) ⟨r.unop.val * e, _⟩ = r • ev (g.hom x.val) ⟨e, he⟩
                have h : (⟨r.unop.val * e, by rw [mul_assoc, he]⟩ : LeftIdealSe S e he) =
                    r • (⟨e, he⟩ : LeftIdealSe S e he) :=
                  LeftIdealSe.ext (by
                    change r.unop.val * e = e * r.unop.val
                    rw [r.unop.right_mul_e, r.unop.left_mul_e])
                rw [h, (ev (g.hom x.val)).map_smul] }
          left_inv := fun f => by
            ext x
            change f.hom ⟨MulOpposite.op e • x.val, _⟩ = f.hom x
            congr 1; exact CornerMod.ext x.prop
          right_inv := fun g => by
            apply ModuleCat.hom_ext
            apply LinearMap.ext; intro m
            apply cornerCoind_ext; intro x
            change ev (g.hom (MulOpposite.op x.val • m)) ⟨e, he⟩ = ev (g.hom m) x
            rw [g.hom.map_smul]
            change ev (g.hom m) ⟨x.val * e, _⟩ = ev (g.hom m) x
            congr 1; exact LeftIdealSe.ext x.prop }
      homEquiv_naturality_left_symm := fun {M1 M2 N} f g => by ext x; rfl
      homEquiv_naturality_right := fun {M N1 N2} f g => by
        ext m; apply cornerCoind_ext; intro x; rfl }

lemma cornerAdjRight_counit_isIso (S : Type) [Ring S] (e : S) (he : e * e = e) :
    IsIso (cornerAdjRight S e he).counit := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro N
  let mkPsi : N → CornerCoind S e he N := fun n =>
    { toFun := fun x => MulOpposite.op (⟨e * x.val, by
        calc e * (e * x.val) * e = (e * e) * (x.val * e) := by simp [mul_assoc]
          _ = e * x.val := by rw [he, x.prop]⟩ : CornerRing S e he) • n
      map_add' := fun x y => by
        rw [← add_smul, ← MulOpposite.op_add]
        congr 2; exact CornerRing.ext (mul_add e x.val y.val)
      map_smul' := fun r x => by
        change MulOpposite.op (⟨e * (x.val * r.unop.val), _⟩ : CornerRing S e he) • n =
          r • (MulOpposite.op (⟨e * x.val, _⟩ : CornerRing S e he) • n)
        rw [← mul_smul, ← MulOpposite.op_unop r, ← MulOpposite.op_mul]
        congr 2; exact CornerRing.ext (mul_assoc e x.val r.unop.val).symm }
  let invHom : N ⟶ (cornerRestrictionFunctor S e he).obj ((cornerCoindFunctor S e he).obj N) :=
    ModuleCat.ofHom (X := N) (Y := (cornerRestrictionFunctor S e he).obj ((cornerCoindFunctor S e he).obj N))
      { toFun := fun n =>
          (⟨mkPsi n, by
            apply LinearMap.ext; intro x
            change MulOpposite.op (⟨e * (e * x.val), _⟩ : CornerRing S e he) • n =
              MulOpposite.op (⟨e * x.val, _⟩ : CornerRing S e he) • n
            congr 2; exact CornerRing.ext (by change e * (e * x.val) = e * x.val; rw [← mul_assoc, he])⟩ :
            CornerMod e he ((cornerCoindFunctor S e he).obj N))
        map_add' := fun n1 n2 => by
          apply CornerMod.ext; apply LinearMap.ext; intro x; exact smul_add _ _ _
        map_smul' := fun r n => by
          apply CornerMod.ext; apply LinearMap.ext; intro x
          change MulOpposite.op (⟨e * x.val, _⟩ : CornerRing S e he) • (r • n) =
            MulOpposite.op (⟨e * (r.unop.val * x.val), _⟩ : CornerRing S e he) • n
          rw [← MulOpposite.op_unop r, ← mul_smul, ← MulOpposite.op_mul]
          congr 2; exact CornerRing.ext (by
            change r.unop.val * (e * x.val) = e * (r.unop.val * x.val)
            rw [← mul_assoc, r.unop.right_mul_e, ← mul_assoc, r.unop.left_mul_e]) }
  refine ⟨⟨invHom, ?_, ?_⟩⟩
  · ext φ
    apply CornerMod.ext; apply LinearMap.ext; intro x
    let ψ : CornerCoind S e he N := φ.val
    change MulOpposite.op (⟨e * x.val, _⟩ : CornerRing S e he) • (ψ ⟨e, he⟩) = ψ x
    rw [← ψ.map_smul]
    have h1 : (MulOpposite.op (⟨e * x.val, by
        calc e * (e * x.val) * e = (e * e) * (x.val * e) := by simp [mul_assoc]
          _ = e * x.val := by rw [he, x.prop]⟩ : CornerRing S e he)) • (⟨e, he⟩ : LeftIdealSe S e he) =
        ⟨e * x.val, by rw [mul_assoc, x.prop]⟩ :=
      LeftIdealSe.ext (by change e * (e * x.val) = e * x.val; rw [← mul_assoc, he])
    rw [h1]
    have h2 : (MulOpposite.op e • ψ) x = ψ x := congrArg (fun k : CornerCoind S e he N => k x) φ.prop
    exact h2
  · ext n
    change (mkPsi n) ⟨e, he⟩ = n
    dsimp [mkPsi]
    have h1 : (⟨e * e, by simp [he]⟩ : CornerRing S e he) = 1 := CornerRing.ext he
    rw [h1]; simp

/-- Right ideal e S as a right S-module. -/
structure RightIdealES (S : Type) [Ring S] (e : S) (he : e * e = e) where
  val : S
  prop : e * val = val

lemma RightIdealES.ext {S : Type} [Ring S] {e : S} {he : e * e = e}
    {x y : RightIdealES S e he} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp at h; subst h; rfl

instance rightIdealESAddCommGroup (S : Type) [Ring S] (e : S) (he : e * e = e) :
    AddCommGroup (RightIdealES S e he) where
  zero := ⟨0, by simp⟩
  add x y := ⟨x.val + y.val, by simp [mul_add, x.prop, y.prop]⟩
  neg x := ⟨-x.val, by simp [x.prop]⟩
  sub x y := ⟨x.val - y.val, by simp [mul_sub, x.prop, y.prop]⟩
  add_assoc a b c := RightIdealES.ext (add_assoc a.val b.val c.val)
  zero_add a := RightIdealES.ext (zero_add a.val)
  add_zero a := RightIdealES.ext (add_zero a.val)
  add_comm a b := RightIdealES.ext (add_comm a.val b.val)
  neg_add_cancel a := RightIdealES.ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := RightIdealES.ext (sub_eq_add_neg a.val b.val)
  nsmul n x := ⟨n • x.val, by rw [mul_smul_comm, x.prop]⟩
  nsmul_zero x := RightIdealES.ext (zero_nsmul x.val)
  nsmul_succ n x := RightIdealES.ext (succ_nsmul x.val n)
  zsmul n x := ⟨n • x.val, by rw [mul_smul_comm, x.prop]⟩
  zsmul_zero' x := RightIdealES.ext (zero_zsmul x.val)
  zsmul_succ' n x := RightIdealES.ext (by
    change ((n.succ : ℤ) • x.val) = ((n : ℤ) • x.val) + x.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := RightIdealES.ext (by
    change (Int.negSucc n • x.val) = -((n.succ : ℤ) • x.val)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ])

instance rightIdealESModule (S : Type) [Ring S] (e : S) (he : e * e = e) :
    Module Sᵐᵒᵖ (RightIdealES S e he) where
  smul s a := ⟨a.val * s.unop, by rw [← mul_assoc, a.prop]⟩
  one_smul a := RightIdealES.ext (mul_one _)
  mul_smul r s a := RightIdealES.ext (by
    change a.val * (s.unop * r.unop) = (a.val * s.unop) * r.unop
    rw [mul_assoc])
  smul_zero r := RightIdealES.ext (zero_mul _)
  smul_add r a b := RightIdealES.ext (add_mul _ _ _)
  add_smul r s a := RightIdealES.ext (mul_add _ _ _)
  zero_smul a := RightIdealES.ext (mul_zero _)

/-- Relations submodule for the induction module N tensor_{eSe} eS. -/
noncomputable def cornerIndRel (S : Type) [Ring S] (e : S) (he : e * e = e)
    (N : ModuleCat.{0} (CornerRing S e he)ᵐᵒᵖ) :
    Submodule Sᵐᵒᵖ (N →₀ RightIdealES S e he) :=
  Submodule.span Sᵐᵒᵖ
    ({ z | ∃ (n1 n2 : N) (a : RightIdealES S e he),
        z = Finsupp.single (n1 + n2) a - Finsupp.single n1 a - Finsupp.single n2 a } ∪
     { z | ∃ (n : N) (r : CornerRing S e he) (a : RightIdealES S e he),
        z = Finsupp.single (MulOpposite.op r • n) a -
            Finsupp.single n ⟨r.val * a.val, by rw [← mul_assoc, r.left_mul_e]⟩ })

/-- Induction module N tensor_{eSe} eS as a right S-module. -/
abbrev CornerInd (S : Type) [Ring S] (e : S) (he : e * e = e)
    (N : ModuleCat.{0} (CornerRing S e he)ᵐᵒᵖ) :=
  (N →₀ RightIdealES S e he) ⧸ cornerIndRel S e he N

noncomputable def cornerIndMk {S : Type} [Ring S] {e : S} {he : e * e = e}
    {N : ModuleCat.{0} (CornerRing S e he)ᵐᵒᵖ} (n : N) (a : RightIdealES S e he) :
    CornerInd S e he N :=
  (cornerIndRel S e he N).mkQ (Finsupp.single n a)

lemma cornerIndMk_add_left {S : Type} [Ring S] {e : S} {he : e * e = e}
    {N : ModuleCat.{0} (CornerRing S e he)ᵐᵒᵖ} (n1 n2 : N) (a : RightIdealES S e he) :
    cornerIndMk (n1 + n2) a = cornerIndMk n1 a + cornerIndMk n2 a := by
  rw [← sub_eq_zero]
  have h : cornerIndMk (n1 + n2) a - (cornerIndMk n1 a + cornerIndMk n2 a) =
      (cornerIndRel S e he N).mkQ (Finsupp.single (n1 + n2) a - Finsupp.single n1 a - Finsupp.single n2 a) := by
    simp [cornerIndMk, sub_sub]
  rw [h, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inl ⟨n1, n2, a, rfl⟩)

lemma cornerIndMk_smul_mid {S : Type} [Ring S] {e : S} {he : e * e = e}
    {N : ModuleCat.{0} (CornerRing S e he)ᵐᵒᵖ} (n : N) (r : CornerRing S e he) (a : RightIdealES S e he) :
    cornerIndMk (MulOpposite.op r • n) a =
      cornerIndMk n ⟨r.val * a.val, by rw [← mul_assoc, r.left_mul_e]⟩ := by
  rw [← sub_eq_zero]
  have h : cornerIndMk (MulOpposite.op r • n) a -
      cornerIndMk n ⟨r.val * a.val, by rw [← mul_assoc, r.left_mul_e]⟩ =
      (cornerIndRel S e he N).mkQ (Finsupp.single (MulOpposite.op r • n) a -
        Finsupp.single n ⟨r.val * a.val, by rw [← mul_assoc, r.left_mul_e]⟩) := by
    simp [cornerIndMk]
  rw [h, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inr ⟨n, r, a, rfl⟩)

lemma cornerInd_hom_ext {S : Type} [Ring S] {e : S} {he : e * e = e}
    {N : ModuleCat.{0} (CornerRing S e he)ᵐᵒᵖ} {M : Type} [AddCommGroup M] [Module Sᵐᵒᵖ M]
    {f g : CornerInd S e he N →ₗ[Sᵐᵒᵖ] M}
    (h : ∀ (n : N) (a : RightIdealES S e he), f (cornerIndMk n a) = g (cornerIndMk n a)) :
    f = g := by
  apply Submodule.linearMap_qext (cornerIndRel S e he N)
  ext n a
  exact h n a

noncomputable def cornerIndLift {S : Type} [Ring S] {e : S} {he : e * e = e}
    {N : ModuleCat.{0} (CornerRing S e he)ᵐᵒᵖ} {M : Type} [AddCommGroup M] [Module Sᵐᵒᵖ M]
    (bil : N → RightIdealES S e he →ₗ[Sᵐᵒᵖ] M)
    (hadd : ∀ n1 n2 a, bil (n1 + n2) a = bil n1 a + bil n2 a)
    (hsmul : ∀ n (r : CornerRing S e he) a,
      bil (MulOpposite.op r • n) a = bil n ⟨r.val * a.val, by rw [← mul_assoc, r.left_mul_e]⟩) :
    CornerInd S e he N →ₗ[Sᵐᵒᵖ] M :=
  Submodule.liftQ (cornerIndRel S e he N) (Finsupp.lsum ℕ bil) (by
    rw [cornerIndRel, Submodule.span_le]
    rintro z (⟨n1, n2, a, rfl⟩ | ⟨n, r, a, rfl⟩)
    · change (Finsupp.lsum ℕ bil) (Finsupp.single (n1 + n2) a - Finsupp.single n1 a - Finsupp.single n2 a) = 0
      simp only [map_sub, Finsupp.lsum_single, hadd]
      abel
    · change (Finsupp.lsum ℕ bil) (Finsupp.single (MulOpposite.op r • n) a -
        Finsupp.single n ⟨r.val * a.val, _⟩) = 0
      simp only [map_sub, Finsupp.lsum_single, hsmul, sub_self])

lemma cornerIndLift_mk {S : Type} [Ring S] {e : S} {he : e * e = e}
    {N : ModuleCat.{0} (CornerRing S e he)ᵐᵒᵖ} {M : Type} [AddCommGroup M] [Module Sᵐᵒᵖ M]
    (bil : N → RightIdealES S e he →ₗ[Sᵐᵒᵖ] M)
    (hadd : ∀ n1 n2 a, bil (n1 + n2) a = bil n1 a + bil n2 a)
    (hsmul : ∀ n (r : CornerRing S e he) a,
      bil (MulOpposite.op r • n) a = bil n ⟨r.val * a.val, by rw [← mul_assoc, r.left_mul_e]⟩)
    (n : N) (a : RightIdealES S e he) :
    cornerIndLift bil hadd hsmul (cornerIndMk n a) = bil n a := by
  change (Finsupp.lsum ℕ bil) (Finsupp.single n a) = bil n a
  simp

noncomputable def cornerIndMap {S : Type} [Ring S] {e : S} {he : e * e = e}
    {N1 N2 : ModuleCat.{0} (CornerRing S e he)ᵐᵒᵖ} (f : N1 ⟶ N2) :
    CornerInd S e he N1 →ₗ[Sᵐᵒᵖ] CornerInd S e he N2 :=
  cornerIndLift
    (fun n =>
      { toFun := fun a => cornerIndMk (f.hom n) a
        map_add' := fun a1 a2 => by
          change (cornerIndRel S e he N2).mkQ (Finsupp.single (f.hom n) (a1 + a2)) = _
          rw [Finsupp.single_add, map_add]; rfl
        map_smul' := fun s a => by
          change (cornerIndRel S e he N2).mkQ (Finsupp.single (f.hom n) (s • a)) = _
          rw [← Finsupp.smul_single, map_smul]; rfl })
    (fun n1 n2 a => by dsimp; rw [map_add f.hom, cornerIndMk_add_left])
    (fun n r a => by dsimp; rw [map_smul f.hom, cornerIndMk_smul_mid])

lemma cornerIndMap_mk {S : Type} [Ring S] {e : S} {he : e * e = e}
    {N1 N2 : ModuleCat.{0} (CornerRing S e he)ᵐᵒᵖ} (f : N1 ⟶ N2) (n : N1) (a : RightIdealES S e he) :
    cornerIndMap f (cornerIndMk n a) = cornerIndMk (f.hom n) a :=
  cornerIndLift_mk _ _ _ n a

noncomputable def cornerIndFunctor (S : Type) [Ring S] (e : S) (he : e * e = e) :
    ModuleCat.{0} (CornerRing S e he)ᵐᵒᵖ ⥤ ModuleCat.{0} Sᵐᵒᵖ where
  obj N := ModuleCat.of Sᵐᵒᵖ (CornerInd S e he N)
  map f := ModuleCat.ofHom (cornerIndMap f)
  map_id N := by
    apply ModuleCat.hom_ext
    apply cornerInd_hom_ext
    intro n a
    exact cornerIndMap_mk (𝟙 N) n a
  map_comp {N1 N2 N3} f g := by
    apply ModuleCat.hom_ext
    apply cornerInd_hom_ext
    intro n a
    change cornerIndMap (f ≫ g) (cornerIndMk n a) = cornerIndMap g (cornerIndMap f (cornerIndMk n a))
    rw [cornerIndMap_mk, cornerIndMap_mk, cornerIndMap_mk]; rfl

noncomputable def cornerAdjLeftToFun {S : Type} [Ring S] {e : S} {he : e * e = e}
    {N : ModuleCat.{0} (CornerRing S e he)ᵐᵒᵖ} {M : ModuleCat.{0} Sᵐᵒᵖ}
    (f : (cornerIndFunctor S e he).obj N ⟶ M) :
    N ⟶ (cornerRestrictionFunctor S e he).obj M :=
  ModuleCat.ofHom
    { toFun := fun n => ⟨f.hom (cornerIndMk n ⟨e, he⟩), by
        have hsm := f.hom.map_smul (MulOpposite.op e) (cornerIndMk n ⟨e, he⟩)
        refine Eq.trans hsm.symm ?_
        congr 1
        change MulOpposite.op e • (cornerIndRel S e he N).mkQ (Finsupp.single n (⟨e, he⟩ : RightIdealES S e he)) =
          (cornerIndRel S e he N).mkQ (Finsupp.single n ⟨e, he⟩)
        rw [← map_smul, Finsupp.smul_single]
        congr 2; exact RightIdealES.ext he⟩
      map_add' := fun n1 n2 => CornerMod.ext (by
        change f.hom (cornerIndMk (n1 + n2) ⟨e, he⟩) = f.hom (cornerIndMk n1 ⟨e, he⟩) + f.hom (cornerIndMk n2 ⟨e, he⟩)
        rw [cornerIndMk_add_left]
        exact f.hom.map_add _ _)
      map_smul' := fun r n => CornerMod.ext (by
        change f.hom (cornerIndMk (r • n) ⟨e, he⟩) = MulOpposite.op r.unop.val • f.hom (cornerIndMk n ⟨e, he⟩)
        rw [← MulOpposite.op_unop r, cornerIndMk_smul_mid]
        have hsm := f.hom.map_smul (MulOpposite.op r.unop.val) (cornerIndMk n ⟨e, he⟩)
        refine Eq.trans ?_ hsm
        congr 1
        change (cornerIndRel S e he N).mkQ (Finsupp.single n ⟨r.unop.val * e, _⟩) =
          MulOpposite.op r.unop.val • (cornerIndRel S e he N).mkQ (Finsupp.single n ⟨e, he⟩)
        rw [← map_smul, Finsupp.smul_single]
        congr 2; exact RightIdealES.ext (by
          change r.unop.val * e = e * r.unop.val
          rw [r.unop.right_mul_e, r.unop.left_mul_e])) }

def cornerAdjLeftInvBil {S : Type} [Ring S] {e : S} {he : e * e = e}
    {N : ModuleCat.{0} (CornerRing S e he)ᵐᵒᵖ} {M : ModuleCat.{0} Sᵐᵒᵖ}
    (g : N ⟶ (cornerRestrictionFunctor S e he).obj M) (n : N) :
    RightIdealES S e he →ₗ[Sᵐᵒᵖ] M where
  toFun a := MulOpposite.op a.val • (g.hom n).val
  map_add' a1 a2 := by
    change MulOpposite.op (a1.val + a2.val) • (g.hom n).val = _
    rw [MulOpposite.op_add, add_smul]
  map_smul' s a := by
    change MulOpposite.op (a.val * s.unop) • (g.hom n).val = s • (MulOpposite.op a.val • (g.hom n).val)
    rw [MulOpposite.op_mul, MulOpposite.op_unop, mul_smul]

noncomputable def cornerAdjLeftInvFun {S : Type} [Ring S] {e : S} {he : e * e = e}
    {N : ModuleCat.{0} (CornerRing S e he)ᵐᵒᵖ} {M : ModuleCat.{0} Sᵐᵒᵖ}
    (g : N ⟶ (cornerRestrictionFunctor S e he).obj M) :
    (cornerIndFunctor S e he).obj N ⟶ M :=
  ModuleCat.ofHom (cornerIndLift (cornerAdjLeftInvBil g)
    (fun n1 n2 a => by
      change MulOpposite.op a.val • (g.hom (n1 + n2)).val = _
      rw [g.hom.map_add]; exact smul_add _ _ _)
    (fun n r a => by
      change MulOpposite.op a.val • (g.hom (MulOpposite.op r • n)).val =
        MulOpposite.op (r.val * a.val) • (g.hom n).val
      rw [g.hom.map_smul]
      change MulOpposite.op a.val • (MulOpposite.op r.val • (g.hom n).val) = _
      rw [← mul_smul, ← MulOpposite.op_mul]))

lemma cornerAdjLeftInvFun_mk {S : Type} [Ring S] {e : S} {he : e * e = e}
    {N : ModuleCat.{0} (CornerRing S e he)ᵐᵒᵖ} {M : ModuleCat.{0} Sᵐᵒᵖ}
    (g : N ⟶ (cornerRestrictionFunctor S e he).obj M) (n : N) (a : RightIdealES S e he) :
    (cornerAdjLeftInvFun g).hom (cornerIndMk n a) = MulOpposite.op a.val • (g.hom n).val := by
  change (Finsupp.lsum ℕ (cornerAdjLeftInvBil g)) (Finsupp.single n a) = cornerAdjLeftInvBil g n a
  simp

noncomputable def cornerAdjLeft (S : Type) [Ring S] (e : S) (he : e * e = e) :
    cornerIndFunctor S e he ⊣ cornerRestrictionFunctor S e he :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun N M =>
        { toFun := cornerAdjLeftToFun
          invFun := cornerAdjLeftInvFun
          left_inv := fun f => by
            apply ModuleCat.hom_ext
            apply cornerInd_hom_ext
            intro n a
            change (cornerAdjLeftInvFun (cornerAdjLeftToFun f)).hom (cornerIndMk n a) = f.hom (cornerIndMk n a)
            rw [cornerAdjLeftInvFun_mk]
            change MulOpposite.op a.val • f.hom (cornerIndMk n ⟨e, he⟩) = f.hom (cornerIndMk n a)
            have hsm := f.hom.map_smul (MulOpposite.op a.val) (cornerIndMk n ⟨e, he⟩)
            refine Eq.trans hsm.symm ?_
            congr 1
            change MulOpposite.op a.val • (cornerIndRel S e he N).mkQ (Finsupp.single n ⟨e, he⟩) =
              (cornerIndRel S e he N).mkQ (Finsupp.single n a)
            rw [← map_smul, Finsupp.smul_single]
            congr 2; exact RightIdealES.ext a.prop
          right_inv := fun g => by
            ext n
            apply CornerMod.ext
            change (cornerAdjLeftInvFun g).hom (cornerIndMk n ⟨e, he⟩) = (g.hom n).val
            rw [cornerAdjLeftInvFun_mk]
            exact (g.hom n).prop }
      homEquiv_naturality_left_symm := fun {N1 N2 M} f g => by
        apply ModuleCat.hom_ext
        apply cornerInd_hom_ext
        intro n a
        change (cornerAdjLeftInvFun (f ≫ g)).hom (cornerIndMk n a) =
          (cornerAdjLeftInvFun g).hom (cornerIndMap f (cornerIndMk n a))
        rw [cornerAdjLeftInvFun_mk, cornerIndMap_mk, cornerAdjLeftInvFun_mk]; rfl
      homEquiv_naturality_right := fun {N M1 M2} f g => by ext n; rfl }

lemma cornerAdjLeft_unit_isIso (S : Type) [Ring S] (e : S) (he : e * e = e) :
    IsIso (cornerAdjLeft S e he).unit := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro N
  let fRaw : (N →₀ RightIdealES S e he) →+ N :=
    Finsupp.liftAddHom (fun n : N =>
      { toFun := fun a : RightIdealES S e he => MulOpposite.op (⟨a.val * e, by
          calc e * (a.val * e) * e = (e * a.val) * (e * e) := by simp [mul_assoc]
            _ = a.val * e := by rw [a.prop, he]⟩ : CornerRing S e he) • n
        map_zero' := by
          change MulOpposite.op (⟨(0 : S) * e, by simp⟩ : CornerRing S e he) • n = 0
          have h0 : (⟨(0 : S) * e, by simp⟩ : CornerRing S e he) = 0 := CornerRing.ext (zero_mul e)
          rw [h0]; simp
        map_add' := fun a1 a2 => by
          rw [← add_smul, ← MulOpposite.op_add]
          congr 2; exact CornerRing.ext (add_mul a1.val a2.val e) })
  have hfRaw_smul_corner : ∀ (r : (CornerRing S e he)ᵐᵒᵖ) (y : N →₀ RightIdealES S e he),
      fRaw (MulOpposite.op r.unop.val • y) = r • fRaw y := by
    intro r y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y1 y2 h1 h2 => simp [smul_add, map_add, h1, h2]
    | single n a =>
      simp only [Finsupp.smul_single, fRaw, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [← MulOpposite.op_unop r, ← mul_smul, ← MulOpposite.op_mul]
      congr 2; apply CornerRing.ext
      change (a.val * r.unop.val) * e = (a.val * e) * r.unop.val
      rw [mul_assoc, r.unop.right_mul_e, mul_assoc, r.unop.left_mul_e]
  have hfRaw_rel : ∀ z ∈ cornerIndRel S e he N, fRaw z = 0 := by
    intro z hz
    have hall : ∀ s : S, fRaw (MulOpposite.op s • z) = 0 := by
      refine Submodule.span_induction
        (p := fun w _ => ∀ s : S, fRaw (MulOpposite.op s • w) = 0)
        ?_ (fun s => by simp)
        (fun x y _ _ hx hy s => by rw [smul_add, map_add, hx s, hy s, add_zero])
        (fun r x _ hx s => by
          rw [← MulOpposite.op_unop r, ← mul_smul, ← MulOpposite.op_mul]
          exact hx (r.unop * s)) hz
      rintro w (⟨n1, n2, a, rfl⟩ | ⟨n, r, a, rfl⟩) s
      · simp only [smul_sub, Finsupp.smul_single, map_sub, fRaw, Finsupp.liftAddHom_apply_single,
          AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [smul_add]; abel
      · simp only [smul_sub, Finsupp.smul_single, map_sub, fRaw, Finsupp.liftAddHom_apply_single,
          AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [← mul_smul, ← MulOpposite.op_mul, sub_eq_zero]
        congr 2; apply CornerRing.ext
        change r.val * ((a.val * s) * e) = ((r.val * a.val) * s) * e
        simp [mul_assoc]
    have h1 := hall 1
    rw [MulOpposite.op_one, one_smul] at h1
    exact h1
  let fQuot : CornerInd S e he N →+ N :=
    QuotientAddGroup.lift (cornerIndRel S e he N).toAddSubgroup fRaw hfRaw_rel
  have hfQuot_mk : ∀ n a, fQuot (cornerIndMk n a) =
      MulOpposite.op (⟨a.val * e, by
        rw [← mul_assoc e a.val e, a.prop, mul_assoc, he]⟩ : CornerRing S e he) • n := fun n a => by
    change fRaw (Finsupp.single n a) = _
    exact Finsupp.liftAddHom_apply_single _ n a
  let invHom : (cornerRestrictionFunctor S e he).obj ((cornerIndFunctor S e he).obj N) ⟶ N :=
    ModuleCat.ofHom
      { toFun := fun x => fQuot x.val
        map_add' := fun x y => map_add fQuot x.val y.val
        map_smul' := fun r x => by
          rcases x with ⟨xval, hxprop⟩
          induction xval using QuotientAddGroup.induction_on with
          | H y =>
            change fRaw (MulOpposite.op r.unop.val • y) = r • fRaw y
            exact hfRaw_smul_corner r y }
  refine ⟨⟨invHom, ?_, ?_⟩⟩
  · ext n
    change fQuot (cornerIndMk n ⟨e, he⟩) = n
    rw [hfQuot_mk]
    have h1 : (⟨e * e, by simp [he]⟩ : CornerRing S e he) = 1 := CornerRing.ext he
    rw [h1]; simp
  · ext x
    apply CornerMod.ext
    have hmain : ∀ y : CornerInd S e he N,
        cornerIndMk (fQuot y) ⟨e, he⟩ = MulOpposite.op e • y := by
      intro y
      induction y using QuotientAddGroup.induction_on with
      | H z =>
        induction z using Finsupp.induction_linear with
        | zero =>
          have h00 : fQuot (QuotientAddGroup.mk (0 : N →₀ RightIdealES S e he)) = 0 := map_zero fRaw
          have hmk0 : cornerIndMk (0 : N) ⟨e, he⟩ = 0 := by
            have h0 := cornerIndMk_add_left (0 : N) 0 (⟨e, he⟩ : RightIdealES S e he)
            rw [add_zero] at h0
            exact add_left_cancel (h0.symm.trans (add_zero _).symm)
          change cornerIndMk (fRaw 0) ⟨e, he⟩ = MulOpposite.op e • (0 : CornerInd S e he N)
          rw [map_zero, hmk0, smul_zero]
        | add z1 z2 h1 h2 =>
          change cornerIndMk (fRaw (z1 + z2)) ⟨e, he⟩ =
            MulOpposite.op e • ((cornerIndRel S e he N).mkQ z1 + (cornerIndRel S e he N).mkQ z2)
          rw [map_add, cornerIndMk_add_left, smul_add]
          exact congrArg₂ (· + ·) h1 h2
        | single n a =>
          change cornerIndMk (fQuot (cornerIndMk n a)) ⟨e, he⟩ = MulOpposite.op e • cornerIndMk n a
          rw [hfQuot_mk, cornerIndMk_smul_mid]
          change (cornerIndRel S e he N).mkQ (Finsupp.single n ⟨(a.val * e) * e, _⟩) =
            MulOpposite.op e • (cornerIndRel S e he N).mkQ (Finsupp.single n a)
          rw [← map_smul, Finsupp.smul_single]
          congr 2; exact RightIdealES.ext (by change (a.val * e) * e = a.val * e; rw [mul_assoc, he])
    change cornerIndMk (fQuot x.val) ⟨e, he⟩ = x.val
    rw [hmain x.val]
    exact x.prop

/- Auxiliary functors i^*, i_*, i^! for Mod-(S/I) -> Mod-S -> Mod-(S/I) -/

def quotModuleOfAnn {S : Type} [Ring S] (I : TwoSidedIdeal S) (M : ModuleCat.{0} Sᵐᵒᵖ)
    (hM : annihilatedByIdeal S I M) : Module (QuotByIdeal S I)ᵐᵒᵖ M where
  smul r m := Quotient.liftOn r.unop (fun a => MulOpposite.op a • m) (fun a b hab => by
    have hsub : a - b ∈ I := by
      rw [TwoSidedIdeal.mem_iff]
      have := I.ringCon.sub hab (I.ringCon.refl b)
      simpa using this
    have h0 := hM m (a - b) hsub
    rw [MulOpposite.op_sub, sub_smul, sub_eq_zero] at h0
    exact h0)
  one_smul m := by change MulOpposite.op (1 : S) • m = m; simp
  mul_smul r s m := by
    rcases r with ⟨r⟩; rcases s with ⟨s⟩
    induction r using Quotient.inductionOn with
    | h a =>
      induction s using Quotient.inductionOn with
      | h b =>
        change MulOpposite.op (b * a) • m = MulOpposite.op a • (MulOpposite.op b • m)
        rw [MulOpposite.op_mul, mul_smul]
  smul_zero r := by
    rcases r with ⟨r⟩
    induction r using Quotient.inductionOn with
    | h a => exact smul_zero _
  smul_add r m1 m2 := by
    rcases r with ⟨r⟩
    induction r using Quotient.inductionOn with
    | h a => exact smul_add _ _ _
  add_smul r s m := by
    rcases r with ⟨r⟩; rcases s with ⟨s⟩
    induction r using Quotient.inductionOn with
    | h a =>
      induction s using Quotient.inductionOn with
      | h b =>
        change MulOpposite.op (a + b) • m = MulOpposite.op a • m + MulOpposite.op b • m
        rw [MulOpposite.op_add, add_smul]
  zero_smul m := by change MulOpposite.op (0 : S) • m = 0; simp

/-- Wrapper for M / M*I carrying a canonical (S/I)^op-module structure. -/
def QuotIStarCarrier {S : Type} [Ring S] (I : TwoSidedIdeal S) (M : ModuleCat.{0} Sᵐᵒᵖ) :=
  M ⧸ smulIdealSubmodule I M

instance quotIStarAddCommGroup {S : Type} [Ring S] (I : TwoSidedIdeal S) (M : ModuleCat.{0} Sᵐᵒᵖ) :
    AddCommGroup (QuotIStarCarrier I M) :=
  inferInstanceAs (AddCommGroup (M ⧸ smulIdealSubmodule I M))

instance quotIStarModule {S : Type} [Ring S] (I : TwoSidedIdeal S) (M : ModuleCat.{0} Sᵐᵒᵖ) :
    Module (QuotByIdeal S I)ᵐᵒᵖ (QuotIStarCarrier I M) :=
  quotModuleOfAnn I (ModuleCat.of Sᵐᵒᵖ (M ⧸ smulIdealSubmodule I M)) (fun q x hx => by
    induction q using Submodule.Quotient.induction_on with
    | H m =>
      change Submodule.Quotient.mk (MulOpposite.op x • m) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span ⟨x, hx, m, rfl⟩)

def quotIStarFunctor {S : Type} [Ring S] (I : TwoSidedIdeal S) :
    ModuleCat.{0} Sᵐᵒᵖ ⥤ ModuleCat.{0} (QuotByIdeal S I)ᵐᵒᵖ where
  obj M := ModuleCat.of (QuotByIdeal S I)ᵐᵒᵖ (QuotIStarCarrier I M)
  map {M N} f :=
    let gS : (M ⧸ smulIdealSubmodule I M) →ₗ[Sᵐᵒᵖ] (N ⧸ smulIdealSubmodule I N) :=
      Submodule.mapQ (smulIdealSubmodule I M) (smulIdealSubmodule I N) f.hom (by
        rw [Submodule.map_le_iff_le_comap.symm, Submodule.map_le_iff_le_comap]
        rw [smulIdealSubmodule, Submodule.span_le]
        rintro z ⟨x, hx, m, rfl⟩
        change f.hom (MulOpposite.op x • m) ∈ smulIdealSubmodule I N
        rw [map_smul f.hom]
        exact Submodule.subset_span ⟨x, hx, f.hom m, rfl⟩)
    ModuleCat.ofHom
      { toFun := fun q => (gS q : QuotIStarCarrier I N)
        map_add' := fun q1 q2 => gS.map_add q1 q2
        map_smul' := fun r q => by
          rcases r with ⟨r⟩
          induction r using Quotient.inductionOn with
          | h a => exact gS.map_smul (MulOpposite.op a) q }
  map_id M := by
    ext q
    induction q using Submodule.Quotient.induction_on with
    | H m => rfl
  map_comp {M N P} f g := by
    ext q
    induction q using Submodule.Quotient.induction_on with
    | H m => rfl

/-- Wrapper for { m in M | m * I = 0 } carrying a canonical (S/I)^op-module structure. -/
def QuotIShriekCarrier {S : Type} [Ring S] (I : TwoSidedIdeal S) (M : ModuleCat.{0} Sᵐᵒᵖ) :=
  annIdealSubmodule I M

instance quotIShriekAddCommGroup {S : Type} [Ring S] (I : TwoSidedIdeal S) (M : ModuleCat.{0} Sᵐᵒᵖ) :
    AddCommGroup (QuotIShriekCarrier I M) :=
  inferInstanceAs (AddCommGroup (annIdealSubmodule I M))

instance quotIShriekModule {S : Type} [Ring S] (I : TwoSidedIdeal S) (M : ModuleCat.{0} Sᵐᵒᵖ) :
    Module (QuotByIdeal S I)ᵐᵒᵖ (QuotIShriekCarrier I M) :=
  quotModuleOfAnn I (ModuleCat.of Sᵐᵒᵖ (annIdealSubmodule I M)) (fun m x hx =>
    Subtype.ext (m.2 x hx))

def quotIShriekFunctor {S : Type} [Ring S] (I : TwoSidedIdeal S) :
    ModuleCat.{0} Sᵐᵒᵖ ⥤ ModuleCat.{0} (QuotByIdeal S I)ᵐᵒᵖ where
  obj M := ModuleCat.of (QuotByIdeal S I)ᵐᵒᵖ (QuotIShriekCarrier I M)
  map {M N} f := ModuleCat.ofHom
    { toFun := fun (m : QuotIShriekCarrier I M) =>
        (⟨f.hom m.1, fun x hx => by rw [← map_smul f.hom, m.2 x hx, map_zero]⟩ : QuotIShriekCarrier I N)
      map_add' := fun m1 m2 => Subtype.ext (map_add f.hom m1.1 m2.1)
      map_smul' := fun r m => by
        rcases r with ⟨r⟩
        induction r using Quotient.inductionOn with
        | h a => exact Subtype.ext (map_smul f.hom (MulOpposite.op a) m.1) }
  map_id M := by ext m; rfl
  map_comp f g := by ext m; rfl

noncomputable def quotAdjILeft {S : Type} [Ring S] (I : TwoSidedIdeal S) :
    quotIStarFunctor I ⊣ ModuleCat.restrictScalars (RingHom.op I.ringCon.mk') :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M N =>
        { toFun := fun f => ModuleCat.ofHom
            (X := M) (Y := (ModuleCat.restrictScalars (RingHom.op I.ringCon.mk')).obj N)
            { toFun := fun m => f.hom (Submodule.Quotient.mk m : QuotIStarCarrier I M)
              map_add' := fun m1 m2 => by
                change f.hom (Submodule.Quotient.mk (m1 + m2) : QuotIStarCarrier I M) = _
                rw [Submodule.Quotient.mk_add]; exact map_add f.hom _ _
              map_smul' := fun s m => by
                let qm : QuotIStarCarrier I M := (smulIdealSubmodule I M).mkQ m
                let qsm : QuotIStarCarrier I M := (smulIdealSubmodule I M).mkQ (s • m)
                have h1 : qsm = (RingHom.op I.ringCon.mk' s) • qm := by
                  change (smulIdealSubmodule I M).mkQ (s • m) =
                    MulOpposite.op s.unop • (smulIdealSubmodule I M).mkQ m
                  rw [MulOpposite.op_unop, map_smul]
                change f.hom qsm = (RingHom.op I.ringCon.mk' s) • f.hom qm
                rw [h1]
                exact f.hom.map_smul (RingHom.op I.ringCon.mk' s) qm }
          invFun := fun g =>
            let gQ : (M ⧸ smulIdealSubmodule I M) →ₗ[Sᵐᵒᵖ] (ModuleCat.restrictScalars (RingHom.op I.ringCon.mk')).obj N :=
              Submodule.liftQ (smulIdealSubmodule I M) g.hom (by
                rw [smulIdealSubmodule, Submodule.span_le]
                rintro z ⟨x, hx, m, rfl⟩
                change g.hom (MulOpposite.op x • m) = 0
                rw [map_smul g.hom]
                change MulOpposite.op (I.ringCon.mk' x) • g.hom m = 0
                have hx0 : I.ringCon.mk' x = 0 := Quotient.sound hx
                rw [hx0]; simp)
            ModuleCat.ofHom (X := (quotIStarFunctor I).obj M) (Y := N)
              { toFun := fun q => gQ q
                map_add' := fun q1 q2 => gQ.map_add q1 q2
                map_smul' := fun r q => by
                  rcases r with ⟨r⟩
                  induction r using Quotient.inductionOn with
                  | h a => exact gQ.map_smul (MulOpposite.op a) q }
          left_inv := fun f => by
            ext q
            induction q using Submodule.Quotient.induction_on with
            | H m => rfl
          right_inv := fun g => by ext m; rfl }
      homEquiv_naturality_left_symm := fun {M1 M2 N} f g => by
        ext q
        induction q using Submodule.Quotient.induction_on with
        | H m => rfl
      homEquiv_naturality_right := fun {M N1 N2} f g => by ext m; rfl }

noncomputable def quotAdjIRight {S : Type} [Ring S] (I : TwoSidedIdeal S) :
    ModuleCat.restrictScalars (RingHom.op I.ringCon.mk') ⊣ quotIShriekFunctor I :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun N M =>
        { toFun := fun f => ModuleCat.ofHom (X := N) (Y := (quotIShriekFunctor I).obj M)
            { toFun := fun n => (⟨f.hom n, fun x hx => by
                let nR : (ModuleCat.restrictScalars (RingHom.op I.ringCon.mk')).obj N := n
                have hsmul : MulOpposite.op x • f.hom nR = f.hom (MulOpposite.op x • nR) :=
                  (f.hom.map_smul (MulOpposite.op x) nR).symm
                have h0 : (MulOpposite.op x : Sᵐᵒᵖ) • nR = 0 := by
                  change MulOpposite.op (I.ringCon.mk' x) • n = 0
                  have hx0 : I.ringCon.mk' x = 0 := Quotient.sound hx
                  rw [hx0]; simp
                change MulOpposite.op x • f.hom nR = 0
                rw [hsmul, h0, map_zero]⟩ : QuotIShriekCarrier I M)
              map_add' := fun n1 n2 => Subtype.ext (f.hom.map_add n1 n2)
              map_smul' := fun r n => by
                rcases r with ⟨r⟩
                induction r using Quotient.inductionOn with
                | h a =>
                  let nR : (ModuleCat.restrictScalars (RingHom.op I.ringCon.mk')).obj N := n
                  exact Subtype.ext (f.hom.map_smul (MulOpposite.op a) nR) }
          invFun := fun g => ModuleCat.ofHom
            (X := (ModuleCat.restrictScalars (RingHom.op I.ringCon.mk')).obj N) (Y := M)
            { toFun := fun n => (g.hom n).1
              map_add' := fun n1 n2 => congrArg Subtype.val (g.hom.map_add n1 n2)
              map_smul' := fun s n => by
                exact congrArg Subtype.val (g.hom.map_smul (RingHom.op I.ringCon.mk' s) n) }
          left_inv := fun f => by ext n; rfl
          right_inv := fun g => by ext n; rfl }
      homEquiv_naturality_left_symm := fun {N1 N2 M} f g => by ext n; rfl
      homEquiv_naturality_right := fun {N M1 M2} f g => by ext n; rfl }

lemma restrictScalars_quot_full {S : Type} [Ring S] (I : TwoSidedIdeal S) :
    (ModuleCat.restrictScalars (RingHom.op I.ringCon.mk')).Full where
  map_surjective {N1 N2} f := by
    refine ⟨ModuleCat.ofHom
      { toFun := f.hom
        map_add' := f.hom.map_add
        map_smul' := fun r n => by
          rcases r with ⟨r⟩
          induction r using Quotient.inductionOn with
          | h a => exact f.hom.map_smul (MulOpposite.op a) n }, ?_⟩
    ext n; rfl

lemma restrictScalars_quot_faithful {S : Type} [Ring S] (I : TwoSidedIdeal S) :
    (ModuleCat.restrictScalars (RingHom.op I.ringCon.mk')).Faithful where
  map_injective h := by
    ext n
    exact congrArg (fun g => g.hom n) h

lemma cornerRestriction_kernel_eq_annihilatedByIdeal {S : Type} [Ring S] (e : S) (he : e * e = e) :
    (cornerRestrictionFunctor S e he).kernel = annihilatedByIdeal S (TwoSidedIdeal.span {e}) := by
  ext M
  constructor
  · intro hM m x hx
    have he0 : ∀ u : M, MulOpposite.op e • u = 0 := fun u => by
      let c : CornerMod e he M := ⟨MulOpposite.op e • u, by rw [← mul_smul, ← MulOpposite.op_mul, he]⟩
      have h0 : c = 0 := by
        have hid := (IsZero.iff_id_eq_zero _).mp hM
        exact congrArg (fun f : (cornerRestrictionFunctor S e he).obj M ⟶ _ => f.hom c) hid
      exact congrArg CornerMod.val h0
    refine TwoSidedIdeal.span_induction
      (p := fun w _ => ∀ u : M, MulOpposite.op w • u = 0)
      ?_ (fun _ => by simp)
      (fun a b _ _ ha hb u => by rw [MulOpposite.op_add, add_smul, ha u, hb u, add_zero])
      (fun a _ ha u => by rw [MulOpposite.op_neg, neg_smul, ha u, neg_zero])
      (fun r a _ ha u => by rw [MulOpposite.op_mul, mul_smul]; exact ha _)
      (fun r a _ ha u => by rw [MulOpposite.op_mul, mul_smul, ha u, smul_zero]) hx m
    rintro w hw u
    rw [Set.mem_singleton_iff.mp hw]
    exact he0 u
  · intro hM
    change IsZero ((cornerRestrictionFunctor S e he).obj M)
    rw [IsZero.iff_id_eq_zero]
    ext x
    have h0 : MulOpposite.op e • x.val = 0 :=
      hM x.val e (TwoSidedIdeal.subset_span (s := ({e} : Set S)) (Set.mem_singleton e))
    exact CornerMod.ext (x.prop.symm.trans h0)

/-- The recollement R(Mod-(S/SeS), Mod-S, Mod-(eSe)) induced by an idempotent e in S (Example 2.9). -/
noncomputable def idempotentRecollement (S : Type) [Ring S] (e : S) (he : e * e = e) :
    Recollement (ModuleCat.{0} (QuotByIdeal S (TwoSidedIdeal.span {e}))ᵐᵒᵖ)
                (ModuleCat.{0} Sᵐᵒᵖ)
                (ModuleCat.{0} (CornerRing S e he)ᵐᵒᵖ) := by
  let I := TwoSidedIdeal.span ({e} : Set S)
  haveI : IsIso (cornerAdjLeft S e he).unit := cornerAdjLeft_unit_isIso S e he
  haveI : IsIso (cornerAdjRight S e he).counit := cornerAdjRight_counit_isIso S e he
  exact
    { iStar := quotIStarFunctor I
      iLowerStar := ModuleCat.restrictScalars (RingHom.op I.ringCon.mk')
      iShriek := quotIShriekFunctor I
      jShriek := cornerIndFunctor S e he
      jStar := cornerRestrictionFunctor S e he
      jLowerStar := cornerCoindFunctor S e he
      adjILeft := quotAdjILeft I
      adjIRight := quotAdjIRight I
      adjJLeft := cornerAdjLeft S e he
      adjJRight := cornerAdjRight S e he
      iStar_additive := ⟨fun {M N} f g => by
        ext q; induction q using Submodule.Quotient.induction_on with | H m => rfl⟩
      iLowerStar_additive := inferInstance
      iShriek_additive := ⟨fun {M N} f g => by ext m; rfl⟩
      jShriek_additive := ⟨fun {N1 N2} f g => by
        apply ModuleCat.hom_ext; apply cornerInd_hom_ext; intro n a
        change cornerIndMap (f + g) (cornerIndMk n a) =
          cornerIndMap f (cornerIndMk n a) + cornerIndMap g (cornerIndMk n a)
        rw [cornerIndMap_mk, cornerIndMap_mk, cornerIndMap_mk]
        exact cornerIndMk_add_left (f.hom n) (g.hom n) a⟩
      jStar_additive := ⟨fun {M N} f g => by ext x; rfl⟩
      jLowerStar_additive := ⟨fun {N1 N2} f g => by ext φ; apply LinearMap.ext; intro x; rfl⟩
      iLowerStar_full := restrictScalars_quot_full I
      iLowerStar_faithful := restrictScalars_quot_faithful I
      jShriek_full := (cornerAdjLeft S e he).fullyFaithfulLOfIsIsoUnit.full
      jShriek_faithful := (cornerAdjLeft S e he).fullyFaithfulLOfIsIsoUnit.faithful
      jLowerStar_full := (cornerAdjRight S e he).fullyFaithfulROfIsIsoCounit.full
      jLowerStar_faithful := (cornerAdjRight S e he).fullyFaithfulROfIsIsoCounit.faithful
      essImage_eq_kernel := (annihilatedByIdeal_eq_restrictScalars_essImage I).symm.trans
        (cornerRestriction_kernel_eq_annihilatedByIdeal e he).symm }

lemma twoSidedIdealMul_span_idempotent {S : Type} [Ring S] (e : S) (he : e * e = e) :
    twoSidedIdealMul (TwoSidedIdeal.span {e}) (TwoSidedIdeal.span {e}) = TwoSidedIdeal.span {e} := by
  refine le_antisymm (twoSidedIdealMul_le_left _ _) ?_
  rw [TwoSidedIdeal.span_le]
  intro x hx
  have hx' : x = e := Set.mem_singleton_iff.mp hx
  rw [hx']
  have he_mem : e ∈ TwoSidedIdeal.span ({e} : Set S) := TwoSidedIdeal.subset_span (Set.mem_singleton e)
  have h2 : e * e ∈ twoSidedIdealMul (TwoSidedIdeal.span {e}) (TwoSidedIdeal.span {e}) :=
    mul_mem_twoSidedIdealMul he_mem he_mem
  rwa [he] at h2

/- -------- Counterexample A = ZMod 2 x ZMod 2 for claims 8, 9, 12 -------- -/

abbrev RingB2 := ZMod 2 × ZMod 2

lemma ringB2_idemp_00 : ((0, 0) : RingB2) * (0, 0) = (0, 0) := by simp
lemma ringB2_idemp_10 : ((1, 0) : RingB2) * (1, 0) = (1, 0) := by simp
lemma ringB2_idemp_01 : ((0, 1) : RingB2) * (0, 1) = (0, 1) := by simp
lemma ringB2_idemp_11 : ((1, 1) : RingB2) * (1, 1) = (1, 1) := by simp

def ringB2_ideal (k : Fin 4) : IdempotentIdeal RingB2 :=
  match k with
  | ⟨0, _⟩ => ⟨TwoSidedIdeal.span {(0, 0)}, twoSidedIdealMul_span_idempotent _ ringB2_idemp_00⟩
  | ⟨1, _⟩ => ⟨TwoSidedIdeal.span {(1, 0)}, twoSidedIdealMul_span_idempotent _ ringB2_idemp_10⟩
  | ⟨2, _⟩ => ⟨TwoSidedIdeal.span {(0, 1)}, twoSidedIdealMul_span_idempotent _ ringB2_idemp_01⟩
  | ⟨3, _⟩ => ⟨TwoSidedIdeal.span {(1, 1)}, twoSidedIdealMul_span_idempotent _ ringB2_idemp_11⟩

lemma ringB2_span10_snd_eq_zero {x : RingB2} (hx : x ∈ TwoSidedIdeal.span ({(1, 0)} : Set RingB2)) :
    x.2 = 0 := by
  refine TwoSidedIdeal.span_induction (p := fun w _ => w.2 = 0) ?_ rfl
    (fun _ _ _ _ ha hb => by simp [ha, hb])
    (fun _ _ ha => by simp [ha])
    (fun _ _ _ ha => by simp [ha])
    (fun _ _ _ ha => by simp [ha]) hx
  rintro w hw; rw [Set.mem_singleton_iff.mp hw]

lemma ringB2_span01_fst_eq_zero {x : RingB2} (hx : x ∈ TwoSidedIdeal.span ({(0, 1)} : Set RingB2)) :
    x.1 = 0 := by
  refine TwoSidedIdeal.span_induction (p := fun w _ => w.1 = 0) ?_ rfl
    (fun _ _ _ _ ha hb => by simp [ha, hb])
    (fun _ _ ha => by simp [ha])
    (fun _ _ _ ha => by simp [ha])
    (fun _ _ _ ha => by simp [ha]) hx
  rintro w hw; rw [Set.mem_singleton_iff.mp hw]

lemma ringB2_span00_eq_zero {x : RingB2} (hx : x ∈ TwoSidedIdeal.span ({(0, 0)} : Set RingB2)) :
    x = (0, 0) := by
  refine TwoSidedIdeal.span_induction (p := fun w _ => w = (0, 0)) ?_ rfl
    (fun _ _ _ _ ha hb => by simp [ha, hb])
    (fun _ _ ha => by simp [ha])
    (fun r _ _ ha => by cases r; simp [ha])
    (fun r _ _ ha => by cases r; simp [ha]) hx
  rintro w hw; exact Set.mem_singleton_iff.mp hw

lemma ringB2_ideal_injective : Function.Injective ringB2_ideal := by
  intro i j hij
  have h10 : ((1, 0) : RingB2) ∈ (ringB2_ideal i).1 ↔ ((1, 0) : RingB2) ∈ (ringB2_ideal j).1 := by rw [hij]
  have h01 : ((0, 1) : RingB2) ∈ (ringB2_ideal i).1 ↔ ((0, 1) : RingB2) ∈ (ringB2_ideal j).1 := by rw [hij]
  have hn10_00 : ((1, 0) : RingB2) ∉ TwoSidedIdeal.span ({(0, 0)} : Set RingB2) := fun h => by
    have := congrArg Prod.fst (ringB2_span00_eq_zero h); revert this; decide
  have hn01_00 : ((0, 1) : RingB2) ∉ TwoSidedIdeal.span ({(0, 0)} : Set RingB2) := fun h => by
    have := congrArg Prod.snd (ringB2_span00_eq_zero h); revert this; decide
  have hn01_10 : ((0, 1) : RingB2) ∉ TwoSidedIdeal.span ({(1, 0)} : Set RingB2) := fun h => by
    have := ringB2_span10_snd_eq_zero h; revert this; decide
  have hn10_01 : ((1, 0) : RingB2) ∉ TwoSidedIdeal.span ({(0, 1)} : Set RingB2) := fun h => by
    have := ringB2_span01_fst_eq_zero h; revert this; decide
  have hm10_10 : ((1, 0) : RingB2) ∈ TwoSidedIdeal.span ({(1, 0)} : Set RingB2) :=
    TwoSidedIdeal.subset_span (Set.mem_singleton _)
  have hm01_01 : ((0, 1) : RingB2) ∈ TwoSidedIdeal.span ({(0, 1)} : Set RingB2) :=
    TwoSidedIdeal.subset_span (Set.mem_singleton _)
  have hm10_11 : ((1, 0) : RingB2) ∈ TwoSidedIdeal.span ({(1, 1)} : Set RingB2) := by
    have h := TwoSidedIdeal.mul_mem_left (TwoSidedIdeal.span ({(1, 1)} : Set RingB2)) (1, 0) (1, 1)
      (TwoSidedIdeal.subset_span (Set.mem_singleton _))
    simpa using h
  have hm01_11 : ((0, 1) : RingB2) ∈ TwoSidedIdeal.span ({(1, 1)} : Set RingB2) := by
    have h := TwoSidedIdeal.mul_mem_left (TwoSidedIdeal.span ({(1, 1)} : Set RingB2)) (0, 1) (1, 1)
      (TwoSidedIdeal.subset_span (Set.mem_singleton _))
    simpa using h
  fin_cases i <;> fin_cases j <;> simp [ringB2_ideal] at h10 h01 ⊢ <;> tauto

lemma ringB2_every_ideal_is_one_of_four (I : TwoSidedIdeal RingB2) :
    I = TwoSidedIdeal.span {(0, 0)} ∨ I = TwoSidedIdeal.span {(1, 0)} ∨
    I = TwoSidedIdeal.span {(0, 1)} ∨ I = TwoSidedIdeal.span {(1, 1)} := by
  by_cases h10 : ((1, 0) : RingB2) ∈ I <;> by_cases h01 : ((0, 1) : RingB2) ∈ I
  · right; right; right
    refine le_antisymm ?_ ?_
    · intro x _
      have h1 : x * (1, 1) = x := mul_one x
      rw [← h1]
      exact TwoSidedIdeal.mul_mem_left _ x (1, 1) (TwoSidedIdeal.subset_span (s := ({(1, 1)} : Set RingB2)) (Set.mem_singleton _))
    · rw [TwoSidedIdeal.span_le]
      rintro w hw; rw [Set.mem_singleton_iff.mp hw]
      have hsum : ((1, 0) : RingB2) + (0, 1) = (1, 1) := by simp
      rw [← hsum]; exact I.add_mem h10 h01
  · right; left
    refine le_antisymm ?_ (TwoSidedIdeal.span_le.mpr (by rintro w hw; rwa [Set.mem_singleton_iff.mp hw]))
    intro x hx
    rcases x with ⟨a, b⟩
    have hb0 : b = 0 := by
      have hxb : ((0, 1) : RingB2) * (a, b) ∈ I := I.mul_mem_left (0, 1) (a, b) hx
      have hb_cases : b = 0 ∨ b = 1 := by clear * -; revert b; decide
      rcases hb_cases with rfl | rfl
      · rfl
      · exfalso; apply h01; simpa using hxb
    subst hb0
    have hmul : ((a, 0) : RingB2) = (a, 0) * (1, 0) := by simp
    rw [hmul]
    exact TwoSidedIdeal.mul_mem_left _ (a, 0) (1, 0) (TwoSidedIdeal.subset_span (s := ({(1, 0)} : Set RingB2)) (Set.mem_singleton _))
  · right; right; left
    refine le_antisymm ?_ (TwoSidedIdeal.span_le.mpr (by rintro w hw; rwa [Set.mem_singleton_iff.mp hw]))
    intro x hx
    rcases x with ⟨a, b⟩
    have ha0 : a = 0 := by
      have hxa : ((1, 0) : RingB2) * (a, b) ∈ I := I.mul_mem_left (1, 0) (a, b) hx
      have ha_cases : a = 0 ∨ a = 1 := by clear * -; revert a; decide
      rcases ha_cases with rfl | rfl
      · rfl
      · exfalso; apply h10; simpa using hxa
    subst ha0
    have hmul : ((0, b) : RingB2) = (0, b) * (0, 1) := by simp
    rw [hmul]
    exact TwoSidedIdeal.mul_mem_left _ (0, b) (0, 1) (TwoSidedIdeal.subset_span (s := ({(0, 1)} : Set RingB2)) (Set.mem_singleton _))
  · left
    refine le_antisymm ?_ (TwoSidedIdeal.span_le.mpr (by rintro w hw; rw [Set.mem_singleton_iff.mp hw]; exact I.zero_mem))
    intro x hx
    rcases x with ⟨a, b⟩
    have ha0 : a = 0 := by
      have hxa : ((1, 0) : RingB2) * (a, b) ∈ I := I.mul_mem_left (1, 0) (a, b) hx
      have ha_cases : a = 0 ∨ a = 1 := by clear * -; revert a; decide
      rcases ha_cases with rfl | rfl
      · rfl
      · exfalso; apply h10; simpa using hxa
    have hb0 : b = 0 := by
      have hxb : ((0, 1) : RingB2) * (a, b) ∈ I := I.mul_mem_left (0, 1) (a, b) hx
      have hb_cases : b = 0 ∨ b = 1 := by clear * -; revert b; decide
      rcases hb_cases with rfl | rfl
      · rfl
      · exfalso; apply h01; simpa using hxb
    subst ha0; subst hb0
    exact TwoSidedIdeal.zero_mem _

/-- Swap ring automorphism (a, b) |-> (b, a) of ZMod 2 x ZMod 2. -/
def ringB2Swap : RingB2 ≃+* RingB2 where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl
  map_mul' p q := by cases p; cases q; rfl
  map_add' p q := by cases p; cases q; rfl

structure RingB2SwapMod (M : ModuleCat.{0} RingB2ᵐᵒᵖ) where
  val : M

instance ringB2SwapModAddCommGroup (M : ModuleCat.{0} RingB2ᵐᵒᵖ) :
    AddCommGroup (RingB2SwapMod M) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  add_assoc a b c := congrArg RingB2SwapMod.mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg RingB2SwapMod.mk (zero_add a.val)
  add_zero a := congrArg RingB2SwapMod.mk (add_zero a.val)
  add_comm a b := congrArg RingB2SwapMod.mk (add_comm a.val b.val)
  neg_add_cancel a := congrArg RingB2SwapMod.mk (neg_add_cancel a.val)
  sub_eq_add_neg a b := congrArg RingB2SwapMod.mk (sub_eq_add_neg a.val b.val)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := congrArg RingB2SwapMod.mk (zero_nsmul x.val)
  nsmul_succ n x := congrArg RingB2SwapMod.mk (succ_nsmul x.val n)
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' x := congrArg RingB2SwapMod.mk (zero_zsmul x.val)
  zsmul_succ' n x := congrArg RingB2SwapMod.mk (by
    change ((n.succ : ℤ) • x.val) = ((n : ℤ) • x.val) + x.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := congrArg RingB2SwapMod.mk (by
    change (Int.negSucc n • x.val) = -((n.succ : ℤ) • x.val)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ])

instance ringB2SwapModModule (M : ModuleCat.{0} RingB2ᵐᵒᵖ) :
    Module RingB2ᵐᵒᵖ (RingB2SwapMod M) where
  smul r x := ⟨MulOpposite.op (ringB2Swap r.unop) • x.val⟩
  one_smul x := congrArg RingB2SwapMod.mk (by change MulOpposite.op (1 : RingB2) • x.val = x.val; simp)
  mul_smul r s x := congrArg RingB2SwapMod.mk (by
    change MulOpposite.op (ringB2Swap (s.unop * r.unop)) • x.val =
      MulOpposite.op (ringB2Swap r.unop) • (MulOpposite.op (ringB2Swap s.unop) • x.val)
    rw [map_mul, MulOpposite.op_mul, mul_smul])
  smul_zero r := congrArg RingB2SwapMod.mk (smul_zero _)
  smul_add r x y := congrArg RingB2SwapMod.mk (smul_add _ _ _)
  add_smul r s x := congrArg RingB2SwapMod.mk (by
    change MulOpposite.op (ringB2Swap (r.unop + s.unop)) • x.val =
      MulOpposite.op (ringB2Swap r.unop) • x.val + MulOpposite.op (ringB2Swap s.unop) • x.val
    rw [map_add, MulOpposite.op_add, add_smul])
  zero_smul x := congrArg RingB2SwapMod.mk (by change MulOpposite.op (0 : RingB2) • x.val = 0; simp)

def ringB2SwapFunctor : ModuleCat.{0} RingB2ᵐᵒᵖ ⥤ ModuleCat.{0} RingB2ᵐᵒᵖ where
  obj M := ModuleCat.of RingB2ᵐᵒᵖ (RingB2SwapMod M)
  map f := ModuleCat.ofHom
    { toFun := fun x => ⟨f.hom x.val⟩
      map_add' := fun x y => congrArg RingB2SwapMod.mk (map_add f.hom x.val y.val)
      map_smul' := fun r x => congrArg RingB2SwapMod.mk (map_smul f.hom (MulOpposite.op (ringB2Swap r.unop)) x.val) }
  map_id M := by ext x; rfl
  map_comp f g := by ext x; rfl

def ringB2SwapEquiv : ModuleCat.{0} RingB2ᵐᵒᵖ ≌ ModuleCat.{0} RingB2ᵐᵒᵖ :=
  CategoryTheory.Equivalence.mk
    ringB2SwapFunctor
    ringB2SwapFunctor
    (NatIso.ofComponents (fun M => LinearEquiv.toModuleIso
      { toFun := fun m => ⟨⟨m⟩⟩
        invFun := fun x => x.val.val
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨_⟩⟩ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun r m => by
          rcases r with ⟨⟨a, b⟩⟩; rfl })
      (fun _ => by ext; rfl))
    (NatIso.ofComponents (fun M => LinearEquiv.toModuleIso
      { toFun := fun x => x.val.val
        invFun := fun m => ⟨⟨m⟩⟩
        left_inv := fun ⟨⟨_⟩⟩ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun r x => by
          rcases r with ⟨⟨a, b⟩⟩; rfl })
      (fun _ => by ext; rfl))

lemma recollement_exists_idempotentIdeal {A : Type} [Ring A]
    {B C : Type 1} [Category.{0} B] [Category.{0} C] [Abelian B] [Abelian C]
    (R : Recollement B (ModuleCat.{0} Aᵐᵒᵖ) C) :
    ∃ I : TwoSidedIdeal A, twoSidedIdealMul I I = I ∧ R.jStar.kernel = annihilatedByIdeal A I := by
  have h4 := prove_claim_4 B (ModuleCat.{0} Aᵐᵒᵖ) C R
  obtain ⟨hSerre, _, _, _⟩ := h4.2.2.1
  haveI : R.iLowerStar.Full := R.iLowerStar_full
  haveI : R.iLowerStar.Faithful := R.iLowerStar_faithful
  haveI : IsIso R.adjILeft.counit := R.adjILeft.counit_isIso_of_R_fully_faithful
  haveI : IsIso R.adjIRight.unit := R.adjIRight.unit_isIso_of_L_fully_faithful
  let Y := R.iLowerStar.essImage
  let iLift : B ⥤ Y.FullSubcategory := ObjectProperty.lift Y R.iLowerStar (fun X => R.iLowerStar.obj_mem_essImage X)
  haveI : iLift.Full :=
    { map_surjective := fun {X1 X2} f => ⟨R.iLowerStar.preimage f.hom, by apply ObjectProperty.hom_ext; exact R.iLowerStar.map_preimage _⟩ }
  haveI : iLift.Faithful :=
    { map_injective := fun h => R.iLowerStar.map_injective (congrArg (fun k => k.hom) h) }
  haveI : iLift.EssSurj :=
    ⟨fun M => by
      obtain ⟨X, ⟨e⟩⟩ := M.property
      refine ⟨X, ⟨{ hom := ObjectProperty.homMk e.hom
                    inv := ObjectProperty.homMk e.inv
                    hom_inv_id := by apply ObjectProperty.hom_ext; exact e.hom_inv_id
                    inv_hom_id := by apply ObjectProperty.hom_ext; exact e.inv_hom_id }⟩⟩⟩
  haveI : iLift.IsEquivalence := {}
  let eB : B ≌ Y.FullSubcategory := iLift.asEquivalence
  have hcomp : eB.inverse ⋙ R.iLowerStar ≅ Y.ι :=
    Functor.isoWhiskerLeft eB.inverse (Iso.refl _ : R.iLowerStar ≅ eB.functor ⋙ Y.ι) ≪≫
    (Functor.associator eB.inverse eB.functor Y.ι).symm ≪≫
    Functor.isoWhiskerRight eB.counitIso Y.ι ≪≫
    Functor.leftUnitor Y.ι
  have hL : Y.ι.IsRightAdjoint :=
    ⟨R.iStar ⋙ eB.functor, ⟨(R.adjILeft.comp eB.toAdjunction).ofNatIsoRight hcomp⟩⟩
  have hR : Y.ι.IsLeftAdjoint :=
    ⟨R.iShriek ⋙ eB.functor, ⟨(eB.symm.toAdjunction.comp R.adjIRight).ofNatIsoLeft hcomp⟩⟩
  obtain ⟨I, hI2, hYeq⟩ := prove_claim_11 A Y hL hR
  refine ⟨I, hI2, ?_⟩
  have hYeq' : R.iLowerStar.essImage = (ModuleCat.restrictScalars (RingHom.op I.ringCon.mk')).essImage := hYeq
  rw [← R.essImage_eq_kernel, hYeq', ← annihilatedByIdeal_eq_restrictScalars_essImage]

noncomputable def ringB2_three_classes : Fin 3 → RecollementClasses (ModuleCat.{0} RingB2ᵐᵒᵖ)
  | ⟨0, _⟩ => Quotient.mk (recollementSetoid _) ⟨_, inferInstance, inferInstance, _, inferInstance, inferInstance,
      idempotentRecollement RingB2 (0, 0) ringB2_idemp_00⟩
  | ⟨1, _⟩ => Quotient.mk (recollementSetoid _) ⟨_, inferInstance, inferInstance, _, inferInstance, inferInstance,
      idempotentRecollement RingB2 (1, 0) ringB2_idemp_10⟩
  | ⟨2, _⟩ => Quotient.mk (recollementSetoid _) ⟨_, inferInstance, inferInstance, _, inferInstance, inferInstance,
      idempotentRecollement RingB2 (1, 1) ringB2_idemp_11⟩

lemma ringB2_three_classes_surjective : Function.Surjective ringB2_three_classes := by
  intro q
  induction q using Quotient.inductionOn with
  | h R =>
    letI := R.catB
    letI := R.abB
    letI := R.catC
    letI := R.abC
    obtain ⟨I, _, hker⟩ := recollement_exists_idempotentIdeal R.data
    rcases ringB2_every_ideal_is_one_of_four I with rfl | rfl | rfl | rfl
    · refine ⟨⟨0, by decide⟩, (Quotient.sound ?_).symm⟩
      apply recollementEquiv_of_map_kernel R.data (idempotentRecollement RingB2 (0, 0) ringB2_idemp_00)
        (CategoryTheory.Equivalence.refl)
      intro X
      change R.data.jStar.kernel X ↔ (cornerRestrictionFunctor RingB2 (0, 0) ringB2_idemp_00).kernel X
      rw [hker, cornerRestriction_kernel_eq_annihilatedByIdeal]
    · refine ⟨⟨1, by decide⟩, (Quotient.sound ?_).symm⟩
      apply recollementEquiv_of_map_kernel R.data (idempotentRecollement RingB2 (1, 0) ringB2_idemp_10)
        (CategoryTheory.Equivalence.refl)
      intro X
      change R.data.jStar.kernel X ↔ (cornerRestrictionFunctor RingB2 (1, 0) ringB2_idemp_10).kernel X
      rw [hker, cornerRestriction_kernel_eq_annihilatedByIdeal]
    · refine ⟨⟨1, by decide⟩, (Quotient.sound ?_).symm⟩
      apply recollementEquiv_of_map_kernel R.data (idempotentRecollement RingB2 (1, 0) ringB2_idemp_10)
        ringB2SwapEquiv
      intro X
      change R.data.jStar.kernel X ↔
        (cornerRestrictionFunctor RingB2 (1, 0) ringB2_idemp_10).kernel (ringB2SwapFunctor.obj X)
      rw [hker, cornerRestriction_kernel_eq_annihilatedByIdeal]
      constructor
      · intro hX m x hx
        have hval : MulOpposite.op (ringB2Swap x) • m.val = 0 := by
          apply hX m.val (ringB2Swap x)
          have h2 : x.2 = 0 := ringB2_span10_snd_eq_zero hx
          have hx_eq : ringB2Swap x = (0, x.1) := Prod.ext h2 rfl
          rw [hx_eq]
          have hmul : ((0, x.1) : RingB2) = (0, x.1) * (0, 1) :=
            Prod.ext (by change (0 : ZMod 2) = 0 * 0; simp) (by change x.1 = x.1 * 1; simp)
          rw [hmul]
          exact TwoSidedIdeal.mul_mem_left _ (0, x.1) (0, 1)
            (TwoSidedIdeal.subset_span (s := ({(0, 1)} : Set RingB2)) (Set.mem_singleton _))
        cases m with
        | mk mv => exact congrArg RingB2SwapMod.mk hval
      · intro hX m x hx
        have h1 : x.1 = 0 := ringB2_span01_fst_eq_zero hx
        have hx_eq : ringB2Swap (ringB2Swap x) = x := by cases x; rfl
        have hmem : ringB2Swap x ∈ TwoSidedIdeal.span ({(1, 0)} : Set RingB2) := by
          have hsw : ringB2Swap x = (x.2, 0) := Prod.ext rfl h1
          rw [hsw]
          have hmul : ((x.2, 0) : RingB2) = (x.2, 0) * (1, 0) :=
            Prod.ext (by change x.2 = x.2 * 1; simp) (by change (0 : ZMod 2) = 0 * 0; simp)
          rw [hmul]
          exact TwoSidedIdeal.mul_mem_left _ (x.2, 0) (1, 0)
            (TwoSidedIdeal.subset_span (s := ({(1, 0)} : Set RingB2)) (Set.mem_singleton _))
        have h0 := congrArg RingB2SwapMod.val (hX (RingB2SwapMod.mk m) (ringB2Swap x) hmem)
        change MulOpposite.op (ringB2Swap (ringB2Swap x)) • m = 0 at h0
        rwa [hx_eq] at h0
    · refine ⟨⟨2, by decide⟩, (Quotient.sound ?_).symm⟩
      apply recollementEquiv_of_map_kernel R.data (idempotentRecollement RingB2 (1, 1) ringB2_idemp_11)
        (CategoryTheory.Equivalence.refl)
      intro X
      change R.data.jStar.kernel X ↔ (cornerRestrictionFunctor RingB2 (1, 1) ringB2_idemp_11).kernel X
      rw [hker, cornerRestriction_kernel_eq_annihilatedByIdeal]

lemma not_equiv_fin3_surj_fin4_inj {α β : Type*}
    (f : Fin 3 → α) (hf : Function.Surjective f)
    (g : Fin 4 → β) (hg : Function.Injective g) :
    IsEmpty (α ≃ β) := by
  refine ⟨fun e => ?_⟩
  let h : Fin 4 → Fin 3 := fun k => (hf (e.symm (g k))).choose
  have h_inj : Function.Injective h := by
    intro k1 k2 heq
    have h1 : f (h k1) = e.symm (g k1) := (hf (e.symm (g k1))).choose_spec
    have h2 : f (h k2) = e.symm (g k2) := (hf (e.symm (g k2))).choose_spec
    rw [heq] at h1
    exact hg (e.symm.injective (h1.symm.trans h2))
  have hcard : Fintype.card (Fin 4) ≤ Fintype.card (Fin 3) := Fintype.card_le_of_injective h h_inj
  norm_num at hcard

lemma isBilocalising_of_eq {A : Type*} [Category* A] [Abelian A]
    {P Q : ObjectProperty A} [P.IsSerreClass] [Q.IsSerreClass] (h : P = Q) :
    IsBilocalising P → IsBilocalising Q := by
  subst h; intro hB; exact hB

lemma ringB2_isStrongTTF_of_idempotent (e : RingB2) (he : e * e = e) :
    IsStrongTTFTriple (idealToX (TwoSidedIdeal.span {e}))
      (annihilatedByIdeal RingB2 (TwoSidedIdeal.span {e}))
      (idealToZ (TwoSidedIdeal.span {e})) := by
  let I : IdempotentIdeal RingB2 := ⟨TwoSidedIdeal.span {e}, twoSidedIdealMul_span_idempotent e he⟩
  have hTTF := isTTFTriple_of_idempotentIdeal I
  let R := idempotentRecollement RingB2 e he
  have h4 := prove_claim_4 _ _ _ R
  obtain ⟨hSerreR, _, _, hBilocR⟩ := h4.2.2.1
  have hYeq : R.iLowerStar.essImage = annihilatedByIdeal RingB2 I.1 :=
    (annihilatedByIdeal_eq_restrictScalars_essImage I.1).symm
  obtain ⟨hSerreY, hLocIff, hColocIff⟩ := prove_claim_6 (ModuleCat.{0} RingB2ᵐᵒᵖ) _ _ _ hTTF
  have hBilocY : IsBilocalising (annihilatedByIdeal RingB2 I.1) :=
    isBilocalising_of_eq hYeq hBilocR
  exact ⟨hColocIff.mp hBilocY.2, hLocIff.mp hBilocY.1⟩

lemma ringB2_four_strongTTF :
    ∃ g : Fin 4 → StrongTTFTripleType (ModuleCat.{0} RingB2ᵐᵒᵖ), Function.Injective g := by
  let g : Fin 4 → StrongTTFTripleType (ModuleCat.{0} RingB2ᵐᵒᵖ) := fun k =>
    match k with
    | ⟨0, _⟩ => ⟨(idealToX (TwoSidedIdeal.span {(0, 0)}), annihilatedByIdeal RingB2 (TwoSidedIdeal.span {(0, 0)}),
        idealToZ (TwoSidedIdeal.span {(0, 0)})), ringB2_isStrongTTF_of_idempotent (0, 0) ringB2_idemp_00⟩
    | ⟨1, _⟩ => ⟨(idealToX (TwoSidedIdeal.span {(1, 0)}), annihilatedByIdeal RingB2 (TwoSidedIdeal.span {(1, 0)}),
        idealToZ (TwoSidedIdeal.span {(1, 0)})), ringB2_isStrongTTF_of_idempotent (1, 0) ringB2_idemp_10⟩
    | ⟨2, _⟩ => ⟨(idealToX (TwoSidedIdeal.span {(0, 1)}), annihilatedByIdeal RingB2 (TwoSidedIdeal.span {(0, 1)}),
        idealToZ (TwoSidedIdeal.span {(0, 1)})), ringB2_isStrongTTF_of_idempotent (0, 1) ringB2_idemp_01⟩
    | ⟨3, _⟩ => ⟨(idealToX (TwoSidedIdeal.span {(1, 1)}), annihilatedByIdeal RingB2 (TwoSidedIdeal.span {(1, 1)}),
        idealToZ (TwoSidedIdeal.span {(1, 1)})), ringB2_isStrongTTF_of_idempotent (1, 1) ringB2_idemp_11⟩
  refine ⟨g, fun i j hij => ringB2_ideal_injective (Subtype.ext ?_)⟩
  have hY : (g i).1.2.1 = (g j).1.2.1 := congrArg (fun t => t.1.2.1) hij
  have hgi : ∀ k : Fin 4, (g k).1.2.1 = annihilatedByIdeal RingB2 (ringB2_ideal k).1 := by
    intro k; fin_cases k <;> rfl
  rw [hgi i, hgi j] at hY
  exact ideal_eq_of_annihilatedByIdeal_eq hY

theorem refute_claim_8 : ¬ claim_8 := by
  intro h8
  obtain ⟨⟨e⟩, _, _⟩ := h8 (ModuleCat.{0} RingB2ᵐᵒᵖ)
  obtain ⟨g, hg⟩ := ringB2_four_strongTTF
  exact (not_equiv_fin3_surj_fin4_inj ringB2_three_classes ringB2_three_classes_surjective g hg).false e

theorem refute_claim_9 : ¬ claim_9 := by
  intro h9
  obtain ⟨e⟩ := h9 (ModuleCat.{0} RingB2ᵐᵒᵖ)
  let g : Fin 4 → TTFTripleType (ModuleCat.{0} RingB2ᵐᵒᵖ) := fun k =>
    ⟨(idealToX (ringB2_ideal k).1, annihilatedByIdeal RingB2 (ringB2_ideal k).1, idealToZ (ringB2_ideal k).1),
      isTTFTriple_of_idempotentIdeal (ringB2_ideal k)⟩
  have hg : Function.Injective g := fun i j hij =>
    ringB2_ideal_injective (Subtype.ext (ideal_eq_of_annihilatedByIdeal_eq
      (congrArg (fun t => t.1.2.1) hij)))
  exact (not_equiv_fin3_surj_fin4_inj ringB2_three_classes ringB2_three_classes_surjective g hg).false e

theorem refute_claim_12 : ¬ claim_12 := by
  intro h12
  obtain ⟨⟨e⟩, _⟩ := h12 RingB2
  let g : Fin 4 → TTFTripleType (ModuleCat.{0} RingB2ᵐᵒᵖ) := fun k =>
    ⟨(idealToX (ringB2_ideal k).1, annihilatedByIdeal RingB2 (ringB2_ideal k).1, idealToZ (ringB2_ideal k).1),
      isTTFTriple_of_idempotentIdeal (ringB2_ideal k)⟩
  have hg : Function.Injective g := fun i j hij =>
    ringB2_ideal_injective (Subtype.ext (ideal_eq_of_annihilatedByIdeal_eq
      (congrArg (fun t => t.1.2.1) hij)))
  exact (not_equiv_fin3_surj_fin4_inj ringB2_three_classes ringB2_three_classes_surjective g hg).false e


/- ===================== PROOFS: BATCH 5 (claims 13, 14, 15: Thm 5.3, Cor 5.4, Cor 5.5) ===================== -/

/- -------- Step 1: Compact projective generator Q = j_!(P) as direct summand of A^m -------- -/

lemma exists_fg_proj_summand_of_isRecollementByMod {A : Type} [Ring A]
    {B C : Type 1} [Category.{0} B] [Category.{0} C] [Abelian B] [Abelian C]
    (R : Recollement B (ModuleCat.{0} Aᵐᵒᵖ) C) (h : IsRecollementByMod R) :
    ∃ (Q : ModuleCat.{0} Aᵐᵒᵖ) (m : ℕ) (_ : 0 < m)
      (ιQ : Q ⟶ ModuleCat.of Aᵐᵒᵖ (Fin m → Aᵐᵒᵖ))
      (πQ : ModuleCat.of Aᵐᵒᵖ (Fin m → Aᵐᵒᵖ) ⟶ Q),
      ιQ ≫ πQ = 𝟙 Q ∧ ∀ M : ModuleCat.{0} Aᵐᵒᵖ, R.jStar.kernel M ↔ ∀ f : Q ⟶ M, f = 0 := by
  rcases h with ⟨B_ring, A'_ring, C_ring, _, _, _, R', ⟨Φ0, Θ0, ⟨iso0⟩⟩⟩
  let P0 : ModuleCat.{0} C_ringᵐᵒᵖ := ModuleCat.of C_ringᵐᵒᵖ C_ringᵐᵒᵖ
  let P : C := Θ0.inverse.obj P0
  let Q : ModuleCat.{0} Aᵐᵒᵖ := R.jShriek.obj P
  have hP0_proj : ∀ {X Y : ModuleCat.{0} C_ringᵐᵒᵖ} (e : X ⟶ Y) [Epi e] (g : P0 ⟶ Y),
      ∃ f : P0 ⟶ X, f ≫ e = g := by
    intro X Y e he g
    have hsurj : Function.Surjective e.hom := (ModuleCat.epi_iff_surjective e).mp he
    obtain ⟨x, hx⟩ := hsurj (g.hom (1 : C_ringᵐᵒᵖ))
    refine ⟨ModuleCat.ofHom
      { toFun := fun r => r • x
        map_add' := fun r1 r2 => add_smul r1 r2 x
        map_smul' := fun r s => by change (r * s) • x = r • (s • x); exact mul_smul r s x }, ?_⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext; intro r
    change e.hom (r • x) = g.hom r
    rw [e.hom.map_smul, hx, ← g.hom.map_smul]
    congr 1; exact mul_one r
  have hQ_proj : ∀ {X Y : ModuleCat.{0} Aᵐᵒᵖ} (e : X ⟶ Y) [Epi e] (g : Q ⟶ Y),
      ∃ f : Q ⟶ X, f ≫ e = g := by
    intro X Y e he g
    have h4 := prove_claim_4 B (ModuleCat.{0} Aᵐᵒᵖ) C R
    haveI : PreservesFiniteColimits R.jStar := h4.1.2.2.2
    haveI : Epi (R.jStar.map e) := inferInstance
    haveI : Epi (Θ0.functor.map (R.jStar.map e)) := inferInstance
    let g1 : P ⟶ R.jStar.obj Y := R.adjJLeft.homEquiv P Y g
    let g2 : P0 ⟶ Θ0.functor.obj (R.jStar.obj Y) :=
      (Θ0.counitIso.app P0).inv ≫ Θ0.functor.map g1
    obtain ⟨f2, hf2⟩ := hP0_proj (Θ0.functor.map (R.jStar.map e)) g2
    let f1 : P ⟶ R.jStar.obj X := Θ0.functor.preimage ((Θ0.counitIso.app P0).hom ≫ f2)
    refine ⟨(R.adjJLeft.homEquiv P X).symm f1, ?_⟩
    apply (R.adjJLeft.homEquiv P Y).injective
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
    apply Θ0.functor.map_injective
    rw [Θ0.functor.map_comp, Θ0.functor.map_preimage, Category.assoc, hf2]
    simp [g2, g1]
  have hkerQ : ∀ M : ModuleCat.{0} Aᵐᵒᵖ, R.jStar.kernel M ↔ ∀ f : Q ⟶ M, f = 0 := by
    intro M
    constructor
    · intro hM f
      apply (R.adjJLeft.homEquiv P M).injective
      have h0 : R.adjJLeft.homEquiv P M 0 = 0 := by
        have : PreservesFiniteLimits R.jStar := (prove_claim_4 B _ C R).1.2.2.1
        rw [Adjunction.homEquiv_unit]; simp
      rw [h0]
      exact hM.eq_zero_of_tgt _
    · intro hf
      change IsZero (R.jStar.obj M)
      have h0Θ : IsZero (Θ0.functor.obj (R.jStar.obj M)) := by
        rw [IsZero.iff_id_eq_zero]
        ext y
        let g2 : P0 ⟶ Θ0.functor.obj (R.jStar.obj M) := ModuleCat.ofHom
          { toFun := fun r => r • y
            map_add' := fun r1 r2 => add_smul r1 r2 y
            map_smul' := fun r s => by change (r * s) • y = r • (s • y); exact mul_smul r s y }
        let g1 : P ⟶ R.jStar.obj M := Θ0.functor.preimage ((Θ0.counitIso.app P0).hom ≫ g2)
        let f : Q ⟶ M := (R.adjJLeft.homEquiv P M).symm g1
        have hf0 : f = 0 := hf f
        have hg1_0 : g1 = 0 := by
          have h1 := congrArg (R.adjJLeft.homEquiv P M) hf0
          rw [Equiv.apply_symm_apply] at h1
          have : PreservesFiniteLimits R.jStar := (prove_claim_4 B _ C R).1.2.2.1
          rw [Adjunction.homEquiv_unit] at h1
          simpa using h1
        have hg2_0 : g2 = 0 := by
          have h1 : (Θ0.counitIso.app P0).hom ≫ g2 = 0 := by
            rw [← Θ0.functor.map_preimage ((Θ0.counitIso.app P0).hom ≫ g2)]
            change Θ0.functor.map g1 = 0
            rw [hg1_0, Θ0.functor.map_zero]
          rw [← cancel_epi (Θ0.counitIso.app P0).hom, comp_zero]; exact h1
        have hy0 := congrArg (fun k : P0 ⟶ _ => k.hom (1 : C_ringᵐᵒᵖ)) hg2_0
        simpa [g2] using hy0
      exact IsZero.of_iso (Functor.map_isZero Θ0.inverse h0Θ) (Θ0.unitIso.app (R.jStar.obj M))
  -- Build canonical surjection p_all : (Q ->₀ A^op) -> Q and its splitting s
  let Rmod : ModuleCat.{0} Aᵐᵒᵖ := ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ
  let M_all : ModuleCat.{0} Aᵐᵒᵖ := ModuleCat.of Aᵐᵒᵖ (Q →₀ Aᵐᵒᵖ)
  let p_all : M_all ⟶ Q := ModuleCat.ofHom
    (Finsupp.lsum ℕ (fun q : Q =>
      { toFun := fun r : Aᵐᵒᵖ => r • q
        map_add' := fun r1 r2 => add_smul r1 r2 q
        map_smul' := fun r s => by change (r * s) • q = r • (s • q); exact mul_smul r s q }))
  have hp_epi : Epi p_all := by
    rw [ModuleCat.epi_iff_surjective]
    intro q
    refine ⟨Finsupp.single q (1 : Aᵐᵒᵖ), ?_⟩
    change (Finsupp.lsum ℕ _) (Finsupp.single q 1) = q
    simp
  obtain ⟨s, hs⟩ := hQ_proj p_all (𝟙 Q)
  -- Show M_all is the coproduct of {Rmod}_{q : Q}
  let Fdiag : Discrete Q ⥤ ModuleCat.{0} Aᵐᵒᵖ := Discrete.functor (fun _ : Q => Rmod)
  let cocA : Cocone Fdiag :=
    { pt := M_all
      ι := Discrete.natTrans (fun q => ModuleCat.ofHom (Finsupp.lsingle q.as)) }
  have hcA : IsColimit cocA :=
    { desc := fun c => ModuleCat.ofHom
        (Finsupp.lsum ℕ (fun q : Q => (c.ι.app ⟨q⟩).hom))
      fac := fun c q => by
        cases q with | mk q =>
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro r
        change (Finsupp.lsum ℕ _) (Finsupp.single q r) = (c.ι.app ⟨q⟩).hom r
        simp
      uniq := fun c m hm => by
        apply ModuleCat.hom_ext
        apply Finsupp.lhom_ext'; intro q; apply LinearMap.ext; intro r
        have hq := congrArg (fun k : Rmod ⟶ c.pt => k.hom r) (hm ⟨q⟩)
        change m.hom (Finsupp.single q r) = (c.ι.app ⟨q⟩).hom r at hq
        change m.hom (Finsupp.single q r) = (Finsupp.lsum ℕ _) (Finsupp.single q r)
        rw [hq]; simp }
  -- Apply G := R.jStar ⋙ Θ0.functor (preserves all colimits!)
  let G : ModuleCat.{0} Aᵐᵒᵖ ⥤ ModuleCat.{0} C_ringᵐᵒᵖ := R.jStar ⋙ Θ0.functor
  haveI : PreservesColimits R.jStar := R.adjJRight.leftAdjoint_preservesColimits
  haveI : PreservesColimits G := inferInstance
  have hcG : IsColimit (G.mapCocone cocA) := isColimitOfPreserves G hcA
  -- Build explicit coproduct cocone in Mod-C_ring using DFinsupp (Q ->₀ Y)
  let Y : ModuleCat.{0} C_ringᵐᵒᵖ := G.obj Rmod
  let M_C : ModuleCat.{0} C_ringᵐᵒᵖ := ModuleCat.of C_ringᵐᵒᵖ (Q →₀ Y)
  let cocC : Cocone (Fdiag ⋙ G) :=
    { pt := M_C
      ι := Discrete.natTrans (fun q => ModuleCat.ofHom (Finsupp.lsingle q.as)) }
  have hcC : IsColimit cocC :=
    { desc := fun c => ModuleCat.ofHom
        (Finsupp.lsum ℕ (fun q : Q => (c.ι.app ⟨q⟩).hom))
      fac := fun c q => by
        cases q with | mk q =>
        ext y
        change (Finsupp.lsum ℕ _) (Finsupp.single q y) = (c.ι.app ⟨q⟩).hom y
        simp
      uniq := fun c m hm => by
        apply ModuleCat.hom_ext
        apply Finsupp.lhom_ext'; intro q; apply LinearMap.ext; intro y
        have hq := congrArg (fun k : Y ⟶ c.pt => k.hom y) (hm ⟨q⟩)
        change m.hom (Finsupp.single q y) = (c.ι.app ⟨q⟩).hom y at hq
        change m.hom (Finsupp.single q y) = (Finsupp.lsum ℕ _) (Finsupp.single q y)
        rw [hq]; simp }
  let eCoprod : G.obj M_all ≅ M_C := IsColimit.coconePointUniqueUpToIso hcG hcC
  have heCoprod_ι : ∀ q : Q, G.map (cocA.ι.app ⟨q⟩) ≫ eCoprod.hom = cocC.ι.app ⟨q⟩ := fun q =>
    IsColimit.comp_coconePointUniqueUpToIso_hom hcG hcC ⟨q⟩
  -- Transport s : Q -> M_all to s' : P0 -> M_C and take finite support F := (s' 1).support
  let s1 : P ⟶ R.jStar.obj M_all := R.adjJLeft.homEquiv P M_all s
  let s' : P0 ⟶ M_C := (Θ0.counitIso.app P0).inv ≫ Θ0.functor.map s1 ≫ eCoprod.hom
  let F : Finset Q := (s'.hom (1 : C_ringᵐᵒᵖ)).support
  -- For any q0 not in F, coordinate projection eval_{q0} : M_all -> Rmod annihilates s!
  have hs_supp : ∀ (q : Q) (q0 : Q), q0 ∉ F → (s.hom q) q0 = 0 := by
    intro q q0 hq0
    let evalA : M_all ⟶ Rmod := ModuleCat.ofHom (Finsupp.lapply q0)
    let evalC : M_C ⟶ Y := ModuleCat.ofHom (Finsupp.lapply q0)
    have hcomm : G.map evalA = eCoprod.hom ≫ evalC := by
      apply hcG.hom_ext
      intro ⟨q1⟩
      change G.map (cocA.ι.app ⟨q1⟩) ≫ G.map evalA = G.map (cocA.ι.app ⟨q1⟩) ≫ eCoprod.hom ≫ evalC
      rw [← Category.assoc, heCoprod_ι q1, ← G.map_comp]
      by_cases hqq : q1 = q0
      · subst hqq
        have hA1 : cocA.ι.app ⟨q1⟩ ≫ evalA = 𝟙 Rmod := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro r
          change (Finsupp.single q1 r) q1 = r; exact Finsupp.single_eq_same
        have hC1 : cocC.ι.app ⟨q1⟩ ≫ evalC = 𝟙 Y := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro y
          change (Finsupp.single q1 y) q1 = y; exact Finsupp.single_eq_same
        rw [hA1, hC1, G.map_id Rmod]
      · have hA0 : cocA.ι.app ⟨q1⟩ ≫ evalA = 0 := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro r
          change (Finsupp.single q1 r) q0 = 0; exact Finsupp.single_eq_of_ne (Ne.symm hqq)
        have hC0 : cocC.ι.app ⟨q1⟩ ≫ evalC = 0 := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro y
          change (Finsupp.single q1 y) q0 = 0; exact Finsupp.single_eq_of_ne (Ne.symm hqq)
        have : PreservesFiniteLimits R.jStar := (prove_claim_4 B _ C R).1.2.2.1
        have : PreservesFiniteLimits G := inferInstance
        rw [hA0, hC0, G.map_zero]
    have hs'_eval : s' ≫ evalC = 0 := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro r
      change (s'.hom r) q0 = 0
      have hr : s'.hom r = r • s'.hom (1 : C_ringᵐᵒᵖ) := by
        rw [← s'.hom.map_smul]; simp
      rw [hr, Finsupp.coe_smul, Pi.smul_apply]
      have h0 : (s'.hom (1 : C_ringᵐᵒᵖ)) q0 = 0 := Finsupp.notMem_support_iff.mp hq0
      rw [h0, smul_zero]
    have hs_eval : s ≫ evalA = 0 := by
      apply (R.adjJLeft.homEquiv P Rmod).injective
      have : PreservesFiniteLimits R.jStar := (prove_claim_4 B _ C R).1.2.2.1
      have h0 : R.adjJLeft.homEquiv P Rmod 0 = 0 := by rw [Adjunction.homEquiv_unit]; simp
      rw [h0, Adjunction.homEquiv_naturality_right]
      apply Θ0.functor.map_injective
      rw [Θ0.functor.map_comp, Θ0.functor.map_zero]
      change Θ0.functor.map s1 ≫ G.map evalA = 0
      rw [hcomm, ← Category.assoc]
      rw [← cancel_epi (Θ0.counitIso.app P0).inv, comp_zero, ← Category.assoc]
      exact hs'_eval
    exact congrArg (fun k : Q ⟶ Rmod => k.hom q) hs_eval
  -- Now factor s : Q -> M_all through Fin (F.card + 1) -> A^op!
  let m : ℕ := F.card + 1
  have hm : 0 < m := Nat.succ_pos F.card
  let eF : Fin F.card ≃ F := F.equivFin.symm
  let ιQ : Q ⟶ ModuleCat.of Aᵐᵒᵖ (Fin m → Aᵐᵒᵖ) := ModuleCat.ofHom
    { toFun := fun q i => if h : i.1 < F.card then (s.hom q) (eF ⟨i.1, h⟩).1 else 0
      map_add' := fun q1 q2 => by
        ext i; by_cases h : i.1 < F.card
        · change (if h' : i.1 < F.card then (s.hom (q1 + q2)) (eF ⟨i.1, h'⟩).1 else 0) =
            (if h' : i.1 < F.card then (s.hom q1) (eF ⟨i.1, h'⟩).1 else 0) +
            (if h' : i.1 < F.card then (s.hom q2) (eF ⟨i.1, h'⟩).1 else 0)
          rw [dif_pos h, dif_pos h, dif_pos h, s.hom.map_add]; rfl
        · change (if h' : i.1 < F.card then (s.hom (q1 + q2)) (eF ⟨i.1, h'⟩).1 else 0) =
            (if h' : i.1 < F.card then (s.hom q1) (eF ⟨i.1, h'⟩).1 else 0) +
            (if h' : i.1 < F.card then (s.hom q2) (eF ⟨i.1, h'⟩).1 else 0)
          simp [dif_neg h]
      map_smul' := fun r q => by
        ext i; by_cases h : i.1 < F.card
        · change (if h' : i.1 < F.card then (s.hom (r • q)) (eF ⟨i.1, h'⟩).1 else 0) =
            r • (if h' : i.1 < F.card then (s.hom q) (eF ⟨i.1, h'⟩).1 else 0)
          rw [dif_pos h, dif_pos h, s.hom.map_smul]; rfl
        · change (if h' : i.1 < F.card then (s.hom (r • q)) (eF ⟨i.1, h'⟩).1 else 0) =
            r • (if h' : i.1 < F.card then (s.hom q) (eF ⟨i.1, h'⟩).1 else 0)
          simp [dif_neg h] }
  let πQ : ModuleCat.of Aᵐᵒᵖ (Fin m → Aᵐᵒᵖ) ⟶ Q := ModuleCat.ofHom
    { toFun := fun v => ∑ i : Fin F.card, (v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) • (eF i).1
      map_add' := fun v1 v2 => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]; rfl }
  refine ⟨Q, m, hm, ιQ, πQ, ?_, hkerQ⟩
  ext q
  have h1 : πQ.hom (ιQ.hom q) = ∑ i : Fin F.card, ((s.hom q) (eF i).1) • (eF i).1 := by
    change (∑ i : Fin F.card, (if h : i.1 < F.card then (s.hom q) (eF ⟨i.1, h⟩).1 else 0) • (eF i).1) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dif_pos i.2]
  have h2 : (∑ i : Fin F.card, ((s.hom q) (eF i).1) • (eF i).1) = ∑ x ∈ F, ((s.hom q) x) • x := by
    rw [← Finset.sum_coe_sort F (fun x => ((s.hom q) x) • x)]
    exact Equiv.sum_comp eF (fun x : F => ((s.hom q) x.1) • x.1)
  have h3 : (∑ x ∈ F, ((s.hom q) x) • x) = p_all.hom (s.hom q) := by
    change (∑ x ∈ F, ((s.hom q) x) • x) = (s.hom q).sum (fun x r => r • x)
    rw [Finsupp.sum]
    symm
    refine Finset.sum_subset (fun x hx => ?_) (fun x _ hx => ?_)
    · by_contra hnot
      exact Finsupp.mem_support_iff.mp hx (hs_supp q x hnot)
    · rw [Finsupp.notMem_support_iff.mp hx, zero_smul]
  have h4 : p_all.hom (s.hom q) = q := congrArg (fun k : Q ⟶ Q => k.hom q) hs
  exact h1.trans (h2.trans (h3.trans h4))

/- -------- Step 2: Explicit Morita equivalence Mod-A ≌ Mod-(Matrix (Fin m) (Fin m) A) for m > 0 -------- -/

abbrev MatRing (A : Type) (m : ℕ) := Matrix (Fin m) (Fin m) A

structure MatRowMod (A : Type) [Ring A] (m : ℕ) (M : ModuleCat.{0} Aᵐᵒᵖ) where
  val : Fin m → M

lemma MatRowMod.ext {A : Type} [Ring A] {m : ℕ} {M : ModuleCat.{0} Aᵐᵒᵖ}
    {x y : MatRowMod A m M} (h : ∀ i, x.val i = y.val i) : x = y := by
  cases x; cases y; congr; funext i; exact h i

instance matRowModAddCommGroup (A : Type) [Ring A] (m : ℕ) (M : ModuleCat.{0} Aᵐᵒᵖ) :
    AddCommGroup (MatRowMod A m M) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  add_assoc a b c := MatRowMod.ext (fun i => add_assoc (a.val i) (b.val i) (c.val i))
  zero_add a := MatRowMod.ext (fun i => zero_add (a.val i))
  add_zero a := MatRowMod.ext (fun i => add_zero (a.val i))
  add_comm a b := MatRowMod.ext (fun i => add_comm (a.val i) (b.val i))
  neg_add_cancel a := MatRowMod.ext (fun i => neg_add_cancel (a.val i))
  sub_eq_add_neg a b := MatRowMod.ext (fun i => sub_eq_add_neg (a.val i) (b.val i))
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := MatRowMod.ext (fun i => zero_nsmul (x.val i))
  nsmul_succ n x := MatRowMod.ext (fun i => succ_nsmul (x.val i) n)
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' x := MatRowMod.ext (fun i => zero_zsmul (x.val i))
  zsmul_succ' n x := MatRowMod.ext (fun i => by
    change ((n.succ : ℤ) • x.val i) = ((n : ℤ) • x.val i) + x.val i
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := MatRowMod.ext (fun i => by
    change (Int.negSucc n • x.val i) = -((n.succ : ℤ) • x.val i)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ])

instance matRowModModule (A : Type) [Ring A] (m : ℕ) (M : ModuleCat.{0} Aᵐᵒᵖ) :
    Module (MatRing A m)ᵐᵒᵖ (MatRowMod A m M) where
  smul B v := ⟨fun j => ∑ i : Fin m, MulOpposite.op (B.unop i j) • v.val i⟩
  one_smul v := MatRowMod.ext (fun j => by
    change (∑ i : Fin m, MulOpposite.op ((1 : Matrix (Fin m) (Fin m) A) i j) • v.val i) = v.val j
    rw [Finset.sum_eq_single j]
    · simp [Matrix.one_apply]
    · intro i _ hi; simp [Matrix.one_apply, hi]
    · intro h; exact absurd (Finset.mem_univ j) h)
  mul_smul B1 B2 v := MatRowMod.ext (fun k => by
    change (∑ i : Fin m, MulOpposite.op ((B2.unop * B1.unop) i k) • v.val i) =
      ∑ j : Fin m, MulOpposite.op (B1.unop j k) • (∑ i : Fin m, MulOpposite.op (B2.unop i j) • v.val i)
    simp only [Matrix.mul_apply, Finset.smul_sum, ← mul_smul, ← MulOpposite.op_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsum : ∀ (s : Finset (Fin m)) (f : Fin m → A),
        MulOpposite.op (∑ j ∈ s, f j) • v.val i = ∑ j ∈ s, MulOpposite.op (f j) • v.val i := by
      intro s f
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, MulOpposite.op_add, add_smul, ih]
    exact hsum Finset.univ (fun j => B2.unop i j * B1.unop j k))
  smul_zero B := MatRowMod.ext (fun j => by
    change (∑ i : Fin m, MulOpposite.op (B.unop i j) • (0 : M)) = 0
    exact Finset.sum_eq_zero fun i _ => smul_zero _)
  smul_add B v1 v2 := MatRowMod.ext (fun j => by
    change (∑ i : Fin m, MulOpposite.op (B.unop i j) • (v1.val i + v2.val i)) =
      (∑ i : Fin m, MulOpposite.op (B.unop i j) • v1.val i) +
      (∑ i : Fin m, MulOpposite.op (B.unop i j) • v2.val i)
    simp [smul_add, Finset.sum_add_distrib])
  add_smul B1 B2 v := MatRowMod.ext (fun j => by
    change (∑ i : Fin m, MulOpposite.op (B1.unop i j + B2.unop i j) • v.val i) =
      (∑ i : Fin m, MulOpposite.op (B1.unop i j) • v.val i) +
      (∑ i : Fin m, MulOpposite.op (B2.unop i j) • v.val i)
    simp [MulOpposite.op_add, add_smul, Finset.sum_add_distrib])
  zero_smul v := MatRowMod.ext (fun j => by
    change (∑ i : Fin m, MulOpposite.op (0 : A) • v.val i) = 0
    exact Finset.sum_eq_zero fun i _ => by rw [MulOpposite.op_zero, zero_smul])

def matRowFunctor (A : Type) [Ring A] (m : ℕ) :
    ModuleCat.{0} Aᵐᵒᵖ ⥤ ModuleCat.{0} (MatRing A m)ᵐᵒᵖ where
  obj M := ModuleCat.of (MatRing A m)ᵐᵒᵖ (MatRowMod A m M)
  map f := ModuleCat.ofHom
    { toFun := fun v => ⟨fun i => f.hom (v.val i)⟩
      map_add' := fun v1 v2 => MatRowMod.ext (fun i => f.hom.map_add (v1.val i) (v2.val i))
      map_smul' := fun B v => MatRowMod.ext (fun j => by
        change f.hom (∑ i : Fin m, MulOpposite.op (B.unop i j) • v.val i) =
          ∑ i : Fin m, MulOpposite.op (B.unop i j) • f.hom (v.val i)
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => f.hom.map_smul _ _) }
  map_id M := by ext v; apply MatRowMod.ext; intro i; rfl
  map_comp f g := by ext v; apply MatRowMod.ext; intro i; rfl

lemma matrix_single_mul_single {A : Type} [Ring A] {m : ℕ} (i j k l : Fin m) (a b : A) :
    Matrix.single i j a * Matrix.single k l b =
      if j = k then Matrix.single i l (a * b) else 0 := by
  ext p q
  rw [Matrix.mul_apply]
  split_ifs with hjk
  · subst hjk
    rw [Finset.sum_eq_single j]
    · by_cases hp : i = p <;> by_cases hq : l = q <;> simp [Matrix.single_apply, hp, hq]
    · intro r _ hr; simp [Matrix.single_apply, Ne.symm hr]
    · intro h; exact absurd (Finset.mem_univ j) h
  · rw [Matrix.zero_apply, Finset.sum_eq_zero]
    intro r _
    by_cases hrj : j = r
    · subst hrj; simp [Matrix.single_apply, Ne.symm hjk]
    · simp [Matrix.single_apply, hrj]

lemma matrix_sum_single_diag {A : Type} [Ring A] (m : ℕ) :
    (∑ i : Fin m, Matrix.single i i (1 : A)) = (1 : Matrix (Fin m) (Fin m) A) := by
  ext p q
  rw [Matrix.sum_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single p]
  · by_cases h : p = q <;> simp [Matrix.single_apply, h]
  · intro r _ hr; simp [Matrix.single_apply, hr]
  · intro h; exact absurd (Finset.mem_univ p) h

structure MatColMod (A : Type) [Ring A] {m : ℕ} (j0 : Fin m) (N : ModuleCat.{0} (MatRing A m)ᵐᵒᵖ) where
  val : N
  prop : MulOpposite.op (Matrix.single j0 j0 (1 : A)) • val = val

lemma MatColMod.ext {A : Type} [Ring A] {m : ℕ} {j0 : Fin m} {N : ModuleCat.{0} (MatRing A m)ᵐᵒᵖ}
    {x y : MatColMod A j0 N} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp at h; subst h; rfl

instance matColModAddCommGroup (A : Type) [Ring A] {m : ℕ} (j0 : Fin m)
    (N : ModuleCat.{0} (MatRing A m)ᵐᵒᵖ) : AddCommGroup (MatColMod A j0 N) where
  zero := ⟨0, by simp⟩
  add x y := ⟨x.val + y.val, by simp [smul_add, x.prop, y.prop]⟩
  neg x := ⟨-x.val, by simp [x.prop]⟩
  sub x y := ⟨x.val - y.val, by simp [smul_sub, x.prop, y.prop]⟩
  add_assoc a b c := MatColMod.ext (add_assoc a.val b.val c.val)
  zero_add a := MatColMod.ext (zero_add a.val)
  add_zero a := MatColMod.ext (add_zero a.val)
  add_comm a b := MatColMod.ext (add_comm a.val b.val)
  neg_add_cancel a := MatColMod.ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := MatColMod.ext (sub_eq_add_neg a.val b.val)
  nsmul n x := ⟨n • x.val, by rw [smul_comm, x.prop]⟩
  nsmul_zero x := MatColMod.ext (zero_nsmul x.val)
  nsmul_succ n x := MatColMod.ext (succ_nsmul x.val n)
  zsmul n x := ⟨n • x.val, by rw [smul_comm, x.prop]⟩
  zsmul_zero' x := MatColMod.ext (zero_zsmul x.val)
  zsmul_succ' n x := MatColMod.ext (by
    change ((n.succ : ℤ) • x.val) = ((n : ℤ) • x.val) + x.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := MatColMod.ext (by
    change (Int.negSucc n • x.val) = -((n.succ : ℤ) • x.val)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ])

instance matColModModule (A : Type) [Ring A] {m : ℕ} (j0 : Fin m)
    (N : ModuleCat.{0} (MatRing A m)ᵐᵒᵖ) : Module Aᵐᵒᵖ (MatColMod A j0 N) where
  smul a x := ⟨MulOpposite.op (Matrix.single j0 j0 a.unop) • x.val, by
    rw [← mul_smul, ← MulOpposite.op_mul, matrix_single_mul_single, if_pos rfl, mul_one]⟩
  one_smul x := MatColMod.ext x.prop
  mul_smul a b x := MatColMod.ext (by
    change MulOpposite.op (Matrix.single j0 j0 (b.unop * a.unop)) • x.val =
      MulOpposite.op (Matrix.single j0 j0 a.unop) • (MulOpposite.op (Matrix.single j0 j0 b.unop) • x.val)
    rw [← mul_smul, ← MulOpposite.op_mul, matrix_single_mul_single, if_pos rfl])
  smul_zero a := MatColMod.ext (smul_zero _)
  smul_add a x y := MatColMod.ext (smul_add _ _ _)
  add_smul a b x := MatColMod.ext (by
    change MulOpposite.op (Matrix.single j0 j0 (a.unop + b.unop)) • x.val =
      MulOpposite.op (Matrix.single j0 j0 a.unop) • x.val + MulOpposite.op (Matrix.single j0 j0 b.unop) • x.val
    have hadd : Matrix.single j0 j0 (a.unop + b.unop) =
        Matrix.single j0 j0 a.unop + Matrix.single j0 j0 b.unop := by
      ext p q; simp only [Matrix.add_apply, Matrix.single_apply]; split_ifs <;> simp
    rw [hadd, MulOpposite.op_add, add_smul])
  zero_smul x := MatColMod.ext (by
    change MulOpposite.op (Matrix.single j0 j0 (0 : A)) • x.val = 0
    have h0 : Matrix.single j0 j0 (0 : A) = 0 := by ext p q; simp [Matrix.single_apply]
    rw [h0, MulOpposite.op_zero, zero_smul])

lemma matColMod_val_sum {A : Type} [Ring A] {m : ℕ} {j0 : Fin m} {N : ModuleCat.{0} (MatRing A m)ᵐᵒᵖ}
    {ι : Type*} (s : Finset ι) (f : ι → MatColMod A j0 N) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg ((f a).val + ·) ih

def matColFunctor (A : Type) [Ring A] {m : ℕ} (j0 : Fin m) :
    ModuleCat.{0} (MatRing A m)ᵐᵒᵖ ⥤ ModuleCat.{0} Aᵐᵒᵖ where
  obj N := ModuleCat.of Aᵐᵒᵖ (MatColMod A j0 N)
  map f := ModuleCat.ofHom
    { toFun := fun x => ⟨f.hom x.val, by rw [← f.hom.map_smul, x.prop]⟩
      map_add' := fun x y => MatColMod.ext (f.hom.map_add x.val y.val)
      map_smul' := fun a x => MatColMod.ext (f.hom.map_smul (MulOpposite.op (Matrix.single j0 j0 a.unop)) x.val) }
  map_id N := by ext x; rfl
  map_comp f g := by ext x; rfl

def matMoritaEquiv (A : Type) [Ring A] (m : ℕ) (hm : 0 < m) :
    ModuleCat.{0} Aᵐᵒᵖ ≌ ModuleCat.{0} (MatRing A m)ᵐᵒᵖ := by
  let j0 : Fin m := ⟨0, hm⟩
  refine CategoryTheory.Equivalence.mk (matRowFunctor A m) (matColFunctor A j0) ?_ ?_
  · refine NatIso.ofComponents (fun M => LinearEquiv.toModuleIso
      { toFun := fun x =>
          ⟨⟨fun j => if j = j0 then x else 0⟩, MatRowMod.ext (fun j => by
            change (∑ i : Fin m, MulOpposite.op ((Matrix.single j0 j0 (1 : A)) i j) •
              (if i = j0 then x else 0)) = if j = j0 then x else 0
            rw [Finset.sum_eq_single j0]
            · by_cases hj : j0 = j
              · subst hj; simp [Matrix.single_apply]
              · simp [Matrix.single_apply, hj, Ne.symm hj]
            · intro i _ hi; simp [Matrix.single_apply, Ne.symm hi]
            · intro h; exact absurd (Finset.mem_univ j0) h)⟩
        invFun := fun y => y.val.val j0
        left_inv := fun x => by simp
        right_inv := fun y => by
          apply MatColMod.ext; apply MatRowMod.ext; intro j
          have hy := congrArg (fun z : MatRowMod A m M => z.val j) y.prop
          change (∑ i : Fin m, MulOpposite.op ((Matrix.single j0 j0 (1 : A)) i j) • y.val.val i) = y.val.val j at hy
          rw [Finset.sum_eq_single j0] at hy
          · by_cases hj : j = j0
            · subst hj; simpa [Matrix.single_apply] using hy
            · simp [Matrix.single_apply, Ne.symm hj] at hy
              change (if j = j0 then y.val.val j0 else 0) = y.val.val j
              rw [if_neg hj]; exact hy
          · intro i _ hi; simp [Matrix.single_apply, Ne.symm hi]
          · intro h; exact absurd (Finset.mem_univ j0) h
        map_add' := fun x1 x2 => by
          apply MatColMod.ext; apply MatRowMod.ext; intro j
          change (if j = j0 then x1 + x2 else 0) = (if j = j0 then x1 else 0) + (if j = j0 then x2 else 0)
          split_ifs <;> simp
        map_smul' := fun a x => by
          apply MatColMod.ext; apply MatRowMod.ext; intro j
          change (if j = j0 then a • x else 0) =
            ∑ i : Fin m, MulOpposite.op ((Matrix.single j0 j0 a.unop) i j) • (if i = j0 then x else 0)
          rw [Finset.sum_eq_single j0]
          · by_cases hj : j = j0
            · subst hj; simp [Matrix.single_apply]
            · simp [Matrix.single_apply, hj, Ne.symm hj]
          · intro i _ hi; simp [Matrix.single_apply, Ne.symm hi]
          · intro h; exact absurd (Finset.mem_univ j0) h })
      (fun {M1 M2} f => by
        ext x; apply MatColMod.ext; apply MatRowMod.ext; intro j
        change (if j = j0 then f.hom x else 0) = f.hom (if j = j0 then x else 0)
        split_ifs <;> simp)
  · refine NatIso.ofComponents (fun N => LinearEquiv.toModuleIso
      { toFun := fun v => ∑ i : Fin m, MulOpposite.op (Matrix.single j0 i (1 : A)) • (v.val i).val
        invFun := fun n => ⟨fun i =>
          ⟨MulOpposite.op (Matrix.single i j0 (1 : A)) • n, by
            rw [← mul_smul, ← MulOpposite.op_mul, matrix_single_mul_single, if_pos rfl, mul_one]⟩⟩
        left_inv := fun v => MatRowMod.ext (fun k => MatColMod.ext (by
          change MulOpposite.op (Matrix.single k j0 (1 : A)) •
            (∑ i : Fin m, MulOpposite.op (Matrix.single j0 i (1 : A)) • (v.val i).val) = (v.val k).val
          rw [Finset.smul_sum]
          rw [Finset.sum_eq_single k]
          · rw [← mul_smul, ← MulOpposite.op_mul, matrix_single_mul_single, if_pos rfl, mul_one]
            exact (v.val k).prop
          · intro i _ hik
            rw [← mul_smul, ← MulOpposite.op_mul, matrix_single_mul_single, if_neg hik]; simp
          · intro h; exact absurd (Finset.mem_univ k) h))
        right_inv := fun n => by
          change (∑ i : Fin m, MulOpposite.op (Matrix.single j0 i (1 : A)) •
            (MulOpposite.op (Matrix.single i j0 (1 : A)) • n)) = n
          have hsum : ∀ (s : Finset (Fin m)) (f : Fin m → MatRing A m),
              (∑ i ∈ s, MulOpposite.op (f i) • n) = MulOpposite.op (∑ i ∈ s, f i) • n := by
            intro s f
            induction s using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, MulOpposite.op_add, add_smul, ih]
          have hstep : ∀ i : Fin m,
              MulOpposite.op (Matrix.single j0 i (1 : A)) • (MulOpposite.op (Matrix.single i j0 (1 : A)) • n) =
              MulOpposite.op (Matrix.single i i (1 : A)) • n := fun i => by
            rw [← mul_smul, ← MulOpposite.op_mul, matrix_single_mul_single, if_pos rfl, mul_one]
          simp_rw [hstep]
          rw [hsum, matrix_sum_single_diag]; simp
        map_add' := fun v1 v2 => by
          change (∑ i : Fin m, MulOpposite.op (Matrix.single j0 i (1 : A)) • ((v1.val i).val + (v2.val i).val)) = _
          simp [smul_add, Finset.sum_add_distrib]
        map_smul' := fun B v => by
          have hval : ∀ j : Fin m,
              ((∑ i : Fin m, MulOpposite.op (B.unop i j) • v.val i) : MatColMod A j0 N).val =
              ∑ i : Fin m, MulOpposite.op (Matrix.single j0 j0 (B.unop i j)) • (v.val i).val := fun j =>
            matColMod_val_sum Finset.univ (fun i => MulOpposite.op (B.unop i j) • v.val i)
          change (∑ j : Fin m, MulOpposite.op (Matrix.single j0 j (1 : A)) •
            ((∑ i : Fin m, MulOpposite.op (B.unop i j) • v.val i) : MatColMod A j0 N).val) =
            B • (∑ i : Fin m, MulOpposite.op (Matrix.single j0 i (1 : A)) • (v.val i).val)
          simp_rw [hval]
          have hterm : ∀ j i : Fin m,
              MulOpposite.op (Matrix.single j0 j (1 : A)) •
                (MulOpposite.op (Matrix.single j0 j0 (B.unop i j)) • (v.val i).val) =
              MulOpposite.op (Matrix.single j0 j (B.unop i j)) • (v.val i).val := fun j i => by
            rw [← mul_smul, ← MulOpposite.op_mul, matrix_single_mul_single, if_pos rfl, mul_one]
          simp_rw [Finset.smul_sum, hterm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← MulOpposite.op_unop B, ← mul_smul, ← MulOpposite.op_mul]
          have hsum : ∀ (s : Finset (Fin m)) (f : Fin m → MatRing A m),
              (∑ j ∈ s, MulOpposite.op (f j) • (v.val i).val) = MulOpposite.op (∑ j ∈ s, f j) • (v.val i).val := by
            intro s f
            induction s using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, MulOpposite.op_add, add_smul, ih]
          rw [hsum]
          congr 2
          ext p q
          rw [Matrix.sum_apply, Matrix.mul_apply, Finset.sum_eq_single q]
          · by_cases hp : j0 = p
            · subst hp
              rw [Finset.sum_eq_single i]
              · simp [Matrix.single_apply]
              · intro r _ hr; simp [Matrix.single_apply, hr.symm]
              · intro h; exact absurd (Finset.mem_univ i) h
            · simp [Matrix.single_apply, hp]
          · intro j _ hj; simp [Matrix.single_apply, hj]
          · intro h; exact absurd (Finset.mem_univ q) h })
      (fun {N1 N2} f => by
        ext v
        change (∑ i : Fin m, MulOpposite.op (Matrix.single j0 i (1 : A)) • f.hom (v.val i).val) =
          f.hom (∑ i : Fin m, MulOpposite.op (Matrix.single j0 i (1 : A)) • (v.val i).val)
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => (f.hom.map_smul _ _).symm)

/- -------- Theorem 5.3 (claim_13) -------- -/

theorem prove_claim_13 : claim_13 := by
  intro A _ B C _ _ _ _ R
  constructor
  · intro hMod
    obtain ⟨Q, m, hm, ιQ, πQ, hsplit, hkerQ⟩ := exists_fg_proj_summand_of_isRecollementByMod R hMod
    let S := MatRing A m
    let p_end : ModuleCat.of Aᵐᵒᵖ (Fin m → Aᵐᵒᵖ) ⟶ ModuleCat.of Aᵐᵒᵖ (Fin m → Aᵐᵒᵖ) := πQ ≫ ιQ
    have hp_idemp : p_end ≫ p_end = p_end := by
      dsimp [p_end]; rw [Category.assoc, ← Category.assoc ιQ πQ, hsplit, Category.id_comp]
    let e : S := fun i j => (p_end.hom (Pi.single j (1 : Aᵐᵒᵖ)) i).unop
    have hp_apply : ∀ (v : Fin m → Aᵐᵒᵖ) (i : Fin m),
        p_end.hom v i = ∑ j : Fin m, v j * MulOpposite.op (e i j) := by
      intro v i
      have hv : v = ∑ j : Fin m, v j • Pi.single j (1 : Aᵐᵒᵖ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [p_end.hom.map_smul, Pi.smul_apply]
      change v j * p_end.hom (Pi.single j 1) i = v j * MulOpposite.op (p_end.hom (Pi.single j 1) i).unop
      rw [MulOpposite.op_unop]
    have he : e * e = e := by
      ext i k
      rw [Matrix.mul_apply]
      have h1 : (p_end ≫ p_end).hom (Pi.single k (1 : Aᵐᵒᵖ)) i = p_end.hom (Pi.single k (1 : Aᵐᵒᵖ)) i :=
        congrArg (fun f => f.hom (Pi.single k 1) i) hp_idemp
      change p_end.hom (p_end.hom (Pi.single k 1)) i = p_end.hom (Pi.single k 1) i at h1
      rw [hp_apply] at h1
      have h2 := congrArg MulOpposite.unop h1
      have hunop_sum : ∀ (s : Finset (Fin m)) (f : Fin m → Aᵐᵒᵖ),
          (∑ j ∈ s, f j).unop = ∑ j ∈ s, (f j).unop := by
        intro s f
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, MulOpposite.unop_add, ih]
      rw [hunop_sum] at h2
      refine Eq.trans ?_ h2
      refine Finset.sum_congr rfl fun j _ => ?_
      change e i j * e j k = (p_end.hom (Pi.single k 1) j * MulOpposite.op (e i j)).unop
      rw [MulOpposite.unop_mul, MulOpposite.unop_op]
    let Φ : ModuleCat.{0} Aᵐᵒᵖ ≌ ModuleCat.{0} Sᵐᵒᵖ := matMoritaEquiv A m hm
    have hker_eq : ∀ M : ModuleCat.{0} Aᵐᵒᵖ,
        R.jStar.kernel M ↔ (cornerRestrictionFunctor S e he).kernel (Φ.functor.obj M) := by
      intro M
      rw [hkerQ M]
      change (∀ f : Q ⟶ M, f = 0) ↔ IsZero ((cornerRestrictionFunctor S e he).obj ((matRowFunctor A m).obj M))
      rw [IsZero.iff_id_eq_zero]
      constructor
      · intro h0
        ext v
        apply CornerMod.ext; apply MatRowMod.ext; intro k
        let g : ModuleCat.of Aᵐᵒᵖ (Fin m → Aᵐᵒᵖ) ⟶ M := ModuleCat.ofHom
          { toFun := fun u => ∑ i : Fin m, u i • v.val.val i
            map_add' := fun u1 u2 => by simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
            map_smul' := fun r u => by simp [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }
        have hfg : ιQ ≫ g = 0 := h0 (ιQ ≫ g)
        have hpg : p_end ≫ g = 0 := by dsimp [p_end]; rw [Category.assoc, hfg, comp_zero]
        have hk0 : g.hom (p_end.hom (Pi.single k (1 : Aᵐᵒᵖ))) = 0 :=
          congrArg (fun l => l.hom (Pi.single k 1)) hpg
        have hvk : g.hom (p_end.hom (Pi.single k (1 : Aᵐᵒᵖ))) = (MulOpposite.op e • v.val).val k := by
          change (∑ i : Fin m, p_end.hom (Pi.single k 1) i • v.val.val i) =
            ∑ i : Fin m, MulOpposite.op (e i k) • v.val.val i
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [e]
        have hvprop := congrArg (fun z : MatRowMod A m M => z.val k) v.prop
        exact hvprop.symm.trans (hvk.symm.trans hk0)
      · intro hid f
        ext q
        let g : ModuleCat.of Aᵐᵒᵖ (Fin m → Aᵐᵒᵖ) ⟶ M := πQ ≫ f
        let v : MatRowMod A m M := ⟨fun i => g.hom (Pi.single i (1 : Aᵐᵒᵖ))⟩
        have hv_prop : MulOpposite.op e • v = v := MatRowMod.ext (fun k => by
          change (∑ i : Fin m, MulOpposite.op (e i k) • g.hom (Pi.single i 1)) = g.hom (Pi.single k 1)
          have hpg : p_end ≫ g = g := by
            dsimp [p_end, g]; rw [Category.assoc, ← Category.assoc ιQ πQ, hsplit, Category.id_comp]
          have h1 : g.hom (p_end.hom (Pi.single k 1)) = g.hom (Pi.single k 1) :=
            congrArg (fun l => l.hom (Pi.single k 1)) hpg
          rw [← h1]
          have hv2 : p_end.hom (Pi.single k (1 : Aᵐᵒᵖ)) =
              ∑ i : Fin m, p_end.hom (Pi.single k 1) i • Pi.single i (1 : Aᵐᵒᵖ) := by
            ext r; simp [Finset.sum_apply, Pi.single_apply]
          conv_rhs => rw [hv2]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [g.hom.map_smul]; dsimp [e])
        let c : CornerMod e he ((matRowFunctor A m).obj M) := ⟨v, hv_prop⟩
        have hc0 : c = 0 := congrArg (fun l => l.hom c) hid
        have hv0 : ∀ i : Fin m, g.hom (Pi.single i 1) = 0 := fun i =>
          congrArg (fun z : CornerMod e he ((matRowFunctor A m).obj M) => z.val.val i) hc0
        have hq : f.hom q = g.hom (ιQ.hom q) := by
          have := congrArg (fun l : Q ⟶ M => l.hom q) (show (ιQ ≫ πQ) ≫ f = f by rw [hsplit, Category.id_comp])
          exact this.symm
        rw [hq]
        have hu : ιQ.hom q = ∑ i : Fin m, (ιQ.hom q i) • Pi.single i (1 : Aᵐᵒᵖ) := by
          ext r; simp [Finset.sum_apply, Pi.single_apply]
        rw [hu, map_sum]
        exact Finset.sum_eq_zero fun i _ => by rw [g.hom.map_smul, hv0 i, smul_zero]
    have hEq := recollementEquiv_of_map_kernel R (idempotentRecollement S e he) Φ hker_eq
    rcases hEq with ⟨Φ', Θ', ⟨iso'⟩⟩
    exact ⟨S, inferInstance, e, he, ⟨Φ⟩, ⟨Φ', Θ', ⟨iso'⟩⟩⟩
  · rintro ⟨S, _, e, he, _, ⟨Φ, Θ, ⟨iso⟩⟩⟩
    exact ⟨QuotByIdeal S (TwoSidedIdeal.span {e}), S, CornerRing S e he,
      inferInstance, inferInstance, inferInstance, idempotentRecollement S e he, ⟨Φ, Θ, ⟨iso⟩⟩⟩

/- -------- Helpers for Semiperfect (Cor 5.4) and Semiprimary (Cor 5.5) -------- -/

lemma noncomm_mem_jacobson_iff {R : Type} [Ring R] (x : R) :
    x ∈ Ring.jacobson R ↔ ∀ y : R, IsUnit (1 - y * x) := by
  constructor
  · intro hx
    have hleft : ∀ y : R, ∃ z : R, z * (1 - y * x) = 1 := by
      intro y
      by_contra hno
      have hne : Ideal.span ({1 - y * x} : Set R) ≠ ⊤ := by
        intro htop
        have h1 : (1 : R) ∈ Ideal.span ({1 - y * x} : Set R) := by rw [htop]; trivial
        obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp h1
        exact hno ⟨z, hz⟩
      obtain ⟨M, hMmax, hle⟩ := Ideal.exists_le_maximal _ hne
      have hxM : x ∈ M := Ring.jacobson_le_of_isMaximal M hx
      have h1M : (1 : R) ∈ M := by
        have hsub : 1 - y * x ∈ M := hle (Ideal.subset_span (Set.mem_singleton _))
        have hprod : y * x ∈ M := M.smul_mem y hxM
        have heq : (1 : R) = (1 - y * x) + y * x := by abel
        rw [heq]; exact M.add_mem hsub hprod
      exact hMmax.ne_top (Ideal.eq_top_of_isUnit_mem M h1M isUnit_one)
    intro y
    obtain ⟨z, hz⟩ := hleft y
    have hz_eq : z = 1 - (-z * y) * x := by
      calc z = z * (1 - y * x) + z * y * x := by noncomm_ring
        _ = 1 + z * y * x := by rw [hz]
        _ = 1 - (-z * y) * x := by noncomm_ring
    obtain ⟨w, hw⟩ := hleft (-z * y)
    rw [← hz_eq] at hw
    have hweq : w = 1 - y * x := by
      calc w = w * (z * (1 - y * x)) := by rw [hz, mul_one]
        _ = (w * z) * (1 - y * x) := by rw [mul_assoc]
        _ = 1 - y * x := by rw [hw, one_mul]
    rw [hweq] at hw
    exact ⟨⟨1 - y * x, z, hw, hz⟩, rfl⟩
  · intro h
    rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
    rintro M hMmax
    by_contra hxM
    have hlt : M < M ⊔ Ideal.span ({x} : Set R) :=
      lt_of_le_of_ne le_sup_left (fun heq => hxM (heq ▸ (le_sup_right : Ideal.span ({x} : Set R) ≤ M ⊔ Ideal.span ({x} : Set R)) (Ideal.subset_span (Set.mem_singleton x))))
    have htop : M ⊔ Ideal.span ({x} : Set R) = ⊤ := by
      by_contra hne
      exact hlt.ne (hMmax.eq_of_le hne le_sup_left)
    have h1 : (1 : R) ∈ M ⊔ Ideal.span ({x} : Set R) := by rw [htop]; trivial
    obtain ⟨m, hm, t, ht, hmt⟩ := Submodule.mem_sup.mp h1
    obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton.mp ht
    have hm_eq : m = 1 - y * x := by
      rw [← hmt]
      change m = (m + y * x) - y * x
      abel
    have hunit : IsUnit m := hm_eq ▸ h y
    exact hMmax.ne_top (Ideal.eq_top_of_isUnit_mem M hm hunit)

lemma isUnit_op_iff {A : Type} [Ring A] (a : A) :
    IsUnit (MulOpposite.op a) ↔ IsUnit a := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨⟨a, u.inv.unop, ?_, ?_⟩, rfl⟩
    · have h := congrArg MulOpposite.unop u.inv_mul
      simpa [hu] using h
    · have h := congrArg MulOpposite.unop u.mul_inv
      simpa [hu] using h
  · rintro ⟨u, hu⟩
    refine ⟨⟨MulOpposite.op a, MulOpposite.op u.inv, ?_, ?_⟩, rfl⟩
    · rw [← MulOpposite.op_mul, ← hu]; exact congrArg MulOpposite.op u.inv_mul
    · rw [← MulOpposite.op_mul, ← hu]; exact congrArg MulOpposite.op u.mul_inv

lemma op_mem_jacobson_iff {A : Type} [Ring A] (x : A) :
    MulOpposite.op x ∈ Ring.jacobson Aᵐᵒᵖ ↔ x ∈ Ring.jacobson A := by
  have hsymm : ∀ (R : Type) [Ring R] (a : R), (∀ b : R, IsUnit (1 - b * a)) → ∀ b : R, IsUnit (1 - a * b) := by
    intro R _ a ha b
    obtain ⟨u, hu⟩ := ha b
    refine ⟨⟨1 - a * b, 1 + a * (u⁻¹ : Rˣ) * b, ?_, ?_⟩, rfl⟩
    · calc (1 - a * b) * (1 + a * (u⁻¹ : Rˣ) * b)
          = 1 - a * b + a * ((1 - b * a) * (u⁻¹ : Rˣ)) * b := by noncomm_ring
        _ = 1 - a * b + a * ((u : R) * (u⁻¹ : Rˣ)) * b := by rw [hu]
        _ = 1 - a * b + a * 1 * b := by simp
        _ = 1 := by noncomm_ring
    · calc (1 + a * (u⁻¹ : Rˣ) * b) * (1 - a * b)
          = 1 - a * b + a * ((u⁻¹ : Rˣ) * (1 - b * a)) * b := by noncomm_ring
        _ = 1 - a * b + a * ((u⁻¹ : Rˣ) * (u : R)) * b := by rw [hu]
        _ = 1 - a * b + a * 1 * b := by simp
        _ = 1 := by noncomm_ring
  rw [noncomm_mem_jacobson_iff, noncomm_mem_jacobson_iff]
  constructor
  · intro h y
    have h1 := hsymm Aᵐᵒᵖ (MulOpposite.op x) (fun b => h b) (MulOpposite.op y)
    rw [← isUnit_op_iff]
    simpa [MulOpposite.op_sub, MulOpposite.op_mul] using h1
  · intro h y
    have h1 := hsymm A x h y.unop
    have h2 : IsUnit (MulOpposite.op (1 - x * y.unop)) := (isUnit_op_iff _).mpr h1
    simpa [MulOpposite.op_sub, MulOpposite.op_mul] using h2

lemma semisimple_twoSidedIdeal_exists_right_idempotent {R : Type} [Ring R] [IsSemisimpleRing R]
    (K : TwoSidedIdeal R) :
    ∃ c : R, c ∈ K ∧ c * c = c ∧ ∀ x ∈ K, x * c = x := by
  obtain ⟨L, hcompl⟩ := exists_isCompl (K.asIdeal : Submodule R R)
  have h1 : (1 : R) ∈ K.asIdeal ⊔ L := by rw [hcompl.sup_eq_top]; trivial
  obtain ⟨c, hc, d, hd, hcd⟩ := Submodule.mem_sup.mp h1
  have hright : ∀ x ∈ K, x * c = x := by
    intro x hx
    have hxd_K : x * d ∈ K.asIdeal := K.mul_mem_right x d hx
    have hxd_L : x * d ∈ L := L.smul_mem x hd
    have hxd_0 : x * d = 0 := by
      have hmem : x * d ∈ K.asIdeal ⊓ L := ⟨hxd_K, hxd_L⟩
      rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
    calc x * c = x * c + x * d := by rw [hxd_0, add_zero]
      _ = x * (c + d) := by rw [← mul_add]
      _ = x * 1 := by rw [hcd]
      _ = x := mul_one x
  exact ⟨c, hc, hright c hc, hright⟩

lemma mem_ideal_of_idempotent_lift_mod_jacobson {A : Type} [Ring A]
    (I : TwoSidedIdeal A) (e : A) (he : e * e = e)
    (hlift : ∃ t ∈ I, e - t ∈ Ring.jacobson A) :
    e ∈ I := by
  obtain ⟨t, ht, hj⟩ := hlift
  have hunit : IsUnit (1 - (e - t)) := by
    have h1 := (noncomm_mem_jacobson_iff (e - t)).mp hj 1
    simpa using h1
  obtain ⟨u, hu⟩ := hunit
  have heu : e * (u : A) = e * t := by
    rw [hu]
    calc e * (1 - (e - t)) = e - e * e + e * t := by noncomm_ring
      _ = e * t := by rw [he, sub_self, zero_add]
  have he_eq : e = (e * t) * (u⁻¹ : Aˣ) := by
    rw [← heu, mul_assoc]
    simp
  rw [he_eq]
  exact I.mul_mem_right (e * t) (u⁻¹ : Aˣ) (I.mul_mem_left e t ht)

/- -------- Corollary 5.4 (claim_14) -------- -/

theorem prove_claim_14 : claim_14 := by
  intro A _ hSP B C _ _ _ _ R I hI2 hker
  constructor
  · intro hMod
    obtain ⟨Q, m, hm, ιQ, πQ, hsplit, hkerQ⟩ := exists_fg_proj_summand_of_isRecollementByMod R hMod
    -- Project I into the semisimple quotient ring A / J(A)
    let J : Ideal A := Ring.jacobson A
    let mkJ : A →+* A ⧸ J := Ideal.Quotient.mk J
    haveI : IsSemisimpleRing (A ⧸ J) := hSP.1
    let K : TwoSidedIdeal (A ⧸ J) := TwoSidedIdeal.mk'
      { y : A ⧸ J | ∃ a ∈ I, mkJ a = y }
      ⟨0, I.zero_mem, map_zero mkJ⟩
      (by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, I.add_mem ha hb, map_add mkJ a b⟩)
      (by rintro _ ⟨a, ha, rfl⟩; exact ⟨-a, I.neg_mem ha, map_neg mkJ a⟩)
      (by rintro r _ ⟨a, ha, rfl⟩; obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
          exact ⟨s * a, I.mul_mem_left s a ha, map_mul mkJ s a⟩)
      (by rintro _ r ⟨a, ha, rfl⟩; obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
          exact ⟨a * s, I.mul_mem_right a s ha, map_mul mkJ a s⟩)
    obtain ⟨c, hcK, hcc, hc_right⟩ := semisimple_twoSidedIdeal_exists_right_idempotent K
    obtain ⟨e, he, hmk_e⟩ := hSP.2 c hcc
    obtain ⟨t, htI, hmk_t⟩ := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ c).mp hcK
    have he_sub_t : e - t ∈ Ring.jacobson A := by
      have h0 : mkJ (e - t) = 0 := by rw [map_sub, hmk_e, hmk_t, sub_self]
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0
    have heI : e ∈ I := mem_ideal_of_idempotent_lift_mod_jacobson I e he ⟨t, htI, he_sub_t⟩
    let I' : TwoSidedIdeal A := TwoSidedIdeal.span {e}
    have hI'_le_I : I' ≤ I := TwoSidedIdeal.span_le.mpr (by
      intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact heI)
    have hI_mod_J : ∀ x ∈ I, x - x * e ∈ Ring.jacobson A := by
      intro x hx
      have hmkx_K : mkJ x ∈ K := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ (mkJ x)).mpr ⟨x, hx, rfl⟩
      have hxc : mkJ x * c = mkJ x := hc_right (mkJ x) hmkx_K
      have h0 : mkJ (x - x * e) = 0 := by rw [map_sub, map_mul, hmk_e, hxc, sub_self]
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0
    -- Show Q = Q * I
    have hQI_top : smulIdealSubmodule I Q = ⊤ := by
      let Mq : ModuleCat.{0} Aᵐᵒᵖ := ModuleCat.of Aᵐᵒᵖ (Q ⧸ smulIdealSubmodule I Q)
      have hMq_ann : annihilatedByIdeal A I Mq := by
        intro q x hx
        induction q using Submodule.Quotient.induction_on with
        | H u =>
          change Submodule.Quotient.mk (MulOpposite.op x • u) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact Submodule.subset_span ⟨x, hx, u, rfl⟩
      have hMq_ker : R.jStar.kernel Mq := by rw [hker]; exact hMq_ann
      have hmk0 : (ModuleCat.ofHom (smulIdealSubmodule I Q).mkQ : Q ⟶ Mq) = 0 := (hkerQ Mq).mp hMq_ker _
      rw [eq_top_iff]
      intro u _
      have hu0 : Submodule.Quotient.mk (p := smulIdealSubmodule I Q) u = 0 :=
        congrArg (fun f : Q ⟶ Mq => f.hom u) hmk0
      exact (Submodule.Quotient.mk_eq_zero _).mp hu0
    -- Show N := Q / (Q * I') is finitely generated and N <= J(A^op) * N, hence N = 0 by Nakayama!
    let N := Q ⧸ smulIdealSubmodule I' Q
    have hN_fg : (⊤ : Submodule Aᵐᵒᵖ N).FG := by
      classical
      let p : (Fin m → Aᵐᵒᵖ) →ₗ[Aᵐᵒᵖ] N := (smulIdealSubmodule I' Q).mkQ.comp πQ.hom
      have hp_surj : Function.Surjective p := by
        intro y
        induction y using Submodule.Quotient.induction_on with
        | H q =>
          refine ⟨ιQ.hom q, ?_⟩
          have hq : πQ.hom (ιQ.hom q) = q := congrArg (fun l : Q ⟶ Q => l.hom q) hsplit
          change (smulIdealSubmodule I' Q).mkQ (πQ.hom (ιQ.hom q)) = (smulIdealSubmodule I' Q).mkQ q
          rw [hq]
      refine ⟨Finset.univ.image (fun i : Fin m => p (Pi.single i (1 : Aᵐᵒᵖ))), ?_⟩
      rw [eq_top_iff]
      intro y _
      obtain ⟨v, rfl⟩ := hp_surj y
      have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : Aᵐᵒᵖ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ (v i) (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have hN_le : (⊤ : Submodule Aᵐᵒᵖ N) ≤ Ring.jacobson Aᵐᵒᵖ • (⊤ : Submodule Aᵐᵒᵖ N) := by
      intro y _
      induction y using Submodule.Quotient.induction_on with
      | H q =>
        have hq_mem : q ∈ smulIdealSubmodule I Q := by rw [hQI_top]; trivial
        have hsub : smulIdealSubmodule I Q ≤
            Submodule.comap (smulIdealSubmodule I' Q).mkQ (Ring.jacobson Aᵐᵒᵖ • (⊤ : Submodule Aᵐᵒᵖ N)) := by
          rw [smulIdealSubmodule, Submodule.span_le]
          rintro z ⟨x, hx, u, rfl⟩
          change (smulIdealSubmodule I' Q).mkQ (MulOpposite.op x • u) ∈
            Ring.jacobson Aᵐᵒᵖ • (⊤ : Submodule Aᵐᵒᵖ N)
          have hxe : x * e ∈ I' := TwoSidedIdeal.mul_mem_left I' x e
            (TwoSidedIdeal.subset_span (s := ({e} : Set A)) (Set.mem_singleton e))
          have hxj : x - x * e ∈ Ring.jacobson A := hI_mod_J x hx
          have hsplit_x : x = x * e + (x - x * e) := by abel
          rw [hsplit_x, MulOpposite.op_add, add_smul, map_add]
          have h0 : (smulIdealSubmodule I' Q).mkQ (MulOpposite.op (x * e) • u) = 0 :=
            (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨x * e, hxe, u, rfl⟩)
          rw [h0, zero_add, map_smul]
          exact Submodule.smul_mem_smul ((op_mem_jacobson_iff (x - x * e)).mpr hxj) trivial
        exact hsub hq_mem
    have hN_bot : (⊤ : Submodule Aᵐᵒᵖ N) = ⊥ := Submodule.FG.eq_bot_of_le_jacobson_smul hN_fg hN_le
    have hQI'_top : smulIdealSubmodule I' Q = ⊤ := by
      rw [eq_top_iff]
      intro q _
      have h0 : (smulIdealSubmodule I' Q).mkQ q = 0 := by
        have hmem : (smulIdealSubmodule I' Q).mkQ q ∈ (⊤ : Submodule Aᵐᵒᵖ N) := trivial
        rwa [hN_bot, Submodule.mem_bot] at hmem
      exact (Submodule.Quotient.mk_eq_zero _).mp h0
    -- Conclude I <= I' by testing Q against A / I'
    have hI_le_I' : I ≤ I' := by
      let QM : ModuleCat.{0} Aᵐᵒᵖ :=
        (ModuleCat.restrictScalars (RingHom.op I'.ringCon.mk')).obj
          (ModuleCat.of (QuotByIdeal A I')ᵐᵒᵖ (QuotByIdeal A I'))
      have hQM_annI' : annihilatedByIdeal A I' QM := by
        intro q x hx
        change MulOpposite.op (I'.ringCon.mk' x) • (q : QuotByIdeal A I') = 0
        have hx0 : I'.ringCon.mk' x = 0 := Quotient.sound hx
        rw [hx0]; simp
      have hQM_hom0 : ∀ f : Q ⟶ QM, f = 0 := by
        intro f
        ext q
        have hq_mem : q ∈ smulIdealSubmodule I' Q := by rw [hQI'_top]; trivial
        have hle : smulIdealSubmodule I' Q ≤ LinearMap.ker f.hom := by
          rw [smulIdealSubmodule, Submodule.span_le]
          rintro z ⟨x, hx, u, rfl⟩
          change f.hom (MulOpposite.op x • u) = 0
          rw [f.hom.map_smul]
          exact hQM_annI' (f.hom u) x hx
        exact hle hq_mem
      have hQM_annI : annihilatedByIdeal A I QM := by
        rw [← hker]; exact (hkerQ QM).mpr hQM_hom0
      intro x hx
      let oneQ : QM := (1 : QuotByIdeal A I')
      have h0 : MulOpposite.op x • oneQ = 0 := hQM_annI oneQ x hx
      change (1 : QuotByIdeal A I') * I'.ringCon.mk' x = 0 at h0
      rw [one_mul] at h0
      exact Quotient.exact h0
    exact ⟨e, he, le_antisymm hI_le_I' hI'_le_I⟩
  · rintro ⟨e, he, hIeq⟩
    have hEq := recollementEquiv_of_map_kernel R (idempotentRecollement A e he)
      (CategoryTheory.Equivalence.refl) (fun M => by
        change R.jStar.kernel M ↔ (cornerRestrictionFunctor A e he).kernel M
        rw [hker, hIeq, cornerRestriction_kernel_eq_annihilatedByIdeal])
    exact ⟨QuotByIdeal A (TwoSidedIdeal.span {e}), A, CornerRing A e he,
      inferInstance, inferInstance, inferInstance, idempotentRecollement A e he, hEq⟩

/- -------- Corollary 5.5 (claim_15) -------- -/

lemma idempotent_lift_iter_step {A : Type} [Ring A] (y : A) :
    let z := 3 * y ^ 2 - 2 * y ^ 3
    z ^ 2 - z = (y ^ 2 - y) ^ 2 * (4 * y ^ 2 - 4 * y - 3) := by
  dsimp only
  noncomm_ring

lemma idempotent_lift_of_nilpotent_jacobson {A : Type} [Ring A]
    (I : TwoSidedIdeal A) {k : ℕ} (hk : (Ring.jacobson A) ^ k = ⊥)
    (x : A) (hxI : x ∈ I) (hxJ : x ^ 2 - x ∈ Ring.jacobson A) :
    ∃ e : A, e * e = e ∧ e ∈ I ∧ e - x ∈ Ring.jacobson A := by
  let step : A → A := fun y => 3 * y ^ 2 - 2 * y ^ 3
  have hstep_I : ∀ y, y ∈ I → step y ∈ I := by
    intro y hy
    dsimp [step]
    have hy2 : y ^ 2 ∈ I := by rw [sq]; exact I.mul_mem_left y y hy
    have hy3 : y ^ 3 ∈ I := by
      have : y ^ 3 = y ^ 2 * y := pow_succ y 2
      rw [this]; exact I.mul_mem_right (y ^ 2) y hy2
    exact I.sub_mem (I.mul_mem_left 3 (y ^ 2) hy2) (I.mul_mem_left 2 (y ^ 3) hy3)
  have hstep_mod : ∀ y, y ^ 2 - y ∈ Ring.jacobson A → step y - y ∈ Ring.jacobson A := by
    intro y hy
    have heq : step y - y = (1 - 2 * y) * (y ^ 2 - y) := by dsimp [step]; noncomm_ring
    rw [heq]
    exact (Ring.jacobson A).smul_mem (1 - 2 * y) hy
  have hstep_pow : ∀ (n : ℕ) (y : A), y ^ 2 - y ∈ (Ring.jacobson A) ^ n →
      (step y) ^ 2 - step y ∈ (Ring.jacobson A) ^ (2 * n) := by
    intro n y hy
    rw [idempotent_lift_iter_step y]
    have hsq : (y ^ 2 - y) ^ 2 ∈ (Ring.jacobson A) ^ (2 * n) := by
      rw [sq, two_mul, Ideal.IsTwoSided.pow_add]
      exact Ideal.mul_mem_mul hy hy
    exact Ideal.IsTwoSided.mul_mem_of_left _ hsq
  have hiter : ∀ n : ℕ, step^[n] x ∈ I ∧ step^[n] x - x ∈ Ring.jacobson A ∧
      (step^[n] x) ^ 2 - step^[n] x ∈ (Ring.jacobson A) ^ (2 ^ n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨hxI, by simp, ?_⟩
      simpa [Submodule.pow_one] using hxJ
    | succ n ih =>
      rcases ih with ⟨hI_n, hmod_n, hpow_n⟩
      rw [Function.iterate_succ_apply']
      have hpow_le : (Ring.jacobson A) ^ (2 ^ n) ≤ Ring.jacobson A := by
        have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        have h := Ideal.pow_le_pow_right hpos (I := Ring.jacobson A)
        rwa [Submodule.pow_one] at h
      refine ⟨hstep_I _ hI_n, ?_, ?_⟩
      · have h1 := hstep_mod _ (hpow_le hpow_n)
        have h2 : step (step^[n] x) - x = (step (step^[n] x) - step^[n] x) + (step^[n] x - x) := by abel
        rw [h2]; exact (Ring.jacobson A).add_mem h1 hmod_n
      · have h2 := hstep_pow (2 ^ n) (step^[n] x) hpow_n
        rwa [pow_succ']
  rcases hiter k with ⟨heI, he_mod, he_pow⟩
  have hle : (Ring.jacobson A) ^ (2 ^ k) ≤ (Ring.jacobson A) ^ k :=
    Ideal.pow_le_pow_right (Nat.le_of_lt (Nat.lt_two_pow_self))
  have h0 : (step^[k] x) ^ 2 - step^[k] x = 0 := by
    have hmem : (step^[k] x) ^ 2 - step^[k] x ∈ (⊥ : Ideal A) := by
      rw [← hk]; exact hle he_pow
    exact (Submodule.mem_bot _).mp hmem
  refine ⟨step^[k] x, ?_, heI, he_mod⟩
  rw [← sq]; exact sub_eq_zero.mp h0

theorem prove_claim_15 : claim_15 := by
  intro A _ hSP B C _ _ _ _ R
  obtain ⟨I, hI2, hker⟩ := recollement_exists_idempotentIdeal R
  obtain ⟨k, hk⟩ := hSP.isNilpotent
  have hk_ideal : (Ring.jacobson A) ^ k = ⊥ := hk
  let J : Ideal A := Ring.jacobson A
  let mkJ : A →+* A ⧸ J := Ideal.Quotient.mk J
  let K : TwoSidedIdeal (A ⧸ J) := TwoSidedIdeal.mk'
    { y : A ⧸ J | ∃ a ∈ I, mkJ a = y }
    ⟨0, I.zero_mem, map_zero mkJ⟩
    (by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, I.add_mem ha hb, map_add mkJ a b⟩)
    (by rintro _ ⟨a, ha, rfl⟩; exact ⟨-a, I.neg_mem ha, map_neg mkJ a⟩)
    (by rintro r _ ⟨a, ha, rfl⟩; obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
        exact ⟨s * a, I.mul_mem_left s a ha, map_mul mkJ s a⟩)
    (by rintro _ r ⟨a, ha, rfl⟩; obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
        exact ⟨a * s, I.mul_mem_right a s ha, map_mul mkJ a s⟩)
  obtain ⟨c, hcK, hcc, hc_right⟩ := semisimple_twoSidedIdeal_exists_right_idempotent K
  obtain ⟨x, hxI, hmk_x⟩ := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ c).mp hcK
  have hxJ : x ^ 2 - x ∈ Ring.jacobson A := by
    have h0 : mkJ (x ^ 2 - x) = 0 := by rw [map_sub, map_pow, sq, hmk_x, hcc, sub_self]
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  obtain ⟨e, he, heI, he_mod⟩ := idempotent_lift_of_nilpotent_jacobson I hk_ideal x hxI hxJ
  have hmk_e : mkJ e = c := by
    have h0 : mkJ (e - x) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr he_mod
    rw [map_sub, sub_eq_zero] at h0
    exact h0.trans hmk_x
  let I' : TwoSidedIdeal A := TwoSidedIdeal.span {e}
  have hI'_le_I : I' ≤ I := TwoSidedIdeal.span_le.mpr (by
    intro a ha; rw [Set.mem_singleton_iff.mp ha]; exact heI)
  have hI_mod_J : ∀ a ∈ I, ∃ b ∈ I', a - b ∈ J := by
    intro a ha
    have hmk_a : mkJ a ∈ K := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ (mkJ a)).mpr ⟨a, ha, rfl⟩
    have hac : mkJ a * c = mkJ a := hc_right (mkJ a) hmk_a
    refine ⟨a * e, TwoSidedIdeal.mul_mem_left I' a e
      (TwoSidedIdeal.subset_span (s := ({e} : Set A)) (Set.mem_singleton e)), ?_⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_mul, hmk_e, hac, sub_self])
  -- Induction: for all n >= 1, every element of I is in I' + J^n!
  have hI_mod_Jpow : ∀ n : ℕ, ∀ a ∈ I, ∃ b ∈ I', a - b ∈ J ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro a ha
      simpa [Submodule.pow_one] using hI_mod_J a ha
    | succ n ih =>
      intro a ha
      have ha2 : a ∈ twoSidedIdealMul I I := by rw [hI2]; exact ha
      refine TwoSidedIdeal.span_induction
        (p := fun w _ => ∃ b ∈ I', w - b ∈ J ^ (n + 2))
        ?_ ⟨0, I'.zero_mem, by simp⟩
        (fun u v _ _ ⟨bu, hbu, hju⟩ ⟨bv, hbv, hjv⟩ =>
          ⟨bu + bv, I'.add_mem hbu hbv, by
            have heq : (u + v) - (bu + bv) = (u - bu) + (v - bv) := by abel
            rw [heq]; exact (J ^ (n + 2)).add_mem hju hjv⟩)
        (fun u _ ⟨bu, hbu, hju⟩ =>
          ⟨-bu, I'.neg_mem hbu, by
            have heq : -u - -bu = -(u - bu) := by abel
            rw [heq]; exact (J ^ (n + 2)).neg_mem hju⟩)
        (fun r u _ ⟨bu, hbu, hju⟩ =>
          ⟨r * bu, I'.mul_mem_left r bu hbu, by
            rw [← mul_sub]; exact (J ^ (n + 2)).smul_mem r hju⟩)
        (fun r u _ ⟨bu, hbu, hju⟩ =>
          ⟨bu * r, I'.mul_mem_right bu r hbu, by
            rw [← sub_mul]
            exact Ideal.IsTwoSided.mul_mem_of_left r hju⟩) ha2
      rintro w ⟨u, hu, v, hv, rfl⟩
      obtain ⟨bu, hbu, hju⟩ := ih u hu
      obtain ⟨bv, hbv, hjv⟩ := hI_mod_J v hv
      refine ⟨bu * v + (u - bu) * bv, I'.add_mem (I'.mul_mem_right bu v hbu) (I'.mul_mem_left (u - bu) bv hbv), ?_⟩
      have heq : u * v - (bu * v + (u - bu) * bv) = (u - bu) * (v - bv) := by noncomm_ring
      rw [heq, show n + 2 = (n + 1) + 1 from rfl, Ideal.IsTwoSided.pow_add, Submodule.pow_one]
      exact Ideal.mul_mem_mul hju hjv
  have hI_le_I' : I ≤ I' := by
    intro a ha
    obtain ⟨b, hb, hj⟩ := hI_mod_Jpow k a ha
    have hle : J ^ (k + 1) ≤ J ^ k := Ideal.pow_le_pow_right (Nat.le_succ k)
    have h0 : a - b = 0 := by
      have hmem : a - b ∈ (⊥ : Ideal A) := by rw [← hk_ideal]; exact hle hj
      exact (Submodule.mem_bot _).mp hmem
    have hab : a = b := sub_eq_zero.mp h0
    rwa [hab]
  have hI_eq : I = TwoSidedIdeal.span {e} := le_antisymm hI_le_I' hI'_le_I
  have hEq := recollementEquiv_of_map_kernel R (idempotentRecollement A e he)
    (CategoryTheory.Equivalence.refl) (fun M => by
      change R.jStar.kernel M ↔ (cornerRestrictionFunctor A e he).kernel M
      rw [hker, hI_eq, cornerRestriction_kernel_eq_annihilatedByIdeal])
  exact ⟨⟨e, he, hEq⟩,
    ⟨QuotByIdeal A (TwoSidedIdeal.span {e}), A, CornerRing A e he,
     inferInstance, inferInstance, inferInstance, idempotentRecollement A e he, hEq⟩⟩

/- ===================== THEOREM 2.10 (CLAIM 16) ===================== -/

/-- Epimorphism in the category of unital rings (Subsection 2.4). -/
def IsRingEpi {A B : Type} [Ring A] [Ring B] (f : A →+* B) : Prop :=
  ∀ (C : Type) [Ring C] (g₁ g₂ : B →+* C), g₁.comp f = g₂.comp f → g₁ = g₂

/-- A ring epimorphism out of a fixed unital ring A. -/
structure RingEpiOut (A : Type) [Ring A] where
  B : Type
  ringB : Ring B
  hom : A →+* B
  isEpi : IsRingEpi hom

/-- Equivalence relation defining epiclasses of A: g = h o f for a ring isomorphism h : B ≃+* C. -/
def ringEpiSetoid (A : Type) [Ring A] : Setoid (RingEpiOut A) where
  r e₁ e₂ :=
    letI := e₁.ringB
    letI := e₂.ringB
    ∃ h : e₁.B ≃+* e₂.B, h.toRingHom.comp e₁.hom = e₂.hom
  iseqv :=
    ⟨fun e =>
      letI := e.ringB
      ⟨RingEquiv.refl e.B, by ext a; rfl⟩,
     fun {e₁ e₂} h => by
      letI := e₁.ringB
      letI := e₂.ringB
      rcases h with ⟨φ, hφ⟩
      refine ⟨φ.symm, ?_⟩
      ext a
      have h1 : φ (e₁.hom a) = e₂.hom a := congrArg (fun k => k a) hφ
      simp [← h1],
     fun {e₁ e₂ e₃} h₁ h₂ => by
      letI := e₁.ringB
      letI := e₂.ringB
      letI := e₃.ringB
      rcases h₁ with ⟨φ₁, hφ₁⟩
      rcases h₂ with ⟨φ₂, hφ₂⟩
      refine ⟨φ₁.trans φ₂, ?_⟩
      ext a
      have h1 : φ₁ (e₁.hom a) = e₂.hom a := congrArg (fun k => k a) hφ₁
      have h2 : φ₂ (e₂.hom a) = e₃.hom a := congrArg (fun k => k a) hφ₂
      change φ₂ (φ₁ (e₁.hom a)) = e₃.hom a
      rw [h1, h2]⟩

/-- Epiclasses of a unital ring A (Subsection 2.4). -/
abbrev Epiclass (A : Type) [Ring A] := Quotient (ringEpiSetoid A)

/-- Strict full subcategory X is bireflective: its inclusion admits both a left and a right adjoint. -/
def IsBireflective {C : Type*} [Category* C] (X : ObjectProperty C) : Prop :=
  X.IsClosedUnderIsomorphisms ∧ X.ι.IsRightAdjoint ∧ X.ι.IsLeftAdjoint

lemma restrictScalars_essImage_eq_of_ringEquiv {A B C : Type} [Ring A] [Ring B] [Ring C]
    {f : A →+* B} {g : A →+* C} (h : B ≃+* C) (hcomp : h.toRingHom.comp f = g) :
    (ModuleCat.restrictScalars (RingHom.op f)).essImage =
      (ModuleCat.restrictScalars (RingHom.op g)).essImage := by
  have hgf : RingHom.op g = (RingHom.op h.toRingHom).comp (RingHom.op f) := by
    ext x
    exact congrArg MulOpposite.op (congrArg (fun k => k x.unop) hcomp).symm
  have hfg : RingHom.op f = (RingHom.op h.symm.toRingHom).comp (RingHom.op g) := by
    ext x
    have hx : h (f x.unop) = g x.unop := congrArg (fun k => k x.unop) hcomp
    exact congrArg MulOpposite.op (by simp [← hx])
  ext M
  constructor
  · rintro ⟨N, ⟨iso⟩⟩
    refine ⟨(ModuleCat.restrictScalars (RingHom.op h.symm.toRingHom)).obj N, ⟨?_⟩⟩
    exact ((ModuleCat.restrictScalarsComp' (RingHom.op g) (RingHom.op h.symm.toRingHom)
      (RingHom.op f) hfg).symm.app N) ≪≫ iso
  · rintro ⟨N, ⟨iso⟩⟩
    refine ⟨(ModuleCat.restrictScalars (RingHom.op h.toRingHom)).obj N, ⟨?_⟩⟩
    exact ((ModuleCat.restrictScalarsComp' (RingHom.op f) (RingHom.op h.toRingHom)
      (RingHom.op g) hgf).symm.app N) ≪≫ iso

/-- Assignment sending an epiclass [f : A -> B] to the essential image Im(f_*) in Mod-A. -/
def epiclassToSubcat (A : Type) [Ring A] :
    Epiclass A → ObjectProperty (ModuleCat.{0} Aᵐᵒᵖ) :=
  Quotient.lift
    (fun e =>
      letI := e.ringB
      (ModuleCat.restrictScalars (RingHom.op e.hom)).essImage)
    (fun e₁ e₂ h => by
      letI := e₁.ringB
      letI := e₂.ringB
      rcases h with ⟨φ, hφ⟩
      exact restrictScalars_essImage_eq_of_ringEquiv φ hφ)

/-- Theorem 2.10 (Gabriel-de la Pena, Geigle-Lenzing, Iyama):
    Bijection between epiclasses of A and bireflective subcategories of Mod-A via f |-> Im(f_*),
    and closure characterization of bireflective subcategories of Mod-A. -/
def claim_16 : Prop :=
  ∀ (A : Type) [Ring A],
    ((∀ e : Epiclass A, IsBireflective (epiclassToSubcat A e)) ∧
     Function.Injective (epiclassToSubcat A) ∧
     (∀ X : ObjectProperty (ModuleCat.{0} Aᵐᵒᵖ), IsBireflective X →
       ∃ e : Epiclass A, epiclassToSubcat A e = X)) ∧
    (∀ X : ObjectProperty (ModuleCat.{0} Aᵐᵒᵖ), X.IsClosedUnderIsomorphisms →
      (IsBireflective X ↔
        (∀ J : Type 0, X.IsClosedUnderLimitsOfShape (Discrete J)) ∧
        (∀ J : Type 0, X.IsClosedUnderColimitsOfShape (Discrete J)) ∧
        (∀ {M N : ModuleCat.{0} Aᵐᵒᵖ} (f : M ⟶ N), X M → X N → X (kernel f)) ∧
        (∀ {M N : ModuleCat.{0} Aᵐᵒᵖ} (f : M ⟶ N), X M → X N → X (cokernel f))))

end Audit.A3543
