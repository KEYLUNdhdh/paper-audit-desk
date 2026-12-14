import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Limits.Opposites
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.CategoryTheory.Monad.Algebra
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Equivalence
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.RingTheory.Flat.Tensor
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451

open CategoryTheory CategoryTheory.Limits Opposite

-- ============================================================
-- Section 2: Skew-monoidal (right-monoidal) categories
-- ============================================================

structure RightMonoidalStruct (M : Type 1) [Category.{0} M] (R : M) where
  tensor : M × M ⥤ M
  γ : ∀ L M' N : M, tensor.obj (L, tensor.obj (M', N)) ⟶ tensor.obj (tensor.obj (L, M'), N)
  γ_nat' : ∀ {L L' M₁ M₂ N N' : M} (f : L ⟶ L') (g : M₁ ⟶ M₂) (h : N ⟶ N'),
    tensor.map (f, tensor.map (g, h)) ≫ γ L' M₂ N' =
      γ L M₁ N ≫ tensor.map (tensor.map (f, g), h)
  η : ∀ A : M, A ⟶ tensor.obj (R, A)
  η_nat' : ∀ {A B : M} (f : A ⟶ B), f ≫ η B = η A ≫ tensor.map (𝟙 R, f)
  ε : ∀ A : M, tensor.obj (A, R) ⟶ A
  ε_nat' : ∀ {A B : M} (f : A ⟶ B), tensor.map (f, 𝟙 R) ≫ ε B = ε A ≫ f
  smc1' : ∀ K L M' N : M,
    tensor.map (𝟙 K, γ L M' N) ≫ γ K (tensor.obj (L, M')) N ≫ tensor.map (γ K L M', 𝟙 N) =
      γ K L (tensor.obj (M', N)) ≫ γ (tensor.obj (K, L)) M' N
  smc2' : ∀ M' N : M,
    η (tensor.obj (M', N)) ≫ γ R M' N = tensor.map (η M', 𝟙 N)
  smc3' : ∀ M' N : M,
    γ M' N R ≫ ε (tensor.obj (M', N)) = tensor.map (𝟙 M', ε N)
  smc4' : ∀ M' N : M,
    tensor.map (𝟙 M', η N) ≫ γ M' R N ≫ tensor.map (ε M', 𝟙 N) = 𝟙 (tensor.obj (M', N))
  smc5 : η R ≫ ε R = 𝟙 R

abbrev RightMonoidalStruct.tObj {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) (A B : M) : M :=
  S.tensor.obj (A, B)

abbrev RightMonoidalStruct.tMap {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) {A A' B B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    S.tObj A B ⟶ S.tObj A' B' :=
  S.tensor.map (f, g)

lemma RightMonoidalStruct.γ_nat {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) {L L' M₁ M₂ N N' : M} (f : L ⟶ L') (g : M₁ ⟶ M₂) (h : N ⟶ N') :
    S.tMap f (S.tMap g h) ≫ S.γ L' M₂ N' = S.γ L M₁ N ≫ S.tMap (S.tMap f g) h :=
  S.γ_nat' f g h

lemma RightMonoidalStruct.η_nat {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) {A B : M} (f : A ⟶ B) :
    f ≫ S.η B = S.η A ≫ S.tMap (𝟙 R) f :=
  S.η_nat' f

lemma RightMonoidalStruct.ε_nat {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) {A B : M} (f : A ⟶ B) :
    S.tMap f (𝟙 R) ≫ S.ε B = S.ε A ≫ f :=
  S.ε_nat' f

lemma RightMonoidalStruct.smc1 {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) (K L M' N : M) :
    S.tMap (𝟙 K) (S.γ L M' N) ≫ S.γ K (S.tObj L M') N ≫ S.tMap (S.γ K L M') (𝟙 N) =
      S.γ K L (S.tObj M' N) ≫ S.γ (S.tObj K L) M' N :=
  S.smc1' K L M' N

lemma RightMonoidalStruct.smc2 {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) (M' N : M) :
    S.η (S.tObj M' N) ≫ S.γ R M' N = S.tMap (S.η M') (𝟙 N) :=
  S.smc2' M' N

lemma RightMonoidalStruct.smc3 {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) (M' N : M) :
    S.γ M' N R ≫ S.ε (S.tObj M' N) = S.tMap (𝟙 M') (S.ε N) :=
  S.smc3' M' N

lemma RightMonoidalStruct.smc4 {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) (M' N : M) :
    S.tMap (𝟙 M') (S.η N) ≫ S.γ M' R N ≫ S.tMap (S.ε M') (𝟙 N) = 𝟙 (S.tObj M' N) :=
  S.smc4' M' N

lemma RightMonoidalStruct.tMap_id {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) (A B : M) :
    S.tMap (𝟙 A) (𝟙 B) = 𝟙 (S.tObj A B) :=
  S.tensor.map_id (A, B)

lemma RightMonoidalStruct.tMap_comp {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) {A₁ A₂ A₃ B₁ B₂ B₃ : M}
    (f₁ : A₁ ⟶ A₂) (f₂ : A₂ ⟶ A₃) (g₁ : B₁ ⟶ B₂) (g₂ : B₂ ⟶ B₃) :
    S.tMap f₁ g₁ ≫ S.tMap f₂ g₂ = S.tMap (f₁ ≫ f₂) (g₁ ≫ g₂) := by
  exact (S.tensor.map_comp ((f₁, g₁) : (A₁, B₁) ⟶ (A₂, B₂)) ((f₂, g₂) : (A₂, B₂) ⟶ (A₃, B₃))).symm

lemma RightMonoidalStruct.tMap_comp_left {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) {A₁ A₂ A₃ B : M}
    (f₁ : A₁ ⟶ A₂) (f₂ : A₂ ⟶ A₃) :
    S.tMap (f₁ ≫ f₂) (𝟙 B) = S.tMap f₁ (𝟙 B) ≫ S.tMap f₂ (𝟙 B) := by
  rw [S.tMap_comp, Category.id_comp]

lemma RightMonoidalStruct.tMap_comp_right {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) {A B₁ B₂ B₃ : M}
    (g₁ : B₁ ⟶ B₂) (g₂ : B₂ ⟶ B₃) :
    S.tMap (𝟙 A) (g₁ ≫ g₂) = S.tMap (𝟙 A) g₁ ≫ S.tMap (𝟙 A) g₂ := by
  rw [S.tMap_comp, Category.id_comp]

def RightMonoidalStruct.leftTensor {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) (L : M) : M ⥤ M where
  obj X := S.tObj L X
  map f := S.tMap (𝟙 L) f
  map_id X := S.tMap_id L X
  map_comp f g := S.tMap_comp_right f g

def RightMonoidalStruct.rightTensor {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) (N : M) : M ⥤ M where
  obj X := S.tObj X N
  map f := S.tMap f (𝟙 N)
  map_id X := S.tMap_id X N
  map_comp f g := S.tMap_comp_left f g

def RightMonoidalStruct.IsOrdinaryMonoidal {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) : Prop :=
  (∀ L M' N : M, IsIso (S.γ L M' N)) ∧ (∀ A : M, IsIso (S.η A)) ∧ (∀ A : M, IsIso (S.ε A))

-- Opposite-reversed right-monoidal category M^{op, rev}
def RightMonoidalStruct.opRev {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) : RightMonoidalStruct Mᵒᵖ (op R) where
  tensor :=
    { obj := fun p => op (S.tObj (unop p.2) (unop p.1))
      map := fun f => (S.tMap f.2.unop f.1.unop).op
      map_id := fun p => by
        change (S.tMap (𝟙 (unop p.2)) (𝟙 (unop p.1))).op = _
        rw [S.tMap_id]; rfl
      map_comp := fun f g => by
        change (S.tMap (g.2.unop ≫ f.2.unop) (g.1.unop ≫ f.1.unop)).op =
          (S.tMap f.2.unop f.1.unop).op ≫ (S.tMap g.2.unop g.1.unop).op
        rw [← op_comp, S.tMap_comp] }
  γ L M' N := (S.γ (unop N) (unop M') (unop L)).op
  γ_nat' f g h := by
    apply Quiver.Hom.unop_inj
    dsimp
    exact (S.γ_nat h.unop g.unop f.unop).symm
  η A := (S.ε (unop A)).op
  η_nat' f := by
    apply Quiver.Hom.unop_inj
    dsimp
    exact (S.ε_nat f.unop).symm
  ε A := (S.η (unop A)).op
  ε_nat' f := by
    apply Quiver.Hom.unop_inj
    dsimp
    exact (S.η_nat f.unop).symm
  smc1' K L M' N := by
    apply Quiver.Hom.unop_inj
    dsimp
    have h := S.smc1 (unop N) (unop M') (unop L) (unop K)
    simpa [Category.assoc] using h
  smc2' M' N := by
    apply Quiver.Hom.unop_inj
    dsimp
    exact S.smc3 (unop N) (unop M')
  smc3' M' N := by
    apply Quiver.Hom.unop_inj
    dsimp
    exact S.smc2 (unop N) (unop M')
  smc4' M' N := by
    apply Quiver.Hom.unop_inj
    dsimp
    have h := S.smc4 (unop N) (unop M')
    simpa [Category.assoc] using h
  smc5 := by
    apply Quiver.Hom.unop_inj
    dsimp
    exact S.smc5

-- Canonical monad T, comonad Q, and distributive law chi (Lemma 2.6)
def canonicalMu {M : Type 1} [Category.{0} M] {R : M} (S : RightMonoidalStruct M R) (X : M) :
    S.tObj R (S.tObj R X) ⟶ S.tObj R X :=
  S.γ R R X ≫ S.tMap (S.ε R) (𝟙 X)

def canonicalDelta {M : Type 1} [Category.{0} M] {R : M} (S : RightMonoidalStruct M R) (X : M) :
    S.tObj X R ⟶ S.tObj (S.tObj X R) R :=
  S.tMap (𝟙 X) (S.η R) ≫ S.γ X R R

lemma smc6 {M : Type 1} [Category.{0} M] {R : M} (S : RightMonoidalStruct M R) :
    S.η R ≫ S.tMap (𝟙 R) (S.η R) ≫ S.γ R R R = S.η R ≫ S.tMap (S.η R) (𝟙 R) := by
  have h1 := S.η_nat (S.η R)
  have h2 := S.smc2 R R
  calc S.η R ≫ S.tMap (𝟙 R) (S.η R) ≫ S.γ R R R
      = (S.η R ≫ S.tMap (𝟙 R) (S.η R)) ≫ S.γ R R R := by rw [Category.assoc]
    _ = (S.η R ≫ S.η (S.tObj R R)) ≫ S.γ R R R := by rw [← h1]
    _ = S.η R ≫ (S.η (S.tObj R R) ≫ S.γ R R R) := by rw [Category.assoc]
    _ = S.η R ≫ S.tMap (S.η R) (𝟙 R) := by rw [h2]

lemma smc7 {M : Type 1} [Category.{0} M] {R : M} (S : RightMonoidalStruct M R) :
    S.γ R R R ≫ S.tMap (S.ε R) (𝟙 R) ≫ S.ε R = S.tMap (𝟙 R) (S.ε R) ≫ S.ε R := by
  have h1 := S.ε_nat (S.ε R)
  have h2 := S.smc3 R R
  calc S.γ R R R ≫ S.tMap (S.ε R) (𝟙 R) ≫ S.ε R
      = S.γ R R R ≫ S.ε (S.tObj R R) ≫ S.ε R := by rw [h1]
    _ = (S.γ R R R ≫ S.ε (S.tObj R R)) ≫ S.ε R := by rw [← Category.assoc]
    _ = S.tMap (𝟙 R) (S.ε R) ≫ S.ε R := by rw [h2]

def canonicalMonad {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) : CategoryTheory.Monad M where
  toFunctor := S.leftTensor R
  η :=
    { app := S.η
      naturality := fun _ _ f => S.η_nat f }
  μ :=
    { app := canonicalMu S
      naturality := fun X Y f => by
        dsimp [RightMonoidalStruct.leftTensor, canonicalMu]
        rw [← Category.assoc, S.γ_nat (𝟙 R) (𝟙 R) f, Category.assoc, Category.assoc, S.tMap_id,
          S.tMap_comp, S.tMap_comp, Category.id_comp, Category.comp_id,
          Category.comp_id, Category.id_comp] }
  assoc X := by
    dsimp [RightMonoidalStruct.leftTensor, canonicalMu]
    calc S.tMap (𝟙 R) (S.γ R R X ≫ S.tMap (S.ε R) (𝟙 X)) ≫ S.γ R R X ≫ S.tMap (S.ε R) (𝟙 X)
        = (S.tMap (𝟙 R) (S.γ R R X) ≫ S.tMap (𝟙 R) (S.tMap (S.ε R) (𝟙 X))) ≫
            S.γ R R X ≫ S.tMap (S.ε R) (𝟙 X) := by
          rw [S.tMap_comp_right]
      _ = S.tMap (𝟙 R) (S.γ R R X) ≫ (S.tMap (𝟙 R) (S.tMap (S.ε R) (𝟙 X)) ≫ S.γ R R X) ≫
            S.tMap (S.ε R) (𝟙 X) := by simp only [Category.assoc]
      _ = S.tMap (𝟙 R) (S.γ R R X) ≫ (S.γ R (S.tObj R R) X ≫
            S.tMap (S.tMap (𝟙 R) (S.ε R)) (𝟙 X)) ≫ S.tMap (S.ε R) (𝟙 X) := by
          rw [S.γ_nat (𝟙 R) (S.ε R) (𝟙 X)]
      _ = S.tMap (𝟙 R) (S.γ R R X) ≫ S.γ R (S.tObj R R) X ≫
            S.tMap (S.tMap (𝟙 R) (S.ε R) ≫ S.ε R) (𝟙 X) := by
          simp only [Category.assoc, S.tMap_comp, Category.id_comp]
      _ = S.tMap (𝟙 R) (S.γ R R X) ≫ S.γ R (S.tObj R R) X ≫
            S.tMap (S.γ R R R ≫ S.tMap (S.ε R) (𝟙 R) ≫ S.ε R) (𝟙 X) := by
          rw [← smc7 S]
      _ = (S.tMap (𝟙 R) (S.γ R R X) ≫ S.γ R (S.tObj R R) X ≫ S.tMap (S.γ R R R) (𝟙 X)) ≫
            S.tMap (S.tMap (S.ε R) (𝟙 R)) (𝟙 X) ≫ S.tMap (S.ε R) (𝟙 X) := by
          simp only [S.tMap_comp_left, Category.assoc]
      _ = (S.γ R R (S.tObj R X) ≫ S.γ (S.tObj R R) R X) ≫
            S.tMap (S.tMap (S.ε R) (𝟙 R)) (𝟙 X) ≫ S.tMap (S.ε R) (𝟙 X) := by
          rw [S.smc1 R R R X]
      _ = S.γ R R (S.tObj R X) ≫ (S.γ (S.tObj R R) R X ≫
            S.tMap (S.tMap (S.ε R) (𝟙 R)) (𝟙 X)) ≫ S.tMap (S.ε R) (𝟙 X) := by
          simp only [Category.assoc]
      _ = S.γ R R (S.tObj R X) ≫ (S.tMap (S.ε R) (S.tMap (𝟙 R) (𝟙 X)) ≫ S.γ R R X) ≫
            S.tMap (S.ε R) (𝟙 X) := by
          rw [← S.γ_nat (S.ε R) (𝟙 R) (𝟙 X)]
      _ = (S.γ R R (S.tObj R X) ≫ S.tMap (S.ε R) (𝟙 (S.tObj R X))) ≫
            S.γ R R X ≫ S.tMap (S.ε R) (𝟙 X) := by
          rw [S.tMap_id]; simp only [Category.assoc]
  left_unit X := by
    dsimp [RightMonoidalStruct.leftTensor, canonicalMu]
    rw [← Category.assoc, S.smc2 R X, S.tMap_comp, Category.id_comp, S.smc5, S.tMap_id]
  right_unit X := by
    dsimp [RightMonoidalStruct.leftTensor, canonicalMu]
    exact S.smc4 R X

def canonicalComonad {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) : CategoryTheory.Comonad M where
  toFunctor := S.rightTensor R
  ε :=
    { app := S.ε
      naturality := fun _ _ f => S.ε_nat f }
  δ :=
    { app := canonicalDelta S
      naturality := fun X Y f => by
        dsimp [RightMonoidalStruct.rightTensor, canonicalDelta]
        rw [← Category.assoc, S.tMap_comp, Category.id_comp, Category.comp_id]
        have h1 : S.tMap f (S.η R) = S.tMap (𝟙 X) (S.η R) ≫ S.tMap f (S.tMap (𝟙 R) (𝟙 R)) := by
          rw [S.tMap_id, S.tMap_comp, Category.id_comp, Category.comp_id]
        rw [h1, Category.assoc, S.γ_nat f (𝟙 R) (𝟙 R), ← Category.assoc] }
  coassoc X := by
    dsimp [RightMonoidalStruct.rightTensor, canonicalDelta]
    calc (S.tMap (𝟙 X) (S.η R) ≫ S.γ X R R) ≫
            S.tMap (S.tMap (𝟙 X) (S.η R) ≫ S.γ X R R) (𝟙 R)
        = S.tMap (𝟙 X) (S.η R) ≫ (S.γ X R R ≫ S.tMap (S.tMap (𝟙 X) (S.η R)) (𝟙 R)) ≫
            S.tMap (S.γ X R R) (𝟙 R) := by
          rw [S.tMap_comp_left]; simp only [Category.assoc]
      _ = S.tMap (𝟙 X) (S.η R) ≫ (S.tMap (𝟙 X) (S.tMap (S.η R) (𝟙 R)) ≫
            S.γ X (S.tObj R R) R) ≫ S.tMap (S.γ X R R) (𝟙 R) := by
          rw [← S.γ_nat (𝟙 X) (S.η R) (𝟙 R)]
      _ = S.tMap (𝟙 X) (S.η R ≫ S.tMap (S.η R) (𝟙 R)) ≫
            S.γ X (S.tObj R R) R ≫ S.tMap (S.γ X R R) (𝟙 R) := by
          rw [S.tMap_comp_right]; simp only [Category.assoc]
      _ = S.tMap (𝟙 X) (S.η R ≫ S.tMap (𝟙 R) (S.η R) ≫ S.γ R R R) ≫
            S.γ X (S.tObj R R) R ≫ S.tMap (S.γ X R R) (𝟙 R) := by
          rw [← smc6 S]
      _ = S.tMap (𝟙 X) (S.η R) ≫ S.tMap (𝟙 X) (S.tMap (𝟙 R) (S.η R)) ≫
            (S.tMap (𝟙 X) (S.γ R R R) ≫ S.γ X (S.tObj R R) R ≫ S.tMap (S.γ X R R) (𝟙 R)) := by
          simp only [S.tMap_comp_right, Category.assoc]
      _ = S.tMap (𝟙 X) (S.η R) ≫ S.tMap (𝟙 X) (S.tMap (𝟙 R) (S.η R)) ≫
            (S.γ X R (S.tObj R R) ≫ S.γ (S.tObj X R) R R) := by
          rw [S.smc1 X R R R]
      _ = S.tMap (𝟙 X) (S.η R) ≫ (S.tMap (𝟙 X) (S.tMap (𝟙 R) (S.η R)) ≫
            S.γ X R (S.tObj R R)) ≫ S.γ (S.tObj X R) R R := by
          simp only [Category.assoc]
      _ = S.tMap (𝟙 X) (S.η R) ≫ (S.γ X R R ≫ S.tMap (S.tMap (𝟙 X) (𝟙 R)) (S.η R)) ≫
            S.γ (S.tObj X R) R R := by
          rw [S.γ_nat (𝟙 X) (𝟙 R) (S.η R)]
      _ = (S.tMap (𝟙 X) (S.η R) ≫ S.γ X R R) ≫
            S.tMap (𝟙 (S.tObj X R)) (S.η R) ≫ S.γ (S.tObj X R) R R := by
          rw [S.tMap_id]; simp only [Category.assoc]
  left_counit X := by
    dsimp [RightMonoidalStruct.rightTensor, canonicalDelta]
    rw [Category.assoc, S.smc3 X R, S.tMap_comp, Category.id_comp, S.smc5, S.tMap_id]
  right_counit X := by
    dsimp [RightMonoidalStruct.rightTensor, canonicalDelta]
    rw [Category.assoc]
    exact S.smc4 X R

structure MonadOn {C : Type 1} [Category.{0} C] (T : C ⥤ C) where
  η : 𝟭 C ⟶ T
  μ : T ⋙ T ⟶ T
  assoc : ∀ X : C, T.map (μ.app X) ≫ μ.app X = μ.app (T.obj X) ≫ μ.app X
  left_unit : ∀ X : C, η.app (T.obj X) ≫ μ.app X = 𝟙 (T.obj X)
  right_unit : ∀ X : C, T.map (η.app X) ≫ μ.app X = 𝟙 (T.obj X)

def MonadOn.toMonad {C : Type 1} [Category.{0} C] {T : C ⥤ C} (M' : MonadOn T) :
    CategoryTheory.Monad C where
  toFunctor := T
  η := M'.η
  μ := M'.μ
  assoc := M'.assoc
  left_unit := M'.left_unit
  right_unit := M'.right_unit

structure ComonadOn {C : Type 1} [Category.{0} C] (Q : C ⥤ C) where
  ε : Q ⟶ 𝟭 C
  δ : Q ⟶ Q ⋙ Q
  coassoc : ∀ X : C, δ.app X ≫ Q.map (δ.app X) = δ.app X ≫ δ.app (Q.obj X)
  left_counit : ∀ X : C, δ.app X ≫ ε.app (Q.obj X) = 𝟙 (Q.obj X)
  right_counit : ∀ X : C, δ.app X ≫ Q.map (ε.app X) = 𝟙 (Q.obj X)

def ComonadOn.toComonad {C : Type 1} [Category.{0} C] {Q : C ⥤ C} (W : ComonadOn Q) :
    CategoryTheory.Comonad C where
  toFunctor := Q
  ε := W.ε
  δ := W.δ
  coassoc := W.coassoc
  left_counit := W.left_counit
  right_counit := W.right_counit

structure MixedDistLaw {M : Type 1} [Category.{0} M]
    (T : CategoryTheory.Monad M) (Q : CategoryTheory.Comonad M) where
  χ : Q.toFunctor ⋙ T.toFunctor ⟶ T.toFunctor ⋙ Q.toFunctor
  mul_law : ∀ X : M,
    T.map (χ.app X) ≫ χ.app (T.obj X) ≫ Q.map (T.μ.app X) = T.μ.app (Q.obj X) ≫ χ.app X
  comul_law : ∀ X : M,
    T.map (Q.δ.app X) ≫ χ.app (Q.obj X) ≫ Q.map (χ.app X) = χ.app X ≫ Q.δ.app (T.obj X)
  unit_law : ∀ X : M,
    T.η.app (Q.obj X) ≫ χ.app X = Q.map (T.η.app X)
  counit_law : ∀ X : M,
    χ.app X ≫ Q.ε.app (T.obj X) = T.map (Q.ε.app X)

-- Claim 1: Lemma 2.6
def claim_1 : Prop :=
  ∀ (M : Type 1) [Category.{0} M] (R : M) (S : RightMonoidalStruct M R),
    ∃ (T : MonadOn (S.leftTensor R)) (Q : ComonadOn (S.rightTensor R))
      (D : MixedDistLaw T.toMonad Q.toComonad),
      (∀ X, T.η.app X = S.η X) ∧
      (∀ X, T.μ.app X = S.γ R R X ≫ S.tMap (S.ε R) (𝟙 X)) ∧
      (∀ X, Q.ε.app X = S.ε X) ∧
      (∀ X, Q.δ.app X = S.tMap (𝟙 X) (S.η R) ≫ S.γ X R R) ∧
      (∀ X, D.χ.app X = S.γ R X R)

theorem prove_claim_1 : claim_1 := by
  intro M _ R S
  let T0 : MonadOn (S.leftTensor R) :=
    ⟨(canonicalMonad S).η, (canonicalMonad S).μ,
     (canonicalMonad S).assoc, (canonicalMonad S).left_unit, (canonicalMonad S).right_unit⟩
  let Q0 : ComonadOn (S.rightTensor R) :=
    ⟨(canonicalComonad S).ε, (canonicalComonad S).δ,
     (canonicalComonad S).coassoc, (canonicalComonad S).left_counit, (canonicalComonad S).right_counit⟩
  let D0 : MixedDistLaw T0.toMonad Q0.toComonad :=
    { χ :=
        { app := fun X => S.γ R X R
          naturality := fun X Y f => by
            dsimp [T0, Q0, MonadOn.toMonad, ComonadOn.toComonad,
              RightMonoidalStruct.leftTensor, RightMonoidalStruct.rightTensor]
            exact S.γ_nat (𝟙 R) f (𝟙 R) }
      mul_law := fun X => by
        dsimp [T0, Q0, MonadOn.toMonad, ComonadOn.toComonad, canonicalMonad, canonicalComonad,
          RightMonoidalStruct.leftTensor, RightMonoidalStruct.rightTensor, canonicalMu]
        calc S.tMap (𝟙 R) (S.γ R X R) ≫ S.γ R (S.tObj R X) R ≫
              S.tMap (S.γ R R X ≫ S.tMap (S.ε R) (𝟙 X)) (𝟙 R)
            = (S.tMap (𝟙 R) (S.γ R X R) ≫ S.γ R (S.tObj R X) R ≫ S.tMap (S.γ R R X) (𝟙 R)) ≫
                S.tMap (S.tMap (S.ε R) (𝟙 X)) (𝟙 R) := by
              rw [S.tMap_comp_left]; simp only [Category.assoc]
          _ = (S.γ R R (S.tObj X R) ≫ S.γ (S.tObj R R) X R) ≫
                S.tMap (S.tMap (S.ε R) (𝟙 X)) (𝟙 R) := by
              rw [S.smc1 R R X R]
          _ = S.γ R R (S.tObj X R) ≫ (S.γ (S.tObj R R) X R ≫
                S.tMap (S.tMap (S.ε R) (𝟙 X)) (𝟙 R)) := by
              simp only [Category.assoc]
          _ = S.γ R R (S.tObj X R) ≫ S.tMap (S.ε R) (S.tMap (𝟙 X) (𝟙 R)) ≫ S.γ R X R := by
              rw [← S.γ_nat (S.ε R) (𝟙 X) (𝟙 R)]
          _ = (S.γ R R (S.tObj X R) ≫ S.tMap (S.ε R) (𝟙 (S.tObj X R))) ≫ S.γ R X R := by
              rw [S.tMap_id]; simp only [Category.assoc]
      comul_law := fun X => by
        dsimp [T0, Q0, MonadOn.toMonad, ComonadOn.toComonad, canonicalMonad, canonicalComonad,
          RightMonoidalStruct.leftTensor, RightMonoidalStruct.rightTensor, canonicalDelta]
        calc S.tMap (𝟙 R) (S.tMap (𝟙 X) (S.η R) ≫ S.γ X R R) ≫ S.γ R (S.tObj X R) R ≫
              S.tMap (S.γ R X R) (𝟙 R)
            = S.tMap (𝟙 R) (S.tMap (𝟙 X) (S.η R)) ≫
                (S.tMap (𝟙 R) (S.γ X R R) ≫ S.γ R (S.tObj X R) R ≫ S.tMap (S.γ R X R) (𝟙 R)) := by
              rw [S.tMap_comp_right]; simp only [Category.assoc]
          _ = S.tMap (𝟙 R) (S.tMap (𝟙 X) (S.η R)) ≫
                (S.γ R X (S.tObj R R) ≫ S.γ (S.tObj R X) R R) := by
              rw [S.smc1 R X R R]
          _ = (S.tMap (𝟙 R) (S.tMap (𝟙 X) (S.η R)) ≫ S.γ R X (S.tObj R R)) ≫
                S.γ (S.tObj R X) R R := by
              simp only [Category.assoc]
          _ = (S.γ R X R ≫ S.tMap (S.tMap (𝟙 R) (𝟙 X)) (S.η R)) ≫ S.γ (S.tObj R X) R R := by
              rw [S.γ_nat (𝟙 R) (𝟙 X) (S.η R)]
          _ = S.γ R X R ≫ S.tMap (𝟙 (S.tObj R X)) (S.η R) ≫ S.γ (S.tObj R X) R R := by
              rw [S.tMap_id]; simp only [Category.assoc]
      unit_law := fun X => by
        dsimp [T0, Q0, MonadOn.toMonad, ComonadOn.toComonad, canonicalMonad, canonicalComonad,
          RightMonoidalStruct.leftTensor, RightMonoidalStruct.rightTensor]
        exact S.smc2 X R
      counit_law := fun X => by
        dsimp [T0, Q0, MonadOn.toMonad, ComonadOn.toComonad, canonicalMonad, canonicalComonad,
          RightMonoidalStruct.leftTensor, RightMonoidalStruct.rightTensor]
        exact S.smc3 R X }
  exact ⟨T0, Q0, D0, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

-- Right-(op)monoidal functors and (co)monad morphisms (Def 2.2, Lemma 2.7)
structure RightMonoidalFunctor {M N : Type 1} [Category.{0} M] [Category.{0} N]
    {RM : M} {RN : N} (SM : RightMonoidalStruct M RM) (SN : RightMonoidalStruct N RN) where
  F : M ⥤ N
  F2 : ∀ X Y : M, SN.tObj (F.obj X) (F.obj Y) ⟶ F.obj (SM.tObj X Y)
  F2_nat : ∀ {X X' Y Y' : M} (f : X ⟶ X') (g : Y ⟶ Y'),
    SN.tMap (F.map f) (F.map g) ≫ F2 X' Y' = F2 X Y ≫ F.map (SM.tMap f g)
  F0 : RN ⟶ F.obj RM
  smf1 : ∀ X Y Z : M,
    SN.γ (F.obj X) (F.obj Y) (F.obj Z) ≫ SN.tMap (F2 X Y) (𝟙 (F.obj Z)) ≫ F2 (SM.tObj X Y) Z =
      SN.tMap (𝟙 (F.obj X)) (F2 Y Z) ≫ F2 X (SM.tObj Y Z) ≫ F.map (SM.γ X Y Z)
  smf2 : ∀ X : M,
    SN.η (F.obj X) ≫ SN.tMap F0 (𝟙 (F.obj X)) ≫ F2 RM X = F.map (SM.η X)
  smf3 : ∀ X : M,
    SN.tMap (𝟙 (F.obj X)) F0 ≫ F2 X RM ≫ F.map (SM.ε X) = SN.ε (F.obj X)

structure RightOpmonoidalFunctor {M N : Type 1} [Category.{0} M] [Category.{0} N]
    {RM : M} {RN : N} (SM : RightMonoidalStruct M RM) (SN : RightMonoidalStruct N RN) where
  F : M ⥤ N
  F2 : ∀ X Y : M, F.obj (SM.tObj X Y) ⟶ SN.tObj (F.obj X) (F.obj Y)
  F2_nat : ∀ {X X' Y Y' : M} (f : X ⟶ X') (g : Y ⟶ Y'),
    F.map (SM.tMap f g) ≫ F2 X' Y' = F2 X Y ≫ SN.tMap (F.map f) (F.map g)
  F0 : F.obj RM ⟶ RN
  opsmf1 : ∀ X Y Z : M,
    F.map (SM.γ X Y Z) ≫ F2 (SM.tObj X Y) Z ≫ SN.tMap (F2 X Y) (𝟙 (F.obj Z)) =
      F2 X (SM.tObj Y Z) ≫ SN.tMap (𝟙 (F.obj X)) (F2 Y Z) ≫ SN.γ (F.obj X) (F.obj Y) (F.obj Z)
  opsmf2 : ∀ X : M,
    F.map (SM.η X) ≫ F2 RM X ≫ SN.tMap F0 (𝟙 (F.obj X)) = SN.η (F.obj X)
  opsmf3 : ∀ X : M,
    F2 X RM ≫ SN.tMap (𝟙 (F.obj X)) F0 ≫ SN.ε (F.obj X) = F.map (SM.ε X)

structure MonadMorphism {M N : Type 1} [Category.{0} M] [Category.{0} N]
    (TM : CategoryTheory.Monad M) (TN : CategoryTheory.Monad N) where
  F : M ⥤ N
  φ : F ⋙ TN.toFunctor ⟶ TM.toFunctor ⋙ F
  mul_comp : ∀ X : M,
    TN.map (φ.app X) ≫ φ.app (TM.obj X) ≫ F.map (TM.μ.app X) = TN.μ.app (F.obj X) ≫ φ.app X
  unit_comp : ∀ X : M,
    TN.η.app (F.obj X) ≫ φ.app X = F.map (TM.η.app X)

structure ComonadMorphism {M N : Type 1} [Category.{0} M] [Category.{0} N]
    (QM : CategoryTheory.Comonad M) (QN : CategoryTheory.Comonad N) where
  F : M ⥤ N
  ψ : QM.toFunctor ⋙ F ⟶ F ⋙ QN.toFunctor
  comul_comp : ∀ X : M,
    ψ.app X ≫ QN.δ.app (F.obj X) = F.map (QM.δ.app X) ≫ ψ.app (QM.obj X) ≫ QN.map (ψ.app X)
  counit_comp : ∀ X : M,
    ψ.app X ≫ QN.ε.app (F.obj X) = F.map (QM.ε.app X)

def monadMorOfRightMonoidal {M N : Type 1} [Category.{0} M] [Category.{0} N]
    {RM : M} {RN : N} {SM : RightMonoidalStruct M RM} {SN : RightMonoidalStruct N RN}
    (G : RightMonoidalFunctor SM SN) :
    MonadMorphism (canonicalMonad SM) (canonicalMonad SN) where
  F := G.F
  φ :=
    { app := fun X => SN.tMap G.F0 (𝟙 (G.F.obj X)) ≫ G.F2 RM X
      naturality := fun X Y f => by
        dsimp [canonicalMonad, RightMonoidalStruct.leftTensor]
        rw [← Category.assoc, SN.tMap_comp, Category.id_comp, Category.comp_id]
        have h1 : SN.tMap G.F0 (G.F.map f) =
            SN.tMap G.F0 (𝟙 (G.F.obj X)) ≫ SN.tMap (𝟙 (G.F.obj RM)) (G.F.map f) := by
          rw [SN.tMap_comp, Category.comp_id, Category.id_comp]
        rw [h1, Category.assoc]
        have h2 := G.F2_nat (𝟙 RM) f
        rw [G.F.map_id] at h2
        rw [h2, ← Category.assoc] }
  mul_comp X := by
    dsimp [canonicalMonad, RightMonoidalStruct.leftTensor, canonicalMu]
    have hF0 : SN.tMap (𝟙 RN) (SN.tMap G.F0 (𝟙 (G.F.obj X))) ≫
        SN.tMap (𝟙 RN) (G.F2 RM X) =
        SN.tMap (𝟙 RN) (SN.tMap G.F0 (𝟙 (G.F.obj X)) ≫ G.F2 RM X) := by
      rw [SN.tMap_comp, Category.id_comp]
    rw [← hF0, Category.assoc]
    have hstep1 : SN.tMap (𝟙 RN) (G.F2 RM X) ≫
        SN.tMap G.F0 (𝟙 (G.F.obj (SM.tObj RM X))) =
        SN.tMap G.F0 (𝟙 (SN.tObj (G.F.obj RM) (G.F.obj X))) ≫
        SN.tMap (𝟙 (G.F.obj RM)) (G.F2 RM X) := by
      rw [SN.tMap_comp, SN.tMap_comp, Category.id_comp, Category.comp_id,
        Category.comp_id, Category.id_comp]
    calc SN.tMap (𝟙 RN) (SN.tMap G.F0 (𝟙 (G.F.obj X))) ≫
          SN.tMap (𝟙 RN) (G.F2 RM X) ≫
          (SN.tMap G.F0 (𝟙 (G.F.obj (SM.tObj RM X))) ≫ G.F2 RM (SM.tObj RM X)) ≫
          G.F.map (SM.γ RM RM X ≫ SM.tMap (SM.ε RM) (𝟙 X))
        = SN.tMap (𝟙 RN) (SN.tMap G.F0 (𝟙 (G.F.obj X))) ≫
          SN.tMap G.F0 (𝟙 (SN.tObj (G.F.obj RM) (G.F.obj X))) ≫
          (SN.tMap (𝟙 (G.F.obj RM)) (G.F2 RM X) ≫ G.F2 RM (SM.tObj RM X) ≫
            G.F.map (SM.γ RM RM X)) ≫ G.F.map (SM.tMap (SM.ε RM) (𝟙 X)) := by
          rw [G.F.map_comp, ← Category.assoc, ← Category.assoc, ← Category.assoc]
          simp only [Category.assoc]
          congr 1
          rw [← Category.assoc, hstep1, Category.assoc]
      _ = SN.tMap G.F0 (SN.tMap G.F0 (𝟙 (G.F.obj X))) ≫
          (SN.γ (G.F.obj RM) (G.F.obj RM) (G.F.obj X) ≫
            SN.tMap (G.F2 RM RM) (𝟙 (G.F.obj X)) ≫ G.F2 (SM.tObj RM RM) X) ≫
          G.F.map (SM.tMap (SM.ε RM) (𝟙 X)) := by
          rw [← G.smf1 RM RM X]
          have hmerge : SN.tMap (𝟙 RN) (SN.tMap G.F0 (𝟙 (G.F.obj X))) ≫
              SN.tMap G.F0 (𝟙 (SN.tObj (G.F.obj RM) (G.F.obj X))) =
              SN.tMap G.F0 (SN.tMap G.F0 (𝟙 (G.F.obj X))) := by
            rw [SN.tMap_comp, Category.id_comp, Category.comp_id]
          rw [← Category.assoc, hmerge, Category.assoc]
      _ = SN.γ RN RN (G.F.obj X) ≫
          SN.tMap (SN.tMap G.F0 G.F0) (𝟙 (G.F.obj X)) ≫
          SN.tMap (G.F2 RM RM) (𝟙 (G.F.obj X)) ≫
          (G.F2 (SM.tObj RM RM) X ≫ G.F.map (SM.tMap (SM.ε RM) (𝟙 X))) := by
          simp only [← Category.assoc]
          have hγ := SN.γ_nat G.F0 G.F0 (𝟙 (G.F.obj X))
          simp only [Category.assoc] at hγ ⊢
          rw [← Category.assoc, hγ]; simp only [Category.assoc]
      _ = SN.γ RN RN (G.F.obj X) ≫
          SN.tMap (SN.tMap G.F0 G.F0 ≫ G.F2 RM RM ≫ G.F.map (SM.ε RM)) (𝟙 (G.F.obj X)) ≫
          G.F2 RM X := by
          have hnat := G.F2_nat (SM.ε RM) (𝟙 X)
          rw [G.F.map_id] at hnat
          rw [← hnat]
          simp only [← Category.assoc]
          congr 1
          simp only [Category.assoc, SN.tMap_comp, Category.id_comp]
      _ = SN.γ RN RN (G.F.obj X) ≫
          SN.tMap (SN.tMap G.F0 (𝟙 RN) ≫ SN.tMap (𝟙 (G.F.obj RM)) G.F0 ≫
            G.F2 RM RM ≫ G.F.map (SM.ε RM)) (𝟙 (G.F.obj X)) ≫
          G.F2 RM X := by
          have hsplit : SN.tMap G.F0 G.F0 =
              SN.tMap G.F0 (𝟙 RN) ≫ SN.tMap (𝟙 (G.F.obj RM)) G.F0 := by
            rw [SN.tMap_comp, Category.comp_id, Category.id_comp]
          rw [hsplit]; simp only [Category.assoc]
      _ = SN.γ RN RN (G.F.obj X) ≫
          SN.tMap (SN.tMap G.F0 (𝟙 RN) ≫ SN.ε (G.F.obj RM)) (𝟙 (G.F.obj X)) ≫
          G.F2 RM X := by
          rw [G.smf3 RM]
      _ = SN.γ RN RN (G.F.obj X) ≫
          SN.tMap (SN.ε RN ≫ G.F0) (𝟙 (G.F.obj X)) ≫ G.F2 RM X := by
          rw [SN.ε_nat G.F0]
      _ = (SN.γ RN RN (G.F.obj X) ≫ SN.tMap (SN.ε RN) (𝟙 (G.F.obj X))) ≫
          SN.tMap G.F0 (𝟙 (G.F.obj X)) ≫ G.F2 RM X := by
          rw [SN.tMap_comp_left]; simp only [Category.assoc]
  unit_comp X := by
    dsimp [canonicalMonad, RightMonoidalStruct.leftTensor]
    exact G.smf2 X

def comonadMorOfRightOpmonoidal {M N : Type 1} [Category.{0} M] [Category.{0} N]
    {RM : M} {RN : N} {SM : RightMonoidalStruct M RM} {SN : RightMonoidalStruct N RN}
    (G : RightOpmonoidalFunctor SM SN) :
    ComonadMorphism (canonicalComonad SM) (canonicalComonad SN) where
  F := G.F
  ψ :=
    { app := fun X => G.F2 X RM ≫ SN.tMap (𝟙 (G.F.obj X)) G.F0
      naturality := fun X Y f => by
        dsimp [canonicalComonad, RightMonoidalStruct.rightTensor]
        have h1 := G.F2_nat f (𝟙 RM)
        rw [G.F.map_id] at h1
        rw [← Category.assoc, h1, Category.assoc, SN.tMap_comp, Category.comp_id, Category.id_comp]
        have h2 : SN.tMap (G.F.map f) G.F0 =
            SN.tMap (𝟙 (G.F.obj X)) G.F0 ≫ SN.tMap (G.F.map f) (𝟙 RN) := by
          rw [SN.tMap_comp, Category.id_comp, Category.comp_id]
        rw [h2, ← Category.assoc] }
  comul_comp X := by
    dsimp [canonicalComonad, RightMonoidalStruct.rightTensor, canonicalDelta]
    let hGop : RightMonoidalFunctor SM.opRev SN.opRev :=
      { F := G.F.op
        F2 := fun A B => (G.F2 (unop B) (unop A)).op
        F2_nat := fun f g => by
          apply Quiver.Hom.unop_inj; dsimp [RightMonoidalStruct.opRev, RightMonoidalStruct.tMap, RightMonoidalStruct.tObj]
          exact (G.F2_nat g.unop f.unop).symm
        F0 := G.F0.op
        smf1 := fun A B C => by
          apply Quiver.Hom.unop_inj; dsimp [RightMonoidalStruct.opRev, RightMonoidalStruct.tMap, RightMonoidalStruct.tObj]
          simpa [Category.assoc] using (G.opsmf1 (unop C) (unop B) (unop A)).symm
        smf2 := fun A => by
          apply Quiver.Hom.unop_inj; dsimp [RightMonoidalStruct.opRev, RightMonoidalStruct.tMap, RightMonoidalStruct.tObj]
          simpa [Category.assoc] using G.opsmf3 (unop A)
        smf3 := fun A => by
          apply Quiver.Hom.unop_inj; dsimp [RightMonoidalStruct.opRev, RightMonoidalStruct.tMap, RightMonoidalStruct.tObj]
          simpa [Category.assoc] using G.opsmf2 (unop A) }
    have hmul := (monadMorOfRightMonoidal hGop).mul_comp (op X)
    have hunop := congrArg Quiver.Hom.unop hmul
    rw [SN.tMap_comp_left]
    simpa [monadMorOfRightMonoidal, hGop, canonicalMonad, canonicalMu, RightMonoidalStruct.opRev,
      RightMonoidalStruct.leftTensor, RightMonoidalStruct.tMap, RightMonoidalStruct.tObj,
      Category.assoc] using hunop.symm
  counit_comp X := by
    dsimp [canonicalComonad, RightMonoidalStruct.rightTensor]
    rw [Category.assoc]
    exact G.opsmf3 X

def IsMonadMorphismOn {M N : Type 1} [Category.{0} M] [Category.{0} N]
    (TM : CategoryTheory.Monad M) (TN : CategoryTheory.Monad N)
    (F : M ⥤ N) (φ : ∀ X : M, TN.obj (F.obj X) ⟶ F.obj (TM.obj X)) : Prop :=
  (∀ {X Y : M} (f : X ⟶ Y), TN.map (F.map f) ≫ φ Y = φ X ≫ F.map (TM.map f)) ∧
  (∀ X : M, TN.map (φ X) ≫ φ (TM.obj X) ≫ F.map (TM.μ.app X) = TN.μ.app (F.obj X) ≫ φ X) ∧
  (∀ X : M, TN.η.app (F.obj X) ≫ φ X = F.map (TM.η.app X))

def IsComonadMorphismOn {M N : Type 1} [Category.{0} M] [Category.{0} N]
    (QM : CategoryTheory.Comonad M) (QN : CategoryTheory.Comonad N)
    (F : M ⥤ N) (ψ : ∀ X : M, F.obj (QM.obj X) ⟶ QN.obj (F.obj X)) : Prop :=
  (∀ {X Y : M} (f : X ⟶ Y), F.map (QM.map f) ≫ ψ Y = ψ X ≫ QN.map (F.map f)) ∧
  (∀ X : M, ψ X ≫ QN.δ.app (F.obj X) = F.map (QM.δ.app X) ≫ ψ (QM.obj X) ≫ QN.map (ψ X)) ∧
  (∀ X : M, ψ X ≫ QN.ε.app (F.obj X) = F.map (QM.ε.app X))

-- Claim 2: Lemma 2.7
def claim_2 : Prop :=
  (∀ (M N : Type 1) [Category.{0} M] [Category.{0} N] {RM : M} {RN : N}
    (SM : RightMonoidalStruct M RM) (SN : RightMonoidalStruct N RN)
    (G : RightMonoidalFunctor SM SN),
    IsMonadMorphismOn (canonicalMonad SM) (canonicalMonad SN) G.F
      (fun X => SN.tMap G.F0 (𝟙 (G.F.obj X)) ≫ G.F2 RM X)) ∧
  (∀ (M N : Type 1) [Category.{0} M] [Category.{0} N] {RM : M} {RN : N}
    (SM : RightMonoidalStruct M RM) (SN : RightMonoidalStruct N RN)
    (G : RightOpmonoidalFunctor SM SN),
    IsComonadMorphismOn (canonicalComonad SM) (canonicalComonad SN) G.F
      (fun X => G.F2 X RM ≫ SN.tMap (𝟙 (G.F.obj X)) G.F0))

theorem prove_claim_2 : claim_2 := by
  refine ⟨fun M N _ _ RM RN SM SN G => ?_, fun M N _ _ RM RN SM SN G => ?_⟩
  · let Φ := monadMorOfRightMonoidal G
    exact ⟨fun f => Φ.φ.naturality f, Φ.mul_comp, Φ.unit_comp⟩
  · let Ψ := comonadMorOfRightOpmonoidal G
    exact ⟨fun f => Ψ.ψ.naturality f, Ψ.comul_comp, Ψ.counit_comp⟩

-- ============================================================
-- Section 4: E-objects, (m, n)-type E-objects, Lemma 4.1 & 4.2
-- ============================================================

structure EObj {M : Type 1} [Category.{0} M] {R : M} (S : RightMonoidalStruct M R) : Type 1 where
  obj : M
  act : End R →* End obj

structure EObjHom {M : Type 1} [Category.{0} M] {R : M} {S : RightMonoidalStruct M R}
    (X Y : EObj S) : Type 0 where
  hom : X.obj ⟶ Y.obj
  comm : ∀ r : End R, (X.act r).asHom ≫ hom = hom ≫ (Y.act r).asHom

lemma EObjHom.ext {M : Type 1} [Category.{0} M] {R : M} {S : RightMonoidalStruct M R}
    {X Y : EObj S} {f g : EObjHom X Y} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

instance instCategoryEObj {M : Type 1} [Category.{0} M] {R : M} (S : RightMonoidalStruct M R) :
    Category.{0} (EObj S) where
  Hom := EObjHom
  id X := ⟨𝟙 X.obj, fun r => by rw [Category.comp_id, Category.id_comp]⟩
  comp f g := ⟨f.hom ≫ g.hom, fun r => by rw [← Category.assoc, f.comm, Category.assoc, g.comm, ← Category.assoc]⟩
  id_comp _ := EObjHom.ext (Category.id_comp _)
  comp_id _ := EObjHom.ext (Category.comp_id _)
  assoc _ _ _ := EObjHom.ext (Category.assoc _ _ _)

def forgetEObj {M : Type 1} [Category.{0} M] {R : M} (S : RightMonoidalStruct M R) :
    EObj S ⥤ M where
  obj X := X.obj
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

def unitEObj {M : Type 1} [Category.{0} M] {R : M} (S : RightMonoidalStruct M R) : EObj S where
  obj := R
  act := MonoidHom.id (End R)

structure MultiEObj {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) (obj : M) (m n : ℕ) : Type 0 where
  leftAct : Fin m → (End R →* End obj)
  rightAct : Fin n → ((End R)ᵐᵒᵖ →* End obj)
  left_comm : ∀ (i j : Fin m), i ≠ j → ∀ r s,
    (leftAct i r).asHom ≫ (leftAct j s).asHom = (leftAct j s).asHom ≫ (leftAct i r).asHom
  right_comm : ∀ (i j : Fin n), i ≠ j → ∀ r s,
    (rightAct i r).asHom ≫ (rightAct j s).asHom = (rightAct j s).asHom ≫ (rightAct i r).asHom
  left_right_comm : ∀ (i : Fin m) (j : Fin n) r s,
    (leftAct i r).asHom ≫ (rightAct j s).asHom = (rightAct j s).asHom ≫ (leftAct i r).asHom

def rho1 {M : Type 1} [Category.{0} M] {R : M} (S : RightMonoidalStruct M R)
    (K L : M) (r : End R) : S.tObj K L ⟶ S.tObj K L :=
  S.tMap (𝟙 K) (S.η L) ≫ S.tMap (𝟙 K) (S.tMap r.asHom (𝟙 L)) ≫
    S.γ K R L ≫ S.tMap (S.ε K) (𝟙 L)

lemma rho1_nat {M : Type 1} [Category.{0} M] {R : M} (S : RightMonoidalStruct M R)
    {K K' L L' : M} (f : K ⟶ K') (g : L ⟶ L') (r : End R) :
    rho1 S K L r ≫ S.tMap f g = S.tMap f g ≫ rho1 S K' L' r := by
  dsimp [rho1]
  simp only [Category.assoc]
  have h1 : S.tMap (𝟙 K) (S.η L) ≫ S.tMap (𝟙 K) (S.tMap r.asHom (𝟙 L)) ≫
      S.γ K R L ≫ S.tMap (S.ε K) (𝟙 L) ≫ S.tMap f g =
      S.tMap (𝟙 K) (S.η L) ≫ S.tMap (𝟙 K) (S.tMap r.asHom (𝟙 L)) ≫
      S.γ K R L ≫ S.tMap (S.tMap f (𝟙 R)) g ≫ S.tMap (S.ε K') (𝟙 L') := by
    congr 1; congr 1; congr 1
    rw [S.tMap_comp, S.tMap_comp, Category.id_comp, Category.comp_id, S.ε_nat f]
  calc S.tMap (𝟙 K) (S.η L) ≫ S.tMap (𝟙 K) (S.tMap r.asHom (𝟙 L)) ≫
        S.γ K R L ≫ S.tMap (S.ε K) (𝟙 L) ≫ S.tMap f g
      = S.tMap (𝟙 K) (S.η L) ≫ S.tMap (𝟙 K) (S.tMap r.asHom (𝟙 L)) ≫
        (S.γ K R L ≫ S.tMap (S.tMap f (𝟙 R)) g) ≫ S.tMap (S.ε K') (𝟙 L') := by
        simpa only [Category.assoc] using h1
    _ = S.tMap (𝟙 K) (S.η L) ≫ S.tMap (𝟙 K) (S.tMap r.asHom (𝟙 L)) ≫
        (S.tMap f (S.tMap (𝟙 R) g) ≫ S.γ K' R L') ≫ S.tMap (S.ε K') (𝟙 L') := by
        rw [← S.γ_nat f (𝟙 R) g]
    _ = S.tMap f (S.η L ≫ S.tMap (𝟙 R) g ≫ S.tMap r.asHom (𝟙 L')) ≫
        S.γ K' R L' ≫ S.tMap (S.ε K') (𝟙 L') := by
        simp only [← Category.assoc]
        congr 1; congr 1
        simp only [Category.assoc, S.tMap_comp, Category.id_comp, Category.comp_id]
    _ = S.tMap f (g ≫ S.η L' ≫ S.tMap r.asHom (𝟙 L')) ≫
        S.γ K' R L' ≫ S.tMap (S.ε K') (𝟙 L') := by
        rw [← Category.assoc (S.η L), ← S.η_nat g, Category.assoc]
    _ = S.tMap f g ≫ S.tMap (𝟙 K') (S.η L') ≫ S.tMap (𝟙 K') (S.tMap r.asHom (𝟙 L')) ≫
        S.γ K' R L' ≫ S.tMap (S.ε K') (𝟙 L') := by
        simp only [← Category.assoc]
        congr 1; congr 1
        rw [S.tMap_comp, S.tMap_comp, Category.comp_id, Category.comp_id, Category.assoc]

lemma rho1_one {M : Type 1} [Category.{0} M] {R : M} (S : RightMonoidalStruct M R)
    (K L : M) : rho1 S K L 1 = 𝟙 (S.tObj K L) := by
  change S.tMap (𝟙 K) (S.η L) ≫ S.tMap (𝟙 K) (S.tMap (𝟙 R) (𝟙 L)) ≫
    S.γ K R L ≫ S.tMap (S.ε K) (𝟙 L) = 𝟙 (S.tObj K L)
  rw [S.tMap_id, S.tMap_id, Category.id_comp]
  exact S.smc4 K L

lemma rho1_mul {M : Type 1} [Category.{0} M] {R : M} (S : RightMonoidalStruct M R)
    (K L : M) (r₁ r₂ : End R) :
    rho1 S K L r₂ ≫ rho1 S K L r₁ = rho1 S K L (r₂ * r₁) := by
  -- Paper Lemma 4.1: rho1(r1) o rho1(r2) = rho1(r2 o r1)
  -- In diagrammatic order: rho1 r2 >> rho1 r1 = rho1 (r2 * r1) since (r2 * r1).asHom = r1.asHom >> r2.asHom
  dsimp [rho1]
  have hr : (r₂ * r₁).asHom = r₁.asHom ≫ r₂.asHom := rfl
  -- Step 1: commute S.tMap (S.ε K) (𝟙 L) past S.tMap (𝟙 K) (S.η L) and S.tMap (𝟙 K) (S.tMap r₁ (𝟙 L))
  have hcomm1 : S.tMap (S.ε K) (𝟙 L) ≫ S.tMap (𝟙 K) (S.η L) ≫ S.tMap (𝟙 K) (S.tMap r₁.asHom (𝟙 L)) =
      S.tMap (𝟙 (S.tObj K R)) (S.η L ≫ S.tMap r₁.asHom (𝟙 L)) ≫ S.tMap (S.ε K) (𝟙 (S.tObj R L)) := by
    simp only [← Category.assoc, S.tMap_comp, Category.id_comp, Category.comp_id]
  have hstep1 :
      (S.tMap (𝟙 K) (S.η L) ≫ S.tMap (𝟙 K) (S.tMap r₂.asHom (𝟙 L)) ≫
        S.γ K R L ≫ S.tMap (S.ε K) (𝟙 L)) ≫
      (S.tMap (𝟙 K) (S.η L) ≫ S.tMap (𝟙 K) (S.tMap r₁.asHom (𝟙 L)) ≫
        S.γ K R L ≫ S.tMap (S.ε K) (𝟙 L)) =
      S.tMap (𝟙 K) (S.η L) ≫
      S.tMap (𝟙 K) (S.tMap (𝟙 R) (S.η L)) ≫
      S.tMap (𝟙 K) (S.tMap r₂.asHom (S.tMap r₁.asHom (𝟙 L))) ≫
      S.γ K R (S.tObj R L) ≫ S.γ (S.tObj K R) R L ≫
      S.tMap (S.tMap (S.ε K) (𝟙 R)) (𝟙 L) ≫ S.tMap (S.ε K) (𝟙 L) := by
    simp only [Category.assoc]
    rw [show S.tMap (S.ε K) (𝟙 L) ≫ S.tMap (𝟙 K) (S.η L) ≫
        S.tMap (𝟙 K) (S.tMap r₁.asHom (𝟙 L)) ≫ S.γ K R L ≫ S.tMap (S.ε K) (𝟙 L) =
      (S.tMap (S.ε K) (𝟙 L) ≫ S.tMap (𝟙 K) (S.η L) ≫ S.tMap (𝟙 K) (S.tMap r₁.asHom (𝟙 L))) ≫
        S.γ K R L ≫ S.tMap (S.ε K) (𝟙 L) by simp only [Category.assoc]]
    rw [hcomm1]
    simp only [Category.assoc]
    have hγ1 : S.tMap (S.ε K) (𝟙 (S.tObj R L)) ≫ S.γ K R L =
        S.tMap (S.ε K) (S.tMap (𝟙 R) (𝟙 L)) ≫ S.γ K R L := by rw [S.tMap_id]
    rw [show S.tMap (S.ε K) (𝟙 (S.tObj R L)) ≫ S.γ K R L ≫ S.tMap (S.ε K) (𝟙 L) =
      (S.tMap (S.ε K) (𝟙 (S.tObj R L)) ≫ S.γ K R L) ≫ S.tMap (S.ε K) (𝟙 L) by simp only [Category.assoc]]
    rw [hγ1, S.γ_nat (S.ε K) (𝟙 R) (𝟙 L)]
    -- Move S.tMap (𝟙 (S.tObj K R)) (S.η L ≫ S.tMap r₁ (𝟙 L)) left past S.γ K R L
    have hγ2 : S.γ K R L ≫ S.tMap (𝟙 (S.tObj K R)) (S.η L ≫ S.tMap r₁.asHom (𝟙 L)) =
        S.tMap (𝟙 K) (S.tMap (𝟙 R) (S.η L ≫ S.tMap r₁.asHom (𝟙 L))) ≫ S.γ K R (S.tObj R L) := by
      have h := S.γ_nat (𝟙 K) (𝟙 R) (S.η L ≫ S.tMap r₁.asHom (𝟙 L))
      rw [S.tMap_id] at h
      exact h.symm
    calc S.tMap (𝟙 K) (S.η L) ≫ S.tMap (𝟙 K) (S.tMap r₂.asHom (𝟙 L)) ≫
          S.γ K R L ≫ S.tMap (𝟙 (S.tObj K R)) (S.η L ≫ S.tMap r₁.asHom (𝟙 L)) ≫
          (S.γ (S.tObj K R) R L ≫ S.tMap (S.tMap (S.ε K) (𝟙 R)) (𝟙 L)) ≫ S.tMap (S.ε K) (𝟙 L)
        = S.tMap (𝟙 K) (S.η L) ≫ S.tMap (𝟙 K) (S.tMap r₂.asHom (𝟙 L)) ≫
          (S.γ K R L ≫ S.tMap (𝟙 (S.tObj K R)) (S.η L ≫ S.tMap r₁.asHom (𝟙 L))) ≫
          S.γ (S.tObj K R) R L ≫ S.tMap (S.tMap (S.ε K) (𝟙 R)) (𝟙 L) ≫ S.tMap (S.ε K) (𝟙 L) := by
          simp only [Category.assoc]
      _ = S.tMap (𝟙 K) (S.η L) ≫ S.tMap (𝟙 K) (S.tMap r₂.asHom (𝟙 L)) ≫
          S.tMap (𝟙 K) (S.tMap (𝟙 R) (S.η L ≫ S.tMap r₁.asHom (𝟙 L))) ≫
          S.γ K R (S.tObj R L) ≫ S.γ (S.tObj K R) R L ≫
          S.tMap (S.tMap (S.ε K) (𝟙 R)) (𝟙 L) ≫ S.tMap (S.ε K) (𝟙 L) := by
          rw [hγ2]; simp only [Category.assoc]
      _ = S.tMap (𝟙 K) (S.η L) ≫ S.tMap (𝟙 K) (S.tMap (𝟙 R) (S.η L)) ≫
          S.tMap (𝟙 K) (S.tMap r₂.asHom (S.tMap r₁.asHom (𝟙 L))) ≫
          S.γ K R (S.tObj R L) ≫ S.γ (S.tObj K R) R L ≫
          S.tMap (S.tMap (S.ε K) (𝟙 R)) (𝟙 L) ≫ S.tMap (S.ε K) (𝟙 L) := by
          congr 1
          simp only [← Category.assoc]
          congr 1; congr 1; congr 1; congr 1
          simp only [S.tMap_comp, Category.id_comp, Category.comp_id]
  rw [hstep1]
  -- Now apply SMC1 to S.γ K R (R*L) ≫ S.γ (K*R) R L and naturality of η and ε
  have hη : S.η L ≫ S.tMap (𝟙 R) (S.η L) = S.η L ≫ S.η (S.tObj R L) := by
    rw [← S.η_nat (S.η L)]
  have hε : S.tMap (S.tMap (S.ε K) (𝟙 R)) (𝟙 L) ≫ S.tMap (S.ε K) (𝟙 L) =
      S.tMap (S.ε (S.tObj K R)) (𝟙 L) ≫ S.tMap (S.ε K) (𝟙 L) := by
    rw [S.tMap_comp, S.tMap_comp, Category.id_comp, S.ε_nat (S.ε K)]
  calc S.tMap (𝟙 K) (S.η L) ≫ S.tMap (𝟙 K) (S.tMap (𝟙 R) (S.η L)) ≫
        S.tMap (𝟙 K) (S.tMap r₂.asHom (S.tMap r₁.asHom (𝟙 L))) ≫
        S.γ K R (S.tObj R L) ≫ S.γ (S.tObj K R) R L ≫
        S.tMap (S.tMap (S.ε K) (𝟙 R)) (𝟙 L) ≫ S.tMap (S.ε K) (𝟙 L)
      = S.tMap (𝟙 K) (S.η L) ≫ S.tMap (𝟙 K) (S.η (S.tObj R L)) ≫
        S.tMap (𝟙 K) (S.tMap r₂.asHom (S.tMap r₁.asHom (𝟙 L))) ≫
        (S.γ K R (S.tObj R L) ≫ S.γ (S.tObj K R) R L) ≫
        S.tMap (S.ε (S.tObj K R)) (𝟙 L) ≫ S.tMap (S.ε K) (𝟙 L) := by
        rw [← Category.assoc (S.tMap (𝟙 K) (S.η L)), S.tMap_comp, Category.id_comp, hη,
          S.tMap_comp_right]
        simp only [Category.assoc]
        rw [hε]
    _ = S.tMap (𝟙 K) (S.η L) ≫ S.tMap (𝟙 K) (S.η (S.tObj R L)) ≫
        S.tMap (𝟙 K) (S.tMap r₂.asHom (S.tMap r₁.asHom (𝟙 L))) ≫
        (S.tMap (𝟙 K) (S.γ R R L) ≫ S.γ K (S.tObj R R) L ≫ S.tMap (S.γ K R R) (𝟙 L)) ≫
        S.tMap (S.ε (S.tObj K R)) (𝟙 L) ≫ S.tMap (S.ε K) (𝟙 L) := by
        rw [← S.smc1 K R R L]
    _ = S.tMap (𝟙 K) (S.η L) ≫
        S.tMap (𝟙 K) (S.η (S.tObj R L) ≫ S.tMap (𝟙 R) (S.tMap r₁.asHom (𝟙 L)) ≫ S.γ R R L) ≫
        S.tMap (𝟙 K) (S.tMap (S.tMap r₂.asHom (𝟙 R)) (𝟙 L)) ≫
        S.γ K (S.tObj R R) L ≫
        S.tMap (S.γ K R R ≫ S.ε (S.tObj K R)) (𝟙 L) ≫ S.tMap (S.ε K) (𝟙 L) := by
        -- Factor r₂ ⊗ (r₁ ⊗ L) = (1 ⊗ (r₁ ⊗ L)) ≫ (r₂ ⊗ (1 ⊗ L)) and push r₂ past γ_{R,R,L}
        have hfact : S.tMap r₂.asHom (S.tMap r₁.asHom (𝟙 L)) ≫ S.γ R R L =
            S.tMap (𝟙 R) (S.tMap r₁.asHom (𝟙 L)) ≫ S.γ R R L ≫
              S.tMap (S.tMap r₂.asHom (𝟙 R)) (𝟙 L) := by
          have h := S.γ_nat r₂.asHom (𝟙 R) (𝟙 L)
          rw [S.tMap_id] at h
          rw [← h, ← Category.assoc, S.tMap_comp, Category.id_comp, Category.comp_id]
        have hleft : S.tMap (𝟙 K) (S.η (S.tObj R L)) ≫
            S.tMap (𝟙 K) (S.tMap r₂.asHom (S.tMap r₁.asHom (𝟙 L))) ≫
            S.tMap (𝟙 K) (S.γ R R L) =
            S.tMap (𝟙 K) (S.η (S.tObj R L) ≫ S.tMap (𝟙 R) (S.tMap r₁.asHom (𝟙 L)) ≫ S.γ R R L) ≫
            S.tMap (𝟙 K) (S.tMap (S.tMap r₂.asHom (𝟙 R)) (𝟙 L)) := by
          simp only [S.tMap_comp_right, Category.assoc]
          congr 1
          rw [S.tMap_comp, Category.id_comp, hfact]
          simp only [S.tMap_comp_right, Category.assoc]
        have hright : S.tMap (S.γ K R R) (𝟙 L) ≫ S.tMap (S.ε (S.tObj K R)) (𝟙 L) =
            S.tMap (S.γ K R R ≫ S.ε (S.tObj K R)) (𝟙 L) := by
          rw [S.tMap_comp, Category.id_comp]
        calc S.tMap (𝟙 K) (S.η L) ≫ S.tMap (𝟙 K) (S.η (S.tObj R L)) ≫
              S.tMap (𝟙 K) (S.tMap r₂.asHom (S.tMap r₁.asHom (𝟙 L))) ≫
              (S.tMap (𝟙 K) (S.γ R R L) ≫ S.γ K (S.tObj R R) L ≫ S.tMap (S.γ K R R) (𝟙 L)) ≫
              S.tMap (S.ε (S.tObj K R)) (𝟙 L) ≫ S.tMap (S.ε K) (𝟙 L)
            = S.tMap (𝟙 K) (S.η L) ≫
              (S.tMap (𝟙 K) (S.η (S.tObj R L)) ≫
                S.tMap (𝟙 K) (S.tMap r₂.asHom (S.tMap r₁.asHom (𝟙 L))) ≫
                S.tMap (𝟙 K) (S.γ R R L)) ≫
              S.γ K (S.tObj R R) L ≫
              (S.tMap (S.γ K R R) (𝟙 L) ≫ S.tMap (S.ε (S.tObj K R)) (𝟙 L)) ≫
              S.tMap (S.ε K) (𝟙 L) := by simp only [Category.assoc]
          _ = _ := by rw [hleft, hright]; simp only [Category.assoc]
    _ = S.tMap (𝟙 K) (S.η L) ≫
        S.tMap (𝟙 K) (S.tMap r₁.asHom (𝟙 L) ≫ S.tMap (S.η R) (𝟙 L)) ≫
        S.tMap (𝟙 K) (S.tMap (S.tMap r₂.asHom (𝟙 R)) (𝟙 L)) ≫
        S.γ K (S.tObj R R) L ≫
        S.tMap (S.tMap (𝟙 K) (S.ε R)) (𝟙 L) ≫ S.tMap (S.ε K) (𝟙 L) := by
        -- Use η_nat (r₁ * L) + smc2 + smc3
        have hmid : S.η (S.tObj R L) ≫ S.tMap (𝟙 R) (S.tMap r₁.asHom (𝟙 L)) ≫ S.γ R R L =
            S.tMap r₁.asHom (𝟙 L) ≫ S.tMap (S.η R) (𝟙 L) := by
          rw [← Category.assoc, ← S.η_nat (S.tMap r₁.asHom (𝟙 L)), Category.assoc, S.smc2 R L]
        rw [hmid, S.smc3 K R]
    _ = S.tMap (𝟙 K) (S.η L) ≫
        S.tMap (𝟙 K) (S.tMap (r₁.asHom ≫ S.η R ≫ S.tMap r₂.asHom (𝟙 R)) (𝟙 L)) ≫
        (S.γ K (S.tObj R R) L ≫ S.tMap (S.tMap (𝟙 K) (S.ε R)) (𝟙 L)) ≫ S.tMap (S.ε K) (𝟙 L) := by
        simp only [S.tMap_comp_left, S.tMap_comp_right, Category.assoc]
    _ = S.tMap (𝟙 K) (S.η L) ≫
        S.tMap (𝟙 K) (S.tMap (r₁.asHom ≫ S.η R ≫ S.tMap r₂.asHom (𝟙 R) ≫ S.ε R) (𝟙 L)) ≫
        S.γ K R L ≫ S.tMap (S.ε K) (𝟙 L) := by
        rw [← S.γ_nat (𝟙 K) (S.ε R) (𝟙 L)]
        simp only [S.tMap_comp_left, S.tMap_comp_right, Category.assoc]
    _ = S.tMap (𝟙 K) (S.η L) ≫
        S.tMap (𝟙 K) (S.tMap (r₁.asHom ≫ r₂.asHom) (𝟙 L)) ≫
        S.γ K R L ≫ S.tMap (S.ε K) (𝟙 L) := by
        rw [S.ε_nat r₂.asHom, ← Category.assoc (S.η R), S.smc5, Category.id_comp]
    _ = S.tMap (𝟙 K) (S.η L) ≫
        S.tMap (𝟙 K) (S.tMap (r₂ * r₁).asHom (𝟙 L)) ≫
        S.γ K R L ≫ S.tMap (S.ε K) (𝟙 L) := by
        rw [hr]

def rho1Hom {M : Type 1} [Category.{0} M] {R : M} (S : RightMonoidalStruct M R)
    (K L : M) : (End R)ᵐᵒᵖ →* End (S.tObj K L) where
  toFun r := End.of (rho1 S K L r.unop)
  map_one' := by
    apply End.homEquiv.injective
    exact rho1_one S K L
  map_mul' r₁ r₂ := by
    apply End.homEquiv.injective
    change rho1 S K L (r₂.unop * r₁.unop) = rho1 S K L r₂.unop ≫ rho1 S K L r₁.unop
    exact (rho1_mul S K L r₁.unop r₂.unop).symm

def tensorMultiEObjLeftAct {M : Type 1} [Category.{0} M] {R : M} {S : RightMonoidalStruct M R}
    {Ko Lo : M} {m₁ n₁ m₂ n₂ : ℕ} (K : MultiEObj S Ko m₁ n₁) (L : MultiEObj S Lo m₂ n₂)
    (i : Fin (m₁ + m₂)) : End R →* End (S.tObj Ko Lo) :=
  Fin.addCases (motive := fun _ => End R →* End (S.tObj Ko Lo))
    (fun i₁ =>
      { toFun := fun r => End.of (S.tMap (K.leftAct i₁ r).asHom (𝟙 Lo))
        map_one' := by
          apply End.homEquiv.injective
          rw [map_one]
          change S.tMap (𝟙 Ko) (𝟙 Lo) = 𝟙 _
          exact S.tMap_id Ko Lo
        map_mul' := fun r₁ r₂ => by
          apply End.homEquiv.injective
          rw [map_mul]
          change S.tMap ((K.leftAct i₁ r₂).asHom ≫ (K.leftAct i₁ r₁).asHom) (𝟙 Lo) =
            S.tMap (K.leftAct i₁ r₂).asHom (𝟙 Lo) ≫ S.tMap (K.leftAct i₁ r₁).asHom (𝟙 Lo)
          rw [S.tMap_comp, Category.id_comp] })
    (fun i₂ =>
      { toFun := fun r => End.of (S.tMap (𝟙 Ko) (L.leftAct i₂ r).asHom)
        map_one' := by
          apply End.homEquiv.injective
          rw [map_one]
          change S.tMap (𝟙 Ko) (𝟙 Lo) = 𝟙 _
          exact S.tMap_id Ko Lo
        map_mul' := fun r₁ r₂ => by
          apply End.homEquiv.injective
          rw [map_mul]
          change S.tMap (𝟙 Ko) ((L.leftAct i₂ r₂).asHom ≫ (L.leftAct i₂ r₁).asHom) =
            S.tMap (𝟙 Ko) (L.leftAct i₂ r₂).asHom ≫ S.tMap (𝟙 Ko) (L.leftAct i₂ r₁).asHom
          rw [S.tMap_comp, Category.id_comp] })
    i

def tensorMultiEObjRightAct {M : Type 1} [Category.{0} M] {R : M} {S : RightMonoidalStruct M R}
    {Ko Lo : M} {m₁ n₁ m₂ n₂ : ℕ} (K : MultiEObj S Ko m₁ n₁) (L : MultiEObj S Lo m₂ n₂)
    (j : Fin (n₁ + 1 + n₂)) : (End R)ᵐᵒᵖ →* End (S.tObj Ko Lo) :=
  Fin.addCases (motive := fun _ => (End R)ᵐᵒᵖ →* End (S.tObj Ko Lo))
    (fun j₁ =>
      Fin.addCases (motive := fun _ => (End R)ᵐᵒᵖ →* End (S.tObj Ko Lo))
        (fun j₁a =>
          { toFun := fun r => End.of (S.tMap (K.rightAct j₁a r).asHom (𝟙 Lo))
            map_one' := by
              apply End.homEquiv.injective
              rw [map_one]
              change S.tMap (𝟙 Ko) (𝟙 Lo) = 𝟙 _
              exact S.tMap_id Ko Lo
            map_mul' := fun r₁ r₂ => by
              apply End.homEquiv.injective
              rw [map_mul]
              change S.tMap ((K.rightAct j₁a r₂).asHom ≫ (K.rightAct j₁a r₁).asHom) (𝟙 Lo) =
                S.tMap (K.rightAct j₁a r₂).asHom (𝟙 Lo) ≫ S.tMap (K.rightAct j₁a r₁).asHom (𝟙 Lo)
              rw [S.tMap_comp, Category.id_comp] })
        (fun _ => rho1Hom S Ko Lo)
        j₁)
    (fun j₂ =>
      { toFun := fun r => End.of (S.tMap (𝟙 Ko) (L.rightAct j₂ r).asHom)
        map_one' := by
          apply End.homEquiv.injective
          rw [map_one]
          change S.tMap (𝟙 Ko) (𝟙 Lo) = 𝟙 _
          exact S.tMap_id Ko Lo
        map_mul' := fun r₁ r₂ => by
          apply End.homEquiv.injective
          rw [map_mul]
          change S.tMap (𝟙 Ko) ((L.rightAct j₂ r₂).asHom ≫ (L.rightAct j₂ r₁).asHom) =
            S.tMap (𝟙 Ko) (L.rightAct j₂ r₂).asHom ≫ S.tMap (𝟙 Ko) (L.rightAct j₂ r₁).asHom
          rw [S.tMap_comp, Category.id_comp] })
    j

def tensorMultiEObj {M : Type 1} [Category.{0} M] {R : M} {S : RightMonoidalStruct M R}
    {Ko Lo : M} {m₁ n₁ m₂ n₂ : ℕ} (K : MultiEObj S Ko m₁ n₁) (L : MultiEObj S Lo m₂ n₂) :
    MultiEObj S (S.tObj Ko Lo) (m₁ + m₂) (n₁ + 1 + n₂) where
  leftAct := tensorMultiEObjLeftAct K L
  rightAct := tensorMultiEObjRightAct K L
  left_comm i j hij r s := by
    dsimp only [tensorMultiEObjLeftAct]
    cases i using Fin.addCases <;> cases j using Fin.addCases
    · simp only [Fin.addCases_left]
      have hne : _ ≠ _ := fun h => hij (congrArg _ h)
      change S.tMap (K.leftAct _ r).asHom (𝟙 Lo) ≫ S.tMap (K.leftAct _ s).asHom (𝟙 Lo) =
        S.tMap (K.leftAct _ s).asHom (𝟙 Lo) ≫ S.tMap (K.leftAct _ r).asHom (𝟙 Lo)
      rw [S.tMap_comp, S.tMap_comp, K.left_comm _ _ hne r s]
    · simp only [Fin.addCases_left, Fin.addCases_right]
      change S.tMap (K.leftAct _ r).asHom (𝟙 Lo) ≫ S.tMap (𝟙 Ko) (L.leftAct _ s).asHom =
        S.tMap (𝟙 Ko) (L.leftAct _ s).asHom ≫ S.tMap (K.leftAct _ r).asHom (𝟙 Lo)
      rw [S.tMap_comp, S.tMap_comp, Category.comp_id, Category.id_comp, Category.id_comp, Category.comp_id]
    · simp only [Fin.addCases_left, Fin.addCases_right]
      change S.tMap (𝟙 Ko) (L.leftAct _ r).asHom ≫ S.tMap (K.leftAct _ s).asHom (𝟙 Lo) =
        S.tMap (K.leftAct _ s).asHom (𝟙 Lo) ≫ S.tMap (𝟙 Ko) (L.leftAct _ r).asHom
      rw [S.tMap_comp, S.tMap_comp, Category.comp_id, Category.id_comp, Category.id_comp, Category.comp_id]
    · simp only [Fin.addCases_right]
      have hne : _ ≠ _ := fun h => hij (congrArg _ h)
      change S.tMap (𝟙 Ko) (L.leftAct _ r).asHom ≫ S.tMap (𝟙 Ko) (L.leftAct _ s).asHom =
        S.tMap (𝟙 Ko) (L.leftAct _ s).asHom ≫ S.tMap (𝟙 Ko) (L.leftAct _ r).asHom
      rw [S.tMap_comp, S.tMap_comp, L.left_comm _ _ hne r s]
  right_comm i j hij r s := by
    dsimp only [tensorMultiEObjRightAct]
    cases i using Fin.addCases with
    | left i₁ =>
      cases i₁ using Fin.addCases with
      | left ia =>
        cases j using Fin.addCases with
        | left j₁ =>
          cases j₁ using Fin.addCases with
          | left ja =>
            simp only [Fin.addCases_left]
            have hne : ia ≠ ja := fun h => hij (by subst h; rfl)
            change S.tMap (K.rightAct ia r).asHom (𝟙 Lo) ≫ S.tMap (K.rightAct ja s).asHom (𝟙 Lo) =
              S.tMap (K.rightAct ja s).asHom (𝟙 Lo) ≫ S.tMap (K.rightAct ia r).asHom (𝟙 Lo)
            rw [S.tMap_comp, S.tMap_comp, K.right_comm ia ja hne r s]
          | right jb =>
            simp only [Fin.addCases_left, Fin.addCases_right]
            exact (rho1_nat S (K.rightAct ia r).asHom (𝟙 Lo) s.unop).symm
        | right j₂ =>
          simp only [Fin.addCases_left, Fin.addCases_right]
          change S.tMap (K.rightAct ia r).asHom (𝟙 Lo) ≫ S.tMap (𝟙 Ko) (L.rightAct j₂ s).asHom =
            S.tMap (𝟙 Ko) (L.rightAct j₂ s).asHom ≫ S.tMap (K.rightAct ia r).asHom (𝟙 Lo)
          rw [S.tMap_comp, S.tMap_comp, Category.comp_id, Category.id_comp, Category.id_comp, Category.comp_id]
      | right ib =>
        cases j using Fin.addCases with
        | left j₁ =>
          cases j₁ using Fin.addCases with
          | left ja =>
            simp only [Fin.addCases_left, Fin.addCases_right]
            exact rho1_nat S (K.rightAct ja s).asHom (𝟙 Lo) r.unop
          | right jb =>
            exfalso; apply hij; congr 1; congr 1; exact Subsingleton.elim ib jb
        | right j₂ =>
          simp only [Fin.addCases_left, Fin.addCases_right]
          exact rho1_nat S (𝟙 Ko) (L.rightAct j₂ s).asHom r.unop
    | right i₂ =>
      cases j using Fin.addCases with
      | left j₁ =>
        cases j₁ using Fin.addCases with
        | left ja =>
          simp only [Fin.addCases_left, Fin.addCases_right]
          change S.tMap (𝟙 Ko) (L.rightAct i₂ r).asHom ≫ S.tMap (K.rightAct ja s).asHom (𝟙 Lo) =
            S.tMap (K.rightAct ja s).asHom (𝟙 Lo) ≫ S.tMap (𝟙 Ko) (L.rightAct i₂ r).asHom
          rw [S.tMap_comp, S.tMap_comp, Category.comp_id, Category.id_comp, Category.id_comp, Category.comp_id]
        | right jb =>
          simp only [Fin.addCases_left, Fin.addCases_right]
          exact (rho1_nat S (𝟙 Ko) (L.rightAct i₂ r).asHom s.unop).symm
      | right j₂ =>
        simp only [Fin.addCases_right]
        have hne : i₂ ≠ j₂ := fun h => hij (by subst h; rfl)
        change S.tMap (𝟙 Ko) (L.rightAct i₂ r).asHom ≫ S.tMap (𝟙 Ko) (L.rightAct j₂ s).asHom =
          S.tMap (𝟙 Ko) (L.rightAct j₂ s).asHom ≫ S.tMap (𝟙 Ko) (L.rightAct i₂ r).asHom
        rw [S.tMap_comp, S.tMap_comp, L.right_comm i₂ j₂ hne r s]
  left_right_comm i j r s := by
    dsimp only [tensorMultiEObjLeftAct, tensorMultiEObjRightAct]
    cases i using Fin.addCases with
    | left i₁ =>
      cases j using Fin.addCases with
      | left j₁ =>
        cases j₁ using Fin.addCases with
        | left ja =>
          simp only [Fin.addCases_left]
          change S.tMap (K.leftAct i₁ r).asHom (𝟙 Lo) ≫ S.tMap (K.rightAct ja s).asHom (𝟙 Lo) =
            S.tMap (K.rightAct ja s).asHom (𝟙 Lo) ≫ S.tMap (K.leftAct i₁ r).asHom (𝟙 Lo)
          rw [S.tMap_comp, S.tMap_comp, K.left_right_comm i₁ ja r s]
        | right jb =>
          simp only [Fin.addCases_left, Fin.addCases_right]
          exact (rho1_nat S (K.leftAct i₁ r).asHom (𝟙 Lo) s.unop).symm
      | right j₂ =>
        simp only [Fin.addCases_left, Fin.addCases_right]
        change S.tMap (K.leftAct i₁ r).asHom (𝟙 Lo) ≫ S.tMap (𝟙 Ko) (L.rightAct j₂ s).asHom =
          S.tMap (𝟙 Ko) (L.rightAct j₂ s).asHom ≫ S.tMap (K.leftAct i₁ r).asHom (𝟙 Lo)
        rw [S.tMap_comp, S.tMap_comp, Category.comp_id, Category.id_comp, Category.id_comp, Category.comp_id]
    | right i₂ =>
      cases j using Fin.addCases with
      | left j₁ =>
        cases j₁ using Fin.addCases with
        | left ja =>
          simp only [Fin.addCases_left, Fin.addCases_right]
          change S.tMap (𝟙 Ko) (L.leftAct i₂ r).asHom ≫ S.tMap (K.rightAct ja s).asHom (𝟙 Lo) =
            S.tMap (K.rightAct ja s).asHom (𝟙 Lo) ≫ S.tMap (𝟙 Ko) (L.leftAct i₂ r).asHom
          rw [S.tMap_comp, S.tMap_comp, Category.comp_id, Category.id_comp, Category.id_comp, Category.comp_id]
        | right jb =>
          simp only [Fin.addCases_left, Fin.addCases_right]
          exact (rho1_nat S (𝟙 Ko) (L.leftAct i₂ r).asHom s.unop).symm
      | right j₂ =>
        simp only [Fin.addCases_right]
        change S.tMap (𝟙 Ko) (L.leftAct i₂ r).asHom ≫ S.tMap (𝟙 Ko) (L.rightAct j₂ s).asHom =
          S.tMap (𝟙 Ko) (L.rightAct j₂ s).asHom ≫ S.tMap (𝟙 Ko) (L.leftAct i₂ r).asHom
        rw [S.tMap_comp, S.tMap_comp, L.left_right_comm i₂ j₂ r s]

-- Claim 3: Lemma 4.1
def claim_3 : Prop :=
  ∀ (M : Type 1) [Category.{0} M] (R : M) (S : RightMonoidalStruct M R),
    (∀ K L : EObj S,
      ∃ X : MultiEObj S (S.tObj K.obj L.obj) 2 1,
        (∀ r, (X.leftAct 0 r).asHom = S.tMap (K.act r).asHom (𝟙 L.obj)) ∧
        (∀ r, (X.leftAct 1 r).asHom = S.tMap (𝟙 K.obj) (L.act r).asHom) ∧
        (∀ r, (X.rightAct 0 r).asHom = rho1 S K.obj L.obj r.unop)) ∧
    (∀ (Ko Lo : M) (m₁ n₁ m₂ n₂ : ℕ) (K : MultiEObj S Ko m₁ n₁) (L : MultiEObj S Lo m₂ n₂),
      ∃ X : MultiEObj S (S.tObj Ko Lo) (m₁ + m₂) (n₁ + 1 + n₂),
        (∀ (i₁ : Fin m₁) (r : End R),
          (X.leftAct (Fin.castAdd m₂ i₁) r).asHom = S.tMap (K.leftAct i₁ r).asHom (𝟙 Lo)) ∧
        (∀ (i₂ : Fin m₂) (r : End R),
          (X.leftAct (Fin.natAdd m₁ i₂) r).asHom = S.tMap (𝟙 Ko) (L.leftAct i₂ r).asHom) ∧
        (∀ (j₁ : Fin n₁) (r : (End R)ᵐᵒᵖ),
          (X.rightAct (Fin.castAdd n₂ (Fin.castAdd 1 j₁)) r).asHom =
            S.tMap (K.rightAct j₁ r).asHom (𝟙 Lo)) ∧
        (∀ (r : (End R)ᵐᵒᵖ),
          (X.rightAct (Fin.castAdd n₂ (Fin.natAdd n₁ (0 : Fin 1))) r).asHom =
            rho1 S Ko Lo r.unop) ∧
        (∀ (j₂ : Fin n₂) (r : (End R)ᵐᵒᵖ),
          (X.rightAct (Fin.natAdd (n₁ + 1) j₂) r).asHom =
            S.tMap (𝟙 Ko) (L.rightAct j₂ r).asHom))

theorem prove_claim_3 : claim_3 := by
  intro M _ R S
  refine ⟨fun K L => ?_, fun Ko Lo m₁ n₁ m₂ n₂ K L => ?_⟩
  · let K' : MultiEObj S K.obj 1 0 :=
      { leftAct := fun _ => K.act
        rightAct := fun j => Fin.elim0 j
        left_comm := fun i j hij => absurd (Subsingleton.elim i j) hij
        right_comm := fun j => Fin.elim0 j
        left_right_comm := fun _ j => Fin.elim0 j }
    let L' : MultiEObj S L.obj 1 0 :=
      { leftAct := fun _ => L.act
        rightAct := fun j => Fin.elim0 j
        left_comm := fun i j hij => absurd (Subsingleton.elim i j) hij
        right_comm := fun j => Fin.elim0 j
        left_right_comm := fun _ j => Fin.elim0 j }
    exact ⟨tensorMultiEObj K' L', fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · refine ⟨tensorMultiEObj K L, ?_, ?_, ?_, ?_, ?_⟩
    · intro i₁ r
      simp [tensorMultiEObj, tensorMultiEObjLeftAct, Fin.addCases_left]
    · intro i₂ r
      simp [tensorMultiEObj, tensorMultiEObjLeftAct, Fin.addCases_right]
    · intro j₁ r
      simp [tensorMultiEObj, tensorMultiEObjRightAct, Fin.addCases_left]
    · intro r
      simp [tensorMultiEObj, tensorMultiEObjRightAct, Fin.addCases_left, Fin.addCases_right, rho1Hom]
    · intro j₂ r
      simp [tensorMultiEObj, tensorMultiEObjRightAct, Fin.addCases_right]

-- Claim 4: Lemma 4.2 (all 14 equivariance identities)
def claim_4 : Prop :=
  ∀ (M : Type 1) [Category.{0} M] (R : M) (S : RightMonoidalStruct M R),
    (∀ (L M' N : EObj S) (r : End R),
      -- (lambda-rho-1) i = 1, 2, 3
      (S.γ L.obj M'.obj N.obj ≫ S.tMap (S.tMap (L.act r).asHom (𝟙 M'.obj)) (𝟙 N.obj) =
        S.tMap (L.act r).asHom (𝟙 (S.tObj M'.obj N.obj)) ≫ S.γ L.obj M'.obj N.obj) ∧
      (S.γ L.obj M'.obj N.obj ≫ S.tMap (S.tMap (𝟙 L.obj) (M'.act r).asHom) (𝟙 N.obj) =
        S.tMap (𝟙 L.obj) (S.tMap (M'.act r).asHom (𝟙 N.obj)) ≫ S.γ L.obj M'.obj N.obj) ∧
      (S.γ L.obj M'.obj N.obj ≫ S.tMap (𝟙 (S.tObj L.obj M'.obj)) (N.act r).asHom =
        S.tMap (𝟙 L.obj) (S.tMap (𝟙 M'.obj) (N.act r).asHom) ≫ S.γ L.obj M'.obj N.obj) ∧
      -- (lambda-rho-2)
      (S.η N.obj ≫ S.tMap (𝟙 R) (N.act r).asHom = (N.act r).asHom ≫ S.η N.obj) ∧
      -- lambda_1 o eps = eps o lambda_1
      (S.ε L.obj ≫ (L.act r).asHom = S.tMap (L.act r).asHom (𝟙 R) ≫ S.ε L.obj) ∧
      -- lambda_1 o mu = mu o lambda_1
      (canonicalMu S N.obj ≫ S.tMap r.asHom (𝟙 N.obj) =
        S.tMap r.asHom (𝟙 (S.tObj R N.obj)) ≫ canonicalMu S N.obj) ∧
      -- (lambda-rho-5) lambda_2 o mu = mu o lambda_3
      (canonicalMu S N.obj ≫ S.tMap (𝟙 R) (N.act r).asHom =
        S.tMap (𝟙 R) (S.tMap (𝟙 R) (N.act r).asHom) ≫ canonicalMu S N.obj) ∧
      -- lambda_3 o delta = delta o lambda_2
      (canonicalDelta S L.obj ≫ S.tMap (𝟙 (S.tObj L.obj R)) r.asHom =
        S.tMap (𝟙 L.obj) r.asHom ≫ canonicalDelta S L.obj) ∧
      -- lambda_1 o delta = delta o lambda_1
      (canonicalDelta S L.obj ≫ S.tMap (S.tMap (L.act r).asHom (𝟙 R)) (𝟙 R) =
        S.tMap (L.act r).asHom (𝟙 R) ≫ canonicalDelta S L.obj)) ∧
    (∀ (L M' N : M) (r : End R),
      -- (lambda-rho-8) i = 1, 2
      (S.γ L M' N ≫ S.tMap (rho1 S L M' r) (𝟙 N) =
        rho1 S L (S.tObj M' N) r ≫ S.γ L M' N) ∧
      (S.γ L M' N ≫ rho1 S (S.tObj L M') N r =
        S.tMap (𝟙 L) (rho1 S M' N r) ≫ S.γ L M' N) ∧
      -- (lambda-rho-9) rho_1 o eta = lambda_1 o eta
      (S.η N ≫ rho1 S R N r = S.η N ≫ S.tMap r.asHom (𝟙 N)) ∧
      -- eps o rho_1 = eps o lambda_2
      (rho1 S L R r ≫ S.ε L = S.tMap (𝟙 L) r.asHom ≫ S.ε L) ∧
      -- (lambda-rho-11) rho_1 o mu = mu o rho_2
      (canonicalMu S N ≫ rho1 S R N r = S.tMap (𝟙 R) (rho1 S R N r) ≫ canonicalMu S N) ∧
      -- rho_1 o delta = delta o rho_1
      (canonicalDelta S L ≫ S.tMap (rho1 S L R r) (𝟙 R) = rho1 S L R r ≫ canonicalDelta S L) ∧
      -- (lambda-rho-13) mu o rho_1 = mu o lambda_2
      (rho1 S R (S.tObj R N) r ≫ canonicalMu S N =
        S.tMap (𝟙 R) (S.tMap r.asHom (𝟙 N)) ≫ canonicalMu S N) ∧
      -- rho_2 o delta = lambda_2 o delta
      (canonicalDelta S L ≫ rho1 S (S.tObj L R) R r =
        canonicalDelta S L ≫ S.tMap (S.tMap (𝟙 L) r.asHom) (𝟙 R)))

theorem prove_claim_4 : claim_4 := by
  intro M _ R S
  constructor
  · intro L M' N r
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := S.γ_nat (L.act r).asHom (𝟙 M'.obj) (𝟙 N.obj)
      rw [S.tMap_id] at h; exact h.symm
    · exact (S.γ_nat (𝟙 L.obj) (M'.act r).asHom (𝟙 N.obj)).symm
    · have h := S.γ_nat (𝟙 L.obj) (𝟙 M'.obj) (N.act r).asHom
      rw [S.tMap_id] at h; exact h.symm
    · exact (S.η_nat (N.act r).asHom).symm
    · exact (S.ε_nat (L.act r).asHom).symm
    · dsimp [canonicalMu]
      have h1 := S.γ_nat r.asHom (𝟙 R) (𝟙 N.obj)
      rw [S.tMap_id] at h1
      rw [Category.assoc, S.tMap_comp, Category.id_comp, ← S.ε_nat r.asHom, S.tMap_comp_left,
        ← Category.assoc, ← h1, Category.assoc]
    · dsimp [canonicalMu]
      have h1 := S.γ_nat (𝟙 R) (𝟙 R) (N.act r).asHom
      rw [S.tMap_id] at h1
      rw [← Category.assoc (S.tMap (𝟙 R) _), h1, Category.assoc, Category.assoc,
        S.tMap_comp, S.tMap_comp, Category.id_comp, Category.comp_id,
        Category.comp_id, Category.id_comp]
    · dsimp [canonicalDelta]
      have h1 := S.γ_nat (𝟙 L.obj) (𝟙 R) r.asHom
      rw [S.tMap_id] at h1
      rw [Category.assoc, ← h1, ← Category.assoc, S.tMap_comp, Category.id_comp,
        ← Category.assoc (S.tMap (𝟙 L.obj) r.asHom), S.tMap_comp, Category.id_comp, S.η_nat r.asHom]
    · dsimp [canonicalDelta]
      have h1 := S.γ_nat (L.act r).asHom (𝟙 R) (𝟙 R)
      rw [S.tMap_id] at h1
      rw [Category.assoc, ← h1, ← Category.assoc, ← Category.assoc (S.tMap (L.act r).asHom (𝟙 R)),
        S.tMap_comp, S.tMap_comp, Category.id_comp, Category.comp_id,
        Category.comp_id, Category.id_comp]
  · -- First prove (lambda-rho-8) i=1, i=2, (lambda-rho-9), eps o rho_1 generically
    have h8_1 : ∀ (L M' N : M) (r : End R), S.γ L M' N ≫ S.tMap (rho1 S L M' r) (𝟙 N) =
        rho1 S L (S.tObj M' N) r ≫ S.γ L M' N := by
      intro L M' N r
      dsimp [rho1]
      simp only [Category.assoc]
      calc S.γ L M' N ≫
            S.tMap (S.tMap (𝟙 L) (S.η M') ≫ S.tMap (𝟙 L) (S.tMap r.asHom (𝟙 M')) ≫
              S.γ L R M' ≫ S.tMap (S.ε L) (𝟙 M')) (𝟙 N)
          = (S.γ L M' N ≫ S.tMap (S.tMap (𝟙 L) (S.η M')) (𝟙 N)) ≫
            S.tMap (S.tMap (𝟙 L) (S.tMap r.asHom (𝟙 M'))) (𝟙 N) ≫
            S.tMap (S.γ L R M') (𝟙 N) ≫ S.tMap (S.tMap (S.ε L) (𝟙 M')) (𝟙 N) := by
            simp only [S.tMap_comp_left, Category.assoc]
        _ = (S.tMap (𝟙 L) (S.tMap (S.η M') (𝟙 N)) ≫ S.γ L (S.tObj R M') N) ≫
            S.tMap (S.tMap (𝟙 L) (S.tMap r.asHom (𝟙 M'))) (𝟙 N) ≫
            S.tMap (S.γ L R M') (𝟙 N) ≫ S.tMap (S.tMap (S.ε L) (𝟙 M')) (𝟙 N) := by
            rw [← S.γ_nat (𝟙 L) (S.η M') (𝟙 N)]
        _ = S.tMap (𝟙 L) (S.tMap (S.η M') (𝟙 N)) ≫
            S.tMap (𝟙 L) (S.tMap (S.tMap r.asHom (𝟙 M')) (𝟙 N)) ≫
            S.γ L (S.tObj R M') N ≫ S.tMap (S.γ L R M') (𝟙 N) ≫
            S.tMap (S.tMap (S.ε L) (𝟙 M')) (𝟙 N) := by
            simp only [Category.assoc]
            rw [← Category.assoc (S.γ L (S.tObj R M') N),
              ← S.γ_nat (𝟙 L) (S.tMap r.asHom (𝟙 M')) (𝟙 N), Category.assoc]
        _ = S.tMap (𝟙 L) (S.η (S.tObj M' N) ≫ S.γ R M' N ≫ S.tMap (S.tMap r.asHom (𝟙 M')) (𝟙 N)) ≫
            S.γ L (S.tObj R M') N ≫ S.tMap (S.γ L R M') (𝟙 N) ≫
            S.tMap (S.tMap (S.ε L) (𝟙 M')) (𝟙 N) := by
            rw [← S.smc2 M' N, ← Category.assoc, S.tMap_comp, Category.id_comp, Category.assoc]
        _ = S.tMap (𝟙 L) (S.η (S.tObj M' N)) ≫
            S.tMap (𝟙 L) (S.tMap r.asHom (𝟙 (S.tObj M' N))) ≫
            (S.tMap (𝟙 L) (S.γ R M' N) ≫ S.γ L (S.tObj R M') N ≫ S.tMap (S.γ L R M') (𝟙 N)) ≫
            S.tMap (S.tMap (S.ε L) (𝟙 M')) (𝟙 N) := by
            have hγ := S.γ_nat r.asHom (𝟙 M') (𝟙 N)
            rw [S.tMap_id] at hγ
            rw [← hγ]
            simp only [S.tMap_comp_right, Category.assoc]
        _ = S.tMap (𝟙 L) (S.η (S.tObj M' N)) ≫
            S.tMap (𝟙 L) (S.tMap r.asHom (𝟙 (S.tObj M' N))) ≫
            (S.γ L R (S.tObj M' N) ≫ S.γ (S.tObj L R) M' N) ≫
            S.tMap (S.tMap (S.ε L) (𝟙 M')) (𝟙 N) := by
            rw [S.smc1 L R M' N]
        _ = S.tMap (𝟙 L) (S.η (S.tObj M' N)) ≫
            S.tMap (𝟙 L) (S.tMap r.asHom (𝟙 (S.tObj M' N))) ≫
            S.γ L R (S.tObj M' N) ≫ S.tMap (S.ε L) (𝟙 (S.tObj M' N)) ≫ S.γ L M' N := by
            simp only [Category.assoc]
            have hγ := S.γ_nat (S.ε L) (𝟙 M') (𝟙 N)
            rw [S.tMap_id] at hγ
            rw [← hγ]
    have h8_2 : ∀ (L M' N : M) (r : End R), S.γ L M' N ≫ rho1 S (S.tObj L M') N r =
        S.tMap (𝟙 L) (rho1 S M' N r) ≫ S.γ L M' N := by
      intro L M' N r
      dsimp [rho1]
      calc S.γ L M' N ≫ S.tMap (𝟙 (S.tObj L M')) (S.η N) ≫
            S.tMap (𝟙 (S.tObj L M')) (S.tMap r.asHom (𝟙 N)) ≫
            S.γ (S.tObj L M') R N ≫ S.tMap (S.ε (S.tObj L M')) (𝟙 N)
          = S.tMap (𝟙 L) (S.tMap (𝟙 M') (S.η N)) ≫
            S.tMap (𝟙 L) (S.tMap (𝟙 M') (S.tMap r.asHom (𝟙 N))) ≫
            (S.γ L M' (S.tObj R N) ≫ S.γ (S.tObj L M') R N) ≫
            S.tMap (S.ε (S.tObj L M')) (𝟙 N) := by
            have h1 := S.γ_nat (𝟙 L) (𝟙 M') (S.η N)
            have h2 := S.γ_nat (𝟙 L) (𝟙 M') (S.tMap r.asHom (𝟙 N))
            rw [S.tMap_id] at h1 h2
            rw [← Category.assoc, ← h1, Category.assoc, ← Category.assoc (S.γ L M' (S.tObj R N)),
              ← h2, Category.assoc, Category.assoc]
        _ = S.tMap (𝟙 L) (S.tMap (𝟙 M') (S.η N)) ≫
            S.tMap (𝟙 L) (S.tMap (𝟙 M') (S.tMap r.asHom (𝟙 N))) ≫
            (S.tMap (𝟙 L) (S.γ M' R N) ≫ S.γ L (S.tObj M' R) N ≫ S.tMap (S.γ L M' R) (𝟙 N)) ≫
            S.tMap (S.ε (S.tObj L M')) (𝟙 N) := by
            rw [← S.smc1 L M' R N]
        _ = S.tMap (𝟙 L) (S.tMap (𝟙 M') (S.η N) ≫ S.tMap (𝟙 M') (S.tMap r.asHom (𝟙 N)) ≫
              S.γ M' R N) ≫
            (S.γ L (S.tObj M' R) N ≫ S.tMap (S.tMap (𝟙 L) (S.ε M')) (𝟙 N)) := by
            have htail : S.tMap (S.γ L M' R) (𝟙 N) ≫ S.tMap (S.ε (S.tObj L M')) (𝟙 N) =
                S.tMap (S.tMap (𝟙 L) (S.ε M')) (𝟙 N) := by
              rw [S.tMap_comp, Category.id_comp, S.smc3 L M']
            simp only [S.tMap_comp_right, Category.assoc, htail]
        _ = S.tMap (𝟙 L) (S.tMap (𝟙 M') (S.η N) ≫ S.tMap (𝟙 M') (S.tMap r.asHom (𝟙 N)) ≫
              S.γ M' R N ≫ S.tMap (S.ε M') (𝟙 N)) ≫ S.γ L M' N := by
            rw [← S.γ_nat (𝟙 L) (S.ε M') (𝟙 N), ← Category.assoc, S.tMap_comp, Category.id_comp]
            simp only [Category.assoc]
    have h9 : ∀ (N : M) (r : End R), S.η N ≫ rho1 S R N r = S.η N ≫ S.tMap r.asHom (𝟙 N) := by
      intro N r
      dsimp [rho1]
      calc S.η N ≫ S.tMap (𝟙 R) (S.η N) ≫ S.tMap (𝟙 R) (S.tMap r.asHom (𝟙 N)) ≫
            S.γ R R N ≫ S.tMap (S.ε R) (𝟙 N)
          = (S.η N ≫ S.tMap (𝟙 R) (S.η N)) ≫ S.tMap (𝟙 R) (S.tMap r.asHom (𝟙 N)) ≫
            S.γ R R N ≫ S.tMap (S.ε R) (𝟙 N) := by simp only [Category.assoc]
        _ = (S.η N ≫ S.η (S.tObj R N)) ≫ S.tMap (𝟙 R) (S.tMap r.asHom (𝟙 N)) ≫
            S.γ R R N ≫ S.tMap (S.ε R) (𝟙 N) := by rw [← S.η_nat (S.η N)]
        _ = S.η N ≫ (S.η (S.tObj R N) ≫ S.tMap (𝟙 R) (S.tMap r.asHom (𝟙 N))) ≫
            S.γ R R N ≫ S.tMap (S.ε R) (𝟙 N) := by simp only [Category.assoc]
        _ = S.η N ≫ (S.tMap r.asHom (𝟙 N) ≫ S.η (S.tObj R N)) ≫
            S.γ R R N ≫ S.tMap (S.ε R) (𝟙 N) := by rw [← S.η_nat (S.tMap r.asHom (𝟙 N))]
        _ = S.η N ≫ S.tMap r.asHom (𝟙 N) ≫ (S.η (S.tObj R N) ≫ S.γ R R N) ≫
            S.tMap (S.ε R) (𝟙 N) := by simp only [Category.assoc]
        _ = S.η N ≫ S.tMap r.asHom (𝟙 N) ≫ S.tMap (S.η R) (𝟙 N) ≫ S.tMap (S.ε R) (𝟙 N) := by
            rw [S.smc2 R N]
        _ = S.η N ≫ S.tMap r.asHom (𝟙 N) := by
            rw [S.tMap_comp, Category.id_comp, S.smc5, S.tMap_id, Category.comp_id]
    have h10 : ∀ (L : M) (r : End R), rho1 S L R r ≫ S.ε L = S.tMap (𝟙 L) r.asHom ≫ S.ε L := by
      intro L r
      dsimp [rho1]
      simp only [Category.assoc]
      calc S.tMap (𝟙 L) (S.η R) ≫ S.tMap (𝟙 L) (S.tMap r.asHom (𝟙 R)) ≫
            S.γ L R R ≫ S.tMap (S.ε L) (𝟙 R) ≫ S.ε L
          = S.tMap (𝟙 L) (S.η R) ≫ S.tMap (𝟙 L) (S.tMap r.asHom (𝟙 R)) ≫
            (S.γ L R R ≫ S.ε (S.tObj L R)) ≫ S.ε L := by
            rw [S.ε_nat (S.ε L)]; simp only [Category.assoc]
        _ = S.tMap (𝟙 L) (S.η R) ≫ S.tMap (𝟙 L) (S.tMap r.asHom (𝟙 R)) ≫
            S.tMap (𝟙 L) (S.ε R) ≫ S.ε L := by rw [S.smc3 L R]
        _ = S.tMap (𝟙 L) (S.η R ≫ S.tMap r.asHom (𝟙 R) ≫ S.ε R) ≫ S.ε L := by
            simp only [S.tMap_comp_right, Category.assoc]
        _ = S.tMap (𝟙 L) r.asHom ≫ S.ε L := by
            rw [S.ε_nat r.asHom, ← Category.assoc, S.smc5, Category.id_comp]
    intro L M' N r
    have h11 : canonicalMu S N ≫ rho1 S R N r = S.tMap (𝟙 R) (rho1 S R N r) ≫ canonicalMu S N := by
      dsimp [canonicalMu]
      rw [Category.assoc, ← rho1_nat S (S.ε R) (𝟙 N) r, ← Category.assoc, h8_2 R R N r, Category.assoc]
    have h12 : canonicalDelta S L ≫ S.tMap (rho1 S L R r) (𝟙 R) =
        rho1 S L R r ≫ canonicalDelta S L := by
      dsimp [canonicalDelta]
      rw [Category.assoc, h8_1 L R R r, ← Category.assoc, ← rho1_nat S (𝟙 L) (S.η R) r, Category.assoc]
    have h13 : rho1 S R (S.tObj R N) r ≫ canonicalMu S N =
        S.tMap (𝟙 R) (S.tMap r.asHom (𝟙 N)) ≫ canonicalMu S N := by
      dsimp [canonicalMu]
      rw [← Category.assoc, ← h8_1 R R N r, Category.assoc, S.tMap_comp, Category.id_comp,
        h10 R r, S.tMap_comp_left, ← Category.assoc, ← S.γ_nat (𝟙 R) r.asHom (𝟙 N),
        Category.assoc]
    have h14 : canonicalDelta S L ≫ rho1 S (S.tObj L R) R r =
        canonicalDelta S L ≫ S.tMap (S.tMap (𝟙 L) r.asHom) (𝟙 R) := by
      dsimp [canonicalDelta]
      rw [Category.assoc, h8_2 L R R r, ← Category.assoc, S.tMap_comp, Category.id_comp,
        h9 R r, S.tMap_comp_right, Category.assoc, S.γ_nat (𝟙 L) r.asHom (𝟙 R), ← Category.assoc]
    exact ⟨h8_1 L M' N r, h8_2 L M' N r, h9 N r, h10 L r, h11, h12, h13, h14⟩

-- ============================================================
-- Equalizers (center) and coequalizers (quotient) of E-objects
-- ============================================================

noncomputable def lam1Pi {M : Type 1} [Category.{0} M] {R : M} (S : RightMonoidalStruct M R)
    [HasLimits M] (L M' : EObj S) :
    S.tObj L.obj M'.obj ⟶ ∏ᶜ (fun _ : End R => S.tObj L.obj M'.obj) :=
  Pi.lift (fun r => S.tMap (L.act r).asHom (𝟙 M'.obj))

noncomputable def rho1Pi {M : Type 1} [Category.{0} M] {R : M} (S : RightMonoidalStruct M R)
    [HasLimits M] (L M' : EObj S) :
    S.tObj L.obj M'.obj ⟶ ∏ᶜ (fun _ : End R => S.tObj L.obj M'.obj) :=
  Pi.lift (fun r => rho1 S L.obj M'.obj r)

noncomputable def rho1Sigma {M : Type 1} [Category.{0} M] {R : M} (S : RightMonoidalStruct M R)
    [HasColimits M] (L M' : EObj S) :
    (∐ (fun _ : End R => S.tObj L.obj M'.obj)) ⟶ S.tObj L.obj M'.obj :=
  Sigma.desc (fun r => rho1 S L.obj M'.obj r)

noncomputable def lam2Sigma {M : Type 1} [Category.{0} M] {R : M} (S : RightMonoidalStruct M R)
    [HasColimits M] (L M' : EObj S) :
    (∐ (fun _ : End R => S.tObj L.obj M'.obj)) ⟶ S.tObj L.obj M'.obj :=
  Sigma.desc (fun r => S.tMap (𝟙 L.obj) (M'.act r).asHom)

-- Chosen equalizer of (lam1Pi, rho1Pi) equipped with the inherited lambda_2 action
structure CenterChoice {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) [HasLimits M] (L M' : EObj S) : Type 1 where
  obj : EObj S
  z : obj.obj ⟶ S.tObj L.obj M'.obj
  cond : z ≫ lam1Pi S L M' = z ≫ rho1Pi S L M'
  isLimit : IsLimit (Fork.ofι z cond)
  act_spec : ∀ r : End R, (obj.act r).asHom ≫ z = z ≫ S.tMap (𝟙 L.obj) (M'.act r).asHom

lemma CenterChoice.eq_action {M : Type 1} [Category.{0} M] {R : M}
    {S : RightMonoidalStruct M R} [HasLimits M] {L M' : EObj S}
    (C : CenterChoice S L M') (r : End R) :
    C.z ≫ S.tMap (L.act r).asHom (𝟙 M'.obj) = C.z ≫ rho1 S L.obj M'.obj r := by
  have h := congrArg (fun k => k ≫ Pi.π (fun _ : End R => S.tObj L.obj M'.obj) r) C.cond
  simpa [lam1Pi, rho1Pi, Category.assoc] using h

lemma CenterChoice.hom_ext {M : Type 1} [Category.{0} M] {R : M}
    {S : RightMonoidalStruct M R} [HasLimits M] {L M' : EObj S}
    (C : CenterChoice S L M') {X : M} {f g : X ⟶ C.obj.obj}
    (h : f ≫ C.z = g ≫ C.z) : f = g :=
  Fork.IsLimit.hom_ext C.isLimit h

lemma CenterChoice.lift_exists_unique {M : Type 1} [Category.{0} M] {R : M}
    {S : RightMonoidalStruct M R} [HasLimits M] {L M' : EObj S}
    (C : CenterChoice S L M') {X : M} (f : X ⟶ S.tObj L.obj M'.obj)
    (hf : ∀ r : End R, f ≫ S.tMap (L.act r).asHom (𝟙 M'.obj) = f ≫ rho1 S L.obj M'.obj r) :
    ∃! u : X ⟶ C.obj.obj, u ≫ C.z = f := by
  have hcond : f ≫ lam1Pi S L M' = f ≫ rho1Pi S L M' := by
    apply Limits.limit.hom_ext
    intro r
    simpa [lam1Pi, rho1Pi, Category.assoc] using hf r.as
  have hι : Fork.IsLimit.lift C.isLimit f hcond ≫ C.z = f := Fork.IsLimit.lift_ι C.isLimit
  refine ⟨Fork.IsLimit.lift C.isLimit f hcond, hι, fun u hu => ?_⟩
  exact C.hom_ext (hu.trans hι.symm)

noncomputable def CenterChoice.canonical {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) [HasLimits M] (L M' : EObj S) : CenterChoice S L M' := by
  let Z : M := equalizer (lam1Pi S L M') (rho1Pi S L M')
  let z : Z ⟶ S.tObj L.obj M'.obj := equalizer.ι (lam1Pi S L M') (rho1Pi S L M')
  have hz : z ≫ lam1Pi S L M' = z ≫ rho1Pi S L M' := equalizer.condition _ _
  have hlim : IsLimit (Fork.ofι z hz) := equalizerIsEqualizer _ _
  have hlift : ∀ {X : M} (f : X ⟶ S.tObj L.obj M'.obj)
      (hf : f ≫ lam1Pi S L M' = f ≫ rho1Pi S L M'),
      Fork.IsLimit.lift hlim f hf ≫ z = f :=
    fun f hf => Fork.IsLimit.lift_ι hlim
  have hact_cond : ∀ r : End R,
      (z ≫ S.tMap (𝟙 L.obj) (M'.act r).asHom) ≫ lam1Pi S L M' =
      (z ≫ S.tMap (𝟙 L.obj) (M'.act r).asHom) ≫ rho1Pi S L M' := by
    intro r
    apply Limits.limit.hom_ext
    intro s
    have hs : z ≫ S.tMap (L.act s.as).asHom (𝟙 M'.obj) = z ≫ rho1 S L.obj M'.obj s.as := by
      have h := congrArg (fun k => k ≫ Pi.π (fun _ : End R => S.tObj L.obj M'.obj) s.as) hz
      simpa [lam1Pi, rho1Pi, Category.assoc] using h
    simp only [lam1Pi, rho1Pi, Category.assoc, limit.lift_π, Fan.mk_π_app]
    rw [S.tMap_comp, Category.id_comp, Category.comp_id]
    have hcomm : S.tMap (L.act s.as).asHom (M'.act r).asHom =
        S.tMap (L.act s.as).asHom (𝟙 M'.obj) ≫ S.tMap (𝟙 L.obj) (M'.act r).asHom := by
      rw [S.tMap_comp, Category.comp_id, Category.id_comp]
    rw [hcomm, ← Category.assoc, hs, Category.assoc, rho1_nat S (𝟙 L.obj) (M'.act r).asHom s.as]
  let actHom : End R →* End Z :=
    { toFun := fun r => End.of (Fork.IsLimit.lift hlim (z ≫ S.tMap (𝟙 L.obj) (M'.act r).asHom) (hact_cond r))
      map_one' := by
        apply End.homEquiv.injective
        apply Fork.IsLimit.hom_ext hlim
        change Fork.IsLimit.lift hlim _ _ ≫ z = 𝟙 Z ≫ z
        rw [hlift, Category.id_comp]
        have h1 : (M'.act 1).asHom = 𝟙 M'.obj := by rw [map_one]; rfl
        rw [h1, S.tMap_id, Category.comp_id]
      map_mul' := fun r₁ r₂ => by
        apply End.homEquiv.injective
        apply Fork.IsLimit.hom_ext hlim
        change Fork.IsLimit.lift hlim _ _ ≫ z =
          (Fork.IsLimit.lift hlim _ _ ≫ Fork.IsLimit.lift hlim _ _) ≫ z
        rw [hlift, Category.assoc, hlift, ← Category.assoc, hlift,
          Category.assoc, S.tMap_comp, Category.id_comp]
        have hm : (M'.act (r₁ * r₂)).asHom = (M'.act r₂).asHom ≫ (M'.act r₁).asHom := by
          rw [map_mul]; rfl
        rw [hm] }
  exact
    { obj := ⟨Z, actHom⟩
      z := z
      cond := hz
      isLimit := hlim
      act_spec := fun r => hlift _ _ }

lemma centerMap_cond {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) [HasLimits M]
    (C : ∀ L M' : EObj S, CenterChoice S L M') {p q : EObj S × EObj S} (f : p ⟶ q) :
    ∀ r : End R,
      ((C p.1 p.2).z ≫ S.tMap f.1.hom f.2.hom) ≫ S.tMap (q.1.act r).asHom (𝟙 q.2.obj) =
      ((C p.1 p.2).z ≫ S.tMap f.1.hom f.2.hom) ≫ rho1 S q.1.obj q.2.obj r := by
  intro r
  rw [Category.assoc, S.tMap_comp, Category.comp_id, ← f.1.comm r,
    show S.tMap ((p.1.act r).asHom ≫ f.1.hom) f.2.hom =
      S.tMap (p.1.act r).asHom (𝟙 p.2.obj) ≫ S.tMap f.1.hom f.2.hom by
      rw [S.tMap_comp, Category.id_comp]]
  rw [← Category.assoc, (C p.1 p.2).eq_action r, Category.assoc,
    rho1_nat S f.1.hom f.2.hom r, ← Category.assoc]

noncomputable def centerMap {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) [HasLimits M]
    (C : ∀ L M' : EObj S, CenterChoice S L M') {p q : EObj S × EObj S} (f : p ⟶ q) :
    (C p.1 p.2).obj ⟶ (C q.1 q.2).obj := by
  let hcond := centerMap_cond S C f
  let u := ((C q.1 q.2).lift_exists_unique ((C p.1 p.2).z ≫ S.tMap f.1.hom f.2.hom) hcond).choose
  have hu : u ≫ (C q.1 q.2).z = (C p.1 p.2).z ≫ S.tMap f.1.hom f.2.hom :=
    ((C q.1 q.2).lift_exists_unique _ hcond).choose_spec.1
  refine ⟨u, fun r => ?_⟩
  apply (C q.1 q.2).hom_ext
  rw [Category.assoc, hu, ← Category.assoc, (C p.1 p.2).act_spec r, Category.assoc,
    S.tMap_comp, Category.id_comp, f.2.comm r,
    show S.tMap f.1.hom (f.2.hom ≫ (q.2.act r).asHom) =
      S.tMap f.1.hom f.2.hom ≫ S.tMap (𝟙 q.1.obj) (q.2.act r).asHom by
      rw [S.tMap_comp, Category.comp_id]]
  rw [← Category.assoc, ← hu, Category.assoc, ← (C q.1 q.2).act_spec r, ← Category.assoc]

lemma centerMap_z {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) [HasLimits M]
    (C : ∀ L M' : EObj S, CenterChoice S L M') {p q : EObj S × EObj S} (f : p ⟶ q) :
    (centerMap S C f).hom ≫ (C q.1 q.2).z = (C p.1 p.2).z ≫ S.tMap f.1.hom f.2.hom :=
  ((C q.1 q.2).lift_exists_unique _ (centerMap_cond S C f)).choose_spec.1

noncomputable def centerFunctor {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) [HasLimits M]
    (C : ∀ L M' : EObj S, CenterChoice S L M') : EObj S × EObj S ⥤ EObj S where
  obj p := (C p.1 p.2).obj
  map f := centerMap S C f
  map_id p := by
    apply EObjHom.ext
    apply (C p.1 p.2).hom_ext
    rw [centerMap_z]
    change (C p.1 p.2).z ≫ S.tMap (𝟙 p.1.obj) (𝟙 p.2.obj) = 𝟙 (C p.1 p.2).obj.obj ≫ (C p.1 p.2).z
    rw [S.tMap_id, Category.comp_id, Category.id_comp]
  map_comp f g := by
    apply EObjHom.ext
    apply (C _ _).hom_ext
    change (centerMap S C (f ≫ g)).hom ≫ (C _ _).z = ((centerMap S C f).hom ≫ (centerMap S C g).hom) ≫ (C _ _).z
    rw [centerMap_z, Category.assoc, centerMap_z, ← Category.assoc, centerMap_z, Category.assoc, S.tMap_comp]
    rfl

structure QuotientChoice {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) [HasColimits M] (L M' : EObj S) : Type 1 where
  obj : EObj S
  q : S.tObj L.obj M'.obj ⟶ obj.obj
  cond : rho1Sigma S L M' ≫ q = lam2Sigma S L M' ≫ q
  isColimit : IsColimit (Cofork.ofπ q cond)
  act_spec : ∀ r : End R, q ≫ (obj.act r).asHom = S.tMap (L.act r).asHom (𝟙 M'.obj) ≫ q

lemma QuotientChoice.eq_action {M : Type 1} [Category.{0} M] {R : M}
    {S : RightMonoidalStruct M R} [HasColimits M] {L M' : EObj S}
    (C : QuotientChoice S L M') (r : End R) :
    rho1 S L.obj M'.obj r ≫ C.q = S.tMap (𝟙 L.obj) (M'.act r).asHom ≫ C.q := by
  have h := congrArg (fun k => Sigma.ι (fun _ : End R => S.tObj L.obj M'.obj) r ≫ k) C.cond
  simpa [rho1Sigma, lam2Sigma, Category.assoc] using h

lemma QuotientChoice.hom_ext {M : Type 1} [Category.{0} M] {R : M}
    {S : RightMonoidalStruct M R} [HasColimits M] {L M' : EObj S}
    (C : QuotientChoice S L M') {X : M} {f g : C.obj.obj ⟶ X}
    (h : C.q ≫ f = C.q ≫ g) : f = g :=
  Cofork.IsColimit.hom_ext C.isColimit h

lemma QuotientChoice.desc_exists_unique {M : Type 1} [Category.{0} M] {R : M}
    {S : RightMonoidalStruct M R} [HasColimits M] {L M' : EObj S}
    (C : QuotientChoice S L M') {X : M} (f : S.tObj L.obj M'.obj ⟶ X)
    (hf : ∀ r : End R, rho1 S L.obj M'.obj r ≫ f = S.tMap (𝟙 L.obj) (M'.act r).asHom ≫ f) :
    ∃! u : C.obj.obj ⟶ X, C.q ≫ u = f := by
  have hcond : rho1Sigma S L M' ≫ f = lam2Sigma S L M' ≫ f := by
    apply Limits.colimit.hom_ext
    intro r
    simpa [rho1Sigma, lam2Sigma, Category.assoc] using hf r.as
  have hπ : C.q ≫ Cofork.IsColimit.desc C.isColimit f hcond = f := Cofork.IsColimit.π_desc C.isColimit
  refine ⟨Cofork.IsColimit.desc C.isColimit f hcond, hπ, fun u hu => ?_⟩
  exact C.hom_ext (hu.trans hπ.symm)

lemma quotientMap_cond {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) [HasColimits M]
    (C : ∀ L M' : EObj S, QuotientChoice S L M') {p q : EObj S × EObj S} (f : p ⟶ q) :
    ∀ r : End R,
      rho1 S p.1.obj p.2.obj r ≫ (S.tMap f.1.hom f.2.hom ≫ (C q.1 q.2).q) =
      S.tMap (𝟙 p.1.obj) (p.2.act r).asHom ≫ (S.tMap f.1.hom f.2.hom ≫ (C q.1 q.2).q) := by
  intro r
  rw [← Category.assoc, rho1_nat S f.1.hom f.2.hom r, Category.assoc, (C q.1 q.2).eq_action r,
    ← Category.assoc, S.tMap_comp, Category.comp_id, ← f.2.comm r,
    show S.tMap f.1.hom ((p.2.act r).asHom ≫ f.2.hom) =
      S.tMap (𝟙 p.1.obj) (p.2.act r).asHom ≫ S.tMap f.1.hom f.2.hom by
      rw [S.tMap_comp, Category.id_comp]]
  rw [Category.assoc]

noncomputable def quotientMap {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) [HasColimits M]
    (C : ∀ L M' : EObj S, QuotientChoice S L M') {p q : EObj S × EObj S} (f : p ⟶ q) :
    (C p.1 p.2).obj ⟶ (C q.1 q.2).obj := by
  let hcond := quotientMap_cond S C f
  let u := ((C p.1 p.2).desc_exists_unique (S.tMap f.1.hom f.2.hom ≫ (C q.1 q.2).q) hcond).choose
  have hu : (C p.1 p.2).q ≫ u = S.tMap f.1.hom f.2.hom ≫ (C q.1 q.2).q :=
    ((C p.1 p.2).desc_exists_unique _ hcond).choose_spec.1
  refine ⟨u, fun r => ?_⟩
  apply (C p.1 p.2).hom_ext
  rw [← Category.assoc, (C p.1 p.2).act_spec r, Category.assoc, hu, ← Category.assoc,
    S.tMap_comp, Category.id_comp, f.1.comm r,
    show S.tMap (f.1.hom ≫ (q.1.act r).asHom) f.2.hom =
      S.tMap f.1.hom f.2.hom ≫ S.tMap (q.1.act r).asHom (𝟙 q.2.obj) by
      rw [S.tMap_comp, Category.comp_id]]
  rw [Category.assoc, ← (C q.1 q.2).act_spec r, ← Category.assoc, ← hu, Category.assoc]

lemma quotientMap_q {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) [HasColimits M]
    (C : ∀ L M' : EObj S, QuotientChoice S L M') {p q : EObj S × EObj S} (f : p ⟶ q) :
    (C p.1 p.2).q ≫ (quotientMap S C f).hom = S.tMap f.1.hom f.2.hom ≫ (C q.1 q.2).q :=
  ((C p.1 p.2).desc_exists_unique _ (quotientMap_cond S C f)).choose_spec.1

noncomputable def quotientFunctor {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) [HasColimits M]
    (C : ∀ L M' : EObj S, QuotientChoice S L M') : EObj S × EObj S ⥤ EObj S where
  obj p := (C p.1 p.2).obj
  map f := quotientMap S C f
  map_id p := by
    apply EObjHom.ext
    apply (C p.1 p.2).hom_ext
    rw [quotientMap_q]
    change S.tMap (𝟙 p.1.obj) (𝟙 p.2.obj) ≫ (C p.1 p.2).q = (C p.1 p.2).q ≫ 𝟙 (C p.1 p.2).obj.obj
    rw [S.tMap_id, Category.id_comp, Category.comp_id]
  map_comp f g := by
    apply EObjHom.ext
    apply (C _ _).hom_ext
    change (C _ _).q ≫ (quotientMap S C (f ≫ g)).hom = (C _ _).q ≫ (quotientMap S C f).hom ≫ (quotientMap S C g).hom
    rw [quotientMap_q, ← Category.assoc, quotientMap_q, Category.assoc, quotientMap_q, ← Category.assoc, S.tMap_comp]
    rfl

-- ============================================================
-- Section 7 helpers: Bimonads, fusion operators, induced structures
-- ============================================================

structure OpmonoidalMonadStruct {E : Type 1} [Category.{0} E] {R : E}
    (S : RightMonoidalStruct E R) (O : CategoryTheory.Monad E) : Type 1 where
  O2 : ∀ M' N : E, O.obj (S.tObj M' N) ⟶ S.tObj (O.obj M') (O.obj N)
  O2_nat : ∀ {M₁ M₂ N₁ N₂ : E} (f : M₁ ⟶ M₂) (g : N₁ ⟶ N₂),
    O.map (S.tMap f g) ≫ O2 M₂ N₂ = O2 M₁ N₁ ≫ S.tMap (O.map f) (O.map g)
  O0 : O.obj R ⟶ R
  opmon1 : ∀ L M' N : E,
    O2 L (S.tObj M' N) ≫ S.tMap (𝟙 (O.obj L)) (O2 M' N) ≫ S.γ (O.obj L) (O.obj M') (O.obj N) =
      O.map (S.γ L M' N) ≫ O2 (S.tObj L M') N ≫ S.tMap (O2 L M') (𝟙 (O.obj N))
  opmon2 : ∀ N : E,
    O.map (S.η N) ≫ O2 R N ≫ S.tMap O0 (𝟙 (O.obj N)) = S.η (O.obj N)
  opmon3 : ∀ M' : E,
    O2 M' R ≫ S.tMap (𝟙 (O.obj M')) O0 ≫ S.ε (O.obj M') = O.map (S.ε M')
  opmon4 : ∀ M' N : E,
    O.map (O2 M' N) ≫ O2 (O.obj M') (O.obj N) ≫ S.tMap (O.μ.app M') (O.μ.app N) =
      O.μ.app (S.tObj M' N) ≫ O2 M' N
  opmon5 : O.μ.app R ≫ O0 = O.map O0 ≫ O0
  opmon6 : ∀ M' N : E,
    O.η.app (S.tObj M' N) ≫ O2 M' N = S.tMap (O.η.app M') (O.η.app N)
  opmon7 : O.η.app R ≫ O0 = 𝟙 R

structure FusionOpStruct {E : Type 1} [Category.{0} E] {R : E}
    (S : RightMonoidalStruct E R) (O : CategoryTheory.Monad E) : Type 1 where
  h : ∀ M' N : E, O.obj (S.tObj M' (O.obj N)) ⟶ S.tObj (O.obj M') (O.obj N)
  h_nat : ∀ {M₁ M₂ N₁ N₂ : E} (f : M₁ ⟶ M₂) (g : N₁ ⟶ N₂),
    O.map (S.tMap f (O.map g)) ≫ h M₂ N₂ = h M₁ N₁ ≫ S.tMap (O.map f) (O.map g)
  O0 : O.obj R ⟶ R
  h0 : ∀ M' N : E,
    h M' (O.obj N) ≫ S.tMap (𝟙 (O.obj M')) (O.μ.app N) =
      O.map (S.tMap (𝟙 M') (O.μ.app N)) ≫ h M' N
  h1 : ∀ L M' N : E,
    O.map (S.tMap (𝟙 L) (h M' N)) ≫ O.map (S.γ L (O.obj M') (O.obj N)) ≫
      h (S.tObj L (O.obj M')) N ≫ S.tMap (h L M') (𝟙 (O.obj N)) =
      h L (S.tObj M' (O.obj N)) ≫ S.tMap (𝟙 (O.obj L)) (h M' N) ≫
        S.γ (O.obj L) (O.obj M') (O.obj N)
  h2 : ∀ M' N : E,
    O.η.app (S.tObj M' (O.obj N)) ≫ h M' N = S.tMap (O.η.app M') (𝟙 (O.obj N))
  h3 : ∀ N : E,
    O.map (S.η (O.obj N)) ≫ h R N ≫ S.tMap O0 (𝟙 (O.obj N)) = O.μ.app N ≫ S.η (O.obj N)
  h4 : ∀ M' : E,
    h M' R ≫ S.tMap (𝟙 (O.obj M')) O0 ≫ S.ε (O.obj M') =
      O.map (S.tMap (𝟙 M') O0) ≫ O.map (S.ε M')
  h5 : ∀ M' N : E,
    O.map (h M' N) ≫ h (O.obj M') N ≫ S.tMap (O.μ.app M') (𝟙 (O.obj N)) =
      O.μ.app (S.tObj M' (O.obj N)) ≫ h M' N
  h6 : O.η.app R ≫ O0 = 𝟙 R

lemma OpmonoidalMonadStruct.ext {E : Type 1} [Category.{0} E] {R : E}
    {S : RightMonoidalStruct E R} {O : CategoryTheory.Monad E}
    {A B : OpmonoidalMonadStruct S O}
    (h2 : A.O2 = B.O2) (h0 : A.O0 = B.O0) : A = B := by
  cases A; cases B; cases h2; cases h0; rfl

lemma FusionOpStruct.ext {E : Type 1} [Category.{0} E] {R : E}
    {S : RightMonoidalStruct E R} {O : CategoryTheory.Monad E}
    {A B : FusionOpStruct S O}
    (hh : A.h = B.h) (h0 : A.O0 = B.O0) : A = B := by
  cases A; cases B; cases hh; cases h0; rfl

def fusionOfOpmon {E : Type 1} [Category.{0} E] {R : E}
    {S : RightMonoidalStruct E R} {O : CategoryTheory.Monad E}
    (B : OpmonoidalMonadStruct S O) : FusionOpStruct S O where
  h M' N := B.O2 M' (O.obj N) ≫ S.tMap (𝟙 (O.obj M')) (O.μ.app N)
  h_nat f g := by
    have hμ : O.map (O.map g) ≫ O.μ.app _ = O.μ.app _ ≫ O.map g := O.μ.naturality g
    rw [← Category.assoc, B.O2_nat f (O.map g), Category.assoc, S.tMap_comp, Category.comp_id, hμ,
      Category.assoc, S.tMap_comp, Category.id_comp]
  O0 := B.O0
  h0 M' N := by
    have hnat := B.O2_nat (𝟙 M') (O.μ.app N)
    dsimp at hnat
    rw [O.map_id] at hnat
    rw [Category.assoc, S.tMap_comp, Category.id_comp, ← O.assoc N, S.tMap_comp_right,
      ← Category.assoc, ← hnat, Category.assoc]
  h1 L M' N := by
    calc O.map (S.tMap (𝟙 L) (B.O2 M' (O.obj N) ≫ S.tMap (𝟙 (O.obj M')) (O.μ.app N))) ≫
          O.map (S.γ L (O.obj M') (O.obj N)) ≫
          (B.O2 (S.tObj L (O.obj M')) (O.obj N) ≫ S.tMap (𝟙 _) (O.μ.app N)) ≫
          S.tMap (B.O2 L (O.obj M') ≫ S.tMap (𝟙 (O.obj L)) (O.μ.app M')) (𝟙 (O.obj N))
        = O.map (S.tMap (𝟙 L) (B.O2 M' (O.obj N))) ≫
          O.map (S.tMap (𝟙 L) (S.tMap (𝟙 (O.obj M')) (O.μ.app N))) ≫
          O.map (S.γ L (O.obj M') (O.obj N)) ≫
          B.O2 (S.tObj L (O.obj M')) (O.obj N) ≫
          S.tMap (B.O2 L (O.obj M')) (O.μ.app N) ≫
          S.tMap (S.tMap (𝟙 (O.obj L)) (O.μ.app M')) (𝟙 (O.obj N)) := by
          rw [S.tMap_comp_right, O.map_comp]
          simp only [Category.assoc]
          congr 1; congr 1; congr 1; congr 1
          simp only [S.tMap_comp, Category.id_comp, Category.comp_id]
      _ = O.map (S.tMap (𝟙 L) (B.O2 M' (O.obj N))) ≫
          O.map (S.γ L (O.obj M') (O.obj (O.obj N))) ≫
          O.map (S.tMap (𝟙 (S.tObj L (O.obj M'))) (O.μ.app N)) ≫
          B.O2 (S.tObj L (O.obj M')) (O.obj N) ≫
          S.tMap (B.O2 L (O.obj M')) (O.μ.app N) ≫
          S.tMap (S.tMap (𝟙 (O.obj L)) (O.μ.app M')) (𝟙 (O.obj N)) := by
          have hγ := S.γ_nat (𝟙 L) (𝟙 (O.obj M')) (O.μ.app N)
          dsimp at hγ
          rw [S.tMap_id] at hγ
          congr 1
          rw [← Category.assoc, ← Category.assoc, ← O.map_comp, hγ, O.map_comp]
          simp only [Category.assoc]
      _ = O.map (S.tMap (𝟙 L) (B.O2 M' (O.obj N))) ≫
          (O.map (S.γ L (O.obj M') (O.obj (O.obj N))) ≫
            B.O2 (S.tObj L (O.obj M')) (O.obj (O.obj N)) ≫
            S.tMap (B.O2 L (O.obj M')) (𝟙 (O.obj (O.obj (O.obj N))))) ≫
          S.tMap (S.tMap (𝟙 (O.obj L)) (O.μ.app M')) (O.map (O.μ.app N) ≫ O.μ.app N) := by
          have hnat := B.O2_nat (𝟙 (S.tObj L (O.obj M'))) (O.μ.app N)
          dsimp at hnat
          rw [O.map_id] at hnat
          simp only [Category.assoc]
          congr 1; congr 1
          rw [← Category.assoc (O.map (S.tMap (𝟙 (S.tObj L (O.obj M'))) (O.μ.app N))), hnat]
          simp only [Category.assoc, S.tMap_comp, Category.id_comp, Category.comp_id]
      _ = O.map (S.tMap (𝟙 L) (B.O2 M' (O.obj N))) ≫
          (B.O2 L (S.tObj (O.obj M') (O.obj (O.obj N))) ≫
            S.tMap (𝟙 (O.obj L)) (B.O2 (O.obj M') (O.obj (O.obj N))) ≫
            S.γ (O.obj L) (O.obj (O.obj M')) (O.obj (O.obj (O.obj N)))) ≫
          S.tMap (S.tMap (𝟙 (O.obj L)) (O.μ.app M')) (O.μ.app (O.obj N) ≫ O.μ.app N) := by
          rw [← B.opmon1 L (O.obj M') (O.obj (O.obj N)), O.assoc N]
      _ = B.O2 L (O.obj (S.tObj M' (O.obj N))) ≫
          S.tMap (𝟙 (O.obj L)) (O.map (B.O2 M' (O.obj N)) ≫ B.O2 (O.obj M') (O.obj (O.obj N)) ≫
            S.tMap (O.μ.app M') (O.μ.app (O.obj N))) ≫
          S.tMap (𝟙 (O.obj L)) (S.tMap (𝟙 (O.obj M')) (O.μ.app N)) ≫
          S.γ (O.obj L) (O.obj M') (O.obj N) := by
          have hnat := B.O2_nat (𝟙 L) (B.O2 M' (O.obj N))
          rw [O.map_id] at hnat
          simp only [Category.assoc]
          rw [← Category.assoc (O.map (S.tMap (𝟙 L) (B.O2 M' (O.obj N)))), hnat]
          simp only [Category.assoc]
          congr 1
          have hγ := S.γ_nat (𝟙 (O.obj L)) (O.μ.app M') (O.μ.app (O.obj N) ≫ O.μ.app N)
          dsimp at hγ
          rw [← hγ]
          simp only [S.tMap_comp_right, Category.assoc]
          congr 1; congr 1
          simp only [← Category.assoc, S.tMap_comp, Category.id_comp, Category.comp_id]
      _ = B.O2 L (O.obj (S.tObj M' (O.obj N))) ≫
          S.tMap (𝟙 (O.obj L)) (O.μ.app (S.tObj M' (O.obj N)) ≫ B.O2 M' (O.obj N)) ≫
          S.tMap (𝟙 (O.obj L)) (S.tMap (𝟙 (O.obj M')) (O.μ.app N)) ≫
          S.γ (O.obj L) (O.obj M') (O.obj N) := by
          rw [B.opmon4 M' (O.obj N)]
      _ = (B.O2 L (O.obj (S.tObj M' (O.obj N))) ≫ S.tMap (𝟙 (O.obj L)) (O.μ.app (S.tObj M' (O.obj N)))) ≫
          S.tMap (𝟙 (O.obj L)) (B.O2 M' (O.obj N) ≫ S.tMap (𝟙 (O.obj M')) (O.μ.app N)) ≫
          S.γ (O.obj L) (O.obj M') (O.obj N) := by
          simp only [S.tMap_comp_right, Category.assoc]
  h2 M' N := by
    rw [← Category.assoc, B.opmon6 M' (O.obj N), S.tMap_comp, Category.comp_id, O.left_unit N]
  h3 N := by
    calc O.map (S.η (O.obj N)) ≫ (B.O2 R (O.obj N) ≫ S.tMap (𝟙 (O.obj R)) (O.μ.app N)) ≫
          S.tMap B.O0 (𝟙 (O.obj N))
        = (O.map (S.η (O.obj N)) ≫ B.O2 R (O.obj N) ≫ S.tMap B.O0 (𝟙 (O.obj (O.obj N)))) ≫
          S.tMap (𝟙 R) (O.μ.app N) := by
          simp only [Category.assoc]
          congr 1; congr 1
          rw [S.tMap_comp, S.tMap_comp, Category.id_comp, Category.comp_id,
            Category.comp_id, Category.id_comp]
      _ = S.η (O.obj (O.obj N)) ≫ S.tMap (𝟙 R) (O.μ.app N) := by rw [B.opmon2 (O.obj N)]
      _ = O.μ.app N ≫ S.η (O.obj N) := (S.η_nat (O.μ.app N)).symm
  h4 M' := by
    calc (B.O2 M' (O.obj R) ≫ S.tMap (𝟙 (O.obj M')) (O.μ.app R)) ≫
          S.tMap (𝟙 (O.obj M')) B.O0 ≫ S.ε (O.obj M')
        = B.O2 M' (O.obj R) ≫ S.tMap (𝟙 (O.obj M')) (O.μ.app R ≫ B.O0) ≫ S.ε (O.obj M') := by
          simp only [S.tMap_comp_right, Category.assoc]
      _ = B.O2 M' (O.obj R) ≫ S.tMap (𝟙 (O.obj M')) (O.map B.O0) ≫
          S.tMap (𝟙 (O.obj M')) B.O0 ≫ S.ε (O.obj M') := by
          rw [B.opmon5, S.tMap_comp_right, Category.assoc]
      _ = O.map (S.tMap (𝟙 M') B.O0) ≫ B.O2 M' R ≫ S.tMap (𝟙 (O.obj M')) B.O0 ≫ S.ε (O.obj M') := by
          have hnat := B.O2_nat (𝟙 M') B.O0
          rw [O.map_id] at hnat
          rw [← Category.assoc, ← hnat, Category.assoc]
      _ = O.map (S.tMap (𝟙 M') B.O0) ≫ O.map (S.ε M') := by rw [B.opmon3 M']
  h5 M' N := by
    calc O.map (B.O2 M' (O.obj N) ≫ S.tMap (𝟙 (O.obj M')) (O.μ.app N)) ≫
          (B.O2 (O.obj M') (O.obj N) ≫ S.tMap (𝟙 (O.obj (O.obj M'))) (O.μ.app N)) ≫
          S.tMap (O.μ.app M') (𝟙 (O.obj N))
        = O.map (B.O2 M' (O.obj N)) ≫
          (O.map (S.tMap (𝟙 (O.obj M')) (O.μ.app N)) ≫ B.O2 (O.obj M') (O.obj N)) ≫
          S.tMap (O.μ.app M') (O.μ.app N) := by
          rw [O.map_comp]; simp only [Category.assoc, S.tMap_comp, Category.id_comp, Category.comp_id]
      _ = O.map (B.O2 M' (O.obj N)) ≫ B.O2 (O.obj M') (O.obj (O.obj N)) ≫
          S.tMap (O.μ.app M') (O.map (O.μ.app N) ≫ O.μ.app N) := by
          have hnat := B.O2_nat (𝟙 (O.obj M')) (O.μ.app N)
          dsimp at hnat
          rw [O.map_id] at hnat
          rw [hnat, Category.assoc, S.tMap_comp, Category.id_comp]
      _ = (O.map (B.O2 M' (O.obj N)) ≫ B.O2 (O.obj M') (O.obj (O.obj N)) ≫
            S.tMap (O.μ.app M') (O.μ.app (O.obj N))) ≫
          S.tMap (𝟙 (O.obj M')) (O.μ.app N) := by
          rw [O.assoc N]; simp only [Category.assoc, S.tMap_comp, Category.comp_id]
      _ = O.μ.app (S.tObj M' (O.obj N)) ≫ B.O2 M' (O.obj N) ≫
          S.tMap (𝟙 (O.obj M')) (O.μ.app N) := by
          rw [B.opmon4 M' (O.obj N), Category.assoc]
  h6 := B.opmon7

def opmonOfFusion {E : Type 1} [Category.{0} E] {R : E}
    {S : RightMonoidalStruct E R} {O : CategoryTheory.Monad E}
    (F : FusionOpStruct S O) : OpmonoidalMonadStruct S O where
  O2 M' N := O.map (S.tMap (𝟙 M') (O.η.app N)) ≫ F.h M' N
  O2_nat f g := by
    have hη : g ≫ O.η.app _ = O.η.app _ ≫ O.map g := O.η.naturality g
    rw [← Category.assoc, ← O.map_comp, S.tMap_comp, Category.comp_id, hη,
      show S.tMap f (O.η.app _ ≫ O.map g) = S.tMap (𝟙 _) (O.η.app _) ≫ S.tMap f (O.map g) by
        rw [S.tMap_comp, Category.id_comp],
      O.map_comp, Category.assoc, F.h_nat f g, ← Category.assoc]
  O0 := F.O0
  opmon1 L M' N := by
    have hop6 : ∀ A B : E,
        O.η.app (S.tObj A B) ≫ O.map (S.tMap (𝟙 A) (O.η.app B)) ≫ F.h A B =
        S.tMap (O.η.app A) (O.η.app B) := by
      intro A B
      have hη : S.tMap (𝟙 A) (O.η.app B) ≫ O.η.app (S.tObj A (O.obj B)) =
          O.η.app (S.tObj A B) ≫ O.map (S.tMap (𝟙 A) (O.η.app B)) :=
        O.η.naturality (S.tMap (𝟙 A) (O.η.app B))
      rw [← Category.assoc, ← hη, Category.assoc, F.h2 A B, S.tMap_comp,
        Category.id_comp, Category.comp_id]
    calc (O.map (S.tMap (𝟙 L) (O.η.app (S.tObj M' N))) ≫ F.h L (S.tObj M' N)) ≫
          S.tMap (𝟙 (O.obj L)) (O.map (S.tMap (𝟙 M') (O.η.app N)) ≫ F.h M' N) ≫
          S.γ (O.obj L) (O.obj M') (O.obj N)
        = O.map (S.tMap (𝟙 L) (O.η.app (S.tObj M' N))) ≫
          O.map (S.tMap (𝟙 L) (O.map (S.tMap (𝟙 M') (O.η.app N)))) ≫
          F.h L (S.tObj M' (O.obj N)) ≫ S.tMap (𝟙 (O.obj L)) (F.h M' N) ≫
          S.γ (O.obj L) (O.obj M') (O.obj N) := by
          have hnat := F.h_nat (𝟙 L) (S.tMap (𝟙 M') (O.η.app N))
          dsimp at hnat
          rw [O.map_id] at hnat
          simp only [Category.assoc]
          congr 1
          rw [S.tMap_comp_right]
          simp only [← Category.assoc]
          rw [← hnat]
      _ = O.map (S.tMap (𝟙 L) (O.η.app (S.tObj M' N))) ≫
          O.map (S.tMap (𝟙 L) (O.map (S.tMap (𝟙 M') (O.η.app N)))) ≫
          O.map (S.tMap (𝟙 L) (F.h M' N)) ≫ O.map (S.γ L (O.obj M') (O.obj N)) ≫
          F.h (S.tObj L (O.obj M')) N ≫ S.tMap (F.h L M') (𝟙 (O.obj N)) := by
          rw [← F.h1 L M' N]
      _ = O.map (S.tMap (𝟙 L) (O.η.app (S.tObj M' N) ≫
            O.map (S.tMap (𝟙 M') (O.η.app N)) ≫ F.h M' N)) ≫
          O.map (S.γ L (O.obj M') (O.obj N)) ≫
          F.h (S.tObj L (O.obj M')) N ≫ S.tMap (F.h L M') (𝟙 (O.obj N)) := by
          simp only [S.tMap_comp_right, O.map_comp, Category.assoc]
      _ = O.map (S.tMap (𝟙 L) (S.tMap (O.η.app M') (O.η.app N)) ≫ S.γ L (O.obj M') (O.obj N)) ≫
          F.h (S.tObj L (O.obj M')) N ≫ S.tMap (F.h L M') (𝟙 (O.obj N)) := by
          rw [hop6 M' N, ← Category.assoc, ← O.map_comp]
      _ = O.map (S.γ L M' N) ≫ O.map (S.tMap (𝟙 (S.tObj L M')) (O.η.app N)) ≫
          O.map (S.tMap (S.tMap (𝟙 L) (O.η.app M')) (𝟙 (O.obj N))) ≫
          F.h (S.tObj L (O.obj M')) N ≫ S.tMap (F.h L M') (𝟙 (O.obj N)) := by
          have hγ := S.γ_nat (𝟙 L) (O.η.app M') (O.η.app N)
          dsimp at hγ
          rw [hγ]
          have hs : S.tMap (S.tMap (𝟙 L) (O.η.app M')) (O.η.app N) =
              S.tMap (𝟙 (S.tObj L M')) (O.η.app N) ≫
              S.tMap (S.tMap (𝟙 L) (O.η.app M')) (𝟙 (O.obj N)) := by
            rw [S.tMap_comp, Category.id_comp, Category.comp_id]
          rw [hs, O.map_comp, O.map_comp]; simp only [Category.assoc]
      _ = O.map (S.γ L M' N) ≫
          (O.map (S.tMap (𝟙 (S.tObj L M')) (O.η.app N)) ≫ F.h (S.tObj L M') N) ≫
          S.tMap (O.map (S.tMap (𝟙 L) (O.η.app M')) ≫ F.h L M') (𝟙 (O.obj N)) := by
          have hnat := F.h_nat (S.tMap (𝟙 L) (O.η.app M')) (𝟙 N)
          dsimp at hnat
          rw [O.map_id] at hnat
          simp only [Category.assoc]
          congr 1; congr 1
          rw [← Category.assoc (O.map (S.tMap (S.tMap (𝟙 L) (O.η.app M')) (𝟙 (O.obj N)))),
            hnat, Category.assoc, S.tMap_comp, Category.id_comp]
  opmon2 N := by
    calc O.map (S.η N) ≫ (O.map (S.tMap (𝟙 R) (O.η.app N)) ≫ F.h R N) ≫
          S.tMap F.O0 (𝟙 (O.obj N))
        = O.map (O.η.app N) ≫ (O.map (S.η (O.obj N)) ≫ F.h R N ≫ S.tMap F.O0 (𝟙 (O.obj N))) := by
          have hη := S.η_nat (O.η.app N)
          dsimp at hη
          simp only [Category.assoc]
          rw [← Category.assoc (O.map (S.η N)), ← O.map_comp, ← hη, O.map_comp, Category.assoc]
      _ = O.map (O.η.app N) ≫ O.μ.app N ≫ S.η (O.obj N) := by rw [F.h3 N]
      _ = S.η (O.obj N) := by
          rw [← Category.assoc, O.right_unit N]
          exact Category.id_comp _
  opmon3 M' := by
    calc (O.map (S.tMap (𝟙 M') (O.η.app R)) ≫ F.h M' R) ≫
          S.tMap (𝟙 (O.obj M')) F.O0 ≫ S.ε (O.obj M')
        = O.map (S.tMap (𝟙 M') (O.η.app R)) ≫ O.map (S.tMap (𝟙 M') F.O0) ≫ O.map (S.ε M') := by
          rw [Category.assoc, F.h4 M']
      _ = O.map (S.ε M') := by
          rw [← Category.assoc, ← O.map_comp, S.tMap_comp, Category.id_comp, F.h6, S.tMap_id]
          have hid : O.map (𝟙 (S.tObj M' R)) ≫ O.map (S.ε M') = O.map (S.ε M') := by
            rw [O.map_id, Category.id_comp]
          exact hid
  opmon4 M' N := by
    calc O.map (O.map (S.tMap (𝟙 M') (O.η.app N)) ≫ F.h M' N) ≫
          (O.map (S.tMap (𝟙 (O.obj M')) (O.η.app (O.obj N))) ≫ F.h (O.obj M') (O.obj N)) ≫
          S.tMap (O.μ.app M') (O.μ.app N)
        = O.map (O.map (S.tMap (𝟙 M') (O.η.app N))) ≫ O.map (F.h M' N) ≫
          O.map (S.tMap (𝟙 (O.obj M')) (O.η.app (O.obj N))) ≫
          (F.h (O.obj M') (O.obj N) ≫ S.tMap (𝟙 (O.obj (O.obj M'))) (O.μ.app N)) ≫
          S.tMap (O.μ.app M') (𝟙 (O.obj N)) := by
          rw [O.map_comp]; simp only [Category.assoc]
          congr 1; congr 1; congr 1
          rw [S.tMap_comp, Category.id_comp, Category.comp_id]
      _ = O.map (O.map (S.tMap (𝟙 M') (O.η.app N))) ≫ O.map (F.h M' N) ≫
          F.h (O.obj M') N ≫ S.tMap (O.μ.app M') (𝟙 (O.obj N)) := by
          rw [F.h0 (O.obj M') N]
          simp only [Category.assoc]
          rw [← Category.assoc (O.map (S.tMap (𝟙 (O.obj M')) (O.η.app (O.obj N)))),
            ← O.map_comp, S.tMap_comp, Category.id_comp, O.left_unit N, S.tMap_id]
          have hid : O.map (𝟙 (S.tObj (O.obj M') (O.obj N))) ≫ F.h (O.obj M') N ≫
              S.tMap (O.μ.app M') (𝟙 (O.obj N)) =
              F.h (O.obj M') N ≫ S.tMap (O.μ.app M') (𝟙 (O.obj N)) := by
            rw [O.map_id, Category.id_comp]
          rw [hid]
      _ = O.map (O.map (S.tMap (𝟙 M') (O.η.app N))) ≫
          O.μ.app (S.tObj M' (O.obj N)) ≫ F.h M' N := by
          rw [F.h5 M' N]
      _ = O.μ.app (S.tObj M' N) ≫ O.map (S.tMap (𝟙 M') (O.η.app N)) ≫ F.h M' N := by
          have hμ : O.map (O.map (S.tMap (𝟙 M') (O.η.app N))) ≫ O.μ.app (S.tObj M' (O.obj N)) =
              O.μ.app (S.tObj M' N) ≫ O.map (S.tMap (𝟙 M') (O.η.app N)) :=
            O.μ.naturality (S.tMap (𝟙 M') (O.η.app N))
          rw [← Category.assoc, hμ, Category.assoc]
  opmon5 := by
    calc O.μ.app R ≫ F.O0
        = O.μ.app R ≫ F.O0 ≫ S.η R ≫ S.ε R := by rw [S.smc5, Category.comp_id]
      _ = (O.μ.app R ≫ S.η (O.obj R)) ≫ S.tMap (𝟙 R) F.O0 ≫ S.ε R := by
          rw [← Category.assoc F.O0, S.η_nat F.O0]; simp only [Category.assoc]
      _ = O.map (S.η (O.obj R)) ≫ F.h R R ≫ S.tMap F.O0 (𝟙 (O.obj R)) ≫
          S.tMap (𝟙 R) F.O0 ≫ S.ε R := by
          rw [← F.h3 R]; simp only [Category.assoc]
      _ = O.map (S.η (O.obj R)) ≫ (F.h R R ≫ S.tMap (𝟙 (O.obj R)) F.O0 ≫ S.ε (O.obj R)) ≫ F.O0 := by
          simp only [Category.assoc]
          congr 1; congr 1
          rw [← S.ε_nat F.O0, ← Category.assoc, ← Category.assoc,
            S.tMap_comp, S.tMap_comp, Category.comp_id, Category.id_comp]
      _ = O.map (S.η (O.obj R)) ≫ (O.map (S.tMap (𝟙 R) F.O0) ≫ O.map (S.ε R)) ≫ F.O0 := by
          rw [F.h4 R]
      _ = O.map (S.η (O.obj R) ≫ S.tMap (𝟙 R) F.O0 ≫ S.ε R) ≫ F.O0 := by
          simp only [← Category.assoc, ← O.map_comp]
      _ = O.map F.O0 ≫ F.O0 := by
          rw [← Category.assoc, ← S.η_nat F.O0, Category.assoc, S.smc5, Category.comp_id]
  opmon6 M' N := by
    have hη : S.tMap (𝟙 M') (O.η.app N) ≫ O.η.app (S.tObj M' (O.obj N)) =
        O.η.app (S.tObj M' N) ≫ O.map (S.tMap (𝟙 M') (O.η.app N)) :=
      O.η.naturality (S.tMap (𝟙 M') (O.η.app N))
    rw [← Category.assoc, ← hη, Category.assoc,
      F.h2 M' N, S.tMap_comp, Category.id_comp, Category.comp_id]
  opmon7 := F.h6

def bimonadInduced {E : Type 1} [Category.{0} E] {R : E}
    (S : RightMonoidalStruct E R) (O : CategoryTheory.Monad E)
    (B : OpmonoidalMonadStruct S O) : RightMonoidalStruct E R :=
  let F := fusionOfOpmon B
  { tensor :=
      { obj := fun p => S.tObj p.1 (O.obj p.2)
        map := fun f => S.tMap f.1 (O.map f.2)
        map_id := fun p => by dsimp; rw [O.map_id, S.tMap_id]
        map_comp := fun f g => by dsimp; rw [O.map_comp, S.tMap_comp] }
    γ := fun L M' N => S.tMap (𝟙 L) (F.h M' N) ≫ S.γ L (O.obj M') (O.obj N)
    γ_nat' := fun f g h => by
      dsimp
      rw [← Category.assoc, S.tMap_comp, Category.comp_id, F.h_nat g h,
        show S.tMap f (F.h _ _ ≫ S.tMap (O.map g) (O.map h)) =
          S.tMap (𝟙 _) (F.h _ _) ≫ S.tMap f (S.tMap (O.map g) (O.map h)) by
          rw [S.tMap_comp, Category.id_comp],
        Category.assoc, S.γ_nat f (O.map g) (O.map h), ← Category.assoc]
    η := fun M' => O.η.app M' ≫ S.η (O.obj M')
    η_nat' := fun f => by
      dsimp
      have hη : f ≫ O.η.app _ = O.η.app _ ≫ O.map f := O.η.naturality f
      rw [← Category.assoc, hη, Category.assoc, S.η_nat (O.map f), ← Category.assoc]
    ε := fun M' => S.tMap (𝟙 M') B.O0 ≫ S.ε M'
    ε_nat' := fun f => by
      dsimp
      rw [← Category.assoc, S.tMap_comp, Category.comp_id,
        show S.tMap f (O.map (𝟙 R) ≫ B.O0) = S.tMap (𝟙 _) B.O0 ≫ S.tMap f (𝟙 R) by
          rw [O.map_id, Category.id_comp, S.tMap_comp, Category.id_comp, Category.comp_id],
        Category.assoc, S.ε_nat f, ← Category.assoc]
    smc1' := fun K L M' N => by
      dsimp
      calc S.tMap (𝟙 K) (O.map (S.tMap (𝟙 L) (F.h M' N) ≫ S.γ L (O.obj M') (O.obj N))) ≫
            (S.tMap (𝟙 K) (F.h (S.tObj L (O.obj M')) N) ≫ S.γ K (O.obj (S.tObj L (O.obj M'))) (O.obj N)) ≫
            S.tMap (S.tMap (𝟙 K) (F.h L M') ≫ S.γ K (O.obj L) (O.obj M')) (O.map (𝟙 N))
          = S.tMap (𝟙 K) (O.map (S.tMap (𝟙 L) (F.h M' N)) ≫ O.map (S.γ L (O.obj M') (O.obj N)) ≫
              F.h (S.tObj L (O.obj M')) N ≫ S.tMap (F.h L M') (𝟙 (O.obj N))) ≫
            S.γ K (S.tObj (O.obj L) (O.obj M')) (O.obj N) ≫ S.tMap (S.γ K (O.obj L) (O.obj M')) (𝟙 (O.obj N)) := by
            rw [O.map_id, O.map_comp]
            simp only [Category.assoc]
            have h1 : S.tMap (S.tMap (𝟙 K) (F.h L M') ≫ S.γ K (O.obj L) (O.obj M')) (𝟙 (O.obj N)) =
                S.tMap (S.tMap (𝟙 K) (F.h L M')) (𝟙 (O.obj N)) ≫
                S.tMap (S.γ K (O.obj L) (O.obj M')) (𝟙 (O.obj N)) := by
              rw [S.tMap_comp, Category.id_comp]
            rw [h1, ← Category.assoc (S.γ K (O.obj (S.tObj L (O.obj M'))) (O.obj N)),
              ← S.γ_nat (𝟙 K) (F.h L M') (𝟙 (O.obj N))]
            simp only [S.tMap_comp_right, Category.assoc]
        _ = S.tMap (𝟙 K) (F.h L (S.tObj M' (O.obj N))) ≫
            S.tMap (𝟙 K) (S.tMap (𝟙 (O.obj L)) (F.h M' N)) ≫
            (S.tMap (𝟙 K) (S.γ (O.obj L) (O.obj M') (O.obj N)) ≫
              S.γ K (S.tObj (O.obj L) (O.obj M')) (O.obj N) ≫
              S.tMap (S.γ K (O.obj L) (O.obj M')) (𝟙 (O.obj N))) := by
            rw [F.h1 L M' N]
            simp only [S.tMap_comp_right, Category.assoc]
        _ = S.tMap (𝟙 K) (F.h L (S.tObj M' (O.obj N))) ≫
            S.tMap (𝟙 K) (S.tMap (𝟙 (O.obj L)) (F.h M' N)) ≫
            S.γ K (O.obj L) (S.tObj (O.obj M') (O.obj N)) ≫
            S.γ (S.tObj K (O.obj L)) (O.obj M') (O.obj N) := by
            rw [S.smc1 K (O.obj L) (O.obj M') (O.obj N)]
        _ = (S.tMap (𝟙 K) (F.h L (S.tObj M' (O.obj N))) ≫
              S.γ K (O.obj L) (O.obj (S.tObj M' (O.obj N)))) ≫
            S.tMap (𝟙 (S.tObj K (O.obj L))) (F.h M' N) ≫
            S.γ (S.tObj K (O.obj L)) (O.obj M') (O.obj N) := by
            have hγ := S.γ_nat (𝟙 K) (𝟙 (O.obj L)) (F.h M' N)
            rw [S.tMap_id] at hγ
            rw [← Category.assoc (S.tMap (𝟙 K) (S.tMap (𝟙 (O.obj L)) (F.h M' N))), hγ]
            simp only [Category.assoc]
    smc2' := fun M' N => by
      dsimp
      rw [O.map_id, Category.assoc, ← Category.assoc (S.η (O.obj (S.tObj M' (O.obj N)))),
        ← S.η_nat (F.h M' N), Category.assoc, S.smc2 (O.obj M') (O.obj N), ← Category.assoc,
        F.h2 M' N, S.tMap_comp, Category.comp_id]
    smc3' := fun M' N => by
      dsimp
      rw [Category.assoc, ← Category.assoc (S.γ M' (O.obj N) (O.obj R)),
        show S.tMap (𝟙 (S.tObj M' (O.obj N))) B.O0 = S.tMap (S.tMap (𝟙 M') (𝟙 (O.obj N))) B.O0 by
          rw [S.tMap_id],
        ← S.γ_nat (𝟙 M') (𝟙 (O.obj N)) B.O0, Category.assoc, S.smc3 M' (O.obj N),
        ← Category.assoc, S.tMap_comp, Category.id_comp, S.tMap_comp, Category.id_comp]
      have hh4 : F.h N R ≫ S.tMap (𝟙 (O.obj N)) B.O0 ≫ S.ε (O.obj N) =
          O.map (S.tMap (𝟙 N) B.O0) ≫ O.map (S.ε N) := F.h4 N
      rw [Category.assoc, hh4, ← O.map_comp]
    smc4' := fun M' N => by
      dsimp
      rw [O.map_id, O.map_comp]
      calc S.tMap (𝟙 M') (O.map (O.η.app N) ≫ O.map (S.η (O.obj N))) ≫
            (S.tMap (𝟙 M') (F.h R N) ≫ S.γ M' (O.obj R) (O.obj N)) ≫
            S.tMap (S.tMap (𝟙 M') B.O0 ≫ S.ε M') (𝟙 (O.obj N))
          = S.tMap (𝟙 M') (O.map (O.η.app N) ≫ O.map (S.η (O.obj N)) ≫ F.h R N ≫
              S.tMap B.O0 (𝟙 (O.obj N))) ≫ S.γ M' R (O.obj N) ≫ S.tMap (S.ε M') (𝟙 (O.obj N)) := by
            have h1 : S.tMap (S.tMap (𝟙 M') B.O0 ≫ S.ε M') (𝟙 (O.obj N)) =
                S.tMap (S.tMap (𝟙 M') B.O0) (𝟙 (O.obj N)) ≫ S.tMap (S.ε M') (𝟙 (O.obj N)) := by
              rw [S.tMap_comp, Category.id_comp]
            rw [h1]
            simp only [Category.assoc]
            rw [← Category.assoc (S.γ M' (O.obj R) (O.obj N)),
              ← S.γ_nat (𝟙 M') B.O0 (𝟙 (O.obj N))]
            simp only [S.tMap_comp_right, Category.assoc]
        _ = S.tMap (𝟙 M') (O.map (O.η.app N) ≫ O.μ.app N ≫ S.η (O.obj N)) ≫
            S.γ M' R (O.obj N) ≫ S.tMap (S.ε M') (𝟙 (O.obj N)) := by
            have hh3 : O.map (S.η (O.obj N)) ≫ F.h R N ≫ S.tMap B.O0 (𝟙 (O.obj N)) =
                O.μ.app N ≫ S.η (O.obj N) := F.h3 N
            rw [hh3]
        _ = S.tMap (𝟙 M') (S.η (O.obj N)) ≫ S.γ M' R (O.obj N) ≫ S.tMap (S.ε M') (𝟙 (O.obj N)) := by
            rw [← Category.assoc (O.map (O.η.app N)), O.right_unit N]
            have hid : 𝟙 (O.obj N) ≫ S.η (O.obj N) = S.η (O.obj N) := Category.id_comp _
            rw [hid]
        _ = 𝟙 (S.tObj M' (O.obj N)) := S.smc4 M' (O.obj N)
    smc5 := by
      dsimp
      rw [Category.assoc, ← Category.assoc (S.η (O.obj R)), ← S.η_nat B.O0,
        ← Category.assoc, ← Category.assoc (O.η.app R), B.opmon7]
      have hid : 𝟙 R ≫ S.η R = S.η R := Category.id_comp _
      rw [hid, S.smc5] }

-- ============================================================
-- Counterexample for Prop 4.3, Prop 4.4, Cor 4.5, Thm 5.3, Thm 5.4
-- ============================================================

-- Countable commutative Boolean ring of eventually constant sequences N -> ZMod 2
def boolSeqSubring : Subring (ℕ → ZMod 2) where
  carrier := { f | ∃ N : ℕ, ∀ n ≥ N, f n = f N }
  mul_mem' := by
    rintro f g ⟨N1, h1⟩ ⟨N2, h2⟩
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have hn1 : n ≥ N1 := le_trans (le_max_left _ _) hn
    have hn2 : n ≥ N2 := le_trans (le_max_right _ _) hn
    have hm1 : max N1 N2 ≥ N1 := le_max_left _ _
    have hm2 : max N1 N2 ≥ N2 := le_max_right _ _
    change f n * g n = f (max N1 N2) * g (max N1 N2)
    rw [h1 n hn1, h2 n hn2, h1 (max N1 N2) hm1, h2 (max N1 N2) hm2]
  one_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨N1, h1⟩ ⟨N2, h2⟩
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have hn1 : n ≥ N1 := le_trans (le_max_left _ _) hn
    have hn2 : n ≥ N2 := le_trans (le_max_right _ _) hn
    have hm1 : max N1 N2 ≥ N1 := le_max_left _ _
    have hm2 : max N1 N2 ≥ N2 := le_max_right _ _
    change f n + g n = f (max N1 N2) + g (max N1 N2)
    rw [h1 n hn1, h2 n hn2, h1 (max N1 N2) hm1, h2 (max N1 N2) hm2]
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  neg_mem' := by
    rintro f ⟨N, h⟩
    refine ⟨N, fun n hn => ?_⟩
    change -f n = -f N
    rw [h n hn]

abbrev BoolSeqRing : Type 0 := boolSeqSubring

lemma zmod2_eq_zero_or_one (v : ZMod 2) : v = 0 ∨ v = 1 := by
  fin_cases v
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma boolSeq_mul_self (x : BoolSeqRing) : x * x = x := by
  apply Subtype.ext
  funext n
  change x.1 n * x.1 n = x.1 n
  rcases zmod2_eq_zero_or_one (x.1 n) with h | h <;> rw [h] <;> decide

lemma boolSeq_add_self (x : BoolSeqRing) : x + x = 0 := by
  apply Subtype.ext
  funext n
  change x.1 n + x.1 n = 0
  rcases zmod2_eq_zero_or_one (x.1 n) with h | h <;> rw [h] <;> decide

lemma boolSeq_neg_eq (x : BoolSeqRing) : -x = x := by
  have h := boolSeq_add_self x
  have h2 := congrArg (fun t => t - x) h
  simpa using h2.symm

-- Every module over BoolSeqRing is flat (Boolean rings are von Neumann regular)
lemma boolSeq_fg_ideal_idempotent (I : Ideal BoolSeqRing) (hI : I.FG) :
    ∃ e ∈ I, ∀ x ∈ I, e * x = x := by
  obtain ⟨S, hS⟩ := hI
  have hex : ∀ T : Finset BoolSeqRing, (↑T : Set BoolSeqRing) ⊆ (I : Set BoolSeqRing) →
      ∃ e ∈ I, ∀ t ∈ T, e * t = t := by
    intro T
    classical
    induction T using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨0, I.zero_mem, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | @insert a T' ha ih =>
      intro hsub
      have haI : a ∈ I := hsub (Finset.mem_insert_self a T')
      have hT' : (↑T' : Set BoolSeqRing) ⊆ (I : Set BoolSeqRing) :=
        fun x hx => hsub (Finset.mem_insert_of_mem hx)
      obtain ⟨e, heI, he⟩ := ih hT'
      refine ⟨a + e + a * e, ?_, ?_⟩
      · exact I.add_mem (I.add_mem haI heI) (I.mul_mem_right e haI)
      · intro t ht
        rcases Finset.mem_insert.mp ht with ht_eq | ht'
        · rw [ht_eq]
          calc (a + e + a * e) * a = a * a + e * a + (a * a) * e := by ring
            _ = a + (e * a + a * e) := by rw [boolSeq_mul_self]; ring
            _ = a + (a * e + a * e) := by ring
            _ = a := by rw [boolSeq_add_self, add_zero]
        · calc (a + e + a * e) * t = a * t + e * t + a * (e * t) := by ring
            _ = a * t + t + a * t := by rw [he t ht']
            _ = t + (a * t + a * t) := by ring
            _ = t := by rw [boolSeq_add_self, add_zero]
  have hSsub : (↑S : Set BoolSeqRing) ⊆ (I : Set BoolSeqRing) := by
    intro x hx
    rw [← hS]
    exact Ideal.subset_span hx
  obtain ⟨e, heI, heS⟩ := hex S hSsub
  refine ⟨e, heI, fun x hx => ?_⟩
  rw [← hS] at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact heS y hy
  | zero => simp
  | add y z _ _ ihy ihz => rw [mul_add, ihy, ihz]
  | smul r y _ ihy =>
    change e * (r * y) = r * y
    calc e * (r * y) = r * (e * y) := by ring
      _ = r * y := by rw [ihy]

instance instFlatBoolSeqRing (M : Type 0) [AddCommGroup M] [Module BoolSeqRing M] :
    Module.Flat BoolSeqRing M := by
  rw [Module.Flat.iff_rTensor_injective]
  intro I hI
  obtain ⟨e, heI, he⟩ := boolSeq_fg_ideal_idempotent I hI
  let p : BoolSeqRing →ₗ[BoolSeqRing] I :=
    { toFun := fun r => ⟨e * r, I.mul_mem_right r heI⟩
      map_add' := fun r s => Subtype.ext (mul_add e r s)
      map_smul' := fun r s => Subtype.ext (by change e * (r * s) = r * (e * s); ring) }
  have hp : p.comp I.subtype = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨x, hx⟩
    exact Subtype.ext (he x hx)
  have hleft : Function.LeftInverse (p.rTensor M) (I.subtype.rTensor M) := by
    intro t
    have hcomp : (p.rTensor M).comp (I.subtype.rTensor M) = LinearMap.id := by
      rw [← LinearMap.rTensor_comp, hp, LinearMap.rTensor_id]
    exact LinearMap.congr_fun hcomp t
  exact hleft.injective

-- Eventual value ring homomorphism BoolSeqRing ->+* ZMod 2
noncomputable def evVal (x : BoolSeqRing) : ZMod 2 :=
  x.1 (Classical.choose x.2)

lemma evVal_eq_of_eventually (x : BoolSeqRing) (M : ℕ) (c : ZMod 2)
    (h : ∀ n ≥ M, x.1 n = c) : evVal x = c := by
  let N := Classical.choose x.2
  have hN : ∀ n ≥ N, x.1 n = x.1 N := Classical.choose_spec x.2
  have h1 := hN (max N M) (le_max_left N M)
  have h2 := h (max N M) (le_max_right N M)
  exact h1.symm.trans h2

noncomputable def evHom : BoolSeqRing →+* ZMod 2 where
  toFun := evVal
  map_one' := evVal_eq_of_eventually 1 0 1 (fun _ _ => rfl)
  map_mul' x y := by
    obtain ⟨N1, h1⟩ := x.2
    obtain ⟨N2, h2⟩ := y.2
    have hx := evVal_eq_of_eventually x N1 (x.1 N1) h1
    have hy := evVal_eq_of_eventually y N2 (y.1 N2) h2
    have hxy := evVal_eq_of_eventually (x * y) (max N1 N2) (x.1 N1 * y.1 N2) (fun n hn => by
      change x.1 n * y.1 n = x.1 N1 * y.1 N2
      rw [h1 n (le_trans (le_max_left _ _) hn), h2 n (le_trans (le_max_right _ _) hn)])
    rw [hxy, hx, hy]
  map_zero' := evVal_eq_of_eventually 0 0 0 (fun _ _ => rfl)
  map_add' x y := by
    obtain ⟨N1, h1⟩ := x.2
    obtain ⟨N2, h2⟩ := y.2
    have hx := evVal_eq_of_eventually x N1 (x.1 N1) h1
    have hy := evVal_eq_of_eventually y N2 (y.1 N2) h2
    have hxy := evVal_eq_of_eventually (x + y) (max N1 N2) (x.1 N1 + y.1 N2) (fun n hn => by
      change x.1 n + y.1 n = x.1 N1 + y.1 N2
      rw [h1 n (le_trans (le_max_left _ _) hn), h2 n (le_trans (le_max_right _ _) hn)])
    rw [hxy, hx, hy]

-- Standard monoidal structure on ModuleCat BoolSeqRing as a RightMonoidalStruct
noncomputable def modMonoidalRM :
    RightMonoidalStruct (ModuleCat.{0} BoolSeqRing) (ModuleCat.of BoolSeqRing BoolSeqRing) where
  tensor :=
    { obj := fun p => MonoidalCategory.tensorObj p.1 p.2
      map := fun f => MonoidalCategory.tensorHom f.1 f.2
      map_id := fun p => MonoidalCategory.id_tensorHom_id p.1 p.2
      map_comp := fun f g => (MonoidalCategory.tensorHom_comp_tensorHom f.1 f.2 g.1 g.2).symm }
  γ L M' N := (MonoidalCategory.associator L M' N).inv
  γ_nat' f g h := by
    dsimp
    exact MonoidalCategory.associator_inv_naturality f g h
  η A := (MonoidalCategory.leftUnitor A).inv
  η_nat' f := by
    change f ≫ (MonoidalCategory.leftUnitor _).inv =
      (MonoidalCategory.leftUnitor _).inv ≫ MonoidalCategory.tensorHom (𝟙 (MonoidalCategory.tensorUnit _)) f
    rw [MonoidalCategory.id_tensorHom]
    exact MonoidalCategory.leftUnitor_inv_naturality f
  ε A := (MonoidalCategory.rightUnitor A).hom
  ε_nat' f := by
    change MonoidalCategory.tensorHom f (𝟙 (MonoidalCategory.tensorUnit _)) ≫ (MonoidalCategory.rightUnitor _).hom =
      (MonoidalCategory.rightUnitor _).hom ≫ f
    rw [MonoidalCategory.tensorHom_id]
    exact MonoidalCategory.rightUnitor_naturality f
  smc1' K L M' N := by
    dsimp
    rw [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id]
    exact MonoidalCategory.pentagon_inv
  smc2' M' N := by
    change (MonoidalCategory.leftUnitor (MonoidalCategory.tensorObj M' N)).inv ≫
      (MonoidalCategory.associator (MonoidalCategory.tensorUnit _) M' N).inv =
      MonoidalCategory.tensorHom (MonoidalCategory.leftUnitor M').inv (𝟙 N)
    rw [MonoidalCategory.tensorHom_id, MonoidalCategory.leftUnitor_tensor_inv, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  smc3' M' N := by
    open TensorProduct in
    apply ModuleCat.hom_ext
    apply TensorProduct.ext; apply LinearMap.ext; intro m
    apply TensorProduct.ext; apply LinearMap.ext; intro n; apply LinearMap.ext; intro r
    change r • (m ⊗ₜ[BoolSeqRing] n) = m ⊗ₜ[BoolSeqRing] (r • n)
    rw [TensorProduct.tmul_smul]
  smc4' M' N := by
    change MonoidalCategory.tensorHom (𝟙 M') (MonoidalCategory.leftUnitor N).inv ≫
      (MonoidalCategory.associator M' (MonoidalCategory.tensorUnit _) N).inv ≫
      MonoidalCategory.tensorHom (MonoidalCategory.rightUnitor M').hom (𝟙 N) =
      𝟙 (MonoidalCategory.tensorObj M' N)
    rw [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id, ← MonoidalCategory.triangle M' N,
      Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id]
  smc5 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext; intro r
    change r • (1 : BoolSeqRing) = r
    simp [smul_eq_mul]

-- Two-summand commutative BoolSeqRing-bialgebra H = R x ZMod 2
structure HopfH : Type 0 where
  fst : BoolSeqRing
  snd : ZMod 2

lemma HopfH.ext {x y : HopfH} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; cases h1; cases h2; rfl

instance : Zero HopfH := ⟨⟨0, 0⟩⟩
instance : Add HopfH := ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance : Neg HopfH := ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
instance : Sub HopfH := ⟨fun x y => ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

instance : AddCommGroup HopfH where
  add_assoc a b c := HopfH.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := HopfH.ext (zero_add _) (zero_add _)
  add_zero a := HopfH.ext (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := HopfH.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := HopfH.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg a b := HopfH.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

noncomputable instance : Module BoolSeqRing HopfH where
  smul r x := ⟨r * x.fst, evHom r * x.snd⟩
  one_smul x := HopfH.ext (one_mul _) (by change evHom 1 * x.snd = x.snd; rw [map_one, one_mul])
  mul_smul r s x := HopfH.ext (mul_assoc _ _ _)
    (by change evHom (r * s) * x.snd = evHom r * (evHom s * x.snd); rw [map_mul, mul_assoc])
  smul_zero r := HopfH.ext (mul_zero _) (mul_zero _)
  smul_add r x y := HopfH.ext (mul_add _ _ _) (mul_add _ _ _)
  add_smul r s x := HopfH.ext (add_mul _ _ _)
    (by change evHom (r + s) * x.snd = evHom r * x.snd + evHom s * x.snd; rw [map_add, add_mul])
  zero_smul x := HopfH.ext (zero_mul _) (by change evHom 0 * x.snd = 0; rw [map_zero, zero_mul])

def hopfHOne : HopfH := ⟨1, 0⟩
def hopfHU : HopfH := ⟨0, 1⟩

noncomputable abbrev hopfHMod : ModuleCat.{0} BoolSeqRing := ModuleCat.of BoolSeqRing HopfH

open TensorProduct in
noncomputable def hopfHMul : HopfH ⊗[BoolSeqRing] HopfH →ₗ[BoolSeqRing] HopfH :=
  TensorProduct.lift
    { toFun := fun x =>
        { toFun := fun y => ⟨x.fst * y.fst, evHom x.fst * y.snd + evHom y.fst * x.snd⟩
          map_add' := fun y1 y2 => HopfH.ext (mul_add _ _ _) (by
            change evHom x.fst * (y1.snd + y2.snd) + evHom (y1.fst + y2.fst) * x.snd =
              (evHom x.fst * y1.snd + evHom y1.fst * x.snd) +
              (evHom x.fst * y2.snd + evHom y2.fst * x.snd)
            rw [map_add]; ring)
          map_smul' := fun r y => HopfH.ext (by change x.fst * (r * y.fst) = r * (x.fst * y.fst); ring)
            (by change evHom x.fst * (evHom r * y.snd) + evHom (r * y.fst) * x.snd =
                  evHom r * (evHom x.fst * y.snd + evHom y.fst * x.snd)
                rw [map_mul]; ring) }
      map_add' := fun x1 x2 => by
        ext y
        apply HopfH.ext
        · change (x1.fst + x2.fst) * y.fst = x1.fst * y.fst + x2.fst * y.fst; ring
        · change evHom (x1.fst + x2.fst) * y.snd + evHom y.fst * (x1.snd + x2.snd) =
            (evHom x1.fst * y.snd + evHom y.fst * x1.snd) +
            (evHom x2.fst * y.snd + evHom y.fst * x2.snd)
          rw [map_add]; ring
      map_smul' := fun r x => by
        ext y
        apply HopfH.ext
        · change (r * x.fst) * y.fst = r * (x.fst * y.fst); ring
        · change evHom (r * x.fst) * y.snd + evHom y.fst * (evHom r * x.snd) =
            evHom r * (evHom x.fst * y.snd + evHom y.fst * x.snd)
          rw [map_mul]; ring }

noncomputable def hopfHUnit : BoolSeqRing →ₗ[BoolSeqRing] HopfH where
  toFun r := ⟨r, 0⟩
  map_add' _ _ := HopfH.ext rfl (by change (0 : ZMod 2) = 0 + 0; simp)
  map_smul' r _ := HopfH.ext rfl (by change (0 : ZMod 2) = evHom r * 0; simp)

noncomputable def hopfHCounit : HopfH →ₗ[BoolSeqRing] BoolSeqRing where
  toFun x := x.fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open TensorProduct in
lemma boolSeq_module_add_self {A : Type 0} [AddCommGroup A] [Module BoolSeqRing A] (a : A) :
    a + a = 0 := by
  calc a + a = (1 : BoolSeqRing) • a + (1 : BoolSeqRing) • a := by rw [one_smul]
    _ = ((1 : BoolSeqRing) + 1) • a := (add_smul _ _ _).symm
    _ = (0 : BoolSeqRing) • a := by rw [boolSeq_add_self]
    _ = 0 := zero_smul _ _

open TensorProduct in
noncomputable def hopfHComul : HopfH →ₗ[BoolSeqRing] (HopfH ⊗[BoolSeqRing] HopfH) where
  toFun x :=
    x.fst • (hopfHOne ⊗ₜ[BoolSeqRing] hopfHOne) +
      (if x.snd = 0 then 0 else (hopfHU ⊗ₜ[BoolSeqRing] hopfHOne + hopfHOne ⊗ₜ[BoolSeqRing] hopfHU))
  map_add' x y := by
    have hadd : ∀ b1 b2 : ZMod 2,
        (if b1 + b2 = 0 then (0 : HopfH ⊗[BoolSeqRing] HopfH)
          else hopfHU ⊗ₜ[BoolSeqRing] hopfHOne + hopfHOne ⊗ₜ[BoolSeqRing] hopfHU) =
        (if b1 = 0 then 0 else hopfHU ⊗ₜ[BoolSeqRing] hopfHOne + hopfHOne ⊗ₜ[BoolSeqRing] hopfHU) +
        (if b2 = 0 then 0 else hopfHU ⊗ₜ[BoolSeqRing] hopfHOne + hopfHOne ⊗ₜ[BoolSeqRing] hopfHU) := by
      intro b1 b2
      rcases zmod2_eq_zero_or_one b1 with rfl | rfl <;> rcases zmod2_eq_zero_or_one b2 with rfl | rfl
      · simp
      · simp
      · simp
      · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        simp [h11, h10, boolSeq_module_add_self]
    change (x.fst + y.fst) • (hopfHOne ⊗ₜ[BoolSeqRing] hopfHOne) +
      (if x.snd + y.snd = 0 then 0 else hopfHU ⊗ₜ[BoolSeqRing] hopfHOne + hopfHOne ⊗ₜ[BoolSeqRing] hopfHU) = _
    rw [add_smul, hadd x.snd y.snd]
    abel
  map_smul' r x := by
    have hu : r • hopfHU = if evHom r = 0 then 0 else hopfHU := by
      rcases zmod2_eq_zero_or_one (evHom r) with h0 | h1
      · simp only [h0, ↓reduceIte]
        exact HopfH.ext (mul_zero r) (by change evHom r * 1 = 0; rw [h0, zero_mul])
      · have h10 : (1 : ZMod 2) ≠ 0 := by decide
        simp only [h1, h10, ↓reduceIte]
        exact HopfH.ext (mul_zero r) (by change evHom r * 1 = 1; rw [h1, one_mul])
    have hru : r • (hopfHU ⊗ₜ[BoolSeqRing] hopfHOne + hopfHOne ⊗ₜ[BoolSeqRing] hopfHU) =
        if evHom r = 0 then 0
        else hopfHU ⊗ₜ[BoolSeqRing] hopfHOne + hopfHOne ⊗ₜ[BoolSeqRing] hopfHU := by
      rw [smul_add, TensorProduct.smul_tmul', ← TensorProduct.tmul_smul, hu]
      by_cases hr : evHom r = 0
      · simp [hr]
      · simp [hr]
    change (r * x.fst) • _ + (if evHom r * x.snd = 0 then _ else _) =
      r • (x.fst • _ + (if x.snd = 0 then _ else _))
    rw [smul_add, mul_smul]
    congr 1
    rcases zmod2_eq_zero_or_one x.snd with hx0 | hx1
    · simp [hx0]
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp only [hx1, h10, ↓reduceIte, mul_one]
      exact hru.symm

open TensorProduct in
lemma hopfHMul_one_one : hopfHMul (hopfHOne ⊗ₜ[BoolSeqRing] hopfHOne) = hopfHOne := by
  apply HopfH.ext
  · change (1 : BoolSeqRing) * 1 = 1; simp
  · change evHom 1 * 0 + evHom 1 * 0 = 0; simp

open TensorProduct in
lemma hopfHMul_one_u : hopfHMul (hopfHOne ⊗ₜ[BoolSeqRing] hopfHU) = hopfHU := by
  apply HopfH.ext
  · change (1 : BoolSeqRing) * 0 = 0; simp
  · change evHom 1 * 1 + evHom 0 * 0 = 1; simp

open TensorProduct in
lemma hopfHMul_u_one : hopfHMul (hopfHU ⊗ₜ[BoolSeqRing] hopfHOne) = hopfHU := by
  apply HopfH.ext
  · change (0 : BoolSeqRing) * 1 = 0; simp
  · change evHom 0 * 0 + evHom 1 * 1 = 1; simp

open TensorProduct in
lemma hopfHMul_u_u : hopfHMul (hopfHU ⊗ₜ[BoolSeqRing] hopfHU) = 0 := by
  apply HopfH.ext
  · change (0 : BoolSeqRing) * 0 = 0; simp
  · change evHom 0 * 1 + evHom 0 * 1 = 0; simp

open TensorProduct in
lemma hopfHComul_one : hopfHComul hopfHOne = hopfHOne ⊗ₜ[BoolSeqRing] hopfHOne := by
  change (1 : BoolSeqRing) • (hopfHOne ⊗ₜ[BoolSeqRing] hopfHOne) +
    (if (0 : ZMod 2) = 0 then 0 else _) = _
  simp

open TensorProduct in
lemma hopfHComul_u : hopfHComul hopfHU =
    hopfHU ⊗ₜ[BoolSeqRing] hopfHOne + hopfHOne ⊗ₜ[BoolSeqRing] hopfHU := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  change (0 : BoolSeqRing) • (hopfHOne ⊗ₜ[BoolSeqRing] hopfHOne) +
    (if (1 : ZMod 2) = 0 then 0 else _) = _
  simp [h10]

-- Monad O = - ⊗ H on ModuleCat BoolSeqRing
open TensorProduct in
noncomputable def hopfMonad : CategoryTheory.Monad (ModuleCat.{0} BoolSeqRing) where
  toFunctor :=
    { obj := fun X => MonoidalCategory.tensorObj X hopfHMod
      map := fun f => MonoidalCategory.whiskerRight f hopfHMod
      map_id := fun X => MonoidalCategory.id_whiskerRight X hopfHMod
      map_comp := fun f g => MonoidalCategory.comp_whiskerRight f g hopfHMod }
  η :=
    { app := fun A =>
        (MonoidalCategory.rightUnitor A).inv ≫
        MonoidalCategory.tensorHom (𝟙 A) (ModuleCat.ofHom hopfHUnit)
      naturality := fun A B f => by
        ext a
        change (f a) ⊗ₜ[BoolSeqRing] hopfHOne = (f a) ⊗ₜ[BoolSeqRing] hopfHOne
        rfl }
  μ :=
    { app := fun A =>
        (MonoidalCategory.associator A hopfHMod hopfHMod).hom ≫
        MonoidalCategory.tensorHom (𝟙 A) (ModuleCat.ofHom hopfHMul)
      naturality := fun A B f => by
        ext : 1
        apply TensorProduct.ext_threefold
        intro a h1 h2
        rfl }
  assoc A := by
    ext : 1
    apply TensorProduct.ext_fourfold
    intro a h1 h2 h3
    change a ⊗ₜ[BoolSeqRing]
      (HopfH.mk ((h1.fst * h2.fst) * h3.fst)
        (evHom (h1.fst * h2.fst) * h3.snd + evHom h3.fst * (evHom h1.fst * h2.snd + evHom h2.fst * h1.snd))) =
      a ⊗ₜ[BoolSeqRing]
      (HopfH.mk (h1.fst * (h2.fst * h3.fst))
        (evHom h1.fst * (evHom h2.fst * h3.snd + evHom h3.fst * h2.snd) + evHom (h2.fst * h3.fst) * h1.snd))
    congr 1
    apply HopfH.ext
    · ring
    · simp only [map_mul]; ring
  left_unit A := by
    ext : 1
    apply TensorProduct.ext
    apply LinearMap.ext; intro a; apply LinearMap.ext; intro h
    change a ⊗ₜ[BoolSeqRing] (HopfH.mk (h.fst * 1) (evHom h.fst * 0 + evHom 1 * h.snd)) =
      a ⊗ₜ[BoolSeqRing] h
    congr 1
    apply HopfH.ext <;> simp
  right_unit A := by
    ext : 1
    apply TensorProduct.ext
    apply LinearMap.ext; intro a; apply LinearMap.ext; intro h
    change a ⊗ₜ[BoolSeqRing] (HopfH.mk (1 * h.fst) (evHom 1 * h.snd + evHom h.fst * 0)) =
      a ⊗ₜ[BoolSeqRing] h
    congr 1
    apply HopfH.ext <;> simp

-- Middle-swap map (A ⊗ B) ⊗ (H ⊗ H) → (A ⊗ H) ⊗ (B ⊗ H)
open TensorProduct in
noncomputable def middleSwap (A B : ModuleCat.{0} BoolSeqRing) :
    MonoidalCategory.tensorObj (MonoidalCategory.tensorObj A B) (MonoidalCategory.tensorObj hopfHMod hopfHMod) ⟶
    MonoidalCategory.tensorObj (MonoidalCategory.tensorObj A hopfHMod) (MonoidalCategory.tensorObj B hopfHMod) :=
  ModuleCat.ofHom (TensorProduct.tensorTensorTensorComm BoolSeqRing A B HopfH HopfH).toLinearMap

open TensorProduct in
lemma middleSwap_tmul (A B : ModuleCat.{0} BoolSeqRing) (a : A) (b : B) (h1 h2 : HopfH) :
    middleSwap A B ((a ⊗ₜ[BoolSeqRing] b) ⊗ₜ[BoolSeqRing] (h1 ⊗ₜ[BoolSeqRing] h2)) =
    (a ⊗ₜ[BoolSeqRing] h1) ⊗ₜ[BoolSeqRing] (b ⊗ₜ[BoolSeqRing] h2) :=
  TensorProduct.tensorTensorTensorComm_tmul BoolSeqRing a b h1 h2

open TensorProduct in
lemma hopfH_basis_eq (h : HopfH) :
    h = h.fst • hopfHOne + (if h.snd = 0 then 0 else hopfHU) := by
  rcases zmod2_eq_zero_or_one h.snd with hs0 | hs1
  · simp only [hs0, ↓reduceIte]
    apply HopfH.ext
    · change h.fst = h.fst * 1 + 0; simp
    · change h.snd = evHom h.fst * 0 + 0; rw [hs0]; simp
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp only [hs1, h10, ↓reduceIte]
    apply HopfH.ext
    · change h.fst = h.fst * 1 + 0; simp
    · change h.snd = evHom h.fst * 0 + 1; rw [hs1]; simp

open TensorProduct in
lemma tmul_smul_bool {A B : Type 0} [AddCommGroup A] [Module BoolSeqRing A]
    [AddCommGroup B] [Module BoolSeqRing B] (r : BoolSeqRing) (a : A) (b : B) :
    a ⊗ₜ[BoolSeqRing] (r • b) = r • (a ⊗ₜ[BoolSeqRing] b) :=
  (TensorProduct.mk BoolSeqRing A B a).map_smul r b

open TensorProduct in
lemma smul_tmul_bool {A B : Type 0} [AddCommGroup A] [Module BoolSeqRing A]
    [AddCommGroup B] [Module BoolSeqRing B] (r : BoolSeqRing) (a : A) (b : B) :
    (r • a) ⊗ₜ[BoolSeqRing] b = r • (a ⊗ₜ[BoolSeqRing] b) :=
  ((TensorProduct.mk BoolSeqRing A B).flip b).map_smul r a

lemma modCat_map_add {X Y : ModuleCat.{0} BoolSeqRing} (f : X ⟶ Y) (x y : X) :
    f (x + y) = f x + f y := f.hom.map_add x y

lemma modCat_map_zero {X Y : ModuleCat.{0} BoolSeqRing} (f : X ⟶ Y) :
    f 0 = 0 := f.hom.map_zero

open TensorProduct in
lemma hopfH_tmul_eq {X Y : ModuleCat.{0} BoolSeqRing}
    (f g : MonoidalCategory.tensorObj X hopfHMod ⟶ Y) (x : X)
    (h1 : f (x ⊗ₜ[BoolSeqRing] hopfHOne) = g (x ⊗ₜ[BoolSeqRing] hopfHOne))
    (hu : f (x ⊗ₜ[BoolSeqRing] hopfHU) = g (x ⊗ₜ[BoolSeqRing] hopfHU)) (h : HopfH) :
    f (x ⊗ₜ[BoolSeqRing] h) = g (x ⊗ₜ[BoolSeqRing] h) := by
  rw [hopfH_basis_eq h]
  by_cases hs : h.snd = 0
  · simp only [hs, ↓reduceIte, add_zero]
    erw [tmul_smul_bool, map_smul, map_smul, h1]
  · simp only [hs, ↓reduceIte]
    erw [TensorProduct.tmul_add, map_add, map_add, tmul_smul_bool,
      map_smul, map_smul, h1, hu]

open TensorProduct in
lemma hopfH_tmul2_eq {X Y : ModuleCat.{0} BoolSeqRing}
    (f g : MonoidalCategory.tensorObj (MonoidalCategory.tensorObj X hopfHMod) hopfHMod ⟶ Y) (x : X)
    (h11 : f ((x ⊗ₜ[BoolSeqRing] hopfHOne) ⊗ₜ[BoolSeqRing] hopfHOne) = g ((x ⊗ₜ[BoolSeqRing] hopfHOne) ⊗ₜ[BoolSeqRing] hopfHOne))
    (h1u : f ((x ⊗ₜ[BoolSeqRing] hopfHOne) ⊗ₜ[BoolSeqRing] hopfHU) = g ((x ⊗ₜ[BoolSeqRing] hopfHOne) ⊗ₜ[BoolSeqRing] hopfHU))
    (hu1 : f ((x ⊗ₜ[BoolSeqRing] hopfHU) ⊗ₜ[BoolSeqRing] hopfHOne) = g ((x ⊗ₜ[BoolSeqRing] hopfHU) ⊗ₜ[BoolSeqRing] hopfHOne))
    (huu : f ((x ⊗ₜ[BoolSeqRing] hopfHU) ⊗ₜ[BoolSeqRing] hopfHU) = g ((x ⊗ₜ[BoolSeqRing] hopfHU) ⊗ₜ[BoolSeqRing] hopfHU))
    (h1 h2 : HopfH) :
    f ((x ⊗ₜ[BoolSeqRing] h1) ⊗ₜ[BoolSeqRing] h2) = g ((x ⊗ₜ[BoolSeqRing] h1) ⊗ₜ[BoolSeqRing] h2) := by
  apply hopfH_tmul_eq f g (x ⊗ₜ[BoolSeqRing] h1) _ _ h2
  · rw [hopfH_basis_eq h1]
    by_cases hs : h1.snd = 0
    · simp only [hs, ↓reduceIte, add_zero]
      erw [tmul_smul_bool, smul_tmul_bool, map_smul, map_smul, h11]
    · simp only [hs, ↓reduceIte]
      erw [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, map_add,
        tmul_smul_bool, smul_tmul_bool, map_smul, map_smul, h11, hu1]
  · rw [hopfH_basis_eq h1]
    by_cases hs : h1.snd = 0
    · simp only [hs, ↓reduceIte, add_zero]
      erw [tmul_smul_bool, smul_tmul_bool, map_smul, map_smul, h1u]
    · simp only [hs, ↓reduceIte]
      erw [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, map_add,
        tmul_smul_bool, smul_tmul_bool, map_smul, map_smul, h1u, huu]

open TensorProduct in
lemma hopfO2_one (A B : ModuleCat.{0} BoolSeqRing) (a : A) (b : B) :
    (MonoidalCategory.tensorHom (𝟙 (MonoidalCategory.tensorObj A B)) (ModuleCat.ofHom hopfHComul) ≫
      middleSwap A B) ((a ⊗ₜ[BoolSeqRing] b) ⊗ₜ[BoolSeqRing] hopfHOne) =
    (a ⊗ₜ[BoolSeqRing] hopfHOne) ⊗ₜ[BoolSeqRing] (b ⊗ₜ[BoolSeqRing] hopfHOne) := by
  change middleSwap A B ((a ⊗ₜ[BoolSeqRing] b) ⊗ₜ[BoolSeqRing] (hopfHComul hopfHOne)) = _
  rw [hopfHComul_one]; rfl

open TensorProduct in
lemma hopfO2_u (A B : ModuleCat.{0} BoolSeqRing) (a : A) (b : B) :
    (MonoidalCategory.tensorHom (𝟙 (MonoidalCategory.tensorObj A B)) (ModuleCat.ofHom hopfHComul) ≫
      middleSwap A B) ((a ⊗ₜ[BoolSeqRing] b) ⊗ₜ[BoolSeqRing] hopfHU) =
    (a ⊗ₜ[BoolSeqRing] hopfHU) ⊗ₜ[BoolSeqRing] (b ⊗ₜ[BoolSeqRing] hopfHOne) +
    (a ⊗ₜ[BoolSeqRing] hopfHOne) ⊗ₜ[BoolSeqRing] (b ⊗ₜ[BoolSeqRing] hopfHU) := by
  change middleSwap A B ((a ⊗ₜ[BoolSeqRing] b) ⊗ₜ[BoolSeqRing] (hopfHComul hopfHU)) = _
  rw [hopfHComul_u, TensorProduct.tmul_add, map_add]; rfl

open TensorProduct in
lemma hopfO0_one (r : BoolSeqRing) :
    ((MonoidalCategory.leftUnitor hopfHMod).hom ≫ ModuleCat.ofHom hopfHCounit)
      (r ⊗ₜ[BoolSeqRing] hopfHOne) = r := by
  change hopfHCounit (((MonoidalCategory.leftUnitor hopfHMod).hom) (r ⊗ₜ[BoolSeqRing] hopfHOne)) = r
  rw [ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
  change (r • hopfHOne).fst = r
  change r * 1 = r
  exact mul_one r

open TensorProduct in
lemma hopfO0_u (r : BoolSeqRing) :
    ((MonoidalCategory.leftUnitor hopfHMod).hom ≫ ModuleCat.ofHom hopfHCounit)
      (r ⊗ₜ[BoolSeqRing] hopfHU) = 0 := by
  change hopfHCounit (((MonoidalCategory.leftUnitor hopfHMod).hom) (r ⊗ₜ[BoolSeqRing] hopfHU)) = 0
  rw [ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
  change (r • hopfHU).fst = 0
  change r * 0 = 0
  exact mul_zero r

open TensorProduct in
noncomputable def hopfOpmon : OpmonoidalMonadStruct modMonoidalRM hopfMonad where
  O2 A B := MonoidalCategory.tensorHom (𝟙 (MonoidalCategory.tensorObj A B)) (ModuleCat.ofHom hopfHComul) ≫ middleSwap A B
  O2_nat f g := by
    dsimp only [modMonoidalRM, hopfMonad, RightMonoidalStruct.tMap, RightMonoidalStruct.tObj]
    apply ModuleCat.MonoidalCategory.tensor_ext₃'
    intro a b h
    refine hopfH_tmul_eq (X := MonoidalCategory.tensorObj _ _) _ _ (a ⊗ₜ[BoolSeqRing] b) ?_ ?_ h
    · change (MonoidalCategory.tensorHom (𝟙 _) (ModuleCat.ofHom hopfHComul) ≫ middleSwap _ _)
          ((f a ⊗ₜ[BoolSeqRing] g b) ⊗ₜ[BoolSeqRing] hopfHOne) =
        (MonoidalCategory.tensorHom (MonoidalCategory.whiskerRight f hopfHMod)
          (MonoidalCategory.whiskerRight g hopfHMod))
          ((MonoidalCategory.tensorHom (𝟙 _) (ModuleCat.ofHom hopfHComul) ≫ middleSwap _ _)
            ((a ⊗ₜ[BoolSeqRing] b) ⊗ₜ[BoolSeqRing] hopfHOne))
      rw [hopfO2_one, hopfO2_one]; rfl
    · change (MonoidalCategory.tensorHom (𝟙 _) (ModuleCat.ofHom hopfHComul) ≫ middleSwap _ _)
          ((f a ⊗ₜ[BoolSeqRing] g b) ⊗ₜ[BoolSeqRing] hopfHU) =
        (MonoidalCategory.tensorHom (MonoidalCategory.whiskerRight f hopfHMod)
          (MonoidalCategory.whiskerRight g hopfHMod))
          ((MonoidalCategory.tensorHom (𝟙 _) (ModuleCat.ofHom hopfHComul) ≫ middleSwap _ _)
            ((a ⊗ₜ[BoolSeqRing] b) ⊗ₜ[BoolSeqRing] hopfHU))
      rw [hopfO2_u, hopfO2_u, map_add]; rfl
  O0 := (MonoidalCategory.leftUnitor hopfHMod).hom ≫ ModuleCat.ofHom hopfHCounit
  opmon1 L M' N := by
    dsimp only [modMonoidalRM, hopfMonad, RightMonoidalStruct.tObj, RightMonoidalStruct.tMap]
    rw [← cancel_epi (MonoidalCategory.whiskerRight (MonoidalCategory.associator L M' N).hom hopfHMod)]
    apply ModuleCat.hom_ext
    apply TensorProduct.ext_fourfold
    intro l m n h
    let A1 := MonoidalCategory.tensorObj L hopfHMod
    let A2 := MonoidalCategory.tensorObj M' hopfHMod
    let A3 := MonoidalCategory.tensorObj N hopfHMod
    refine hopfH_tmul_eq (X := MonoidalCategory.tensorObj (MonoidalCategory.tensorObj L M') N) _ _
      ((l ⊗ₜ[BoolSeqRing] m) ⊗ₜ[BoolSeqRing] n) ?_ ?_ h
    · change (MonoidalCategory.associator A1 A2 A3).inv
          ((MonoidalCategory.tensorHom (𝟙 A1) (MonoidalCategory.tensorHom (𝟙 _) (ModuleCat.ofHom hopfHComul) ≫ middleSwap M' N))
            ((MonoidalCategory.tensorHom (𝟙 _) (ModuleCat.ofHom hopfHComul) ≫ middleSwap L (MonoidalCategory.tensorObj M' N))
              ((l ⊗ₜ[BoolSeqRing] (m ⊗ₜ[BoolSeqRing] n)) ⊗ₜ[BoolSeqRing] hopfHOne))) =
        (MonoidalCategory.tensorHom (MonoidalCategory.tensorHom (𝟙 _) (ModuleCat.ofHom hopfHComul) ≫ middleSwap L M') (𝟙 A3))
          ((MonoidalCategory.tensorHom (𝟙 _) (ModuleCat.ofHom hopfHComul) ≫ middleSwap (MonoidalCategory.tensorObj L M') N)
            (((l ⊗ₜ[BoolSeqRing] m) ⊗ₜ[BoolSeqRing] n) ⊗ₜ[BoolSeqRing] hopfHOne))
      rw [hopfO2_one, hopfO2_one]
      change (MonoidalCategory.associator A1 A2 A3).inv
          ((l ⊗ₜ[BoolSeqRing] hopfHOne) ⊗ₜ[BoolSeqRing]
            ((MonoidalCategory.tensorHom (𝟙 _) (ModuleCat.ofHom hopfHComul) ≫ middleSwap M' N)
              ((m ⊗ₜ[BoolSeqRing] n) ⊗ₜ[BoolSeqRing] hopfHOne))) =
        ((MonoidalCategory.tensorHom (𝟙 _) (ModuleCat.ofHom hopfHComul) ≫ middleSwap L M')
          ((l ⊗ₜ[BoolSeqRing] m) ⊗ₜ[BoolSeqRing] hopfHOne)) ⊗ₜ[BoolSeqRing] (n ⊗ₜ[BoolSeqRing] hopfHOne)
      rw [hopfO2_one, hopfO2_one]; rfl
    · change (MonoidalCategory.associator A1 A2 A3).inv
          ((MonoidalCategory.tensorHom (𝟙 A1) (MonoidalCategory.tensorHom (𝟙 _) (ModuleCat.ofHom hopfHComul) ≫ middleSwap M' N))
            ((MonoidalCategory.tensorHom (𝟙 _) (ModuleCat.ofHom hopfHComul) ≫ middleSwap L (MonoidalCategory.tensorObj M' N))
              ((l ⊗ₜ[BoolSeqRing] (m ⊗ₜ[BoolSeqRing] n)) ⊗ₜ[BoolSeqRing] hopfHU))) =
        (MonoidalCategory.tensorHom (MonoidalCategory.tensorHom (𝟙 _) (ModuleCat.ofHom hopfHComul) ≫ middleSwap L M') (𝟙 A3))
          ((MonoidalCategory.tensorHom (𝟙 _) (ModuleCat.ofHom hopfHComul) ≫ middleSwap (MonoidalCategory.tensorObj L M') N)
            (((l ⊗ₜ[BoolSeqRing] m) ⊗ₜ[BoolSeqRing] n) ⊗ₜ[BoolSeqRing] hopfHU))
      rw [hopfO2_u, hopfO2_u, map_add, map_add, map_add]
      change (MonoidalCategory.associator A1 A2 A3).inv
            ((l ⊗ₜ[BoolSeqRing] hopfHU) ⊗ₜ[BoolSeqRing]
              ((MonoidalCategory.tensorHom (𝟙 _) (ModuleCat.ofHom hopfHComul) ≫ middleSwap M' N)
                ((m ⊗ₜ[BoolSeqRing] n) ⊗ₜ[BoolSeqRing] hopfHOne))) +
          (MonoidalCategory.associator A1 A2 A3).inv
            ((l ⊗ₜ[BoolSeqRing] hopfHOne) ⊗ₜ[BoolSeqRing]
              ((MonoidalCategory.tensorHom (𝟙 _) (ModuleCat.ofHom hopfHComul) ≫ middleSwap M' N)
                ((m ⊗ₜ[BoolSeqRing] n) ⊗ₜ[BoolSeqRing] hopfHU))) =
        ((MonoidalCategory.tensorHom (𝟙 _) (ModuleCat.ofHom hopfHComul) ≫ middleSwap L M')
          ((l ⊗ₜ[BoolSeqRing] m) ⊗ₜ[BoolSeqRing] hopfHU)) ⊗ₜ[BoolSeqRing] (n ⊗ₜ[BoolSeqRing] hopfHOne) +
        ((MonoidalCategory.tensorHom (𝟙 _) (ModuleCat.ofHom hopfHComul) ≫ middleSwap L M')
          ((l ⊗ₜ[BoolSeqRing] m) ⊗ₜ[BoolSeqRing] hopfHOne)) ⊗ₜ[BoolSeqRing] (n ⊗ₜ[BoolSeqRing] hopfHU)
      rw [hopfO2_one, hopfO2_u, hopfO2_u, hopfO2_one,
        TensorProduct.tmul_add, TensorProduct.add_tmul, map_add]
      change (((l ⊗ₜ[BoolSeqRing] hopfHU) ⊗ₜ[BoolSeqRing] (m ⊗ₜ[BoolSeqRing] hopfHOne)) ⊗ₜ[BoolSeqRing] (n ⊗ₜ[BoolSeqRing] hopfHOne)) +
          ((((l ⊗ₜ[BoolSeqRing] hopfHOne) ⊗ₜ[BoolSeqRing] (m ⊗ₜ[BoolSeqRing] hopfHU)) ⊗ₜ[BoolSeqRing] (n ⊗ₜ[BoolSeqRing] hopfHOne)) +
           (((l ⊗ₜ[BoolSeqRing] hopfHOne) ⊗ₜ[BoolSeqRing] (m ⊗ₜ[BoolSeqRing] hopfHOne)) ⊗ₜ[BoolSeqRing] (n ⊗ₜ[BoolSeqRing] hopfHU))) =
        ((((l ⊗ₜ[BoolSeqRing] hopfHU) ⊗ₜ[BoolSeqRing] (m ⊗ₜ[BoolSeqRing] hopfHOne)) ⊗ₜ[BoolSeqRing] (n ⊗ₜ[BoolSeqRing] hopfHOne)) +
         (((l ⊗ₜ[BoolSeqRing] hopfHOne) ⊗ₜ[BoolSeqRing] (m ⊗ₜ[BoolSeqRing] hopfHU)) ⊗ₜ[BoolSeqRing] (n ⊗ₜ[BoolSeqRing] hopfHOne))) +
        (((l ⊗ₜ[BoolSeqRing] hopfHOne) ⊗ₜ[BoolSeqRing] (m ⊗ₜ[BoolSeqRing] hopfHOne)) ⊗ₜ[BoolSeqRing] (n ⊗ₜ[BoolSeqRing] hopfHU))
      abel
  opmon2 N := by
    dsimp only [modMonoidalRM, hopfMonad, RightMonoidalStruct.tMap, RightMonoidalStruct.tObj]
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro n h
    refine hopfH_tmul_eq _ _ n ?_ ?_ h
    · change (MonoidalCategory.tensorHom ((MonoidalCategory.leftUnitor hopfHMod).hom ≫ ModuleCat.ofHom hopfHCounit) (𝟙 _))
          ((MonoidalCategory.tensorHom (𝟙 _) (ModuleCat.ofHom hopfHComul) ≫ middleSwap _ N)
            (((1 : BoolSeqRing) ⊗ₜ[BoolSeqRing] n) ⊗ₜ[BoolSeqRing] hopfHOne)) =
        (1 : BoolSeqRing) ⊗ₜ[BoolSeqRing] (n ⊗ₜ[BoolSeqRing] hopfHOne)
      rw [hopfO2_one]
      change (((MonoidalCategory.leftUnitor hopfHMod).hom ≫ ModuleCat.ofHom hopfHCounit)
          ((1 : BoolSeqRing) ⊗ₜ[BoolSeqRing] hopfHOne)) ⊗ₜ[BoolSeqRing] (n ⊗ₜ[BoolSeqRing] hopfHOne) = _
      rw [hopfO0_one]
    · change (MonoidalCategory.tensorHom ((MonoidalCategory.leftUnitor hopfHMod).hom ≫ ModuleCat.ofHom hopfHCounit) (𝟙 _))
          ((MonoidalCategory.tensorHom (𝟙 _) (ModuleCat.ofHom hopfHComul) ≫ middleSwap _ N)
            (((1 : BoolSeqRing) ⊗ₜ[BoolSeqRing] n) ⊗ₜ[BoolSeqRing] hopfHU)) =
        (1 : BoolSeqRing) ⊗ₜ[BoolSeqRing] (n ⊗ₜ[BoolSeqRing] hopfHU)
      rw [hopfO2_u, map_add]
      change (((MonoidalCategory.leftUnitor hopfHMod).hom ≫ ModuleCat.ofHom hopfHCounit)
            ((1 : BoolSeqRing) ⊗ₜ[BoolSeqRing] hopfHU)) ⊗ₜ[BoolSeqRing] (n ⊗ₜ[BoolSeqRing] hopfHOne) +
          (((MonoidalCategory.leftUnitor hopfHMod).hom ≫ ModuleCat.ofHom hopfHCounit)
            ((1 : BoolSeqRing) ⊗ₜ[BoolSeqRing] hopfHOne)) ⊗ₜ[BoolSeqRing] (n ⊗ₜ[BoolSeqRing] hopfHU) = _
      rw [hopfO0_u, hopfO0_one, TensorProduct.zero_tmul, zero_add]
  opmon3 M' := by
    dsimp only [modMonoidalRM, hopfMonad, RightMonoidalStruct.tMap, RightMonoidalStruct.tObj]
    apply ModuleCat.MonoidalCategory.tensor_ext₃'
    intro m r h
    let MH := MonoidalCategory.tensorObj M' hopfHMod
    refine hopfH_tmul_eq (X := MonoidalCategory.tensorObj M' _) _ _ (m ⊗ₜ[BoolSeqRing] r) ?_ ?_ h
    · change (MonoidalCategory.rightUnitor MH).hom
          ((MonoidalCategory.tensorHom (𝟙 MH) ((MonoidalCategory.leftUnitor hopfHMod).hom ≫ ModuleCat.ofHom hopfHCounit))
            ((MonoidalCategory.tensorHom (𝟙 _) (ModuleCat.ofHom hopfHComul) ≫ middleSwap M' _)
              ((m ⊗ₜ[BoolSeqRing] r) ⊗ₜ[BoolSeqRing] hopfHOne))) =
        (r • m) ⊗ₜ[BoolSeqRing] hopfHOne
      rw [hopfO2_one]
      change (MonoidalCategory.rightUnitor MH).hom
          ((m ⊗ₜ[BoolSeqRing] hopfHOne) ⊗ₜ[BoolSeqRing]
            (((MonoidalCategory.leftUnitor hopfHMod).hom ≫ ModuleCat.ofHom hopfHCounit)
              (r ⊗ₜ[BoolSeqRing] hopfHOne))) = _
      rw [hopfO0_one, ModuleCat.MonoidalCategory.rightUnitor_hom_apply, smul_tmul_bool]
    · change (MonoidalCategory.rightUnitor MH).hom
          ((MonoidalCategory.tensorHom (𝟙 MH) ((MonoidalCategory.leftUnitor hopfHMod).hom ≫ ModuleCat.ofHom hopfHCounit))
            ((MonoidalCategory.tensorHom (𝟙 _) (ModuleCat.ofHom hopfHComul) ≫ middleSwap M' _)
              ((m ⊗ₜ[BoolSeqRing] r) ⊗ₜ[BoolSeqRing] hopfHU))) =
        (r • m) ⊗ₜ[BoolSeqRing] hopfHU
      rw [hopfO2_u, map_add, map_add]
      change (MonoidalCategory.rightUnitor MH).hom
            ((m ⊗ₜ[BoolSeqRing] hopfHU) ⊗ₜ[BoolSeqRing]
              (((MonoidalCategory.leftUnitor hopfHMod).hom ≫ ModuleCat.ofHom hopfHCounit)
                (r ⊗ₜ[BoolSeqRing] hopfHOne))) +
          (MonoidalCategory.rightUnitor MH).hom
            ((m ⊗ₜ[BoolSeqRing] hopfHOne) ⊗ₜ[BoolSeqRing]
              (((MonoidalCategory.leftUnitor hopfHMod).hom ≫ ModuleCat.ofHom hopfHCounit)
                (r ⊗ₜ[BoolSeqRing] hopfHU))) = _
      rw [hopfO0_one, hopfO0_u, TensorProduct.tmul_zero, map_zero, add_zero,
        ModuleCat.MonoidalCategory.rightUnitor_hom_apply, smul_tmul_bool]
  opmon4 M' N := by
    dsimp only [modMonoidalRM, hopfMonad, RightMonoidalStruct.tMap, RightMonoidalStruct.tObj]
    apply ModuleCat.hom_ext
    apply TensorProduct.ext_fourfold
    intro m n h1 h2
    let MH := MonoidalCategory.tensorObj M' hopfHMod
    let NH := MonoidalCategory.tensorObj N hopfHMod
    symm
    refine hopfH_tmul2_eq (X := MonoidalCategory.tensorObj M' N) _ _ (m ⊗ₜ[BoolSeqRing] n) ?_ ?_ ?_ ?_ h1 h2
    · change (MonoidalCategory.tensorHom (𝟙 _) (ModuleCat.ofHom hopfHComul) ≫ middleSwap M' N)
          ((m ⊗ₜ[BoolSeqRing] n) ⊗ₜ[BoolSeqRing] (hopfHMul (hopfHOne ⊗ₜ[BoolSeqRing] hopfHOne))) =
        (MonoidalCategory.tensorHom (hopfMonad.μ.app M') (hopfMonad.μ.app N))
          ((MonoidalCategory.tensorHom (𝟙 (MonoidalCategory.tensorObj MH NH)) (ModuleCat.ofHom hopfHComul) ≫ middleSwap MH NH)
            (((MonoidalCategory.tensorHom (𝟙 _) (ModuleCat.ofHom hopfHComul) ≫ middleSwap M' N)
                ((m ⊗ₜ[BoolSeqRing] n) ⊗ₜ[BoolSeqRing] hopfHOne)) ⊗ₜ[BoolSeqRing] hopfHOne))
      rw [hopfHMul_one_one, hopfO2_one]
      dsimp only [MH, NH]
      rw [hopfO2_one]
      change _ = (m ⊗ₜ[BoolSeqRing] hopfHMul (hopfHOne ⊗ₜ[BoolSeqRing] hopfHOne)) ⊗ₜ[BoolSeqRing]
        (n ⊗ₜ[BoolSeqRing] hopfHMul (hopfHOne ⊗ₜ[BoolSeqRing] hopfHOne))
      rw [hopfHMul_one_one]
    · change (MonoidalCategory.tensorHom (𝟙 _) (ModuleCat.ofHom hopfHComul) ≫ middleSwap M' N)
          ((m ⊗ₜ[BoolSeqRing] n) ⊗ₜ[BoolSeqRing] (hopfHMul (hopfHOne ⊗ₜ[BoolSeqRing] hopfHU))) =
        (MonoidalCategory.tensorHom (hopfMonad.μ.app M') (hopfMonad.μ.app N))
          ((MonoidalCategory.tensorHom (𝟙 (MonoidalCategory.tensorObj MH NH)) (ModuleCat.ofHom hopfHComul) ≫ middleSwap MH NH)
            (((MonoidalCategory.tensorHom (𝟙 _) (ModuleCat.ofHom hopfHComul) ≫ middleSwap M' N)
                ((m ⊗ₜ[BoolSeqRing] n) ⊗ₜ[BoolSeqRing] hopfHOne)) ⊗ₜ[BoolSeqRing] hopfHU))
      rw [hopfHMul_one_u, hopfO2_u, hopfO2_one]
      dsimp only [MH, NH]
      rw [hopfO2_u]
      erw [modCat_map_add]
      change _ = (m ⊗ₜ[BoolSeqRing] hopfHMul (hopfHOne ⊗ₜ[BoolSeqRing] hopfHU)) ⊗ₜ[BoolSeqRing]
          (n ⊗ₜ[BoolSeqRing] hopfHMul (hopfHOne ⊗ₜ[BoolSeqRing] hopfHOne)) +
        (m ⊗ₜ[BoolSeqRing] hopfHMul (hopfHOne ⊗ₜ[BoolSeqRing] hopfHOne)) ⊗ₜ[BoolSeqRing]
          (n ⊗ₜ[BoolSeqRing] hopfHMul (hopfHOne ⊗ₜ[BoolSeqRing] hopfHU))
      rw [hopfHMul_one_u, hopfHMul_one_one]
    · change (MonoidalCategory.tensorHom (𝟙 _) (ModuleCat.ofHom hopfHComul) ≫ middleSwap M' N)
          ((m ⊗ₜ[BoolSeqRing] n) ⊗ₜ[BoolSeqRing] (hopfHMul (hopfHU ⊗ₜ[BoolSeqRing] hopfHOne))) =
        (MonoidalCategory.tensorHom (hopfMonad.μ.app M') (hopfMonad.μ.app N))
          ((MonoidalCategory.tensorHom (𝟙 (MonoidalCategory.tensorObj MH NH)) (ModuleCat.ofHom hopfHComul) ≫ middleSwap MH NH)
            (((MonoidalCategory.tensorHom (𝟙 _) (ModuleCat.ofHom hopfHComul) ≫ middleSwap M' N)
                ((m ⊗ₜ[BoolSeqRing] n) ⊗ₜ[BoolSeqRing] hopfHU)) ⊗ₜ[BoolSeqRing] hopfHOne))
      rw [hopfHMul_u_one, hopfO2_u, TensorProduct.add_tmul]
      erw [modCat_map_add, modCat_map_add]
      dsimp only [MH, NH]
      rw [hopfO2_one, hopfO2_one]
      change _ = (m ⊗ₜ[BoolSeqRing] hopfHMul (hopfHU ⊗ₜ[BoolSeqRing] hopfHOne)) ⊗ₜ[BoolSeqRing]
          (n ⊗ₜ[BoolSeqRing] hopfHMul (hopfHOne ⊗ₜ[BoolSeqRing] hopfHOne)) +
        (m ⊗ₜ[BoolSeqRing] hopfHMul (hopfHOne ⊗ₜ[BoolSeqRing] hopfHOne)) ⊗ₜ[BoolSeqRing]
          (n ⊗ₜ[BoolSeqRing] hopfHMul (hopfHU ⊗ₜ[BoolSeqRing] hopfHOne))
      rw [hopfHMul_u_one, hopfHMul_one_one]
    · change (MonoidalCategory.tensorHom (𝟙 _) (ModuleCat.ofHom hopfHComul) ≫ middleSwap M' N)
          ((m ⊗ₜ[BoolSeqRing] n) ⊗ₜ[BoolSeqRing] (hopfHMul (hopfHU ⊗ₜ[BoolSeqRing] hopfHU))) =
        (MonoidalCategory.tensorHom (hopfMonad.μ.app M') (hopfMonad.μ.app N))
          ((MonoidalCategory.tensorHom (𝟙 (MonoidalCategory.tensorObj MH NH)) (ModuleCat.ofHom hopfHComul) ≫ middleSwap MH NH)
            (((MonoidalCategory.tensorHom (𝟙 _) (ModuleCat.ofHom hopfHComul) ≫ middleSwap M' N)
                ((m ⊗ₜ[BoolSeqRing] n) ⊗ₜ[BoolSeqRing] hopfHU)) ⊗ₜ[BoolSeqRing] hopfHU))
      rw [hopfHMul_u_u, TensorProduct.tmul_zero]
      erw [modCat_map_zero]
      rw [hopfO2_u, TensorProduct.add_tmul]
      erw [modCat_map_add, modCat_map_add]
      dsimp only [MH, NH]
      rw [hopfO2_u, hopfO2_u]
      erw [modCat_map_add, modCat_map_add]
      change 0 = ((m ⊗ₜ[BoolSeqRing] hopfHMul (hopfHU ⊗ₜ[BoolSeqRing] hopfHU)) ⊗ₜ[BoolSeqRing]
            (n ⊗ₜ[BoolSeqRing] hopfHMul (hopfHOne ⊗ₜ[BoolSeqRing] hopfHOne)) +
          (m ⊗ₜ[BoolSeqRing] hopfHMul (hopfHU ⊗ₜ[BoolSeqRing] hopfHOne)) ⊗ₜ[BoolSeqRing]
            (n ⊗ₜ[BoolSeqRing] hopfHMul (hopfHOne ⊗ₜ[BoolSeqRing] hopfHU))) +
        ((m ⊗ₜ[BoolSeqRing] hopfHMul (hopfHOne ⊗ₜ[BoolSeqRing] hopfHU)) ⊗ₜ[BoolSeqRing]
            (n ⊗ₜ[BoolSeqRing] hopfHMul (hopfHU ⊗ₜ[BoolSeqRing] hopfHOne)) +
          (m ⊗ₜ[BoolSeqRing] hopfHMul (hopfHOne ⊗ₜ[BoolSeqRing] hopfHOne)) ⊗ₜ[BoolSeqRing]
            (n ⊗ₜ[BoolSeqRing] hopfHMul (hopfHU ⊗ₜ[BoolSeqRing] hopfHU)))
      rw [hopfHMul_u_u, hopfHMul_u_one, hopfHMul_one_u,
        TensorProduct.tmul_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
        TensorProduct.tmul_zero, zero_add, add_zero]
      exact (boolSeq_module_add_self _).symm
  opmon5 := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext_threefold
    intro r h1 h2
    change r * (h1.fst * h2.fst) = (r * h1.fst) * h2.fst
    ring
  opmon6 M' N := by
    dsimp only [modMonoidalRM, hopfMonad, RightMonoidalStruct.tMap, RightMonoidalStruct.tObj]
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro m n
    change (MonoidalCategory.tensorHom (𝟙 _) (ModuleCat.ofHom hopfHComul) ≫ middleSwap M' N)
        ((m ⊗ₜ[BoolSeqRing] n) ⊗ₜ[BoolSeqRing] hopfHOne) =
      (m ⊗ₜ[BoolSeqRing] hopfHOne) ⊗ₜ[BoolSeqRing] (n ⊗ₜ[BoolSeqRing] hopfHOne)
    exact hopfO2_one M' N m n
  opmon7 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext; intro r
    change ((MonoidalCategory.leftUnitor hopfHMod).hom ≫ ModuleCat.ofHom hopfHCounit)
        (r ⊗ₜ[BoolSeqRing] hopfHOne) = r
    exact hopfO0_one r

-- The counterexample right-monoidal category on ModuleCat BoolSeqRing
noncomputable def counterRM :
    RightMonoidalStruct (ModuleCat.{0} BoolSeqRing) (ModuleCat.of BoolSeqRing BoolSeqRing) :=
  bimonadInduced modMonoidalRM hopfMonad hopfOpmon

-- Every right-tensor functor (- * N) of counterRM preserves all finite limits
lemma counterRM_preservesFiniteLimits (N : ModuleCat.{0} BoolSeqRing) :
    PreservesFiniteLimits (counterRM.rightTensor N) := by
  have hflat : Module.Flat BoolSeqRing (hopfMonad.obj N) := instFlatBoolSeqRing _
  have h1 : PreservesFiniteLimits (MonoidalCategory.tensorRight (hopfMonad.obj N)) :=
    inferInstance
  have hiso : MonoidalCategory.tensorRight (hopfMonad.obj N) ≅ counterRM.rightTensor N :=
    NatIso.ofComponents (fun A => Iso.refl _) (fun f => by
      dsimp [counterRM, bimonadInduced, RightMonoidalStruct.rightTensor, modMonoidalRM,
        RightMonoidalStruct.tMap, RightMonoidalStruct.tObj]
      simp [MonoidalCategory.tensorHom_id])
  exact preservesFiniteLimits_of_natIso hiso

-- Shifted bimodule M = C(X, F_2): underlying R-action shifted by n+1, left E-action pointwise at n
structure ShiftedR : Type 0 where
  val : BoolSeqRing

lemma ShiftedR.ext {x y : ShiftedR} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

instance : Zero ShiftedR := ⟨⟨0⟩⟩
instance : Add ShiftedR := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg ShiftedR := ⟨fun x => ⟨-x.val⟩⟩
instance : Sub ShiftedR := ⟨fun x y => ⟨x.val - y.val⟩⟩

instance : AddCommGroup ShiftedR where
  add_assoc a b c := ShiftedR.ext (add_assoc _ _ _)
  zero_add a := ShiftedR.ext (zero_add _)
  add_zero a := ShiftedR.ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ShiftedR.ext (neg_add_cancel _)
  add_comm a b := ShiftedR.ext (add_comm _ _)
  sub_eq_add_neg a b := ShiftedR.ext (sub_eq_add_neg _ _)

def shiftSeq (r : BoolSeqRing) : BoolSeqRing :=
  ⟨fun n => r.1 (n + 1), by
    obtain ⟨N, hN⟩ := r.2
    refine ⟨N, fun n hn => ?_⟩
    dsimp only
    rw [hN (n + 1) (Nat.le_succ_of_le hn), hN (N + 1) (Nat.le_succ N)]⟩

lemma shiftSeq_mul (r s : BoolSeqRing) : shiftSeq (r * s) = shiftSeq r * shiftSeq s := rfl
lemma shiftSeq_add (r s : BoolSeqRing) : shiftSeq (r + s) = shiftSeq r + shiftSeq s := rfl
lemma shiftSeq_one : shiftSeq 1 = 1 := rfl
lemma shiftSeq_zero : shiftSeq 0 = 0 := rfl

lemma evHom_shiftSeq (r : BoolSeqRing) : evHom (shiftSeq r) = evHom r := by
  obtain ⟨N, hN⟩ := r.2
  have h1 := evVal_eq_of_eventually r N (r.1 N) hN
  have h2 := evVal_eq_of_eventually (shiftSeq r) N (r.1 N) (fun n hn =>
    hN (n + 1) (Nat.le_succ_of_le hn))
  exact h2.trans h1.symm

instance : Module BoolSeqRing ShiftedR where
  smul r m := ⟨shiftSeq r * m.val⟩
  one_smul m := ShiftedR.ext (one_mul _)
  mul_smul r s m := ShiftedR.ext (by
    change shiftSeq (r * s) * m.val = shiftSeq r * (shiftSeq s * m.val)
    rw [shiftSeq_mul, mul_assoc])
  smul_zero r := ShiftedR.ext (mul_zero _)
  smul_add r m1 m2 := ShiftedR.ext (mul_add _ _ _)
  add_smul r s m := ShiftedR.ext (by
    change shiftSeq (r + s) * m.val = shiftSeq r * m.val + shiftSeq s * m.val
    rw [shiftSeq_add, add_mul])
  zero_smul m := ShiftedR.ext (zero_mul _)

abbrev shiftedMod : ModuleCat.{0} BoolSeqRing := ModuleCat.of BoolSeqRing ShiftedR

-- Left E-object action on shiftedMod: pointwise multiplication by r(1)
def shiftedEObj : EObj counterRM where
  obj := shiftedMod
  act :=
    { toFun := fun e =>
        End.of <| ModuleCat.ofHom
          { toFun := fun m => ⟨e.asHom (1 : BoolSeqRing) * m.val⟩
            map_add' := fun m1 m2 => ShiftedR.ext (mul_add _ _ _)
            map_smul' := fun r m => ShiftedR.ext (by
              change e.asHom (1 : BoolSeqRing) * (shiftSeq r * m.val) =
                shiftSeq r * (e.asHom (1 : BoolSeqRing) * m.val)
              ring) }
      map_one' := by
        apply End.homEquiv.injective
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro m; apply ShiftedR.ext
        change (1 : BoolSeqRing) * m.val = m.val
        exact one_mul _
      map_mul' := fun e1 e2 => by
        apply End.homEquiv.injective
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro m; apply ShiftedR.ext
        change (e1.asHom (e2.asHom (1 : BoolSeqRing))) * m.val =
          e1.asHom (1 : BoolSeqRing) * (e2.asHom (1 : BoolSeqRing) * m.val)
        have hlin : e1.asHom (e2.asHom (1 : BoolSeqRing)) =
            e2.asHom (1 : BoolSeqRing) * e1.asHom (1 : BoolSeqRing) := by
          have := e1.asHom.hom.map_smul (e2.asHom (1 : BoolSeqRing)) (1 : BoolSeqRing)
          simpa using this
        rw [hlin]; ring }

-- Basis indicator sequences e_k in BoolSeqRing
def basisSeq (k : ℕ) : BoolSeqRing :=
  ⟨fun n => if n = k then 1 else 0, ⟨k + 1, fun n hn => by
    have h1 : n ≠ k := by omega
    have h2 : k + 1 ≠ k := by omega
    simp [h1, h2]⟩⟩

def endOfScalar (r : BoolSeqRing) : End (ModuleCat.of BoolSeqRing BoolSeqRing) :=
  End.of <| ModuleCat.ofHom (LinearMap.lsmul BoolSeqRing BoolSeqRing r)

lemma endOfScalar_apply_one (r : BoolSeqRing) : (endOfScalar r).asHom (1 : BoolSeqRing) = r := by
  change r * 1 = r
  exact mul_one r

-- Helper: any element x of shiftedMod equalizing left and right actions is 0
lemma shifted_central_eq_zero (m : ShiftedR)
    (hm : ∀ r : BoolSeqRing, r * m.val = shiftSeq r * m.val) : m = 0 := by
  apply ShiftedR.ext
  apply Subtype.ext
  funext k
  have hk := congrArg (fun x : BoolSeqRing => x.1 k) (hm (basisSeq k))
  change (if k = k then (1 : ZMod 2) else 0) * m.val.1 k =
    (if k + 1 = k then (1 : ZMod 2) else 0) * m.val.1 k at hk
  have hne : k + 1 ≠ k := by omega
  simp [hne] at hk
  exact hk

-- ZMod 2 as a BoolSeqRing-module via evHom
structure ZMod2Mod : Type 0 where
  val : ZMod 2

lemma ZMod2Mod.ext {x y : ZMod2Mod} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

instance : Zero ZMod2Mod := ⟨⟨0⟩⟩
instance : Add ZMod2Mod := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg ZMod2Mod := ⟨fun x => ⟨-x.val⟩⟩
instance : Sub ZMod2Mod := ⟨fun x y => ⟨x.val - y.val⟩⟩

instance : AddCommGroup ZMod2Mod where
  add_assoc a b c := ZMod2Mod.ext (add_assoc _ _ _)
  zero_add a := ZMod2Mod.ext (zero_add _)
  add_zero a := ZMod2Mod.ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ZMod2Mod.ext (neg_add_cancel _)
  add_comm a b := ZMod2Mod.ext (add_comm _ _)
  sub_eq_add_neg a b := ZMod2Mod.ext (sub_eq_add_neg _ _)

noncomputable instance : Module BoolSeqRing ZMod2Mod where
  smul r b := ⟨evHom r * b.val⟩
  one_smul b := ZMod2Mod.ext (by change evHom 1 * b.val = b.val; rw [map_one, one_mul])
  mul_smul r s b := ZMod2Mod.ext (by
    change evHom (r * s) * b.val = evHom r * (evHom s * b.val); rw [map_mul, mul_assoc])
  smul_zero r := ZMod2Mod.ext (mul_zero _)
  smul_add r b1 b2 := ZMod2Mod.ext (mul_add _ _ _)
  add_smul r s b := ZMod2Mod.ext (by
    change evHom (r + s) * b.val = evHom r * b.val + evHom s * b.val; rw [map_add, add_mul])
  zero_smul b := ZMod2Mod.ext (by change evHom 0 * b.val = 0; rw [map_zero, zero_mul])

-- Nonzero R-linear projection pr2 : M * R -> ZMod2Mod
open TensorProduct in
noncomputable def counterPr2 :
    (counterRM.tObj shiftedMod (ModuleCat.of BoolSeqRing BoolSeqRing)) →ₗ[BoolSeqRing] ZMod2Mod :=
  TensorProduct.lift
    { toFun := fun m =>
        TensorProduct.lift
          { toFun := fun r =>
              { toFun := fun h => ⟨evHom m.val * evHom r * h.snd⟩
                map_add' := fun h1 h2 => ZMod2Mod.ext (mul_add _ _ _)
                map_smul' := fun s h => ZMod2Mod.ext (by
                  change evHom m.val * evHom r * (evHom s * h.snd) =
                    evHom s * (evHom m.val * evHom r * h.snd)
                  ring) }
            map_add' := fun r1 r2 => by
              ext h; apply ZMod2Mod.ext
              change evHom m.val * evHom (r1 + r2) * h.snd =
                evHom m.val * evHom r1 * h.snd + evHom m.val * evHom r2 * h.snd
              simp; ring
            map_smul' := fun s r => by
              ext h; apply ZMod2Mod.ext
              change evHom m.val * evHom (s * r) * h.snd =
                evHom s * (evHom m.val * evHom r * h.snd)
              simp; ring }
      map_add' := fun m1 m2 => by
        apply TensorProduct.ext; apply LinearMap.ext; intro r; apply LinearMap.ext; intro h; apply ZMod2Mod.ext
        change evHom (m1.val + m2.val) * evHom r * h.snd =
          evHom m1.val * evHom r * h.snd + evHom m2.val * evHom r * h.snd
        simp; ring
      map_smul' := fun s m => by
        apply TensorProduct.ext; apply LinearMap.ext; intro r; apply LinearMap.ext; intro h; apply ZMod2Mod.ext
        dsimp only [LinearMap.compr₂ₛₗ_apply, LinearMap.smul_apply, TensorProduct.lift.tmul,
          LinearMap.coe_mk, AddHom.coe_mk]
        change evHom (shiftSeq s * m.val) * evHom r * h.snd =
          evHom s * (evHom m.val * evHom r * h.snd)
        rw [map_mul, evHom_shiftSeq]; ring }

-- Key 5-line contradiction lemma for counterRM
open TensorProduct in
lemma counterRM_no_factor (C : CenterChoice counterRM shiftedEObj (unitEObj counterRM))
    (f : C.obj.obj ⟶ counterRM.tObj C.obj.obj (ModuleCat.of BoolSeqRing BoolSeqRing))
    (hf : C.z ≫ canonicalDelta counterRM shiftedMod =
      f ≫ counterRM.tMap C.z (𝟙 (ModuleCat.of BoolSeqRing BoolSeqRing))) : False := by
  let z : C.obj.obj ⟶ counterRM.tObj shiftedMod (ModuleCat.of BoolSeqRing BoolSeqRing) := C.z
  have hz_eq : ∀ e : End (ModuleCat.of BoolSeqRing BoolSeqRing),
      z ≫ counterRM.tMap (shiftedEObj.act e).asHom (𝟙 (ModuleCat.of BoolSeqRing BoolSeqRing)) =
      z ≫ rho1 counterRM shiftedMod (ModuleCat.of BoolSeqRing BoolSeqRing) e :=
    fun e => C.eq_action e
  have hfz : z ≫ canonicalDelta counterRM shiftedMod =
      f ≫ counterRM.tMap z (𝟙 (ModuleCat.of BoolSeqRing BoolSeqRing)) := hf
  have heps_zero : z ≫ counterRM.ε shiftedMod = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    apply shifted_central_eq_zero
    intro r
    let a : shiftedMod ⟶ shiftedMod := (shiftedEObj.act (endOfScalar r)).asHom
    have hcomp := congrArg (fun g => (g ≫ counterRM.ε shiftedMod) x) (hz_eq (endOfScalar r))
    have hl1 : ((z ≫ counterRM.tMap a (𝟙 (ModuleCat.of BoolSeqRing BoolSeqRing))) ≫
        counterRM.ε shiftedMod) x =
        ⟨r * ((z ≫ counterRM.ε shiftedMod) x).val⟩ := by
      have hnat : counterRM.tMap a (𝟙 (ModuleCat.of BoolSeqRing BoolSeqRing)) ≫
          counterRM.ε shiftedMod = counterRM.ε shiftedMod ≫ a :=
        counterRM.ε_nat a
      rw [Category.assoc, hnat, ← Category.assoc]
      change a ((z ≫ counterRM.ε shiftedMod) x) = _
      change ShiftedR.mk ((endOfScalar r).asHom (1 : BoolSeqRing) * ((z ≫ counterRM.ε shiftedMod) x).val) = _
      rw [endOfScalar_apply_one]
    have hr1 : ((z ≫ rho1 counterRM shiftedMod (ModuleCat.of BoolSeqRing BoolSeqRing) (endOfScalar r)) ≫
        counterRM.ε shiftedMod) x =
        ⟨shiftSeq r * ((z ≫ counterRM.ε shiftedMod) x).val⟩ := by
      have h4 := (prove_claim_4 (ModuleCat.{0} BoolSeqRing) (ModuleCat.of BoolSeqRing BoolSeqRing)
        counterRM).2 shiftedMod (ModuleCat.of BoolSeqRing BoolSeqRing) (ModuleCat.of BoolSeqRing BoolSeqRing)
        (endOfScalar r)
      have h10 : rho1 counterRM shiftedMod (ModuleCat.of BoolSeqRing BoolSeqRing) (endOfScalar r) ≫
          counterRM.ε shiftedMod =
          counterRM.tMap (𝟙 shiftedMod) (endOfScalar r).asHom ≫ counterRM.ε shiftedMod := h4.2.2.2.1
      rw [Category.assoc, h10]
      have hsmul : ∀ t : counterRM.tObj shiftedMod (ModuleCat.of BoolSeqRing BoolSeqRing),
          counterRM.tMap (𝟙 shiftedMod) (endOfScalar r).asHom t = r • t := by
        intro t
        induction t using TensorProduct.inductionOn with
        | tmul m rh =>
          induction rh using TensorProduct.inductionOn with
          | tmul s h =>
            change m ⊗ₜ[BoolSeqRing] ((r • s) ⊗ₜ[BoolSeqRing] h) =
              r • (m ⊗ₜ[BoolSeqRing] (s ⊗ₜ[BoolSeqRing] h))
            rw [smul_tmul_bool, tmul_smul_bool]
          | add x1 x2 ih1 ih2 =>
            erw [TensorProduct.tmul_add, map_add, smul_add, ih1, ih2]
        | add t1 t2 ih1 ih2 =>
          erw [map_add, smul_add, ih1, ih2]
      change counterRM.ε shiftedMod (counterRM.tMap (𝟙 shiftedMod) (endOfScalar r).asHom (z x)) = _
      rw [hsmul (z x), map_smul]
      rfl
    exact congrArg ShiftedR.val (hl1.symm.trans (hcomp.trans hr1))
  have hz_zero : z = 0 := by
    have h1 := congrArg (fun g => g ≫ counterRM.tMap (counterRM.ε shiftedMod) (𝟙 (ModuleCat.of BoolSeqRing BoolSeqRing))) hfz
    rw [Category.assoc] at h1
    have hcounit : canonicalDelta counterRM shiftedMod ≫
        counterRM.tMap (counterRM.ε shiftedMod) (𝟙 (ModuleCat.of BoolSeqRing BoolSeqRing)) = 𝟙 _ :=
      (canonicalComonad counterRM).right_counit shiftedMod
    rw [hcounit, Category.comp_id, Category.assoc, counterRM.tMap_comp, Category.id_comp,
      heps_zero] at h1
    have hzero_map : counterRM.tMap (0 : C.obj.obj ⟶ shiftedMod)
        (𝟙 (ModuleCat.of BoolSeqRing BoolSeqRing)) = 0 := by
      dsimp only [counterRM, bimonadInduced, modMonoidalRM, RightMonoidalStruct.tMap]
      rw [hopfMonad.map_id]
      apply ModuleCat.MonoidalCategory.tensor_ext
      intro y rh
      change (0 : ShiftedR) ⊗ₜ[BoolSeqRing] rh = 0
      exact TensorProduct.zero_tmul _ _
    rw [hzero_map, Limits.comp_zero] at h1
    exact h1
  let x0 : counterRM.tObj shiftedMod (ModuleCat.of BoolSeqRing BoolSeqRing) :=
    (⟨1⟩ : ShiftedR) ⊗ₜ[BoolSeqRing] ((1 : BoolSeqRing) ⊗ₜ[BoolSeqRing] hopfHU)
  let g : ModuleCat.of BoolSeqRing BoolSeqRing ⟶
      counterRM.tObj shiftedMod (ModuleCat.of BoolSeqRing BoolSeqRing) :=
    ModuleCat.ofHom
      { toFun := fun s => s • x0
        map_add' := fun s1 s2 => add_smul s1 s2 x0
        map_smul' := fun s1 s2 => mul_smul s1 s2 x0 }
  have hg_eq : ∀ e : End (ModuleCat.of BoolSeqRing BoolSeqRing),
      g ≫ counterRM.tMap (shiftedEObj.act e).asHom (𝟙 (ModuleCat.of BoolSeqRing BoolSeqRing)) =
      g ≫ rho1 counterRM shiftedMod (ModuleCat.of BoolSeqRing BoolSeqRing) e := by
    intro e
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
    change counterRM.tMap (shiftedEObj.act e).asHom (𝟙 (ModuleCat.of BoolSeqRing BoolSeqRing)) (s • x0) =
      rho1 counterRM shiftedMod (ModuleCat.of BoolSeqRing BoolSeqRing) e (s • x0)
    erw [map_smul, map_smul]
    congr 1
    let r0 : BoolSeqRing := e.asHom (1 : BoolSeqRing)
    have hlhs : counterRM.tMap (shiftedEObj.act e).asHom (𝟙 _) x0 =
        (⟨r0⟩ : ShiftedR) ⊗ₜ[BoolSeqRing] ((1 : BoolSeqRing) ⊗ₜ[BoolSeqRing] hopfHU) := by
      change (⟨r0 * 1⟩ : ShiftedR) ⊗ₜ[BoolSeqRing] ((1 : BoolSeqRing) ⊗ₜ[BoolSeqRing] hopfHU) = _
      rw [mul_one]
    have hrhs : rho1 counterRM shiftedMod (ModuleCat.of BoolSeqRing BoolSeqRing) e x0 =
        (⟨shiftSeq r0⟩ : ShiftedR) ⊗ₜ[BoolSeqRing] ((1 : BoolSeqRing) ⊗ₜ[BoolSeqRing] hopfHU) := by
      let RMod : ModuleCat.{0} BoolSeqRing := ModuleCat.of BoolSeqRing BoolSeqRing
      have he_r0 : e.asHom (1 : BoolSeqRing) = r0 := rfl
      change (counterRM.tMap (counterRM.ε shiftedMod) (𝟙 RMod))
          ((counterRM.γ shiftedMod RMod RMod)
            ((counterRM.tMap (𝟙 shiftedMod) (counterRM.tMap e.asHom (𝟙 RMod)))
              ((counterRM.tMap (𝟙 shiftedMod) (counterRM.η RMod)) x0))) = _
      have hstep1 : counterRM.tMap (𝟙 shiftedMod) (counterRM.η RMod) x0 =
          (⟨1⟩ : ShiftedR) ⊗ₜ[BoolSeqRing]
            (((1 : BoolSeqRing) ⊗ₜ[BoolSeqRing] ((1 : BoolSeqRing) ⊗ₜ[BoolSeqRing] hopfHOne)) ⊗ₜ[BoolSeqRing] hopfHU) := by
        rfl
      have hstep2 : counterRM.tMap (𝟙 shiftedMod) (counterRM.tMap e.asHom (𝟙 RMod))
            ((⟨1⟩ : ShiftedR) ⊗ₜ[BoolSeqRing]
              (((1 : BoolSeqRing) ⊗ₜ[BoolSeqRing] ((1 : BoolSeqRing) ⊗ₜ[BoolSeqRing] hopfHOne)) ⊗ₜ[BoolSeqRing] hopfHU)) =
          (⟨1⟩ : ShiftedR) ⊗ₜ[BoolSeqRing]
            ((r0 ⊗ₜ[BoolSeqRing] ((1 : BoolSeqRing) ⊗ₜ[BoolSeqRing] hopfHOne)) ⊗ₜ[BoolSeqRing] hopfHU) := by
        change (⟨1⟩ : ShiftedR) ⊗ₜ[BoolSeqRing]
          (((e.asHom (1 : BoolSeqRing)) ⊗ₜ[BoolSeqRing] ((1 : BoolSeqRing) ⊗ₜ[BoolSeqRing] hopfHOne)) ⊗ₜ[BoolSeqRing] hopfHU) = _
        rw [he_r0]
      have hstep3 : counterRM.γ shiftedMod RMod RMod
            ((⟨1⟩ : ShiftedR) ⊗ₜ[BoolSeqRing]
              ((r0 ⊗ₜ[BoolSeqRing] ((1 : BoolSeqRing) ⊗ₜ[BoolSeqRing] hopfHOne)) ⊗ₜ[BoolSeqRing] hopfHU)) =
          ((⟨1⟩ : ShiftedR) ⊗ₜ[BoolSeqRing] (r0 ⊗ₜ[BoolSeqRing] hopfHU)) ⊗ₜ[BoolSeqRing]
            ((1 : BoolSeqRing) ⊗ₜ[BoolSeqRing] hopfHOne) +
          ((⟨1⟩ : ShiftedR) ⊗ₜ[BoolSeqRing] (r0 ⊗ₜ[BoolSeqRing] hopfHOne)) ⊗ₜ[BoolSeqRing]
            ((1 : BoolSeqRing) ⊗ₜ[BoolSeqRing] hopfHU) := by
        let RH := MonoidalCategory.tensorObj RMod hopfHMod
        change (MonoidalCategory.associator shiftedMod RH RH).inv
            ((⟨1⟩ : ShiftedR) ⊗ₜ[BoolSeqRing]
              ((MonoidalCategory.tensorHom (𝟙 RH) (hopfMonad.μ.app RMod))
                ((MonoidalCategory.tensorHom (𝟙 (MonoidalCategory.tensorObj RMod RH)) (ModuleCat.ofHom hopfHComul) ≫ middleSwap RMod RH)
                  ((r0 ⊗ₜ[BoolSeqRing] ((1 : BoolSeqRing) ⊗ₜ[BoolSeqRing] hopfHOne)) ⊗ₜ[BoolSeqRing] hopfHU)))) = _
        rw [hopfO2_u]
        erw [modCat_map_add, TensorProduct.tmul_add, modCat_map_add]
        change ((⟨1⟩ : ShiftedR) ⊗ₜ[BoolSeqRing] (r0 ⊗ₜ[BoolSeqRing] hopfHU)) ⊗ₜ[BoolSeqRing]
            ((1 : BoolSeqRing) ⊗ₜ[BoolSeqRing] hopfHMul (hopfHOne ⊗ₜ[BoolSeqRing] hopfHOne)) +
          ((⟨1⟩ : ShiftedR) ⊗ₜ[BoolSeqRing] (r0 ⊗ₜ[BoolSeqRing] hopfHOne)) ⊗ₜ[BoolSeqRing]
            ((1 : BoolSeqRing) ⊗ₜ[BoolSeqRing] hopfHMul (hopfHOne ⊗ₜ[BoolSeqRing] hopfHU)) = _
        rw [hopfHMul_one_one, hopfHMul_one_u]
      have h12 := (congrArg (counterRM.tMap (𝟙 shiftedMod) (counterRM.tMap e.asHom (𝟙 RMod))) hstep1).trans hstep2
      have h123 := (congrArg (counterRM.γ shiftedMod RMod RMod) h12).trans hstep3
      rw [h123]
      erw [modCat_map_add]
      change ((MonoidalCategory.rightUnitor shiftedMod).hom
            ((⟨1⟩ : ShiftedR) ⊗ₜ[BoolSeqRing]
              (((MonoidalCategory.leftUnitor hopfHMod).hom ≫ ModuleCat.ofHom hopfHCounit)
                (r0 ⊗ₜ[BoolSeqRing] hopfHU)))) ⊗ₜ[BoolSeqRing]
            ((1 : BoolSeqRing) ⊗ₜ[BoolSeqRing] hopfHOne) +
          ((MonoidalCategory.rightUnitor shiftedMod).hom
            ((⟨1⟩ : ShiftedR) ⊗ₜ[BoolSeqRing]
              (((MonoidalCategory.leftUnitor hopfHMod).hom ≫ ModuleCat.ofHom hopfHCounit)
                (r0 ⊗ₜ[BoolSeqRing] hopfHOne)))) ⊗ₜ[BoolSeqRing]
            ((1 : BoolSeqRing) ⊗ₜ[BoolSeqRing] hopfHU) = _
      rw [hopfO0_u, hopfO0_one, TensorProduct.tmul_zero]
      erw [modCat_map_zero]
      rw [TensorProduct.zero_tmul, zero_add,
        ModuleCat.MonoidalCategory.rightUnitor_hom_apply]
      change ShiftedR.mk (shiftSeq r0 * 1) ⊗ₜ[BoolSeqRing] ((1 : BoolSeqRing) ⊗ₜ[BoolSeqRing] hopfHU) = _
      rw [mul_one]
    rw [hlhs, hrhs]
    let d : BoolSeqRing := r0 - shiftSeq r0
    have hd_ev : evHom d = 0 := by rw [map_sub, evHom_shiftSeq, sub_self]
    let fseq : BoolSeqRing :=
      ⟨fun n => match n with | 0 => 0 | k + 1 => d.1 k, by
        obtain ⟨N, hN⟩ := d.2
        refine ⟨N + 1, fun n hn => ?_⟩
        cases n with
        | zero => omega
        | succ k => exact hN k (by omega)⟩
    have hf_ev : evHom fseq = 0 := by
      obtain ⟨N, hN⟩ := d.2
      have hdN : d.1 N = 0 := (evVal_eq_of_eventually d N (d.1 N) hN).symm.trans hd_ev
      exact evVal_eq_of_eventually fseq (N + 1) 0 (fun n hn => by
        cases n with
        | zero => omega
        | succ k => exact (hN k (by omega)).trans hdN)
    have hf_shift : shiftSeq fseq = d := by
      apply Subtype.ext; funext n; rfl
    have hdiff_zero : ((⟨d⟩ : ShiftedR) ⊗ₜ[BoolSeqRing] ((1 : BoolSeqRing) ⊗ₜ[BoolSeqRing] hopfHU)) = 0 := by
      have hm : (⟨d⟩ : ShiftedR) = fseq • (⟨1⟩ : ShiftedR) := by
        apply ShiftedR.ext; change d = shiftSeq fseq * 1; rw [hf_shift, mul_one]
      have hfu : fseq • hopfHU = 0 :=
        HopfH.ext (mul_zero fseq) (by change evHom fseq * 1 = 0; rw [hf_ev, zero_mul])
      rw [hm]
      rw [smul_tmul_bool, ← tmul_smul_bool, ← tmul_smul_bool,
        hfu, TensorProduct.tmul_zero, TensorProduct.tmul_zero]
    have hsub : ((⟨r0⟩ : ShiftedR) ⊗ₜ[BoolSeqRing] ((1 : BoolSeqRing) ⊗ₜ[BoolSeqRing] hopfHU)) -
        ((⟨shiftSeq r0⟩ : ShiftedR) ⊗ₜ[BoolSeqRing] ((1 : BoolSeqRing) ⊗ₜ[BoolSeqRing] hopfHU)) = 0 := by
      rw [← TensorProduct.sub_tmul]; exact hdiff_zero
    exact sub_eq_zero.mp hsub
  obtain ⟨u, hu, _⟩ := C.lift_exists_unique g hg_eq
  change u ≫ z = g at hu
  rw [hz_zero, Limits.comp_zero] at hu
  have hx0_zero : x0 = 0 := by
    have h1 := congrArg (fun k => k (1 : BoolSeqRing)) hu.symm
    change (1 : BoolSeqRing) • x0 = 0 at h1
    rwa [one_smul] at h1
  have hpr : counterPr2 x0 = ⟨1⟩ := by
    change ZMod2Mod.mk (evHom 1 * evHom 1 * (1 : ZMod 2)) = ⟨1⟩
    simp
  rw [hx0_zero, map_zero] at hpr
  exact absurd (congrArg ZMod2Mod.val hpr) (by decide)

-- Fixed-tensor right-monoidal data and fixed-functor (co)monad structures
structure RightMonoidalData {M : Type 1} [Category.{0} M]
    (tensor : M × M ⥤ M) (R : M) where
  γ : ∀ L M' N : M, tensor.obj (L, tensor.obj (M', N)) ⟶ tensor.obj (tensor.obj (L, M'), N)
  γ_nat : ∀ {L L' M₁ M₂ N N' : M} (f : L ⟶ L') (g : M₁ ⟶ M₂) (h : N ⟶ N'),
    tensor.map (f, tensor.map (g, h)) ≫ γ L' M₂ N' =
      γ L M₁ N ≫ tensor.map (tensor.map (f, g), h)
  η : ∀ A : M, A ⟶ tensor.obj (R, A)
  η_nat : ∀ {A B : M} (f : A ⟶ B), f ≫ η B = η A ≫ tensor.map (𝟙 R, f)
  ε : ∀ A : M, tensor.obj (A, R) ⟶ A
  ε_nat : ∀ {A B : M} (f : A ⟶ B), tensor.map (f, 𝟙 R) ≫ ε B = ε A ≫ f
  smc1 : ∀ K L M' N : M,
    tensor.map (𝟙 K, γ L M' N) ≫ γ K (tensor.obj (L, M')) N ≫ tensor.map (γ K L M', 𝟙 N) =
      γ K L (tensor.obj (M', N)) ≫ γ (tensor.obj (K, L)) M' N
  smc2 : ∀ M' N : M, η (tensor.obj (M', N)) ≫ γ R M' N = tensor.map (η M', 𝟙 N)
  smc3 : ∀ M' N : M, γ M' N R ≫ ε (tensor.obj (M', N)) = tensor.map (𝟙 M', ε N)
  smc4 : ∀ M' N : M, tensor.map (𝟙 M', η N) ≫ γ M' R N ≫ tensor.map (ε M', 𝟙 N) = 𝟙 (tensor.obj (M', N))
  smc5 : η R ≫ ε R = 𝟙 R

def RightMonoidalData.toStruct {M : Type 1} [Category.{0} M] {tensor : M × M ⥤ M} {R : M}
    (D : RightMonoidalData tensor R) : RightMonoidalStruct M R where
  tensor := tensor
  γ := D.γ
  γ_nat' := D.γ_nat
  η := D.η
  η_nat' := D.η_nat
  ε := D.ε
  ε_nat' := D.ε_nat
  smc1' := D.smc1
  smc2' := D.smc2
  smc3' := D.smc3
  smc4' := D.smc4
  smc5 := D.smc5

def IsRightMonoidalFunctorOn {M N : Type 1} [Category.{0} M] [Category.{0} N]
    {RM : M} {RN : N} (SM : RightMonoidalStruct M RM) (SN : RightMonoidalStruct N RN)
    (F : M ⥤ N) (F2 : ∀ X Y : M, SN.tObj (F.obj X) (F.obj Y) ⟶ F.obj (SM.tObj X Y))
    (F0 : RN ⟶ F.obj RM) : Prop :=
  (∀ {X X' Y Y' : M} (f : X ⟶ X') (g : Y ⟶ Y'),
    SN.tMap (F.map f) (F.map g) ≫ F2 X' Y' = F2 X Y ≫ F.map (SM.tMap f g)) ∧
  (∀ X Y Z : M,
    SN.γ (F.obj X) (F.obj Y) (F.obj Z) ≫ SN.tMap (F2 X Y) (𝟙 (F.obj Z)) ≫ F2 (SM.tObj X Y) Z =
      SN.tMap (𝟙 (F.obj X)) (F2 Y Z) ≫ F2 X (SM.tObj Y Z) ≫ F.map (SM.γ X Y Z)) ∧
  (∀ X : M, SN.η (F.obj X) ≫ SN.tMap F0 (𝟙 (F.obj X)) ≫ F2 RM X = F.map (SM.η X)) ∧
  (∀ X : M, SN.tMap (𝟙 (F.obj X)) F0 ≫ F2 X RM ≫ F.map (SM.ε X) = SN.ε (F.obj X))

def IsRightOpmonoidalFunctorOn {M N : Type 1} [Category.{0} M] [Category.{0} N]
    {RM : M} {RN : N} (SM : RightMonoidalStruct M RM) (SN : RightMonoidalStruct N RN)
    (F : M ⥤ N) (F2 : ∀ X Y : M, F.obj (SM.tObj X Y) ⟶ SN.tObj (F.obj X) (F.obj Y))
    (F0 : F.obj RM ⟶ RN) : Prop :=
  (∀ {X X' Y Y' : M} (f : X ⟶ X') (g : Y ⟶ Y'),
    F.map (SM.tMap f g) ≫ F2 X' Y' = F2 X Y ≫ SN.tMap (F.map f) (F.map g)) ∧
  (∀ X Y Z : M,
    F.map (SM.γ X Y Z) ≫ F2 (SM.tObj X Y) Z ≫ SN.tMap (F2 X Y) (𝟙 (F.obj Z)) =
      F2 X (SM.tObj Y Z) ≫ SN.tMap (𝟙 (F.obj X)) (F2 Y Z) ≫ SN.γ (F.obj X) (F.obj Y) (F.obj Z)) ∧
  (∀ X : M, F.map (SM.η X) ≫ F2 RM X ≫ SN.tMap F0 (𝟙 (F.obj X)) = SN.η (F.obj X)) ∧
  (∀ X : M, F2 X RM ≫ SN.tMap (𝟙 (F.obj X)) F0 ≫ SN.ε (F.obj X) = F.map (SM.ε X))

def opRevEObj {M : Type 1} [Category.{0} M] {R : M} (S : RightMonoidalStruct M R)
    (X : EObj S) : EObj S.opRev where
  obj := op X.obj
  act :=
    { toFun := fun e => End.of (X.act (End.of e.asHom.unop)).asHom.op
      map_one' := by
        apply End.homEquiv.injective; apply Quiver.Hom.unop_inj
        change (X.act 1).asHom = 𝟙 X.obj; rw [map_one]; rfl
      map_mul' := fun e1 e2 => by
        apply End.homEquiv.injective; apply Quiver.Hom.unop_inj
        change (X.act (End.of (e1.asHom.unop ≫ e2.asHom.unop))).asHom =
          (X.act (End.of e1.asHom.unop)).asHom ≫ (X.act (End.of e2.asHom.unop)).asHom
        have hm : End.of (e1.asHom.unop ≫ e2.asHom.unop) =
            End.of e2.asHom.unop * End.of e1.asHom.unop := rfl
        rw [hm, map_mul]; rfl }

noncomputable def centerOfOpRevQuotientUnit {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) [HasLimits M]
    (L : EObj S) (Q : QuotientChoice S.opRev (unitEObj S.opRev) (opRevEObj S L)) :
    CenterChoice S L (unitEObj S) := by
  have hrho_op : ∀ r : End R,
      (rho1 S.opRev (op R) (op L.obj) (End.of r.asHom.op)).unop = rho1 S L.obj R r := by
    intro r
    dsimp [rho1, RightMonoidalStruct.opRev, RightMonoidalStruct.tMap, RightMonoidalStruct.tObj]
    simp only [Category.assoc]
    change S.tMap (𝟙 L.obj) (S.η R) ≫ S.γ L.obj R R ≫
        S.tMap (S.tMap (𝟙 L.obj) r.asHom) (𝟙 R) ≫ S.tMap (S.ε L.obj) (𝟙 R) =
      S.tMap (𝟙 L.obj) (S.η R) ≫ S.tMap (𝟙 L.obj) (S.tMap r.asHom (𝟙 R)) ≫
        S.γ L.obj R R ≫ S.tMap (S.ε L.obj) (𝟙 R)
    rw [← Category.assoc (S.γ L.obj R R), ← S.γ_nat (𝟙 L.obj) r.asHom (𝟙 R), Category.assoc]
  let qU : unop Q.obj.obj ⟶ S.tObj L.obj R := Q.q.unop
  have hcond_pt : ∀ r : End R,
      qU ≫ S.tMap (L.act r).asHom (𝟙 R) = qU ≫ rho1 S L.obj R r := by
    intro r
    have hq := congrArg Quiver.Hom.unop (Q.eq_action (End.of r.asHom.op))
    dsimp [RightMonoidalStruct.opRev, RightMonoidalStruct.tMap, RightMonoidalStruct.tObj, opRevEObj] at hq
    change qU ≫ (rho1 S.opRev (op R) (op L.obj) (End.of r.asHom.op)).unop =
      qU ≫ S.tMap (L.act r).asHom (𝟙 R) at hq
    rw [hrho_op r] at hq
    exact hq.symm
  have hcond : qU ≫ lam1Pi S L (unitEObj S) = qU ≫ rho1Pi S L (unitEObj S) := by
    apply Limits.limit.hom_ext
    intro r
    dsimp only [lam1Pi, rho1Pi, unitEObj]
    rw [Category.assoc, Category.assoc, limit.lift_π, limit.lift_π]
    exact hcond_pt r.as
  have hs_op : ∀ s : Fork (lam1Pi S L (unitEObj S)) (rho1Pi S L (unitEObj S)),
      rho1Sigma S.opRev (unitEObj S.opRev) (opRevEObj S L) ≫ s.ι.op =
      lam2Sigma S.opRev (unitEObj S.opRev) (opRevEObj S L) ≫ s.ι.op := by
    intro s
    apply Limits.colimit.hom_ext
    intro e
    let sOp : S.opRev.tObj (op R) (op L.obj) ⟶ op s.pt := s.ι.op
    change colimit.ι (Discrete.functor fun _ : End (op R) => S.opRev.tObj (op R) (op L.obj)) e ≫
        (rho1Sigma S.opRev (unitEObj S.opRev) (opRevEObj S L) ≫ sOp) =
      colimit.ι (Discrete.functor fun _ : End (op R) => S.opRev.tObj (op R) (op L.obj)) e ≫
        (lam2Sigma S.opRev (unitEObj S.opRev) (opRevEObj S L) ≫ sOp)
    dsimp only [rho1Sigma, lam2Sigma, unitEObj, opRevEObj]
    rw [← Category.assoc, ← Category.assoc, colimit.ι_desc, colimit.ι_desc]
    apply Quiver.Hom.unop_inj
    have h1 := congrArg (fun k => k ≫ Pi.π (fun _ : End R => S.tObj L.obj R) (End.of e.as.asHom.unop))
      s.condition
    dsimp only [lam1Pi, rho1Pi, unitEObj] at h1
    rw [Category.assoc, Category.assoc, limit.lift_π, limit.lift_π] at h1
    have h2 := hrho_op (End.of e.as.asHom.unop)
    have heq : End.of (End.of e.as.asHom.unop).asHom.op = e.as := by
      apply End.homEquiv.injective; rfl
    rw [heq] at h2
    change s.ι ≫ (rho1 S.opRev (op R) (op L.obj) e.as).unop =
      s.ι ≫ S.tMap (L.act (End.of e.as.asHom.unop)).asHom (𝟙 R)
    rw [h2]
    exact h1.symm
  refine
    { obj :=
        { obj := unop Q.obj.obj
          act :=
            { toFun := fun r => End.of (Q.obj.act (End.of r.asHom.op)).asHom.unop
              map_one' := by
                apply End.homEquiv.injective
                change (Q.obj.act 1).asHom.unop = 𝟙 _; rw [map_one]; rfl
              map_mul' := fun r1 r2 => by
                apply End.homEquiv.injective
                change (Q.obj.act (End.of (r2.asHom ≫ r1.asHom).op)).asHom.unop =
                  (Q.obj.act (End.of r2.asHom.op)).asHom.unop ≫ (Q.obj.act (End.of r1.asHom.op)).asHom.unop
                have hm : End.of (r2.asHom ≫ r1.asHom).op =
                    End.of r2.asHom.op * End.of r1.asHom.op := by
                  apply End.homEquiv.injective; rfl
                rw [hm, map_mul]; rfl } }
      z := qU
      cond := hcond
      isLimit := Fork.IsLimit.mk _
        (fun s => (Cofork.IsColimit.desc Q.isColimit s.ι.op (hs_op s)).unop)
        (fun s => by
          apply Quiver.Hom.op_inj
          dsimp
          exact Cofork.IsColimit.π_desc Q.isColimit)
        (fun s m hm => by
          apply Quiver.Hom.op_inj
          apply Q.hom_ext
          have h1 : Q.q ≫ m.op = s.ι.op := congrArg Quiver.Hom.op hm
          have hπ : Q.q ≫ Cofork.IsColimit.desc Q.isColimit s.ι.op (hs_op s) = s.ι.op :=
            Cofork.IsColimit.π_desc Q.isColimit
          exact h1.trans hπ.symm)
      act_spec := fun r => by
        have h1 := congrArg Quiver.Hom.unop (Q.act_spec (End.of r.asHom.op))
        dsimp [RightMonoidalStruct.opRev, RightMonoidalStruct.tMap, RightMonoidalStruct.tObj,
          unitEObj, opRevEObj] at h1
        exact h1 }

lemma preservesFiniteColimits_op_of_preservesFiniteLimits {C D : Type 1}
    [Category.{0} C] [Category.{0} D] (F : C ⥤ D) [PreservesFiniteLimits F] :
    PreservesFiniteColimits F.op := by
  refine ⟨fun J _ _ => ?_⟩
  haveI : PreservesLimitsOfShape Jᵒᵖ F := PreservesFiniteLimits.preservesFiniteLimits Jᵒᵖ
  exact preservesColimitsOfShape_op J F

noncomputable def QuotientChoice.canonical {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) [HasColimits M] (L M' : EObj S) : QuotientChoice S L M' := by
  let Qobj : M := coequalizer (rho1Sigma S L M') (lam2Sigma S L M')
  let q : S.tObj L.obj M'.obj ⟶ Qobj := coequalizer.π (rho1Sigma S L M') (lam2Sigma S L M')
  have hq : rho1Sigma S L M' ≫ q = lam2Sigma S L M' ≫ q := coequalizer.condition _ _
  have hcol : IsColimit (Cofork.ofπ q hq) := coequalizerIsCoequalizer _ _
  have hdesc : ∀ {X : M} (f : S.tObj L.obj M'.obj ⟶ X)
      (hf : rho1Sigma S L M' ≫ f = lam2Sigma S L M' ≫ f),
      q ≫ Cofork.IsColimit.desc hcol f hf = f :=
    fun f hf => Cofork.IsColimit.π_desc hcol
  have hact_cond : ∀ r : End R,
      rho1Sigma S L M' ≫ (S.tMap (L.act r).asHom (𝟙 M'.obj) ≫ q) =
      lam2Sigma S L M' ≫ (S.tMap (L.act r).asHom (𝟙 M'.obj) ≫ q) := by
    intro r
    apply Limits.colimit.hom_ext
    intro s
    have hs : rho1 S L.obj M'.obj s.as ≫ q = S.tMap (𝟙 L.obj) (M'.act s.as).asHom ≫ q := by
      have h := congrArg (fun k => Sigma.ι (fun _ : End R => S.tObj L.obj M'.obj) s.as ≫ k) hq
      simpa [rho1Sigma, lam2Sigma, Category.assoc] using h
    simp only [rho1Sigma, lam2Sigma, colimit.ι_desc_assoc, Cofan.mk_ι_app]
    rw [← Category.assoc, rho1_nat S (L.act r).asHom (𝟙 M'.obj) s.as, Category.assoc, hs,
      ← Category.assoc, ← Category.assoc, S.tMap_comp, S.tMap_comp, Category.comp_id, Category.id_comp,
      Category.id_comp, Category.comp_id]
  let actHom : End R →* End Qobj :=
    { toFun := fun r => End.of (Cofork.IsColimit.desc hcol (S.tMap (L.act r).asHom (𝟙 M'.obj) ≫ q) (hact_cond r))
      map_one' := by
        apply End.homEquiv.injective
        apply Cofork.IsColimit.hom_ext hcol
        change q ≫ Cofork.IsColimit.desc hcol _ _ = q ≫ 𝟙 Qobj
        rw [hdesc, Category.comp_id]
        have h1 : (L.act 1).asHom = 𝟙 L.obj := by rw [map_one]; rfl
        rw [h1, S.tMap_id, Category.id_comp]
      map_mul' := fun r1 r2 => by
        apply End.homEquiv.injective
        apply Cofork.IsColimit.hom_ext hcol
        change q ≫ Cofork.IsColimit.desc hcol _ _ =
          q ≫ (Cofork.IsColimit.desc hcol _ _ ≫ Cofork.IsColimit.desc hcol _ _)
        rw [hdesc, ← Category.assoc, hdesc, Category.assoc, hdesc,
          ← Category.assoc, S.tMap_comp, Category.id_comp]
        have hm : (L.act (r1 * r2)).asHom = (L.act r2).asHom ≫ (L.act r1).asHom := by
          rw [map_mul]; rfl
        rw [hm] }
  exact ⟨⟨Qobj, actHom⟩, q, hq, hcol, fun r => hdesc _ _⟩

lemma tqMap_cond {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) [HasColimits M]
    (C : ∀ X : EObj S, QuotientChoice S (unitEObj S) X) {X Y : EObj S} (f : X ⟶ Y) :
    ∀ r : End R,
      rho1 S (unitEObj S).obj X.obj r ≫ (S.tMap (𝟙 (unitEObj S).obj) f.hom ≫ (C Y).q) =
      S.tMap (𝟙 (unitEObj S).obj) (X.act r).asHom ≫ (S.tMap (𝟙 (unitEObj S).obj) f.hom ≫ (C Y).q) := by
  intro r
  let qY : S.tObj R Y.obj ⟶ (C Y).obj.obj := (C Y).q
  have h1 : rho1 S R X.obj r ≫ S.tMap (𝟙 R) f.hom = S.tMap (𝟙 R) f.hom ≫ rho1 S R Y.obj r :=
    rho1_nat S (𝟙 R) f.hom r
  have h2 : rho1 S R Y.obj r ≫ qY = S.tMap (𝟙 R) (Y.act r).asHom ≫ qY := (C Y).eq_action r
  change rho1 S R X.obj r ≫ (S.tMap (𝟙 R) f.hom ≫ qY) =
    S.tMap (𝟙 R) (X.act r).asHom ≫ (S.tMap (𝟙 R) f.hom ≫ qY)
  rw [← Category.assoc, h1, Category.assoc, h2, ← Category.assoc, S.tMap_comp, Category.id_comp,
    ← f.comm r, S.tMap_comp_right, Category.assoc]

noncomputable def tqMap {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) [HasColimits M]
    (C : ∀ X : EObj S, QuotientChoice S (unitEObj S) X) {X Y : EObj S} (f : X ⟶ Y) :
    (C X).obj ⟶ (C Y).obj :=
  ⟨((C X).desc_exists_unique (S.tMap (𝟙 (unitEObj S).obj) f.hom ≫ (C Y).q) (tqMap_cond S C f)).choose,
    fun r => by
      let qX : S.tObj R X.obj ⟶ (C X).obj.obj := (C X).q
      let qY : S.tObj R Y.obj ⟶ (C Y).obj.obj := (C Y).q
      let u := ((C X).desc_exists_unique (S.tMap (𝟙 (unitEObj S).obj) f.hom ≫ (C Y).q) (tqMap_cond S C f)).choose
      have hu : qX ≫ u = S.tMap (𝟙 R) f.hom ≫ qY :=
        ((C X).desc_exists_unique _ (tqMap_cond S C f)).choose_spec.1
      have hactX : qX ≫ ((C X).obj.act r).asHom = S.tMap r.asHom (𝟙 X.obj) ≫ qX :=
        (C X).act_spec r
      have hactY : qY ≫ ((C Y).obj.act r).asHom = S.tMap r.asHom (𝟙 Y.obj) ≫ qY :=
        (C Y).act_spec r
      apply (C X).hom_ext
      change qX ≫ (((C X).obj.act r).asHom ≫ u) = qX ≫ (u ≫ ((C Y).obj.act r).asHom)
      rw [← Category.assoc, hactX, Category.assoc, hu, ← Category.assoc,
        S.tMap_comp, Category.comp_id, Category.id_comp,
        show S.tMap r.asHom f.hom = S.tMap (𝟙 R) f.hom ≫ S.tMap r.asHom (𝟙 Y.obj) by
          rw [S.tMap_comp, Category.id_comp, Category.comp_id],
        Category.assoc, ← hactY, ← Category.assoc, ← hu, Category.assoc]⟩

lemma tqMap_q {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) [HasColimits M]
    (C : ∀ X : EObj S, QuotientChoice S (unitEObj S) X) {X Y : EObj S} (f : X ⟶ Y) :
    (C X).q ≫ (tqMap S C f).hom = S.tMap (𝟙 (unitEObj S).obj) f.hom ≫ (C Y).q :=
  ((C X).desc_exists_unique _ (tqMap_cond S C f)).choose_spec.1

noncomputable def tqFunctor {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) [HasColimits M]
    (C : ∀ X : EObj S, QuotientChoice S (unitEObj S) X) : EObj S ⥤ EObj S where
  obj X := (C X).obj
  map f := tqMap S C f
  map_id X := by
    apply EObjHom.ext; apply (C X).hom_ext
    rw [tqMap_q]
    change S.tMap (𝟙 (unitEObj S).obj) (𝟙 X.obj) ≫ (C X).q = (C X).q ≫ 𝟙 (C X).obj.obj
    rw [S.tMap_id, Category.id_comp, Category.comp_id]
  map_comp f g := by
    apply EObjHom.ext; apply (C _).hom_ext
    change (C _).q ≫ (tqMap S C (f ≫ g)).hom = (C _).q ≫ (tqMap S C f).hom ≫ (tqMap S C g).hom
    rw [tqMap_q, ← Category.assoc, tqMap_q, Category.assoc, tqMap_q, ← Category.assoc, S.tMap_comp, Category.id_comp]
    rfl

lemma qzMap_cond {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) [HasLimits M]
    (C : ∀ X : EObj S, CenterChoice S X (unitEObj S)) {X Y : EObj S} (f : X ⟶ Y) :
    ∀ r : End R,
      ((C X).z ≫ S.tMap f.hom (𝟙 (unitEObj S).obj)) ≫ S.tMap (Y.act r).asHom (𝟙 (unitEObj S).obj) =
      ((C X).z ≫ S.tMap f.hom (𝟙 (unitEObj S).obj)) ≫ rho1 S Y.obj (unitEObj S).obj r := by
  intro r
  let zX : (C X).obj.obj ⟶ S.tObj X.obj R := (C X).z
  have h1 : zX ≫ S.tMap (X.act r).asHom (𝟙 R) = zX ≫ rho1 S X.obj R r := (C X).eq_action r
  have h2 : rho1 S X.obj R r ≫ S.tMap f.hom (𝟙 R) = S.tMap f.hom (𝟙 R) ≫ rho1 S Y.obj R r :=
    rho1_nat S f.hom (𝟙 R) r
  change (zX ≫ S.tMap f.hom (𝟙 R)) ≫ S.tMap (Y.act r).asHom (𝟙 R) =
    (zX ≫ S.tMap f.hom (𝟙 R)) ≫ rho1 S Y.obj R r
  rw [Category.assoc, S.tMap_comp, Category.id_comp, ← f.comm r,
    S.tMap_comp_left, ← Category.assoc, h1, Category.assoc, h2, ← Category.assoc]

noncomputable def qzMap {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) [HasLimits M]
    (C : ∀ X : EObj S, CenterChoice S X (unitEObj S)) {X Y : EObj S} (f : X ⟶ Y) :
    (C X).obj ⟶ (C Y).obj :=
  ⟨((C Y).lift_exists_unique ((C X).z ≫ S.tMap f.hom (𝟙 (unitEObj S).obj)) (qzMap_cond S C f)).choose,
    fun r => by
      let zX : (C X).obj.obj ⟶ S.tObj X.obj R := (C X).z
      let zY : (C Y).obj.obj ⟶ S.tObj Y.obj R := (C Y).z
      let u := ((C Y).lift_exists_unique ((C X).z ≫ S.tMap f.hom (𝟙 (unitEObj S).obj)) (qzMap_cond S C f)).choose
      have hu : u ≫ zY = zX ≫ S.tMap f.hom (𝟙 R) :=
        ((C Y).lift_exists_unique _ (qzMap_cond S C f)).choose_spec.1
      have hactX : ((C X).obj.act r).asHom ≫ zX = zX ≫ S.tMap (𝟙 X.obj) r.asHom :=
        (C X).act_spec r
      have hactY : ((C Y).obj.act r).asHom ≫ zY = zY ≫ S.tMap (𝟙 Y.obj) r.asHom :=
        (C Y).act_spec r
      apply (C Y).hom_ext
      change (((C X).obj.act r).asHom ≫ u) ≫ zY = (u ≫ ((C Y).obj.act r).asHom) ≫ zY
      rw [Category.assoc, hu, ← Category.assoc, hactX, Category.assoc,
        S.tMap_comp, Category.id_comp, Category.comp_id,
        show S.tMap f.hom r.asHom = S.tMap f.hom (𝟙 R) ≫ S.tMap (𝟙 Y.obj) r.asHom by
          rw [S.tMap_comp, Category.comp_id, Category.id_comp],
        ← Category.assoc, ← hu, Category.assoc, ← hactY, ← Category.assoc]⟩

lemma qzMap_z {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) [HasLimits M]
    (C : ∀ X : EObj S, CenterChoice S X (unitEObj S)) {X Y : EObj S} (f : X ⟶ Y) :
    (qzMap S C f).hom ≫ (C Y).z = (C X).z ≫ S.tMap f.hom (𝟙 (unitEObj S).obj) :=
  ((C Y).lift_exists_unique _ (qzMap_cond S C f)).choose_spec.1

noncomputable def qzFunctor {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) [HasLimits M]
    (C : ∀ X : EObj S, CenterChoice S X (unitEObj S)) : EObj S ⥤ EObj S where
  obj X := (C X).obj
  map f := qzMap S C f
  map_id X := by
    apply EObjHom.ext; apply (C X).hom_ext
    rw [qzMap_z]
    change (C X).z ≫ S.tMap (𝟙 X.obj) (𝟙 (unitEObj S).obj) = 𝟙 (C X).obj.obj ≫ (C X).z
    rw [S.tMap_id, Category.comp_id, Category.id_comp]
  map_comp f g := by
    apply EObjHom.ext; apply (C _).hom_ext
    change (qzMap S C (f ≫ g)).hom ≫ (C _).z = ((qzMap S C f).hom ≫ (qzMap S C g).hom) ≫ (C _).z
    rw [qzMap_z, Category.assoc, qzMap_z, ← Category.assoc, qzMap_z, Category.assoc, S.tMap_comp, Category.id_comp]
    rfl

lemma counterRM_opRev_preservesFiniteColimits (L : (ModuleCat.{0} BoolSeqRing)ᵒᵖ) :
    PreservesFiniteColimits (counterRM.opRev.leftTensor L) := by
  have hlim : PreservesFiniteLimits (counterRM.rightTensor (unop L)) :=
    counterRM_preservesFiniteLimits (unop L)
  have hop : PreservesFiniteColimits (counterRM.rightTensor (unop L)).op :=
    preservesFiniteColimits_op_of_preservesFiniteLimits _
  have hiso : (counterRM.rightTensor (unop L)).op ≅ counterRM.opRev.leftTensor L :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
      dsimp [RightMonoidalStruct.opRev, RightMonoidalStruct.leftTensor,
        RightMonoidalStruct.rightTensor, RightMonoidalStruct.tMap, RightMonoidalStruct.tObj]
      simp)
  exact preservesFiniteColimits_of_natIso hiso

lemma counterRM_opRev_no_monad
    (C : ∀ X : EObj counterRM.opRev, QuotientChoice counterRM.opRev (unitEObj counterRM.opRev) X)
    (Mq : MonadOn (tqFunctor counterRM.opRev C))
    (hmor : IsMonadMorphismOn Mq.toMonad (canonicalMonad counterRM.opRev) (forgetEObj counterRM.opRev) (fun X => (C X).q)) :
    False := by
  let M_op : EObj counterRM.opRev := opRevEObj counterRM shiftedEObj
  let C_center : CenterChoice counterRM shiftedEObj (unitEObj counterRM) :=
    centerOfOpRevQuotientUnit counterRM shiftedEObj (C M_op)
  have hmul := hmor.2.1 M_op
  have hunop := congrArg Quiver.Hom.unop hmul
  have hf : C_center.z ≫ canonicalDelta counterRM shiftedMod =
      ((Mq.μ.app M_op).hom.unop ≫ (C (Mq.toMonad.obj M_op)).q.unop) ≫
      counterRM.tMap C_center.z (𝟙 (ModuleCat.of BoolSeqRing BoolSeqRing)) := by
    have h1 : (C M_op).q.unop ≫ (canonicalMu counterRM.opRev (op shiftedMod)).unop =
        ((Mq.μ.app M_op).hom.unop ≫ (C (Mq.toMonad.obj M_op)).q.unop) ≫
        ((canonicalMonad counterRM.opRev).map (C M_op).q).unop := by
      have h2 : ((canonicalMonad counterRM.opRev).map (C M_op).q ≫
          (C (Mq.toMonad.obj M_op)).q ≫ (Mq.μ.app M_op).hom).unop =
          (canonicalMu counterRM.opRev (op shiftedMod) ≫ (C M_op).q).unop := hunop
      erw [unop_comp, unop_comp, unop_comp, ← Category.assoc] at h2
      exact h2.symm
    have hmu : (canonicalMu counterRM.opRev (op shiftedMod)).unop =
        canonicalDelta counterRM shiftedMod := rfl
    have hmap : ((canonicalMonad counterRM.opRev).map (C M_op).q).unop =
        counterRM.tMap C_center.z (𝟙 (ModuleCat.of BoolSeqRing BoolSeqRing)) := rfl
    rw [hmu, hmap] at h1
    exact h1
  exact counterRM_no_factor C_center
    ((Mq.μ.app M_op).hom.unop ≫ (C (Mq.toMonad.obj M_op)).q.unop) hf

-- Claim 5: Proposition 4.3 (FALSE as printed!)
def claim_5 : Prop :=
  ∀ (M : Type 1) [Category.{0} M] (R : M) (S : RightMonoidalStruct M R)
    [HasColimits M] (_ : ∀ L : M, PreservesFiniteColimits (S.leftTensor L))
    (C : ∀ L M' : EObj S, QuotientChoice S L M'),
    ∃! D : RightMonoidalData (quotientFunctor S C) (unitEObj S),
      IsRightMonoidalFunctorOn D.toStruct S (forgetEObj S) (fun L M' => (C L M').q) (𝟙 R)

theorem refute_claim_5 : ¬ claim_5 := by
  intro hclaim
  let C : ∀ L N : EObj counterRM.opRev, QuotientChoice counterRM.opRev L N :=
    fun L N => QuotientChoice.canonical counterRM.opRev L N
  obtain ⟨D, hG, _⟩ :=
    hclaim (ModuleCat.{0} BoolSeqRing)ᵒᵖ (op (ModuleCat.of BoolSeqRing BoolSeqRing))
      counterRM.opRev counterRM_opRev_preservesFiniteColimits C
  let G : RightMonoidalFunctor D.toStruct counterRM.opRev :=
    ⟨forgetEObj counterRM.opRev, fun L N => (C L N).q, hG.1, 𝟙 _, hG.2.1, hG.2.2.1, hG.2.2.2⟩
  let Φ := monadMorOfRightMonoidal G
  have hφ : ∀ X, Φ.φ.app X = (C (unitEObj counterRM.opRev) X).q := fun X => by
    change counterRM.opRev.tMap (𝟙 (op (ModuleCat.of BoolSeqRing BoolSeqRing))) (𝟙 X.obj) ≫
      (C (unitEObj counterRM.opRev) X).q = _
    rw [counterRM.opRev.tMap_id]
    erw [Category.id_comp]
  let M_op : EObj counterRM.opRev := opRevEObj counterRM shiftedEObj
  let C_center : CenterChoice counterRM shiftedEObj (unitEObj counterRM) :=
    centerOfOpRevQuotientUnit counterRM shiftedEObj (C (unitEObj counterRM.opRev) M_op)
  have hmul := Φ.mul_comp M_op
  rw [hφ M_op, hφ ((canonicalMonad D.toStruct).obj M_op)] at hmul
  have hunop := congrArg Quiver.Hom.unop hmul
  let mD := ((canonicalMonad D.toStruct).μ.app M_op).hom
  let q1 := (C (unitEObj counterRM.opRev) M_op).q
  let q2 := (C (unitEObj counterRM.opRev) ((canonicalMonad D.toStruct).obj M_op)).q
  have h1 : q1.unop ≫ (canonicalMu counterRM.opRev (op shiftedMod)).unop =
      (mD.unop ≫ q2.unop) ≫ ((canonicalMonad counterRM.opRev).map q1).unop := by
    have h2 : ((canonicalMonad counterRM.opRev).map q1 ≫ (q2 ≫ mD)).unop =
        (canonicalMu counterRM.opRev (op shiftedMod) ≫ q1).unop := hunop
    have hL : ((canonicalMonad counterRM.opRev).map q1 ≫ (q2 ≫ mD)).unop =
        (mD.unop ≫ q2.unop) ≫ ((canonicalMonad counterRM.opRev).map q1).unop := by
      have hA : ((canonicalMonad counterRM.opRev).map q1 ≫ (q2 ≫ mD)).unop =
          (q2 ≫ mD).unop ≫ ((canonicalMonad counterRM.opRev).map q1).unop := unop_comp
      have hB : (q2 ≫ mD).unop = mD.unop ≫ q2.unop := unop_comp
      exact hA.trans (congrArg (fun k => k ≫ _) hB)
    have hR : (canonicalMu counterRM.opRev (op shiftedMod) ≫ q1).unop =
        q1.unop ≫ (canonicalMu counterRM.opRev (op shiftedMod)).unop := unop_comp
    exact hR.symm.trans (h2.symm.trans hL)
  have hmu : (canonicalMu counterRM.opRev (op shiftedMod)).unop =
      canonicalDelta counterRM shiftedMod := rfl
  have hmap : ((canonicalMonad counterRM.opRev).map q1).unop =
      counterRM.tMap C_center.z (𝟙 (ModuleCat.of BoolSeqRing BoolSeqRing)) := rfl
  rw [hmu, hmap] at h1
  exact counterRM_no_factor C_center (mD.unop ≫ q2.unop) h1

-- Claim 6: Proposition 4.4 (FALSE as printed!)
def claim_6 : Prop :=
  ∀ (M : Type 1) [Category.{0} M] (R : M) (S : RightMonoidalStruct M R)
    [HasLimits M] (_ : ∀ N : M, PreservesFiniteLimits (S.rightTensor N))
    (C : ∀ L M' : EObj S, CenterChoice S L M'),
    ∃! D : RightMonoidalData (centerFunctor S C) (unitEObj S),
      IsRightOpmonoidalFunctorOn D.toStruct S (forgetEObj S) (fun L M' => (C L M').z) (𝟙 R)

theorem refute_claim_6 : ¬ claim_6 := by
  intro hclaim
  let C : ∀ L M' : EObj counterRM, CenterChoice counterRM L M' :=
    fun L M' => CenterChoice.canonical counterRM L M'
  obtain ⟨D, hG, _⟩ :=
    hclaim (ModuleCat.{0} BoolSeqRing) (ModuleCat.of BoolSeqRing BoolSeqRing)
      counterRM counterRM_preservesFiniteLimits C
  let G : RightOpmonoidalFunctor D.toStruct counterRM :=
    ⟨forgetEObj counterRM, fun L N => (C L N).z, hG.1, 𝟙 _, hG.2.1, hG.2.2.1, hG.2.2.2⟩
  let Ψ := comonadMorOfRightOpmonoidal G
  have hψ : ∀ X, Ψ.ψ.app X = (C X (unitEObj counterRM)).z := fun X => by
    change (C X (unitEObj counterRM)).z ≫
      counterRM.tMap (𝟙 X.obj) (𝟙 (ModuleCat.of BoolSeqRing BoolSeqRing)) = _
    erw [counterRM.tMap_id, Category.comp_id]
  have hcomul := Ψ.comul_comp shiftedEObj
  rw [hψ shiftedEObj, hψ ((canonicalComonad D.toStruct).obj shiftedEObj)] at hcomul
  have hf : (C shiftedEObj (unitEObj counterRM)).z ≫ canonicalDelta counterRM shiftedMod =
      ((canonicalDelta D.toStruct shiftedEObj).hom ≫
        (C ((canonicalComonad D.toStruct).obj shiftedEObj) (unitEObj counterRM)).z) ≫
      counterRM.tMap (C shiftedEObj (unitEObj counterRM)).z
        (𝟙 (ModuleCat.of BoolSeqRing BoolSeqRing)) := by
    erw [Category.assoc]
    exact hcomul
  exact counterRM_no_factor (C shiftedEObj (unitEObj counterRM))
    ((canonicalDelta D.toStruct shiftedEObj).hom ≫
      (C ((canonicalComonad D.toStruct).obj shiftedEObj) (unitEObj counterRM)).z) hf

-- Claim 7: Corollary 4.5 (FALSE as printed — both (i) and (ii) fail!)
def claim_7 : Prop :=
  (∀ (M : Type 1) [Category.{0} M] (R : M) (S : RightMonoidalStruct M R)
    [HasColimits M] (_ : ∀ L : M, PreservesFiniteColimits (S.leftTensor L))
    (C : ∀ L M' : EObj S, QuotientChoice S L M'),
    ∃ D : RightMonoidalData (quotientFunctor S C) (unitEObj S),
      IsMonadMorphismOn (canonicalMonad D.toStruct) (canonicalMonad S)
        (forgetEObj S) (fun X => (C (unitEObj S) X).q)) ∧
  (∀ (M : Type 1) [Category.{0} M] (R : M) (S : RightMonoidalStruct M R)
    [HasLimits M] (_ : ∀ N : M, PreservesFiniteLimits (S.rightTensor N))
    (C : ∀ L M' : EObj S, CenterChoice S L M'),
    ∃ D : RightMonoidalData (centerFunctor S C) (unitEObj S),
      IsComonadMorphismOn (canonicalComonad D.toStruct) (canonicalComonad S)
        (forgetEObj S) (fun X => (C X (unitEObj S)).z))

theorem refute_claim_7 : ¬ claim_7 := by
  intro hclaim
  let C : ∀ L M' : EObj counterRM, CenterChoice counterRM L M' :=
    fun L M' => CenterChoice.canonical counterRM L M'
  obtain ⟨D, hmor⟩ :=
    hclaim.2 (ModuleCat.{0} BoolSeqRing) (ModuleCat.of BoolSeqRing BoolSeqRing)
      counterRM counterRM_preservesFiniteLimits C
  have hcomul := hmor.2.1 shiftedEObj
  have hf : (C shiftedEObj (unitEObj counterRM)).z ≫ canonicalDelta counterRM shiftedMod =
      ((canonicalDelta D.toStruct shiftedEObj).hom ≫
        (C ((canonicalComonad D.toStruct).obj shiftedEObj) (unitEObj counterRM)).z) ≫
      counterRM.tMap (C shiftedEObj (unitEObj counterRM)).z
        (𝟙 (ModuleCat.of BoolSeqRing BoolSeqRing)) := by
    erw [Category.assoc]
    exact hcomul
  exact counterRM_no_factor (C shiftedEObj (unitEObj counterRM))
    ((canonicalDelta D.toStruct shiftedEObj).hom ≫
      (C ((canonicalComonad D.toStruct).obj shiftedEObj) (unitEObj counterRM)).z) hf

-- ============================================================
-- Section 5: Comodules and modules (Lemma 5.1, Lemma 5.2, Thm 5.3, Thm 5.4)
-- ============================================================

def functorFz {M : Type 1} [Category.{0} M] {R : M} (S : RightMonoidalStruct M R) :
    Comonad.Coalgebra (canonicalComonad S) ⥤ EObj S where
  obj L :=
    { obj := L.A
      act :=
        { toFun := fun r => End.of (L.a ≫ S.tMap (𝟙 L.A) r.asHom ≫ S.ε L.A)
          map_one' := by
            apply End.homEquiv.injective
            let la : L.A ⟶ S.tObj L.A R := L.a
            change la ≫ S.tMap (𝟙 L.A) (𝟙 R) ≫ S.ε L.A = 𝟙 L.A
            rw [S.tMap_id, Category.id_comp]
            exact L.counit
          map_mul' := fun r1 r2 => by
            apply End.homEquiv.injective
            let la : L.A ⟶ S.tObj L.A R := L.a
            have hco : la ≫ S.tMap la (𝟙 R) = la ≫ canonicalDelta S L.A := L.coassoc.symm
            change la ≫ S.tMap (𝟙 L.A) (r2.asHom ≫ r1.asHom) ≫ S.ε L.A =
              (la ≫ S.tMap (𝟙 L.A) r2.asHom ≫ S.ε L.A) ≫
              (la ≫ S.tMap (𝟙 L.A) r1.asHom ≫ S.ε L.A)
            symm
            calc (la ≫ S.tMap (𝟙 L.A) r2.asHom ≫ S.ε L.A) ≫
                  (la ≫ S.tMap (𝟙 L.A) r1.asHom ≫ S.ε L.A)
                = la ≫ S.tMap (𝟙 L.A) r2.asHom ≫
                  (S.ε L.A ≫ la ≫ S.tMap (𝟙 L.A) r1.asHom) ≫ S.ε L.A := by
                  simp only [Category.assoc]
              _ = la ≫ S.tMap (𝟙 L.A) r2.asHom ≫
                  S.tMap (la ≫ S.tMap (𝟙 L.A) r1.asHom) (𝟙 R) ≫
                  S.ε (S.tObj L.A R) ≫ S.ε L.A := by
                  rw [← S.ε_nat (la ≫ S.tMap (𝟙 L.A) r1.asHom)]; simp only [Category.assoc]
              _ = (la ≫ S.tMap la (𝟙 R)) ≫ S.tMap (S.tMap (𝟙 L.A) r1.asHom) r2.asHom ≫
                  S.ε (S.tObj L.A R) ≫ S.ε L.A := by
                  simp only [Category.assoc]
                  congr 1
                  rw [← Category.assoc (S.tMap (𝟙 L.A) r2.asHom), S.tMap_comp,
                    Category.id_comp, Category.comp_id,
                    ← Category.assoc (S.tMap la (𝟙 R)), S.tMap_comp,
                    Category.id_comp]
              _ = (la ≫ S.tMap (𝟙 L.A) (S.η R) ≫ S.γ L.A R R) ≫
                  S.tMap (S.tMap (𝟙 L.A) r1.asHom) r2.asHom ≫
                  S.ε (S.tObj L.A R) ≫ S.ε L.A := by
                  rw [hco]; rfl
              _ = la ≫ S.tMap (𝟙 L.A) (S.η R) ≫
                  S.tMap (𝟙 L.A) (S.tMap r1.asHom r2.asHom) ≫
                  (S.γ L.A R R ≫ S.ε (S.tObj L.A R)) ≫ S.ε L.A := by
                  simp only [Category.assoc]
                  rw [← Category.assoc (S.γ L.A R R), ← S.γ_nat (𝟙 L.A) r1.asHom r2.asHom]
                  simp only [Category.assoc]
              _ = la ≫ S.tMap (𝟙 L.A) (S.η R ≫ S.tMap r1.asHom r2.asHom ≫ S.ε R) ≫ S.ε L.A := by
                  rw [S.smc3 L.A R]
                  rw [← Category.assoc (S.tMap (𝟙 L.A) (S.tMap r1.asHom r2.asHom)),
                    S.tMap_comp, Category.id_comp,
                    ← Category.assoc (S.tMap (𝟙 L.A) (S.η R)),
                    S.tMap_comp, Category.id_comp]
              _ = la ≫ S.tMap (𝟙 L.A) (r2.asHom ≫ r1.asHom) ≫ S.ε L.A := by
                  have hmid : S.η R ≫ S.tMap r1.asHom r2.asHom ≫ S.ε R = r2.asHom ≫ r1.asHom := by
                    have hs : S.tMap r1.asHom r2.asHom =
                        S.tMap (𝟙 R) r2.asHom ≫ S.tMap r1.asHom (𝟙 R) := by
                      rw [S.tMap_comp, Category.id_comp, Category.comp_id]
                    calc S.η R ≫ S.tMap r1.asHom r2.asHom ≫ S.ε R
                        = (S.η R ≫ S.tMap (𝟙 R) r2.asHom) ≫ S.tMap r1.asHom (𝟙 R) ≫ S.ε R := by
                          rw [hs]; simp only [Category.assoc]
                      _ = (r2.asHom ≫ S.η R) ≫ (S.ε R ≫ r1.asHom) := by
                          rw [← S.η_nat r2.asHom, S.ε_nat r1.asHom]
                      _ = r2.asHom ≫ (S.η R ≫ S.ε R) ≫ r1.asHom := by simp only [Category.assoc]
                      _ = r2.asHom ≫ r1.asHom := by rw [S.smc5, Category.id_comp]
                  rw [hmid] } }
  map {K L} t :=
    { hom := t.f
      comm := fun r => by
        let ka : K.A ⟶ S.tObj K.A R := K.a
        let la : L.A ⟶ S.tObj L.A R := L.a
        have ht : ka ≫ S.tMap t.f (𝟙 R) = t.f ≫ la := t.h
        change (ka ≫ S.tMap (𝟙 K.A) r.asHom ≫ S.ε K.A) ≫ t.f =
          t.f ≫ la ≫ S.tMap (𝟙 L.A) r.asHom ≫ S.ε L.A
        calc (ka ≫ S.tMap (𝟙 K.A) r.asHom ≫ S.ε K.A) ≫ t.f
            = ka ≫ S.tMap (𝟙 K.A) r.asHom ≫ S.tMap t.f (𝟙 R) ≫ S.ε L.A := by
              simp only [Category.assoc, S.ε_nat t.f]
          _ = (ka ≫ S.tMap t.f (𝟙 R)) ≫ S.tMap (𝟙 L.A) r.asHom ≫ S.ε L.A := by
              simp only [Category.assoc]; congr 1
              rw [← Category.assoc, S.tMap_comp, ← Category.assoc, S.tMap_comp,
                Category.id_comp, Category.comp_id, Category.comp_id, Category.id_comp]
          _ = t.f ≫ la ≫ S.tMap (𝟙 L.A) r.asHom ≫ S.ε L.A := by
              rw [ht, Category.assoc] }
  map_id _ := EObjHom.ext rfl
  map_comp _ _ := EObjHom.ext rfl

def functorFq {M : Type 1} [Category.{0} M] {R : M} (S : RightMonoidalStruct M R) :
    Monad.Algebra (canonicalMonad S) ⥤ EObj S where
  obj N :=
    { obj := N.A
      act :=
        { toFun := fun r => End.of (S.η N.A ≫ S.tMap r.asHom (𝟙 N.A) ≫ N.a)
          map_one' := by
            apply End.homEquiv.injective
            let na : S.tObj R N.A ⟶ N.A := N.a
            change S.η N.A ≫ S.tMap (𝟙 R) (𝟙 N.A) ≫ na = 𝟙 N.A
            rw [S.tMap_id, Category.id_comp]
            exact N.unit
          map_mul' := fun r1 r2 => by
            apply End.homEquiv.injective
            let na : S.tObj R N.A ⟶ N.A := N.a
            have ha : S.tMap (𝟙 R) na ≫ na = canonicalMu S N.A ≫ na := N.assoc.symm
            change S.η N.A ≫ S.tMap (r2.asHom ≫ r1.asHom) (𝟙 N.A) ≫ na =
              (S.η N.A ≫ S.tMap r2.asHom (𝟙 N.A) ≫ na) ≫
              (S.η N.A ≫ S.tMap r1.asHom (𝟙 N.A) ≫ na)
            symm
            calc (S.η N.A ≫ S.tMap r2.asHom (𝟙 N.A) ≫ na) ≫
                  (S.η N.A ≫ S.tMap r1.asHom (𝟙 N.A) ≫ na)
                = S.η N.A ≫ ((S.tMap r2.asHom (𝟙 N.A) ≫ na) ≫ S.η N.A) ≫
                  S.tMap r1.asHom (𝟙 N.A) ≫ na := by simp only [Category.assoc]
              _ = S.η N.A ≫ (S.η (S.tObj R N.A) ≫
                  S.tMap (𝟙 R) (S.tMap r2.asHom (𝟙 N.A) ≫ na)) ≫
                  S.tMap r1.asHom (𝟙 N.A) ≫ na := by
                  rw [S.η_nat (S.tMap r2.asHom (𝟙 N.A) ≫ na)]
              _ = S.η N.A ≫ S.η (S.tObj R N.A) ≫
                  S.tMap r1.asHom (S.tMap r2.asHom (𝟙 N.A)) ≫
                  (S.tMap (𝟙 R) na ≫ na) := by
                  simp only [Category.assoc]
                  congr 1; congr 1
                  rw [← Category.assoc, S.tMap_comp, Category.id_comp, Category.comp_id]
                  have hsplit : S.tMap r1.asHom (S.tMap r2.asHom (𝟙 N.A) ≫ na) =
                      S.tMap r1.asHom (S.tMap r2.asHom (𝟙 N.A)) ≫ S.tMap (𝟙 R) na := by
                    rw [S.tMap_comp, Category.comp_id]
                  rw [hsplit, Category.assoc]
              _ = S.η N.A ≫ S.η (S.tObj R N.A) ≫
                  S.tMap r1.asHom (S.tMap r2.asHom (𝟙 N.A)) ≫
                  (S.γ R R N.A ≫ S.tMap (S.ε R) (𝟙 N.A) ≫ na) := by
                  rw [ha]; simp only [canonicalMu, Category.assoc]
              _ = S.η N.A ≫ (S.η (S.tObj R N.A) ≫ S.γ R R N.A) ≫
                  S.tMap (S.tMap r1.asHom r2.asHom) (𝟙 N.A) ≫
                  S.tMap (S.ε R) (𝟙 N.A) ≫ na := by
                  simp only [Category.assoc]
                  rw [← Category.assoc (S.tMap r1.asHom (S.tMap r2.asHom (𝟙 N.A))),
                    S.γ_nat r1.asHom r2.asHom (𝟙 N.A)]
                  simp only [Category.assoc]
              _ = S.η N.A ≫ S.tMap (S.η R ≫ S.tMap r1.asHom r2.asHom ≫ S.ε R) (𝟙 N.A) ≫ na := by
                  rw [S.smc2 R N.A]
                  rw [← Category.assoc (S.tMap (S.tMap r1.asHom r2.asHom) (𝟙 N.A)),
                    S.tMap_comp, Category.id_comp,
                    ← Category.assoc (S.tMap (S.η R) (𝟙 N.A)),
                    S.tMap_comp, Category.id_comp]
              _ = S.η N.A ≫ S.tMap (r2.asHom ≫ r1.asHom) (𝟙 N.A) ≫ na := by
                  have hmid : S.η R ≫ S.tMap r1.asHom r2.asHom ≫ S.ε R = r2.asHom ≫ r1.asHom := by
                    have hs : S.tMap r1.asHom r2.asHom =
                        S.tMap (𝟙 R) r2.asHom ≫ S.tMap r1.asHom (𝟙 R) := by
                      rw [S.tMap_comp, Category.id_comp, Category.comp_id]
                    calc S.η R ≫ S.tMap r1.asHom r2.asHom ≫ S.ε R
                        = (S.η R ≫ S.tMap (𝟙 R) r2.asHom) ≫ S.tMap r1.asHom (𝟙 R) ≫ S.ε R := by
                          rw [hs]; simp only [Category.assoc]
                      _ = (r2.asHom ≫ S.η R) ≫ (S.ε R ≫ r1.asHom) := by
                          rw [← S.η_nat r2.asHom, S.ε_nat r1.asHom]
                      _ = r2.asHom ≫ (S.η R ≫ S.ε R) ≫ r1.asHom := by simp only [Category.assoc]
                      _ = r2.asHom ≫ r1.asHom := by rw [S.smc5, Category.id_comp]
                  rw [hmid] } }
  map {K L} t :=
    { hom := t.f
      comm := fun r => by
        let ka : S.tObj R K.A ⟶ K.A := K.a
        let la : S.tObj R L.A ⟶ L.A := L.a
        have ht : S.tMap (𝟙 R) t.f ≫ la = ka ≫ t.f := t.h
        change (S.η K.A ≫ S.tMap r.asHom (𝟙 K.A) ≫ ka) ≫ t.f =
          t.f ≫ S.η L.A ≫ S.tMap r.asHom (𝟙 L.A) ≫ la
        calc (S.η K.A ≫ S.tMap r.asHom (𝟙 K.A) ≫ ka) ≫ t.f
            = S.η K.A ≫ S.tMap r.asHom (𝟙 K.A) ≫ S.tMap (𝟙 R) t.f ≫ la := by
              simp only [Category.assoc, ht]
          _ = (S.η K.A ≫ S.tMap (𝟙 R) t.f) ≫ S.tMap r.asHom (𝟙 L.A) ≫ la := by
              simp only [Category.assoc]; congr 1
              rw [← Category.assoc, S.tMap_comp, ← Category.assoc, S.tMap_comp,
                Category.comp_id, Category.id_comp, Category.id_comp, Category.comp_id]
          _ = t.f ≫ S.η L.A ≫ S.tMap r.asHom (𝟙 L.A) ≫ la := by
              rw [← S.η_nat t.f, Category.assoc] }
  map_id _ := EObjHom.ext rfl
  map_comp _ _ := EObjHom.ext rfl

-- Claim 8: Lemma 5.1
def claim_8 : Prop :=
  ∀ (M : Type 1) [Category.{0} M] (R : M) (S : RightMonoidalStruct M R),
    ∃ (Fz : Comonad.Coalgebra (canonicalComonad S) ⥤ EObj S)
      (Fq : Monad.Algebra (canonicalMonad S) ⥤ EObj S),
      Fz.Faithful ∧ Fq.Faithful ∧
      (∀ L : Comonad.Coalgebra (canonicalComonad S),
        ∃ h : (Fz.obj L).obj = L.A,
          ∀ r : End R, eqToHom h.symm ≫ ((Fz.obj L).act r).asHom ≫ eqToHom h =
            L.a ≫ S.tMap (𝟙 L.A) r.asHom ≫ S.ε L.A) ∧
      (∀ N : Monad.Algebra (canonicalMonad S),
        ∃ h : (Fq.obj N).obj = N.A,
          ∀ r : End R, eqToHom h.symm ≫ ((Fq.obj N).act r).asHom ≫ eqToHom h =
            S.η N.A ≫ S.tMap r.asHom (𝟙 N.A) ≫ N.a)

theorem prove_claim_8 : claim_8 := by
  intro M _ R S
  refine ⟨functorFz S, functorFq S, ?_, ?_,
    fun L => ⟨rfl, fun r => by
      change eqToHom (rfl : L.A = L.A) ≫ (L.a ≫ S.tMap (𝟙 L.A) r.asHom ≫ S.ε L.A) ≫
        eqToHom (rfl : L.A = L.A) = L.a ≫ S.tMap (𝟙 L.A) r.asHom ≫ S.ε L.A
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]⟩,
    fun N => ⟨rfl, fun r => by
      change eqToHom (rfl : N.A = N.A) ≫ (S.η N.A ≫ S.tMap r.asHom (𝟙 N.A) ≫ N.a) ≫
        eqToHom (rfl : N.A = N.A) = S.η N.A ≫ S.tMap r.asHom (𝟙 N.A) ≫ N.a
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]⟩⟩
  · exact ⟨fun h => Comonad.Coalgebra.Hom.ext (congrArg EObjHom.hom h)⟩
  · exact ⟨fun h => Monad.Algebra.Hom.ext (congrArg EObjHom.hom h)⟩

-- Claim 9: Lemma 5.2
def claim_9 : Prop :=
  (∀ (M : Type 1) [Category.{0} M] (R : M) (S : RightMonoidalStruct M R) [HasLimits M]
    (L : Comonad.Coalgebra (canonicalComonad S))
    (C : CenterChoice S ((functorFz S).obj L) (unitEObj S)),
    (∀ r : End R, (((functorFz S).obj L).act r).asHom ≫ L.a = L.a ≫ S.tMap (𝟙 L.A) r.asHom) ∧
    ∃! (Δz : ((functorFz S).obj L) ⟶ C.obj), Δz.hom ≫ C.z = L.a) ∧
  (∀ (M : Type 1) [Category.{0} M] (R : M) (S : RightMonoidalStruct M R) [HasColimits M]
    (N : Monad.Algebra (canonicalMonad S))
    (C : QuotientChoice S (unitEObj S) ((functorFq S).obj N)),
    (∀ r : End R, S.tMap r.asHom (𝟙 N.A) ≫ N.a = N.a ≫ (((functorFq S).obj N).act r).asHom) ∧
    ∃! (mq : C.obj ⟶ ((functorFq S).obj N)), C.q ≫ mq.hom = N.a)

theorem prove_claim_9 : claim_9 := by
  constructor
  · intro M _ R S _ L C
    let la : L.A ⟶ S.tObj L.A R := L.a
    have hE : ∀ r : End R, (((functorFz S).obj L).act r).asHom ≫ L.a = L.a ≫ S.tMap (𝟙 L.A) r.asHom := by
      intro r
      dsimp [functorFz]
      let hfree : Comonad.Coalgebra.Hom L ((Comonad.cofree (canonicalComonad S)).obj L.A) :=
        ⟨L.a, L.coassoc.symm⟩
      have hcomm := ((functorFz S).map hfree).comm r
      change (la ≫ S.tMap (𝟙 L.A) r.asHom ≫ S.ε L.A) ≫ la =
        la ≫ canonicalDelta S L.A ≫ S.tMap (𝟙 (S.tObj L.A R)) r.asHom ≫ S.ε (S.tObj L.A R) at hcomm
      have hrhs : canonicalDelta S L.A ≫ S.tMap (𝟙 (S.tObj L.A R)) r.asHom ≫ S.ε (S.tObj L.A R) =
          S.tMap (𝟙 L.A) r.asHom := by
        dsimp [canonicalDelta]
        have hγ := S.γ_nat (𝟙 L.A) (𝟙 R) r.asHom
        rw [S.tMap_id] at hγ
        rw [Category.assoc, ← Category.assoc (S.γ L.A R R), ← hγ, Category.assoc, S.smc3 L.A R,
          ← Category.assoc, S.tMap_comp, Category.id_comp, S.tMap_comp, Category.id_comp,
          ← S.η_nat r.asHom, Category.assoc, S.smc5, Category.comp_id]
      rw [hrhs] at hcomm
      exact hcomm
    have heq : ∀ r : End R,
        la ≫ S.tMap (((functorFz S).obj L).act r).asHom (𝟙 R) = la ≫ rho1 S L.A R r := by
      intro r
      have hco : la ≫ S.tMap (𝟙 L.A) (S.η R) ≫ S.γ L.A R R = la ≫ S.tMap la (𝟙 R) := L.coassoc
      change la ≫ S.tMap (la ≫ S.tMap (𝟙 L.A) r.asHom ≫ S.ε L.A) (𝟙 R) =
        la ≫ S.tMap (𝟙 L.A) (S.η R) ≫ S.tMap (𝟙 L.A) (S.tMap r.asHom (𝟙 R)) ≫
          S.γ L.A R R ≫ S.tMap (S.ε L.A) (𝟙 R)
      calc la ≫ S.tMap (la ≫ S.tMap (𝟙 L.A) r.asHom ≫ S.ε L.A) (𝟙 R)
          = (la ≫ S.tMap la (𝟙 R)) ≫ S.tMap (S.tMap (𝟙 L.A) r.asHom) (𝟙 R) ≫
            S.tMap (S.ε L.A) (𝟙 R) := by
            rw [S.tMap_comp_left, S.tMap_comp_left, Category.assoc]
        _ = (la ≫ S.tMap (𝟙 L.A) (S.η R) ≫ S.γ L.A R R) ≫
            S.tMap (S.tMap (𝟙 L.A) r.asHom) (𝟙 R) ≫ S.tMap (S.ε L.A) (𝟙 R) := by rw [← hco]
        _ = la ≫ S.tMap (𝟙 L.A) (S.η R) ≫ S.tMap (𝟙 L.A) (S.tMap r.asHom (𝟙 R)) ≫
            S.γ L.A R R ≫ S.tMap (S.ε L.A) (𝟙 R) := by
            simp only [Category.assoc]
            rw [← Category.assoc (S.γ L.A R R), ← S.γ_nat (𝟙 L.A) r.asHom (𝟙 R), Category.assoc]
    obtain ⟨u, hu, huniq⟩ := C.lift_exists_unique la heq
    have hu_comm : ∀ r : End R, (((functorFz S).obj L).act r).asHom ≫ u = u ≫ (C.obj.act r).asHom := by
      intro r
      apply C.hom_ext
      let zC : C.obj.obj ⟶ S.tObj L.A R := C.z
      have hu' : u ≫ zC = la := hu
      have hact : (C.obj.act r).asHom ≫ zC = zC ≫ S.tMap (𝟙 L.A) r.asHom := C.act_spec r
      have h1 : (((functorFz S).obj L).act r).asHom ≫ la = la ≫ S.tMap (𝟙 L.A) r.asHom := hE r
      change ((((functorFz S).obj L).act r).asHom ≫ u) ≫ zC = (u ≫ (C.obj.act r).asHom) ≫ zC
      erw [Category.assoc, hu', h1, ← hu', Category.assoc, ← hact, ← Category.assoc]
    refine ⟨hE, ⟨u, hu_comm⟩, hu, fun v hv => EObjHom.ext (huniq v.hom hv)⟩
  · intro M _ R S _ N C
    let na : S.tObj R N.A ⟶ N.A := N.a
    have hE : ∀ r : End R, S.tMap r.asHom (𝟙 N.A) ≫ N.a = N.a ≫ (((functorFq S).obj N).act r).asHom := by
      intro r
      dsimp [functorFq]
      let hfree : Monad.Algebra.Hom ((Monad.free (canonicalMonad S)).obj N.A) N :=
        ⟨N.a, N.assoc.symm⟩
      have hcomm := ((functorFq S).map hfree).comm r
      change (S.η (S.tObj R N.A) ≫ S.tMap r.asHom (𝟙 (S.tObj R N.A)) ≫ canonicalMu S N.A) ≫ na =
        na ≫ S.η N.A ≫ S.tMap r.asHom (𝟙 N.A) ≫ na at hcomm
      have hlhs : S.η (S.tObj R N.A) ≫ S.tMap r.asHom (𝟙 (S.tObj R N.A)) ≫ canonicalMu S N.A =
          S.tMap r.asHom (𝟙 N.A) := by
        dsimp [canonicalMu]
        have hγ := S.γ_nat r.asHom (𝟙 R) (𝟙 N.A)
        rw [S.tMap_id] at hγ
        rw [← Category.assoc (S.tMap r.asHom (𝟙 (S.tObj R N.A))), hγ,
          ← Category.assoc (S.η (S.tObj R N.A)), ← Category.assoc (S.η (S.tObj R N.A)),
          S.smc2 R N.A, Category.assoc, S.tMap_comp, Category.id_comp, S.tMap_comp, Category.id_comp,
          S.ε_nat r.asHom, ← Category.assoc (S.η R), S.smc5, Category.id_comp]
      rw [hlhs] at hcomm
      exact hcomm
    have heq : ∀ r : End R,
        rho1 S R N.A r ≫ na = S.tMap (𝟙 R) (((functorFq S).obj N).act r).asHom ≫ na := by
      intro r
      have ha : S.tMap (𝟙 R) na ≫ na = canonicalMu S N.A ≫ na := N.assoc.symm
      change (S.tMap (𝟙 R) (S.η N.A) ≫ S.tMap (𝟙 R) (S.tMap r.asHom (𝟙 N.A)) ≫
          S.γ R R N.A ≫ S.tMap (S.ε R) (𝟙 N.A)) ≫ na =
        S.tMap (𝟙 R) (S.η N.A ≫ S.tMap r.asHom (𝟙 N.A) ≫ na) ≫ na
      calc (S.tMap (𝟙 R) (S.η N.A) ≫ S.tMap (𝟙 R) (S.tMap r.asHom (𝟙 N.A)) ≫
            S.γ R R N.A ≫ S.tMap (S.ε R) (𝟙 N.A)) ≫ na
          = S.tMap (𝟙 R) (S.η N.A) ≫ S.tMap (𝟙 R) (S.tMap r.asHom (𝟙 N.A)) ≫
            (canonicalMu S N.A ≫ na) := by simp only [canonicalMu, Category.assoc]
        _ = S.tMap (𝟙 R) (S.η N.A) ≫ S.tMap (𝟙 R) (S.tMap r.asHom (𝟙 N.A)) ≫
            (S.tMap (𝟙 R) na ≫ na) := by rw [← ha]
        _ = S.tMap (𝟙 R) (S.η N.A ≫ S.tMap r.asHom (𝟙 N.A) ≫ na) ≫ na := by
            simp only [S.tMap_comp_right, Category.assoc]
    obtain ⟨u, hu, huniq⟩ := C.desc_exists_unique na heq
    have hu_comm : ∀ r : End R, (C.obj.act r).asHom ≫ u = u ≫ (((functorFq S).obj N).act r).asHom := by
      intro r
      apply C.hom_ext
      let qC : S.tObj R N.A ⟶ C.obj.obj := C.q
      have hu' : qC ≫ u = na := hu
      have hact : qC ≫ (C.obj.act r).asHom = S.tMap r.asHom (𝟙 N.A) ≫ qC := C.act_spec r
      have h1 : S.tMap r.asHom (𝟙 N.A) ≫ na = na ≫ (((functorFq S).obj N).act r).asHom := hE r
      change qC ≫ ((C.obj.act r).asHom ≫ u) = qC ≫ (u ≫ (((functorFq S).obj N).act r).asHom)
      rw [← Category.assoc, hact, Category.assoc, hu', h1, ← hu']
      erw [Category.assoc]
    refine ⟨hE, ⟨u, hu_comm⟩, hu, fun v hv => EObjHom.ext (huniq v.hom hv)⟩

-- Claim 10: Theorem 5.3 (FALSE as printed!)
def claim_10 : Prop :=
  ∀ (M : Type 1) [Category.{0} M] (R : M) (S : RightMonoidalStruct M R)
    [HasColimits M] (_ : PreservesColimitsOfShape WalkingParallelPair (S.leftTensor R))
    (C : ∀ X : EObj S, QuotientChoice S (unitEObj S) X),
    (∃! Mq : MonadOn (tqFunctor S C),
      IsMonadMorphismOn Mq.toMonad (canonicalMonad S) (forgetEObj S) (fun X => (C X).q)) ∧
    (∀ (Mq : MonadOn (tqFunctor S C)),
      IsMonadMorphismOn Mq.toMonad (canonicalMonad S) (forgetEObj S) (fun X => (C X).q) →
      ∃ (φq : Monad.Algebra Mq.toMonad ⥤ Monad.Algebra (canonicalMonad S)),
        φq.IsEquivalence ∧
        φq ⋙ Monad.forget (canonicalMonad S) = Monad.forget Mq.toMonad ⋙ forgetEObj S ∧
        φq ⋙ functorFq S = Monad.forget Mq.toMonad ∧
        functorFq S ⋙ forgetEObj S = Monad.forget (canonicalMonad S))

theorem refute_claim_10 : ¬ claim_10 := by
  intro hclaim
  let C : ∀ X : EObj counterRM.opRev, QuotientChoice counterRM.opRev (unitEObj counterRM.opRev) X :=
    fun X => QuotientChoice.canonical counterRM.opRev (unitEObj counterRM.opRev) X
  haveI : PreservesFiniteColimits (counterRM.opRev.leftTensor (op (ModuleCat.of BoolSeqRing BoolSeqRing))) :=
    counterRM_opRev_preservesFiniteColimits _
  have hcoeq : PreservesColimitsOfShape WalkingParallelPair
      (counterRM.opRev.leftTensor (op (ModuleCat.of BoolSeqRing BoolSeqRing))) :=
    PreservesFiniteColimits.preservesFiniteColimits WalkingParallelPair
  obtain ⟨⟨Mq, hmor, _⟩, _⟩ :=
    hclaim (ModuleCat.{0} BoolSeqRing)ᵒᵖ (op (ModuleCat.of BoolSeqRing BoolSeqRing))
      counterRM.opRev hcoeq C
  exact counterRM_opRev_no_monad C Mq hmor

-- Claim 11: Theorem 5.4 (FALSE as printed!)
def claim_11 : Prop :=
  ∀ (M : Type 1) [Category.{0} M] (R : M) (S : RightMonoidalStruct M R)
    [HasLimits M] (_ : PreservesLimitsOfShape WalkingParallelPair (S.rightTensor R))
    (C : ∀ X : EObj S, CenterChoice S X (unitEObj S)),
    (∃! Wz : ComonadOn (qzFunctor S C),
      IsComonadMorphismOn Wz.toComonad (canonicalComonad S) (forgetEObj S) (fun X => (C X).z)) ∧
    (∀ (Wz : ComonadOn (qzFunctor S C)),
      IsComonadMorphismOn Wz.toComonad (canonicalComonad S) (forgetEObj S) (fun X => (C X).z) →
      ∃ (φz : Comonad.Coalgebra Wz.toComonad ⥤ Comonad.Coalgebra (canonicalComonad S)),
        φz.IsEquivalence ∧
        φz ⋙ Comonad.forget (canonicalComonad S) = Comonad.forget Wz.toComonad ⋙ forgetEObj S ∧
        φz ⋙ functorFz S = Comonad.forget Wz.toComonad ∧
        functorFz S ⋙ forgetEObj S = Comonad.forget (canonicalComonad S))

theorem refute_claim_11 : ¬ claim_11 := by
  intro hclaim
  let C : ∀ X : EObj counterRM, CenterChoice counterRM X (unitEObj counterRM) :=
    fun X => CenterChoice.canonical counterRM X (unitEObj counterRM)
  haveI : PreservesFiniteLimits (counterRM.rightTensor (ModuleCat.of BoolSeqRing BoolSeqRing)) :=
    counterRM_preservesFiniteLimits _
  have heq : PreservesLimitsOfShape WalkingParallelPair
      (counterRM.rightTensor (ModuleCat.of BoolSeqRing BoolSeqRing)) :=
    PreservesFiniteLimits.preservesFiniteLimits WalkingParallelPair
  obtain ⟨⟨Wz, hmor, _⟩, _⟩ :=
    hclaim (ModuleCat.{0} BoolSeqRing) (ModuleCat.of BoolSeqRing BoolSeqRing)
      counterRM heq C
  have hcomul := hmor.2.1 shiftedEObj
  exact counterRM_no_factor (C shiftedEObj)
    ((Wz.δ.app shiftedEObj).hom ≫ (C (C shiftedEObj).obj).z)
    (by erw [Category.assoc]; exact hcomul)

-- ============================================================
-- Section 6: Lax comonads, Lemma 6.1, Proposition 6.2, Theorem 6.3
-- ============================================================

def ordAdd {m₁ n₁ m₂ n₂ : ℕ} (f : Fin m₁ →o Fin n₁) (g : Fin m₂ →o Fin n₂) :
    Fin (m₁ + m₂) →o Fin (n₁ + n₂) where
  toFun := Fin.addCases (fun i => Fin.castAdd n₂ (f i)) (fun j => Fin.natAdd n₁ (g j))
  monotone' i j h := by
    cases i using Fin.addCases <;> cases j using Fin.addCases
    · simp only [Fin.addCases_left, Fin.le_def, Fin.val_castAdd] at h ⊢
      exact f.monotone h
    · simp only [Fin.addCases_left, Fin.addCases_right, Fin.le_def, Fin.val_castAdd, Fin.val_natAdd]
      exact le_trans (le_of_lt (f _).isLt) (Nat.le_add_right n₁ _)
    · exfalso
      simp only [Fin.le_def, Fin.val_natAdd, Fin.val_castAdd] at h
      omega
    · simp only [Fin.addCases_right, Fin.le_def, Fin.val_natAdd] at h ⊢
      exact Nat.add_le_add_left (g.monotone (Nat.le_of_add_le_add_left h)) n₁

def ordAddAssoc (l m n : ℕ) : Fin (l + (m + n)) →o Fin ((l + m) + n) :=
  (Fin.castOrderIso (Nat.add_assoc l m n).symm).toOrderEmbedding.toOrderHom

def ordZeroAdd (n : ℕ) : Fin n →o Fin (0 + n) :=
  (Fin.castOrderIso (Nat.zero_add n).symm).toOrderEmbedding.toOrderHom

def ordZeroToOne : Fin 0 →o Fin 1 where
  toFun := Fin.elim0
  monotone' i := Fin.elim0 i

def ordTwoToOne : Fin 2 →o Fin 1 where
  toFun _ := 0
  monotone' _ _ _ := le_rfl

-- Lax comonad on E: monoidal functor Delta^op -> End E (Section 6, lines 1117-1120)
structure LaxComonad (E : Type 1) [Category.{0} E] : Type 1 where
  obj : ℕ → (E ⥤ E)
  map : ∀ {m n : ℕ}, (Fin m →o Fin n) → (obj n ⟶ obj m)
  map_id : ∀ n : ℕ, map (OrderHom.id : Fin n →o Fin n) = 𝟙 (obj n)
  map_comp : ∀ {l m n : ℕ} (f : Fin l →o Fin m) (g : Fin m →o Fin n),
    map (g.comp f) = map g ≫ map f
  ι : 𝟭 E ⟶ obj 0
  ν : ∀ m n : ℕ, obj n ⋙ obj m ⟶ obj (m + n)
  ν_nat : ∀ {m m' n n' : ℕ} (f : Fin m' →o Fin m) (g : Fin n' →o Fin n),
    ν m n ≫ map (ordAdd f g) = (map g ◫ map f) ≫ ν m' n'
  ν_assoc : ∀ (l m n : ℕ) (X : E),
    (ν l m).app ((obj n).obj X) ≫ (ν (l + m) n).app X ≫ (map (ordAddAssoc l m n)).app X =
      (obj l).map ((ν m n).app X) ≫ (ν l (m + n)).app X
  ν_left_unit : ∀ (n : ℕ) (X : E),
    ι.app ((obj n).obj X) ≫ (ν 0 n).app X ≫ (map (ordZeroAdd n)).app X = 𝟙 ((obj n).obj X)
  ν_right_unit : ∀ (m : ℕ) (X : E),
    (obj m).map (ι.app X) ≫ (ν m 0).app X = 𝟙 ((obj m).obj X)

-- Eilenberg-Moore category E^G of comodules for a lax comonad G (lines 1123-1139)
structure LaxComodule {E : Type 1} [Category.{0} E] (G : LaxComonad E) : Type 1 where
  obj : E
  α : ∀ n : ℕ, obj ⟶ (G.obj n).obj obj
  α_nat : ∀ {m n : ℕ} (f : Fin m →o Fin n), α n ≫ (G.map f).app obj = α m
  α_mul : ∀ m n : ℕ, α (m + n) = α m ≫ (G.obj m).map (α n) ≫ (G.ν m n).app obj
  α_zero : α 0 = G.ι.app obj

structure LaxComoduleHom {E : Type 1} [Category.{0} E] {G : LaxComonad E}
    (M' N : LaxComodule G) : Type 0 where
  hom : M'.obj ⟶ N.obj
  comm : ∀ n : ℕ, M'.α n ≫ (G.obj n).map hom = hom ≫ N.α n

lemma LaxComoduleHom.ext {E : Type 1} [Category.{0} E] {G : LaxComonad E}
    {M' N : LaxComodule G} {f g : LaxComoduleHom M' N} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

instance instCategoryLaxComodule {E : Type 1} [Category.{0} E] (G : LaxComonad E) :
    Category.{0} (LaxComodule G) where
  Hom := LaxComoduleHom
  id M' := ⟨𝟙 M'.obj, fun n => by rw [(G.obj n).map_id, Category.comp_id, Category.id_comp]⟩
  comp f g := ⟨f.hom ≫ g.hom, fun n => by
    rw [(G.obj n).map_comp, ← Category.assoc, f.comm n, Category.assoc, g.comm n, ← Category.assoc]⟩
  id_comp _ := LaxComoduleHom.ext (Category.id_comp _)
  comp_id _ := LaxComoduleHom.ext (Category.comp_id _)
  assoc _ _ _ := LaxComoduleHom.ext (Category.assoc _ _ _)

-- Morphisms and modifications of lax comonads (lines 1142-1172)
structure LaxComonadMorphism {D E : Type 1} [Category.{0} D] [Category.{0} E]
    (F : LaxComonad D) (G : LaxComonad E) : Type 1 where
  U : D ⥤ E
  ξ : ∀ n : ℕ, F.obj n ⋙ U ⟶ U ⋙ G.obj n
  ξ_nat : ∀ {m n : ℕ} (f : Fin m →o Fin n) (X : D),
    U.map ((F.map f).app X) ≫ (ξ m).app X = (ξ n).app X ≫ (G.map f).app (U.obj X)
  ξ_mul : ∀ (m n : ℕ) (X : D),
    (ξ m).app ((F.obj n).obj X) ≫ (G.obj m).map ((ξ n).app X) ≫ (G.ν m n).app (U.obj X) =
      U.map ((F.ν m n).app X) ≫ (ξ (m + n)).app X
  ξ_unit : ∀ X : D, U.map (F.ι.app X) ≫ (ξ 0).app X = G.ι.app (U.obj X)

structure LaxComonadMod {D E : Type 1} [Category.{0} D] [Category.{0} E]
    {F : LaxComonad D} {G : LaxComonad E}
    (M1 M2 : LaxComonadMorphism F G) : Type 1 where
  τ : M1.U ⟶ M2.U
  comm : ∀ (n : ℕ) (X : D),
    (M1.ξ n).app X ≫ (G.obj n).map (τ.app X) = τ.app ((F.obj n).obj X) ≫ (M2.ξ n).app X

lemma LaxComonadMod.ext {D E : Type 1} [Category.{0} D] [Category.{0} E]
    {F : LaxComonad D} {G : LaxComonad E}
    {M1 M2 : LaxComonadMorphism F G} {a b : LaxComonadMod M1 M2}
    (h : a.τ = b.τ) : a = b := by
  cases a; cases b; cases h; rfl

instance instCategoryLaxComonadMorphism {D E : Type 1} [Category.{0} D] [Category.{0} E]
    (F : LaxComonad D) (G : LaxComonad E) :
    Category.{1} (LaxComonadMorphism F G) where
  Hom := LaxComonadMod
  id M1 := ⟨𝟙 M1.U, fun n X => by dsimp; rw [(G.obj n).map_id, Category.comp_id, Category.id_comp]⟩
  comp a b := ⟨a.τ ≫ b.τ, fun n X => by
    dsimp
    rw [(G.obj n).map_comp, ← Category.assoc, a.comm n X, Category.assoc, b.comm n X, ← Category.assoc]⟩
  id_comp _ := LaxComonadMod.ext (Category.id_comp _)
  comp_id _ := LaxComonadMod.ext (Category.comp_id _)
  assoc _ _ _ := LaxComonadMod.ext (Category.assoc _ _ _)

-- Terminal category 1 in Type 1 with Category.{0} and identity lax comonad 1
inductive UnitCat : Type 1
  | star : UnitCat

instance : Category.{0} UnitCat where
  Hom _ _ := PUnit.{1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

def unitLaxComonad : LaxComonad UnitCat where
  obj _ := 𝟭 UnitCat
  map _ := 𝟙 (𝟭 UnitCat)
  map_id _ := rfl
  map_comp _ _ := (Category.comp_id _).symm
  ι := 𝟙 (𝟭 UnitCat)
  ν _ _ := 𝟙 (𝟭 UnitCat)
  ν_nat _ _ := by ext x; cases x; rfl
  ν_assoc _ _ _ _ := rfl
  ν_left_unit _ _ := rfl
  ν_right_unit _ _ := rfl

-- Claim 12: Lemma 6.1
def claim_12 : Prop :=
  ∀ (E : Type 1) [Category.{0} E] (G : LaxComonad E),
    Nonempty (LaxComodule G ≌ LaxComonadMorphism unitLaxComonad G)

theorem prove_claim_12 : claim_12 := by
  intro E _ G
  let toFun : LaxComodule G ⥤ LaxComonadMorphism unitLaxComonad G :=
    { obj := fun M' =>
        { U :=
            { obj := fun _ => M'.obj
              map := fun _ => 𝟙 M'.obj
              map_id := fun _ => rfl
              map_comp := fun _ _ => (Category.comp_id _).symm }
          ξ := fun n =>
            { app := fun _ => M'.α n
              naturality := fun _ _ _ => by dsimp; rw [(G.obj n).map_id, Category.comp_id, Category.id_comp] }
          ξ_nat := fun f _ => by dsimp [unitLaxComonad]; rw [Category.id_comp]; exact (M'.α_nat f).symm
          ξ_mul := fun m n _ => by dsimp [unitLaxComonad]; rw [Category.id_comp]; exact (M'.α_mul m n).symm
          ξ_unit := fun _ => by dsimp [unitLaxComonad]; rw [Category.id_comp]; exact M'.α_zero }
      map := fun t =>
        { τ :=
            { app := fun _ => t.hom
              naturality := fun _ _ _ => by dsimp; rw [Category.comp_id, Category.id_comp] }
          comm := fun n _ => t.comm n }
      map_id := fun _ => LaxComonadMod.ext (by ext x; cases x; rfl)
      map_comp := fun _ _ => LaxComonadMod.ext (by ext x; cases x; rfl) }
  let invFun : LaxComonadMorphism unitLaxComonad G ⥤ LaxComodule G :=
    { obj := fun Φ =>
        { obj := Φ.U.obj UnitCat.star
          α := fun n => (Φ.ξ n).app UnitCat.star
          α_nat := fun f => by
            have h := Φ.ξ_nat f UnitCat.star
            dsimp [unitLaxComonad] at h
            rw [Φ.U.map_id, Category.id_comp] at h
            exact h.symm
          α_mul := fun m n => by
            have h := Φ.ξ_mul m n UnitCat.star
            dsimp [unitLaxComonad] at h
            rw [Φ.U.map_id, Category.id_comp] at h
            exact h.symm
          α_zero := by
            have h := Φ.ξ_unit UnitCat.star
            dsimp [unitLaxComonad] at h
            rw [Φ.U.map_id, Category.id_comp] at h
            exact h }
      map := fun a => ⟨a.τ.app UnitCat.star, fun n => a.comm n UnitCat.star⟩
      map_id := fun _ => LaxComoduleHom.ext rfl
      map_comp := fun _ _ => LaxComoduleHom.ext rfl }
  refine ⟨CategoryTheory.Equivalence.mk toFun invFun ?_ ?_⟩
  · refine NatIso.ofComponents (fun M' =>
      { hom := ⟨𝟙 M'.obj, fun n => by
          change M'.α n ≫ (G.obj n).map (𝟙 M'.obj) = 𝟙 M'.obj ≫ M'.α n
          rw [(G.obj n).map_id, Category.comp_id, Category.id_comp]⟩
        inv := ⟨𝟙 M'.obj, fun n => by
          change M'.α n ≫ (G.obj n).map (𝟙 M'.obj) = 𝟙 M'.obj ≫ M'.α n
          rw [(G.obj n).map_id, Category.comp_id, Category.id_comp]⟩
        hom_inv_id := LaxComoduleHom.ext (Category.id_comp _)
        inv_hom_id := LaxComoduleHom.ext (Category.id_comp _) })
      (fun f => LaxComoduleHom.ext ((Category.comp_id f.hom).trans (Category.id_comp f.hom).symm))
  · refine NatIso.ofComponents (fun Φ =>
      { hom :=
          { τ :=
              { app := fun x => by cases x; exact 𝟙 (Φ.U.obj UnitCat.star)
                naturality := fun X Y f => by
                  cases X; cases Y
                  have hf : f = 𝟙 UnitCat.star := rfl
                  subst hf
                  change 𝟙 (Φ.U.obj UnitCat.star) ≫ 𝟙 (Φ.U.obj UnitCat.star) =
                    𝟙 (Φ.U.obj UnitCat.star) ≫ Φ.U.map (𝟙 UnitCat.star)
                  rw [Φ.U.map_id] }
            comm := fun n X => by
              cases X
              change (Φ.ξ n).app UnitCat.star ≫ (G.obj n).map (𝟙 (Φ.U.obj UnitCat.star)) =
                𝟙 (Φ.U.obj UnitCat.star) ≫ (Φ.ξ n).app UnitCat.star
              rw [(G.obj n).map_id]; erw [Category.comp_id, Category.id_comp] }
        inv :=
          { τ :=
              { app := fun x => by cases x; exact 𝟙 (Φ.U.obj UnitCat.star)
                naturality := fun X Y f => by
                  cases X; cases Y
                  have hf : f = 𝟙 UnitCat.star := rfl
                  subst hf
                  change Φ.U.map (𝟙 UnitCat.star) ≫ 𝟙 (Φ.U.obj UnitCat.star) =
                    𝟙 (Φ.U.obj UnitCat.star) ≫ 𝟙 (Φ.U.obj UnitCat.star)
                  rw [Φ.U.map_id] }
            comm := fun n X => by
              cases X
              change (Φ.ξ n).app UnitCat.star ≫ (G.obj n).map (𝟙 (Φ.U.obj UnitCat.star)) =
                𝟙 (Φ.U.obj UnitCat.star) ≫ (Φ.ξ n).app UnitCat.star
              rw [(G.obj n).map_id]; erw [Category.comp_id, Category.id_comp] }
        hom_inv_id := LaxComonadMod.ext (by ext x; cases x; exact Category.id_comp _)
        inv_hom_id := LaxComonadMod.ext (by ext x; cases x; exact Category.id_comp _) })
      (fun a => LaxComonadMod.ext (by
        ext x; cases x
        change a.τ.app UnitCat.star ≫ 𝟙 _ = 𝟙 _ ≫ a.τ.app UnitCat.star
        rw [Category.comp_id, Category.id_comp]))

-- Iterated functor Q^n : M ⥤ M and strict lax comonad of any Comonad Q
def iterF {M : Type 1} [Category.{0} M] (Q : M ⥤ M) : ℕ → (M ⥤ M)
  | 0 => 𝟭 M
  | n + 1 => iterF Q n ⋙ Q

def iterFAddIso {M : Type 1} [Category.{0} M] (Q : M ⥤ M) :
    ∀ m n : ℕ, iterF Q n ⋙ iterF Q m ≅ iterF Q (m + n)
  | 0, n =>
    (Functor.rightUnitor (iterF Q n)).trans (eqToIso (by rw [Nat.zero_add]))
  | m + 1, n =>
    (Functor.associator (iterF Q n) (iterF Q m) Q).symm.trans
      ((Functor.isoWhiskerRight (iterFAddIso Q m n) Q).trans
        (eqToIso (by rw [Nat.succ_add]; rfl)))

-- Induced functor between Eilenberg-Moore categories from a lax comonad morphism
def inducedLaxComoduleFunctor {D E : Type 1} [Category.{0} D] [Category.{0} E]
    {F : LaxComonad D} {G : LaxComonad E} (Φ : LaxComonadMorphism F G) :
    LaxComodule F ⥤ LaxComodule G where
  obj X :=
    { obj := Φ.U.obj X.obj
      α := fun n => Φ.U.map (X.α n) ≫ (Φ.ξ n).app X.obj
      α_nat := fun f => by
        rw [Category.assoc, ← Φ.ξ_nat f X.obj, ← Category.assoc, ← Φ.U.map_comp, X.α_nat f]
      α_mul := fun m n => by
        rw [X.α_mul m n, Φ.U.map_comp, Φ.U.map_comp, Category.assoc, Category.assoc,
          ← Φ.ξ_mul m n X.obj]
        have hnat : Φ.U.map ((F.obj m).map (X.α n)) ≫ (Φ.ξ m).app ((F.obj n).obj X.obj) =
            (Φ.ξ m).app X.obj ≫ (G.obj m).map (Φ.U.map (X.α n)) := (Φ.ξ m).naturality (X.α n)
        rw [(G.obj m).map_comp, ← Category.assoc, ← Category.assoc,
          Category.assoc (Φ.U.map (X.α m)), hnat]
        simp only [Category.assoc]
      α_zero := by
        rw [X.α_zero, Φ.ξ_unit X.obj] }
  map {X Y} t :=
    { hom := Φ.U.map t.hom
      comm := fun n => by
        have hnat : Φ.U.map ((F.obj n).map t.hom) ≫ (Φ.ξ n).app Y.obj =
            (Φ.ξ n).app X.obj ≫ (G.obj n).map (Φ.U.map t.hom) := (Φ.ξ n).naturality t.hom
        change (Φ.U.map (X.α n) ≫ (Φ.ξ n).app X.obj) ≫ (G.obj n).map (Φ.U.map t.hom) =
          Φ.U.map t.hom ≫ Φ.U.map (Y.α n) ≫ (Φ.ξ n).app Y.obj
        rw [Category.assoc, ← hnat, ← Category.assoc, ← Φ.U.map_comp,
          t.comm n, Φ.U.map_comp, Category.assoc] }
  map_id X := LaxComoduleHom.ext (Φ.U.map_id X.obj)
  map_comp f g := LaxComoduleHom.ext (Φ.U.map_comp f.hom g.hom)

-- Strictly associated lax comonad of an ordinary Comonad Q on M
-- Recursively defines comonadMap Q : (Fin m →o Fin n) → (iterF Q n ⟶ iterF Q m)
def comonadMapAux {M : Type 1} [Category.{0} M] (Q : CategoryTheory.Comonad M) :
    ∀ (k : ℕ) {m n : ℕ}, m + n ≤ k → (Fin m →o Fin n) → (iterF Q.toFunctor n ⟶ iterF Q.toFunctor m)
  | 0, m, n, hk, _ =>
    have hm : m = 0 := by omega
    have hn : n = 0 := by omega
    eqToHom (by subst hm; subst hn; rfl)
  | k + 1, m, 0, _, f =>
    have hm : m = 0 := by
      cases m with
      | zero => rfl
      | succ m' => exact Fin.elim0 (f ⟨0, Nat.zero_lt_succ m'⟩)
    eqToHom (by subst hm; rfl)
  | k + 1, m, n' + 1, hk, f =>
    if hlt : ∀ i : Fin m, (f i).val < n' then
      let f' : Fin m →o Fin n' :=
        { toFun := fun i => ⟨(f i).val, hlt i⟩
          monotone' := fun _ _ h => f.monotone h }
      Functor.whiskerLeft (iterF Q.toFunctor n') Q.ε ≫ (Functor.rightUnitor _).hom ≫
        comonadMapAux Q k (by omega) f'
    else
      match m, f, hlt with
      | 0, _, hlt => absurd (fun i => Fin.elim0 i) hlt
      | m' + 1, f, _ =>
        let f' : Fin m' →o Fin (n' + 1) :=
          { toFun := fun i => f i.castSucc
            monotone' := fun _ _ h => f.monotone h }
        Functor.whiskerLeft (iterF Q.toFunctor n') Q.δ ≫
          (Functor.associator _ _ _).inv ≫
          Functor.whiskerRight (comonadMapAux Q k (by omega) f') Q.toFunctor

def comonadMap {M : Type 1} [Category.{0} M] (Q : CategoryTheory.Comonad M)
    {m n : ℕ} (f : Fin m →o Fin n) : iterF Q.toFunctor n ⟶ iterF Q.toFunctor m :=
  comonadMapAux Q (m + n) le_rfl f

-- Clean non-dependent characterization of the canonical strict lax comonad of Q
structure StrictComonadLax {M : Type 1} [Category.{0} M]
    (Q : CategoryTheory.Comonad M) : Type 1 where
  map : ∀ {m n : ℕ}, (Fin m →o Fin n) → (iterF Q.toFunctor n ⟶ iterF Q.toFunctor m)
  map_id : ∀ n : ℕ, map (OrderHom.id : Fin n →o Fin n) = 𝟙 (iterF Q.toFunctor n)
  map_comp : ∀ {l m n : ℕ} (f : Fin l →o Fin m) (g : Fin m →o Fin n),
    map (g.comp f) = map g ≫ map f
  map_zero_one : ∀ X : M, (map ordZeroToOne).app X = Q.ε.app X
  map_two_one : ∀ X : M, (map ordTwoToOne).app X = Q.δ.app X
  ν_nat : ∀ {m m' n n' : ℕ} (f : Fin m' →o Fin m) (g : Fin n' →o Fin n),
    (iterFAddIso Q.toFunctor m n).hom ≫ map (ordAdd f g) =
      (map g ◫ map f) ≫ (iterFAddIso Q.toFunctor m' n').hom

lemma eqToHom_app_eq {C D : Type 1} [Category.{0} C] [Category.{0} D]
    {F G : C ⥤ D} (h : F = G) (X : C) :
    (eqToHom h).app X = eqToHom (congrArg (fun K => K.obj X) h) := by
  subst h; rfl

lemma iterF_obj_add {M : Type 1} [Category.{0} M] (Q : M ⥤ M) :
    ∀ (a b : ℕ) (Y : M), (iterF Q a).obj ((iterF Q b).obj Y) = (iterF Q (a + b)).obj Y
  | 0, _, _ => by simp [iterF]
  | a + 1, b, Y => by rw [Nat.succ_add]; exact congrArg Q.obj (iterF_obj_add Q a b Y)

lemma iterFAddIso_hom_app {M : Type 1} [Category.{0} M] (Q : M ⥤ M) :
    ∀ (a b : ℕ) (Y : M),
      (iterFAddIso Q a b).hom.app Y = eqToHom (iterF_obj_add Q a b Y)
  | 0, b, Y => by
    dsimp [iterFAddIso, iterF]
    rw [eqToHom_app_eq, Category.id_comp]
  | a + 1, b, Y => by
    dsimp [iterFAddIso, iterF]
    rw [eqToHom_app_eq, iterFAddIso_hom_app Q a b Y, Category.id_comp]
    have hq : ∀ {X Z : M} (h : X = Z), Q.map (eqToHom h) = eqToHom (congrArg Q.obj h) := by
      intro X Z h; subst h; simp
    rw [hq, eqToHom_trans]

def StrictComonadLax.toLaxComonad {M : Type 1} [Category.{0} M]
    {Q : CategoryTheory.Comonad M} (SQ : StrictComonadLax Q) : LaxComonad M where
  obj := iterF Q.toFunctor
  map := SQ.map
  map_id := SQ.map_id
  map_comp := SQ.map_comp
  ι := 𝟙 (𝟭 M)
  ν m n := (iterFAddIso Q.toFunctor m n).hom
  ν_nat := SQ.ν_nat
  ν_assoc l m n X := by
    have hmap_cast : ∀ (a b : ℕ) (h : a = b) (Y : M),
        (SQ.map (Fin.castOrderIso h).toOrderEmbedding.toOrderHom).app Y =
        eqToHom (congrArg (fun k => (iterF Q.toFunctor k).obj Y) h.symm) := by
      intro a b h Y; subst h
      have hid : (Fin.castOrderIso (rfl : a = a)).toOrderEmbedding.toOrderHom = OrderHom.id := by
        ext i; rfl
      rw [hid, SQ.map_id]; rfl
    have hfunc : ∀ (a : ℕ) {Y Z : M} (h : Y = Z),
        (iterF Q.toFunctor a).map (eqToHom h) = eqToHom (congrArg (iterF Q.toFunctor a).obj h) := by
      intro a Y Z h; subst h; simp
    dsimp only [ordAddAssoc]
    rw [hmap_cast _ _ (Nat.add_assoc l m n).symm X,
      iterFAddIso_hom_app, iterFAddIso_hom_app, iterFAddIso_hom_app, iterFAddIso_hom_app,
      hfunc l, eqToHom_trans, eqToHom_trans, eqToHom_trans]
  ν_left_unit n X := by
    have hmap_cast : ∀ (a b : ℕ) (h : a = b) (Y : M),
        (SQ.map (Fin.castOrderIso h).toOrderEmbedding.toOrderHom).app Y =
        eqToHom (congrArg (fun k => (iterF Q.toFunctor k).obj Y) h.symm) := by
      intro a b h Y; subst h
      have hid : (Fin.castOrderIso (rfl : a = a)).toOrderEmbedding.toOrderHom = OrderHom.id := by
        ext i; rfl
      rw [hid, SQ.map_id]; rfl
    dsimp only [ordZeroAdd]
    rw [hmap_cast _ _ (Nat.zero_add n).symm X, iterFAddIso_hom_app]
    dsimp only [NatTrans.id_app, Functor.id_obj]
    erw [Category.id_comp, eqToHom_trans, eqToHom_refl]; rfl
  ν_right_unit m X := by
    dsimp only [NatTrans.id_app, Functor.id_obj]
    erw [(iterF Q.toFunctor m).map_id, Category.id_comp, iterFAddIso_hom_app, eqToHom_refl]; rfl

-- Multi-action left/right endomorphisms on Q^n(M) for n >= 0 and i : Fin n
def iterQObj {M : Type 1} [Category.{0} M] {R : M} (S : RightMonoidalStruct M R) :
    ℕ → M → M
  | 0, X => X
  | n + 1, X => S.tObj (iterQObj S n X) R

def iterQLam {M : Type 1} [Category.{0} M] {R : M} (S : RightMonoidalStruct M R) :
    ∀ (n : ℕ) (X : EObj S) (i : Fin n) (r : End R),
      (iterF (canonicalComonad S).toFunctor n).obj X.obj ⟶
      (iterF (canonicalComonad S).toFunctor n).obj X.obj
  | 0, _, i, _ => Fin.elim0 i
  | 1, X, _, r => S.tMap (X.act r).asHom (𝟙 R)
  | n + 2, X, i, r =>
    if hi : i.val < n + 1 then
      S.tMap (iterQLam S (n + 1) X ⟨i.val, hi⟩ r) (𝟙 R)
    else
      -- lambda_{n+2} on Q^{n+2}(X) = Q(Q^{n+1}(X)) is Q(lambda_{n+1}) = (Q^n(X) * r) * R
      S.tMap (S.tMap (𝟙 ((iterF (canonicalComonad S).toFunctor n).obj X.obj)) r.asHom) (𝟙 R)

def iterQRho {M : Type 1} [Category.{0} M] {R : M} (S : RightMonoidalStruct M R) :
    ∀ (n : ℕ) (X : M) (i : Fin n) (r : End R),
      (iterF (canonicalComonad S).toFunctor n).obj X ⟶
      (iterF (canonicalComonad S).toFunctor n).obj X
  | 0, _, i, _ => Fin.elim0 i
  | n + 1, X, i, r =>
    if hi : i.val < n then
      S.tMap (iterQRho S n X ⟨i.val, hi⟩ r) (𝟙 R)
    else
      rho1 S ((iterF (canonicalComonad S).toFunctor n).obj X) R r

def iterQLastLam {M : Type 1} [Category.{0} M] {R : M} (S : RightMonoidalStruct M R) :
    ∀ (n : ℕ) (X : EObj S) (r : End R),
      (iterF (canonicalComonad S).toFunctor n).obj X.obj ⟶
      (iterF (canonicalComonad S).toFunctor n).obj X.obj
  | 0, X, r => (X.act r).asHom
  | n + 1, X, r => S.tMap (𝟙 ((iterF (canonicalComonad S).toFunctor n).obj X.obj)) r.asHom

noncomputable def iterLamPi {M : Type 1} [Category.{0} M] {R : M} (S : RightMonoidalStruct M R)
    [HasLimits M] (n : ℕ) (X : EObj S) :
    (iterF (canonicalComonad S).toFunctor n).obj X.obj ⟶
    ∏ᶜ (fun _ : Fin n × End R => (iterF (canonicalComonad S).toFunctor n).obj X.obj) :=
  Pi.lift (fun p => iterQLam S n X p.1 p.2)

noncomputable def iterRhoPi {M : Type 1} [Category.{0} M] {R : M} (S : RightMonoidalStruct M R)
    [HasLimits M] (n : ℕ) (X : EObj S) :
    (iterF (canonicalComonad S).toFunctor n).obj X.obj ⟶
    ∏ᶜ (fun _ : Fin n × End R => (iterF (canonicalComonad S).toFunctor n).obj X.obj) :=
  Pi.lift (fun p => iterQRho S n X.obj p.1 p.2)

-- Equalizer choice for bfQ_n(X) (Proposition 6.2, line 1210)
structure BfQChoice {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) [HasLimits M] (n : ℕ) (X : EObj S) : Type 1 where
  obj : EObj S
  ζ : obj.obj ⟶ (iterF (canonicalComonad S).toFunctor n).obj X.obj
  cond : ζ ≫ iterLamPi S n X = ζ ≫ iterRhoPi S n X
  isLimit : IsLimit (Fork.ofι ζ cond)
  act_spec : ∀ r : End R, (obj.act r).asHom ≫ ζ = ζ ≫ iterQLastLam S n X r

lemma BfQChoice.eq_action {M : Type 1} [Category.{0} M] {R : M}
    {S : RightMonoidalStruct M R} [HasLimits M] {n : ℕ} {X : EObj S}
    (C : BfQChoice S n X) (i : Fin n) (r : End R) :
    C.ζ ≫ iterQLam S n X i r = C.ζ ≫ iterQRho S n X.obj i r := by
  have h := congrArg (fun k => k ≫ Pi.π (fun _ : Fin n × End R =>
    (iterF (canonicalComonad S).toFunctor n).obj X.obj) (i, r)) C.cond
  simpa [iterLamPi, iterRhoPi, Category.assoc] using h

lemma BfQChoice.hom_ext {M : Type 1} [Category.{0} M] {R : M}
    {S : RightMonoidalStruct M R} [HasLimits M] {n : ℕ} {X : EObj S}
    (C : BfQChoice S n X) {Y : M} {f g : Y ⟶ C.obj.obj} (h : f ≫ C.ζ = g ≫ C.ζ) :
    f = g :=
  Fork.IsLimit.hom_ext C.isLimit h

lemma BfQChoice.lift_exists_unique {M : Type 1} [Category.{0} M] {R : M}
    {S : RightMonoidalStruct M R} [HasLimits M] {n : ℕ} {X : EObj S}
    (C : BfQChoice S n X) {Y : M} (f : Y ⟶ (iterF (canonicalComonad S).toFunctor n).obj X.obj)
    (hf : ∀ (i : Fin n) (r : End R), f ≫ iterQLam S n X i r = f ≫ iterQRho S n X.obj i r) :
    ∃! u : Y ⟶ C.obj.obj, u ≫ C.ζ = f := by
  have hcond : f ≫ iterLamPi S n X = f ≫ iterRhoPi S n X := by
    apply Limits.limit.hom_ext
    intro p
    simpa [iterLamPi, iterRhoPi, Category.assoc] using hf p.as.1 p.as.2
  have hι : Fork.IsLimit.lift C.isLimit f hcond ≫ C.ζ = f := Fork.IsLimit.lift_ι C.isLimit
  exact ⟨Fork.IsLimit.lift C.isLimit f hcond, hι, fun u hu => C.hom_ext (hu.trans hι.symm)⟩

lemma iterQLam_nat {M : Type 1} [Category.{0} M] {R : M} (S : RightMonoidalStruct M R) :
    ∀ (n : ℕ) {X Y : EObj S} (f : X ⟶ Y) (i : Fin n) (r : End R),
      iterQLam S n X i r ≫ (iterF (canonicalComonad S).toFunctor n).map f.hom =
      (iterF (canonicalComonad S).toFunctor n).map f.hom ≫ iterQLam S n Y i r
  | 0, _, _, _, i, _ => Fin.elim0 i
  | 1, X, Y, f, _, r => by
    change S.tMap (X.act r).asHom (𝟙 R) ≫ S.tMap f.hom (𝟙 R) =
      S.tMap f.hom (𝟙 R) ≫ S.tMap (Y.act r).asHom (𝟙 R)
    rw [S.tMap_comp, S.tMap_comp, Category.id_comp, f.comm r]
  | n + 2, X, Y, f, i, r => by
    dsimp only [iterQLam]
    by_cases hi : i.val < n + 1
    · simp only [hi, ↓reduceDIte]
      change S.tMap (iterQLam S (n + 1) X ⟨i.val, hi⟩ r) (𝟙 R) ≫
        S.tMap ((iterF (canonicalComonad S).toFunctor (n + 1)).map f.hom) (𝟙 R) =
        S.tMap ((iterF (canonicalComonad S).toFunctor (n + 1)).map f.hom) (𝟙 R) ≫
        S.tMap (iterQLam S (n + 1) Y ⟨i.val, hi⟩ r) (𝟙 R)
      rw [S.tMap_comp, S.tMap_comp, Category.id_comp, iterQLam_nat S (n + 1) f ⟨i.val, hi⟩ r]
    · simp only [hi, ↓reduceDIte]
      change S.tMap (S.tMap (𝟙 _) r.asHom) (𝟙 R) ≫
        S.tMap (S.tMap ((iterF (canonicalComonad S).toFunctor n).map f.hom) (𝟙 R)) (𝟙 R) =
        S.tMap (S.tMap ((iterF (canonicalComonad S).toFunctor n).map f.hom) (𝟙 R)) (𝟙 R) ≫
        S.tMap (S.tMap (𝟙 _) r.asHom) (𝟙 R)
      rw [S.tMap_comp, S.tMap_comp, Category.id_comp, S.tMap_comp, S.tMap_comp,
        Category.id_comp, Category.comp_id, Category.comp_id, Category.id_comp]

lemma iterQRho_nat {M : Type 1} [Category.{0} M] {R : M} (S : RightMonoidalStruct M R) :
    ∀ (n : ℕ) {X Y : M} (f : X ⟶ Y) (i : Fin n) (r : End R),
      iterQRho S n X i r ≫ (iterF (canonicalComonad S).toFunctor n).map f =
      (iterF (canonicalComonad S).toFunctor n).map f ≫ iterQRho S n Y i r
  | 0, _, _, _, i, _ => Fin.elim0 i
  | n + 1, X, Y, f, i, r => by
    dsimp only [iterQRho]
    by_cases hi : i.val < n
    · simp only [hi, ↓reduceDIte]
      change S.tMap (iterQRho S n X ⟨i.val, hi⟩ r) (𝟙 R) ≫
        S.tMap ((iterF (canonicalComonad S).toFunctor n).map f) (𝟙 R) =
        S.tMap ((iterF (canonicalComonad S).toFunctor n).map f) (𝟙 R) ≫
        S.tMap (iterQRho S n Y ⟨i.val, hi⟩ r) (𝟙 R)
      rw [S.tMap_comp, S.tMap_comp, Category.id_comp, iterQRho_nat S n f ⟨i.val, hi⟩ r]
    · simp only [hi, ↓reduceDIte]
      exact rho1_nat S ((iterF (canonicalComonad S).toFunctor n).map f) (𝟙 R) r

lemma iterQLastLam_nat {M : Type 1} [Category.{0} M] {R : M} (S : RightMonoidalStruct M R) :
    ∀ (n : ℕ) {X Y : EObj S} (f : X ⟶ Y) (r : End R),
      iterQLastLam S n X r ≫ (iterF (canonicalComonad S).toFunctor n).map f.hom =
      (iterF (canonicalComonad S).toFunctor n).map f.hom ≫ iterQLastLam S n Y r
  | 0, _, _, f, r => f.comm r
  | n + 1, X, Y, f, r => by
    change S.tMap (𝟙 _) r.asHom ≫ S.tMap ((iterF (canonicalComonad S).toFunctor n).map f.hom) (𝟙 R) =
      S.tMap ((iterF (canonicalComonad S).toFunctor n).map f.hom) (𝟙 R) ≫ S.tMap (𝟙 _) r.asHom
    rw [S.tMap_comp, S.tMap_comp, Category.id_comp, Category.comp_id, Category.comp_id, Category.id_comp]

lemma bfQMap_cond {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) [HasLimits M]
    (C : ∀ (n : ℕ) (X : EObj S), BfQChoice S n X) (n : ℕ) {X Y : EObj S} (f : X ⟶ Y) :
    ∀ (i : Fin n) (r : End R),
      ((C n X).ζ ≫ (iterF (canonicalComonad S).toFunctor n).map f.hom) ≫ iterQLam S n Y i r =
      ((C n X).ζ ≫ (iterF (canonicalComonad S).toFunctor n).map f.hom) ≫ iterQRho S n Y.obj i r := by
  intro i r
  rw [Category.assoc, ← iterQLam_nat S n f i r, ← Category.assoc, (C n X).eq_action i r,
    Category.assoc, iterQRho_nat S n f.hom i r, ← Category.assoc]

noncomputable def bfQMap {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) [HasLimits M]
    (C : ∀ (n : ℕ) (X : EObj S), BfQChoice S n X) (n : ℕ) {X Y : EObj S} (f : X ⟶ Y) :
    (C n X).obj ⟶ (C n Y).obj :=
  ⟨((C n Y).lift_exists_unique ((C n X).ζ ≫ (iterF (canonicalComonad S).toFunctor n).map f.hom)
    (bfQMap_cond S C n f)).choose,
   fun r => by
    let u := ((C n Y).lift_exists_unique ((C n X).ζ ≫ (iterF (canonicalComonad S).toFunctor n).map f.hom)
      (bfQMap_cond S C n f)).choose
    have hu : u ≫ (C n Y).ζ = (C n X).ζ ≫ (iterF (canonicalComonad S).toFunctor n).map f.hom :=
      ((C n Y).lift_exists_unique _ (bfQMap_cond S C n f)).choose_spec.1
    apply (C n Y).hom_ext
    change (((C n X).obj.act r).asHom ≫ u) ≫ (C n Y).ζ = (u ≫ ((C n Y).obj.act r).asHom) ≫ (C n Y).ζ
    rw [Category.assoc, hu, ← Category.assoc, (C n X).act_spec r, Category.assoc,
      iterQLastLam_nat S n f r, ← Category.assoc, ← hu, Category.assoc, ← (C n Y).act_spec r,
      ← Category.assoc]⟩

lemma bfQMap_ζ {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) [HasLimits M]
    (C : ∀ (n : ℕ) (X : EObj S), BfQChoice S n X) (n : ℕ) {X Y : EObj S} (f : X ⟶ Y) :
    (bfQMap S C n f).hom ≫ (C n Y).ζ =
      (C n X).ζ ≫ (iterF (canonicalComonad S).toFunctor n).map f.hom :=
  ((C n Y).lift_exists_unique _ (bfQMap_cond S C n f)).choose_spec.1

noncomputable def bfQFunctor {M : Type 1} [Category.{0} M] {R : M}
    (S : RightMonoidalStruct M R) [HasLimits M]
    (C : ∀ (n : ℕ) (X : EObj S), BfQChoice S n X) (n : ℕ) : EObj S ⥤ EObj S where
  obj X := (C n X).obj
  map f := bfQMap S C n f
  map_id X := by
    apply EObjHom.ext; apply (C n X).hom_ext
    rw [bfQMap_ζ]
    change (C n X).ζ ≫ (iterF (canonicalComonad S).toFunctor n).map (𝟙 X.obj) =
      𝟙 (C n X).obj.obj ≫ (C n X).ζ
    rw [(iterF (canonicalComonad S).toFunctor n).map_id, Category.comp_id, Category.id_comp]
  map_comp {X Y Z} f g := by
    apply EObjHom.ext; apply (C n Z).hom_ext
    change (bfQMap S C n (f ≫ g)).hom ≫ (C n Z).ζ =
      ((bfQMap S C n f).hom ≫ (bfQMap S C n g).hom) ≫ (C n Z).ζ
    rw [bfQMap_ζ, Category.assoc, bfQMap_ζ, ← Category.assoc, bfQMap_ζ, Category.assoc]
    change (C n X).ζ ≫ (iterF (canonicalComonad S).toFunctor n).map (f.hom ≫ g.hom) = _
    rw [(iterF (canonicalComonad S).toFunctor n).map_comp]

-- Fixed-object-functors LaxComonadOn (eliminates eqToHom)
structure LaxComonadOn {E : Type 1} [Category.{0} E] (F : ℕ → (E ⥤ E)) : Type 1 where
  map : ∀ {m n : ℕ}, (Fin m →o Fin n) → (F n ⟶ F m)
  map_id : ∀ n : ℕ, map (OrderHom.id : Fin n →o Fin n) = 𝟙 (F n)
  map_comp : ∀ {l m n : ℕ} (f : Fin l →o Fin m) (g : Fin m →o Fin n),
    map (g.comp f) = map g ≫ map f
  ι : 𝟭 E ⟶ F 0
  ν : ∀ m n : ℕ, F n ⋙ F m ⟶ F (m + n)
  ν_nat : ∀ {m m' n n' : ℕ} (f : Fin m' →o Fin m) (g : Fin n' →o Fin n),
    ν m n ≫ map (ordAdd f g) = (map g ◫ map f) ≫ ν m' n'
  ν_assoc : ∀ (l m n : ℕ) (X : E),
    (ν l m).app ((F n).obj X) ≫ (ν (l + m) n).app X ≫ (map (ordAddAssoc l m n)).app X =
      (F l).map ((ν m n).app X) ≫ (ν l (m + n)).app X
  ν_left_unit : ∀ (n : ℕ) (X : E),
    ι.app ((F n).obj X) ≫ (ν 0 n).app X ≫ (map (ordZeroAdd n)).app X = 𝟙 ((F n).obj X)
  ν_right_unit : ∀ (m : ℕ) (X : E),
    (F m).map (ι.app X) ≫ (ν m 0).app X = 𝟙 ((F m).obj X)

def LaxComonadOn.toLaxComonad {E : Type 1} [Category.{0} E] {F : ℕ → (E ⥤ E)}
    (L : LaxComonadOn F) : LaxComonad E where
  obj := F
  map := L.map
  map_id := L.map_id
  map_comp := L.map_comp
  ι := L.ι
  ν := L.ν
  ν_nat := L.ν_nat
  ν_assoc := L.ν_assoc
  ν_left_unit := L.ν_left_unit
  ν_right_unit := L.ν_right_unit

def IsLaxComonadMorphismOn {D E : Type 1} [Category.{0} D] [Category.{0} E]
    (F : LaxComonad D) (G : LaxComonad E) (U : D ⥤ E)
    (ξ : ∀ (n : ℕ) (X : D), U.obj ((F.obj n).obj X) ⟶ (G.obj n).obj (U.obj X)) : Prop :=
  (∀ (n : ℕ) {X Y : D} (f : X ⟶ Y), U.map ((F.obj n).map f) ≫ ξ n Y = ξ n X ≫ (G.obj n).map (U.map f)) ∧
  (∀ {m n : ℕ} (f : Fin m →o Fin n) (X : D),
    U.map ((F.map f).app X) ≫ ξ m X = ξ n X ≫ (G.map f).app (U.obj X)) ∧
  (∀ (m n : ℕ) (X : D),
    ξ m ((F.obj n).obj X) ≫ (G.obj m).map (ξ n X) ≫ (G.ν m n).app (U.obj X) =
      U.map ((F.ν m n).app X) ≫ ξ (m + n) X) ∧
  (∀ X : D, U.map (F.ι.app X) ≫ ξ 0 X = G.ι.app (U.obj X))

-- Claim 13: Proposition 6.2 (open — simplicial equalizer coherence for arbitrary Fin m ->o Fin n)
def claim_13 : Prop :=
  ∀ (M : Type 1) [Category.{0} M] (R : M) (S : RightMonoidalStruct M R) [HasLimits M]
    (SQ : StrictComonadLax (canonicalComonad S))
    (C : ∀ (n : ℕ) (X : EObj S), BfQChoice S n X),
    ∃! bfQ : LaxComonadOn (bfQFunctor S C),
      IsLaxComonadMorphismOn bfQ.toLaxComonad SQ.toLaxComonad (forgetEObj S) (fun n X => (C n X).ζ)

-- Claim 14: Theorem 6.3 (open — depends on Prop 6.2's bfQ and strict comonad simplicial action)
def claim_14 : Prop :=
  ∀ (M : Type 1) [Category.{0} M] (R : M) (S : RightMonoidalStruct M R) [HasLimits M]
    (SQ : StrictComonadLax (canonicalComonad S))
    (C : ∀ (n : ℕ) (X : EObj S), BfQChoice S n X)
    (bfQ : LaxComonadOn (bfQFunctor S C))
    (hΦ : IsLaxComonadMorphismOn bfQ.toLaxComonad SQ.toLaxComonad (forgetEObj S) (fun n X => (C n X).ζ)),
    ∃ (hatPhi : LaxComodule bfQ.toLaxComonad ⥤ Comonad.Coalgebra (canonicalComonad S)),
      hatPhi.IsEquivalence ∧
      (∀ X : LaxComodule bfQ.toLaxComonad,
        ∃ h : (hatPhi.obj X).A = X.obj.obj,
          eqToHom h.symm ≫ (hatPhi.obj X).a ≫ (canonicalComonad S).map (eqToHom h) =
            (X.α 1).hom ≫ (C 1 X.obj).ζ)

-- ============================================================
-- Section 7: Proposition 7.1 & Proposition 7.2
-- ============================================================

-- Claim 15: Proposition 7.1
def claim_15 : Prop :=
  ∀ (E : Type 1) [Category.{0} E] (R : E) (S : RightMonoidalStruct E R)
    (O : CategoryTheory.Monad E),
    ∃ (e : OpmonoidalMonadStruct S O ≃ FusionOpStruct S O),
      (∀ (B : OpmonoidalMonadStruct S O) (M' N : E),
        (e B).h M' N = B.O2 M' (O.obj N) ≫ S.tMap (𝟙 (O.obj M')) (O.μ.app N) ∧
        (e B).O0 = B.O0) ∧
      (∀ (F : FusionOpStruct S O) (M' N : E),
        (e.symm F).O2 M' N = O.map (S.tMap (𝟙 M') (O.η.app N)) ≫ F.h M' N ∧
        (e.symm F).O0 = F.O0)

theorem prove_claim_15 : claim_15 := by
  intro E _ R S O
  refine ⟨⟨fusionOfOpmon, opmonOfFusion, ?_, ?_⟩, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩
  · intro B
    apply OpmonoidalMonadStruct.ext
    · funext M' N
      dsimp [opmonOfFusion, fusionOfOpmon]
      rw [← Category.assoc, B.O2_nat (𝟙 M') (O.η.app N), O.map_id, Category.assoc,
        S.tMap_comp, Category.id_comp, O.right_unit N, S.tMap_id]
      erw [Category.comp_id]; rfl
    · rfl
  · intro F
    apply FusionOpStruct.ext
    · funext M' N
      dsimp [fusionOfOpmon, opmonOfFusion]
      rw [Category.assoc, F.h0 M' N, ← Category.assoc, ← O.map_comp, S.tMap_comp,
        Category.id_comp, O.left_unit N, S.tMap_id, O.map_id, Category.id_comp]
    · rfl

def bimonadTensor {E : Type 1} [Category.{0} E] {R : E}
    (S : RightMonoidalStruct E R) (O : CategoryTheory.Monad E) : E × E ⥤ E where
  obj p := S.tObj p.1 (O.obj p.2)
  map f := S.tMap f.1 (O.map f.2)
  map_id _ := by dsimp; rw [O.map_id, S.tMap_id]
  map_comp _ _ := by dsimp; rw [O.map_comp, S.tMap_comp]

def bimonadData {E : Type 1} [Category.{0} E] {R : E}
    (S : RightMonoidalStruct E R) (O : CategoryTheory.Monad E)
    (B : OpmonoidalMonadStruct S O) : RightMonoidalData (bimonadTensor S O) R where
  γ := (bimonadInduced S O B).γ
  γ_nat := (bimonadInduced S O B).γ_nat'
  η := (bimonadInduced S O B).η
  η_nat := (bimonadInduced S O B).η_nat'
  ε := (bimonadInduced S O B).ε
  ε_nat := (bimonadInduced S O B).ε_nat'
  smc1 := (bimonadInduced S O B).smc1'
  smc2 := (bimonadInduced S O B).smc2'
  smc3 := (bimonadInduced S O B).smc3'
  smc4 := (bimonadInduced S O B).smc4'
  smc5 := (bimonadInduced S O B).smc5

-- Claim 16: Proposition 7.2
def claim_16 : Prop :=
  ∀ (E : Type 1) [Category.{0} E] (R : E) (S : RightMonoidalStruct E R)
    (O : CategoryTheory.Monad E) (B : OpmonoidalMonadStruct S O),
    ∃ D : RightMonoidalData (bimonadTensor S O) R,
      (∀ L M' N : E, D.γ L M' N =
        S.tMap (𝟙 L) (B.O2 M' (O.obj N)) ≫ S.tMap (𝟙 L) (S.tMap (𝟙 (O.obj M')) (O.μ.app N)) ≫
          S.γ L (O.obj M') (O.obj N)) ∧
      (∀ M' : E, D.η M' = O.η.app M' ≫ S.η (O.obj M')) ∧
      (∀ M' : E, D.ε M' = S.tMap (𝟙 M') B.O0 ≫ S.ε M') ∧
      (∀ N : E,
        O.map (S.η (O.obj N)) ≫ S.η (O.obj (S.tObj R (O.obj N))) ≫ canonicalMu D.toStruct N =
          O.μ.app N ≫ S.η (O.obj N)) ∧
      (∀ M' : E, O.η.app M' ≫ S.η (O.obj M') = D.η M')

theorem prove_claim_16 : claim_16 := by
  intro E _ R S O B
  let F := fusionOfOpmon B
  refine ⟨bimonadData S O B, ?_, fun _ => rfl, fun _ => rfl, ?_, fun _ => rfl⟩
  · intro L M' N
    dsimp [bimonadData, bimonadInduced, fusionOfOpmon]
    rw [S.tMap_comp_right, Category.assoc]
  · intro N
    change O.map (S.η (O.obj N)) ≫ S.η (O.obj (S.tObj R (O.obj N))) ≫
      (S.tMap (𝟙 R) (F.h R N) ≫ S.γ R (O.obj R) (O.obj N)) ≫
      S.tMap (S.tMap (𝟙 R) B.O0 ≫ S.ε R) (O.map (𝟙 N)) =
      O.μ.app N ≫ S.η (O.obj N)
    rw [O.map_id]
    calc O.map (S.η (O.obj N)) ≫ S.η (O.obj (S.tObj R (O.obj N))) ≫
          (S.tMap (𝟙 R) (F.h R N) ≫ S.γ R (O.obj R) (O.obj N)) ≫
          S.tMap (S.tMap (𝟙 R) B.O0 ≫ S.ε R) (𝟙 (O.obj N))
        = O.map (S.η (O.obj N)) ≫
          (S.η (O.obj (S.tObj R (O.obj N))) ≫ S.tMap (𝟙 R) (F.h R N)) ≫
          (S.γ R (O.obj R) (O.obj N) ≫ S.tMap (S.tMap (𝟙 R) B.O0) (𝟙 (O.obj N))) ≫
          S.tMap (S.ε R) (𝟙 (O.obj N)) := by
          have hs : S.tMap (S.tMap (𝟙 R) B.O0 ≫ S.ε R) (𝟙 (O.obj N)) =
              S.tMap (S.tMap (𝟙 R) B.O0) (𝟙 (O.obj N)) ≫ S.tMap (S.ε R) (𝟙 (O.obj N)) := by
            rw [S.tMap_comp, Category.id_comp]
          rw [hs]; simp only [Category.assoc]
      _ = (O.map (S.η (O.obj N)) ≫ F.h R N) ≫ S.η (S.tObj (O.obj R) (O.obj N)) ≫
          S.tMap (𝟙 R) (S.tMap B.O0 (𝟙 (O.obj N))) ≫ S.γ R R (O.obj N) ≫
          S.tMap (S.ε R) (𝟙 (O.obj N)) := by
          rw [← S.η_nat (F.h R N), ← S.γ_nat (𝟙 R) B.O0 (𝟙 (O.obj N))]
          simp only [Category.assoc]
      _ = (O.map (S.η (O.obj N)) ≫ F.h R N ≫ S.tMap B.O0 (𝟙 (O.obj N))) ≫
          (S.η (S.tObj R (O.obj N)) ≫ S.γ R R (O.obj N) ≫ S.tMap (S.ε R) (𝟙 (O.obj N))) := by
          rw [← Category.assoc (S.η (S.tObj (O.obj R) (O.obj N))),
            ← S.η_nat (S.tMap B.O0 (𝟙 (O.obj N)))]; simp only [Category.assoc]
      _ = (O.μ.app N ≫ S.η (O.obj N)) ≫ 𝟙 (S.tObj R (O.obj N)) := by
          have hf3 : O.map (S.η (O.obj N)) ≫ F.h R N ≫ S.tMap B.O0 (𝟙 (O.obj N)) =
              O.μ.app N ≫ S.η (O.obj N) := F.h3 N
          rw [hf3, ← Category.assoc (S.η (S.tObj R (O.obj N))), S.smc2 R (O.obj N),
            S.tMap_comp, Category.id_comp, S.smc5, S.tMap_id]
      _ = O.μ.app N ≫ S.η (O.obj N) := Category.comp_id _

-- ============================================================
-- Section 8: Representability Theorem (Lem 8.2, Prop 8.3, Lem 8.4, Prop 8.5, Thm 8.6)
-- ============================================================

-- Notation: S_ot is (E, ⊗, R, a, l⁻¹, r), S_ast is (E, *, R, γ, η, ε)
structure TetrahedralHom {E : Type 1} [Category.{0} E] {R : E}
    (S_ot S_ast : RightMonoidalStruct E R) : Type 1 where
  t : ∀ L M' N : E, S_ot.tObj L (S_ast.tObj M' N) ⟶ S_ast.tObj (S_ot.tObj L M') N
  t_nat : ∀ {L L' M₁ M₂ N N' : E} (f : L ⟶ L') (g : M₁ ⟶ M₂) (h : N ⟶ N'),
    S_ot.tMap f (S_ast.tMap g h) ≫ t L' M₂ N' = t L M₁ N ≫ S_ast.tMap (S_ot.tMap f g) h
  p1 : ∀ K L M' N : E,
    S_ot.tMap (𝟙 K) (t L M' N) ≫ t K (S_ot.tObj L M') N ≫ S_ast.tMap (S_ot.γ K L M') (𝟙 N) =
      S_ot.γ K L (S_ast.tObj M' N) ≫ t (S_ot.tObj K L) M' N
  p2 : ∀ K L M' N : E,
    S_ot.tMap (𝟙 K) (S_ast.γ L M' N) ≫ t K (S_ast.tObj L M') N ≫ S_ast.tMap (t K L M') (𝟙 N) =
      t K L (S_ast.tObj M' N) ≫ S_ast.γ (S_ot.tObj K L) M' N
  tet_unit : ∀ M' N : E,
    S_ot.η (S_ast.tObj M' N) ≫ t R M' N = S_ast.tMap (S_ot.η M') (𝟙 N)
  tet_counit : ∀ M' N : E,
    t M' N R ≫ S_ast.ε (S_ot.tObj M' N) = S_ot.tMap (𝟙 M') (S_ast.ε N)

def tetToW {E : Type 1} [Category.{0} E] {R : E}
    {S_ot S_ast : RightMonoidalStruct E R} (T : TetrahedralHom S_ot S_ast) (M' N : E) :
    S_ot.tObj M' (S_ast.tObj R N) ⟶ S_ast.tObj M' N :=
  T.t M' R N ≫ S_ast.tMap (S_ot.ε M') (𝟙 N)

structure TetrahedralIso {E : Type 1} [Category.{0} E] {R : E}
    (S_ot S_ast : RightMonoidalStruct E R) extends TetrahedralHom S_ot S_ast where
  w_isIso : ∀ M' N : E, IsIso (tetToW toTetrahedralHom M' N)

lemma TetrahedralIso.ext {E : Type 1} [Category.{0} E] {R : E}
    {S_ot S_ast : RightMonoidalStruct E R} {A B : TetrahedralIso S_ot S_ast}
    (h : A.t = B.t) : A = B := by
  cases A with | mk A1 A2 =>
  cases B with | mk B1 B2 =>
  cases A1; cases B1; cases h; rfl

structure ValidW {E : Type 1} [Category.{0} E] {R : E}
    (S_ot S_ast : RightMonoidalStruct E R) : Type 1 where
  w : ∀ M' N : E, S_ot.tObj M' (S_ast.tObj R N) ≅ S_ast.tObj M' N
  w_nat : ∀ {M₁ M₂ N₁ N₂ : E} (f : M₁ ⟶ M₂) (g : N₁ ⟶ N₂),
    S_ot.tMap f (S_ast.tMap (𝟙 R) g) ≫ (w M₂ N₂).hom = (w M₁ N₁).hom ≫ S_ast.tMap f g
  heptagon : ∀ L M' N : E,
    S_ot.tMap (𝟙 L) (S_ast.γ R M' N) ≫ S_ot.tMap (𝟙 L) (w (S_ast.tObj R M') N).inv ≫
      S_ot.γ L (S_ast.tObj R M') (S_ast.tObj R N) ≫
      (w (S_ot.tObj L (S_ast.tObj R M')) N).hom ≫ S_ast.tMap (w L M').hom (𝟙 N) =
      (w L (S_ast.tObj M' N)).hom ≫ S_ast.γ L M' N
  tetragon : ∀ M' : E,
    (w M' R).hom ≫ S_ast.ε M' = S_ot.tMap (𝟙 M') (S_ast.ε R) ≫ S_ot.ε M'

lemma ValidW.ext {E : Type 1} [Category.{0} E] {R : E}
    {S_ot S_ast : RightMonoidalStruct E R} {A B : ValidW S_ot S_ast}
    (h : ∀ M' N, (A.w M' N).hom = (B.w M' N).hom) : A = B := by
  cases A with | mk w1 _ _ _ =>
  cases B with | mk w2 _ _ _ =>
  have hw : w1 = w2 := by
    funext M' N
    exact Iso.ext (h M' N)
  subst hw; rfl

lemma ValidW.w_inv_nat {E : Type 1} [Category.{0} E] {R : E}
    {S_ot S_ast : RightMonoidalStruct E R} (W : ValidW S_ot S_ast)
    {M₁ M₂ N₁ N₂ : E} (f : M₁ ⟶ M₂) (g : N₁ ⟶ N₂) :
    S_ast.tMap f g ≫ (W.w M₂ N₂).inv = (W.w M₁ N₁).inv ≫ S_ot.tMap f (S_ast.tMap (𝟙 R) g) := by
  rw [Iso.comp_inv_eq, Category.assoc, W.w_nat f g, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

-- Claim 17: Lemma 8.2
def claim_17 : Prop :=
  ∀ (E : Type 1) [Category.{0} E] (R : E) (S_ot S_ast : RightMonoidalStruct E R)
    (T : TetrahedralIso S_ot S_ast),
    letI := T.w_isIso
    (∀ N : E, S_ot.η (S_ast.tObj R N) ≫ tetToW T.toTetrahedralHom R N = 𝟙 (S_ast.tObj R N)) ∧
    (∀ L M' N : E, T.t L M' N =
      S_ot.tMap (𝟙 L) (inv (tetToW T.toTetrahedralHom M' N)) ≫
        S_ot.γ L M' (S_ast.tObj R N) ≫ tetToW T.toTetrahedralHom (S_ot.tObj L M') N) ∧
    (∀ L M' N : E,
      S_ot.tMap (𝟙 L) (S_ast.γ R M' N) ≫ S_ot.tMap (𝟙 L) (inv (tetToW T.toTetrahedralHom (S_ast.tObj R M') N)) ≫
        S_ot.γ L (S_ast.tObj R M') (S_ast.tObj R N) ≫
        tetToW T.toTetrahedralHom (S_ot.tObj L (S_ast.tObj R M')) N ≫
        S_ast.tMap (tetToW T.toTetrahedralHom L M') (𝟙 N) =
        tetToW T.toTetrahedralHom L (S_ast.tObj M' N) ≫ S_ast.γ L M' N) ∧
    (∀ M' : E,
      tetToW T.toTetrahedralHom M' R ≫ S_ast.ε M' = S_ot.tMap (𝟙 M') (S_ast.ε R) ≫ S_ot.ε M')

theorem prove_claim_17 : claim_17 := by
  intro E _ R S_ot S_ast T
  letI := T.w_isIso
  have h1 : ∀ N : E, S_ot.η (S_ast.tObj R N) ≫ tetToW T.toTetrahedralHom R N = 𝟙 (S_ast.tObj R N) := by
    intro N
    dsimp [tetToW]
    rw [← Category.assoc, T.tet_unit R N, S_ast.tMap_comp, Category.id_comp, S_ot.smc5, S_ast.tMap_id]
  have h2 : ∀ L M' N : E, T.t L M' N =
      S_ot.tMap (𝟙 L) (inv (tetToW T.toTetrahedralHom M' N)) ≫
        S_ot.γ L M' (S_ast.tObj R N) ≫ tetToW T.toTetrahedralHom (S_ot.tObj L M') N := by
    intro L M' N
    have hp1 := congrArg (fun k => k ≫ S_ast.tMap (S_ot.ε (S_ot.tObj L M')) (𝟙 N)) (T.p1 L M' R N)
    simp only [Category.assoc, S_ast.tMap_comp, Category.id_comp, S_ot.smc3 L M'] at hp1
    have hnat : T.t L (S_ot.tObj M' R) N ≫ S_ast.tMap (S_ot.tMap (𝟙 L) (S_ot.ε M')) (𝟙 N) =
        S_ot.tMap (𝟙 L) (S_ast.tMap (S_ot.ε M') (𝟙 N)) ≫ T.t L M' N := by
      exact (T.t_nat (𝟙 L) (S_ot.ε M') (𝟙 N)).symm
    rw [hnat, ← Category.assoc, S_ot.tMap_comp, Category.id_comp] at hp1
    change S_ot.tMap (𝟙 L) (tetToW T.toTetrahedralHom M' N) ≫ T.t L M' N =
      S_ot.γ L M' (S_ast.tObj R N) ≫ tetToW T.toTetrahedralHom (S_ot.tObj L M') N at hp1
    calc T.t L M' N
        = S_ot.tMap (𝟙 L) (inv (tetToW T.toTetrahedralHom M' N) ≫ tetToW T.toTetrahedralHom M' N) ≫
            T.t L M' N := by rw [IsIso.inv_hom_id, S_ot.tMap_id, Category.id_comp]
      _ = S_ot.tMap (𝟙 L) (inv (tetToW T.toTetrahedralHom M' N)) ≫
            (S_ot.tMap (𝟙 L) (tetToW T.toTetrahedralHom M' N) ≫ T.t L M' N) := by
            rw [S_ot.tMap_comp_right, Category.assoc]
      _ = S_ot.tMap (𝟙 L) (inv (tetToW T.toTetrahedralHom M' N)) ≫
            S_ot.γ L M' (S_ast.tObj R N) ≫ tetToW T.toTetrahedralHom (S_ot.tObj L M') N := by
            rw [hp1]
  have h3 : ∀ L M' N : E,
      S_ot.tMap (𝟙 L) (S_ast.γ R M' N) ≫ S_ot.tMap (𝟙 L) (inv (tetToW T.toTetrahedralHom (S_ast.tObj R M') N)) ≫
        S_ot.γ L (S_ast.tObj R M') (S_ast.tObj R N) ≫
        tetToW T.toTetrahedralHom (S_ot.tObj L (S_ast.tObj R M')) N ≫
        S_ast.tMap (tetToW T.toTetrahedralHom L M') (𝟙 N) =
        tetToW T.toTetrahedralHom L (S_ast.tObj M' N) ≫ S_ast.γ L M' N := by
    intro L M' N
    have hp2 := congrArg (fun k => k ≫ S_ast.tMap (S_ast.tMap (S_ot.ε L) (𝟙 M')) (𝟙 N)) (T.p2 L R M' N)
    simp only [Category.assoc, S_ast.tMap_comp, Category.id_comp] at hp2
    have hγ := S_ast.γ_nat (S_ot.ε L) (𝟙 M') (𝟙 N)
    rw [S_ast.tMap_id] at hγ
    rw [← hγ] at hp2
    rw [← Category.assoc (T.t L R (S_ast.tObj M' N))] at hp2
    change S_ot.tMap (𝟙 L) (S_ast.γ R M' N) ≫ T.t L (S_ast.tObj R M') N ≫
      S_ast.tMap (tetToW T.toTetrahedralHom L M') (𝟙 N) =
      tetToW T.toTetrahedralHom L (S_ast.tObj M' N) ≫ S_ast.γ L M' N at hp2
    rw [h2 L (S_ast.tObj R M') N] at hp2
    simpa only [Category.assoc] using hp2
  have h4 : ∀ M' : E,
      tetToW T.toTetrahedralHom M' R ≫ S_ast.ε M' = S_ot.tMap (𝟙 M') (S_ast.ε R) ≫ S_ot.ε M' := by
    intro M'
    dsimp [tetToW]
    rw [Category.assoc, S_ast.ε_nat (S_ot.ε M'), ← Category.assoc, T.tet_counit M' R]
  exact ⟨h1, h2, h3, h4⟩

-- Helper: Prop 8.3 bijection maps (with clean non-circular proof of w -> t -> w = id!)
noncomputable def validWOfTetIso {E : Type 1} [Category.{0} E] {R : E}
    {S_ot S_ast : RightMonoidalStruct E R} (T : TetrahedralIso S_ot S_ast) :
    ValidW S_ot S_ast :=
  letI := T.w_isIso
  let h := prove_claim_17 E R S_ot S_ast T
  { w := fun M' N => asIso (tetToW T.toTetrahedralHom M' N)
    w_nat := fun f g => by
      dsimp [tetToW, asIso]
      rw [← Category.assoc, T.t_nat f (𝟙 R) g, Category.assoc, Category.assoc, S_ast.tMap_comp,
        S_ast.tMap_comp, Category.id_comp, Category.comp_id, S_ot.ε_nat f]
    heptagon := fun L M' N => by simpa using h.2.2.1 L M' N
    tetragon := fun M' => by simpa using h.2.2.2 M' }

lemma validW_recover {E : Type 1} [Category.{0} E] {R : E}
    {S_ot S_ast : RightMonoidalStruct E R} (W : ValidW S_ot S_ast) (L N : E) :
    (S_ot.tMap (𝟙 L) (W.w R N).inv ≫ S_ot.γ L R (S_ast.tObj R N) ≫ (W.w (S_ot.tObj L R) N).hom) ≫
      S_ast.tMap (S_ot.ε L) (𝟙 N) = (W.w L N).hom := by
  have hhep := W.heptagon L R N
  have h1 := congrArg (fun k =>
    S_ot.tMap (𝟙 L) (S_ast.tMap (𝟙 R) (S_ast.η N)) ≫ k ≫ S_ast.tMap (S_ast.ε L) (𝟙 N)) hhep
  have hrhs : S_ot.tMap (𝟙 L) (S_ast.tMap (𝟙 R) (S_ast.η N)) ≫
      ((W.w L (S_ast.tObj R N)).hom ≫ S_ast.γ L R N) ≫ S_ast.tMap (S_ast.ε L) (𝟙 N) =
      (W.w L N).hom := by
    rw [← Category.assoc, ← Category.assoc, W.w_nat (𝟙 L) (S_ast.η N), Category.assoc,
      Category.assoc, S_ast.smc4 L N, Category.comp_id]
  have hlhs : S_ot.tMap (𝟙 L) (S_ast.tMap (𝟙 R) (S_ast.η N)) ≫
      (S_ot.tMap (𝟙 L) (S_ast.γ R R N) ≫ S_ot.tMap (𝟙 L) (W.w (S_ast.tObj R R) N).inv ≫
        S_ot.γ L (S_ast.tObj R R) (S_ast.tObj R N) ≫
        (W.w (S_ot.tObj L (S_ast.tObj R R)) N).hom ≫ S_ast.tMap (W.w L R).hom (𝟙 N)) ≫
      S_ast.tMap (S_ast.ε L) (𝟙 N) =
      (S_ot.tMap (𝟙 L) (W.w R N).inv ≫ S_ot.γ L R (S_ast.tObj R N) ≫ (W.w (S_ot.tObj L R) N).hom) ≫
        S_ast.tMap (S_ot.ε L) (𝟙 N) := by
    simp only [Category.assoc]
    rw [S_ast.tMap_comp, Category.id_comp, W.tetragon L, S_ast.tMap_comp_left]
    have hwnat1 := W.w_nat (S_ot.tMap (𝟙 L) (S_ast.ε R)) (𝟙 N)
    rw [S_ast.tMap_id] at hwnat1
    rw [← Category.assoc ((W.w (S_ot.tObj L (S_ast.tObj R R)) N).hom), ← hwnat1]
    simp only [Category.assoc]
    have hγnat := S_ot.γ_nat (𝟙 L) (S_ast.ε R) (𝟙 (S_ast.tObj R N))
    rw [← Category.assoc (S_ot.γ L (S_ast.tObj R R) (S_ast.tObj R N)), ← hγnat]
    have hwnat2 := W.w_inv_nat (S_ast.ε R) (𝟙 N)
    rw [S_ast.tMap_id] at hwnat2
    have hfront : S_ot.tMap (𝟙 L) (S_ast.tMap (𝟙 R) (S_ast.η N)) ≫
        S_ot.tMap (𝟙 L) (S_ast.γ R R N) ≫
        S_ot.tMap (𝟙 L) (W.w (S_ast.tObj R R) N).inv ≫
        S_ot.tMap (𝟙 L) (S_ot.tMap (S_ast.ε R) (𝟙 (S_ast.tObj R N))) =
        S_ot.tMap (𝟙 L) (W.w R N).inv := by
      calc S_ot.tMap (𝟙 L) (S_ast.tMap (𝟙 R) (S_ast.η N)) ≫
            S_ot.tMap (𝟙 L) (S_ast.γ R R N) ≫
            S_ot.tMap (𝟙 L) (W.w (S_ast.tObj R R) N).inv ≫
            S_ot.tMap (𝟙 L) (S_ot.tMap (S_ast.ε R) (𝟙 (S_ast.tObj R N)))
          = S_ot.tMap (𝟙 L) (S_ast.tMap (𝟙 R) (S_ast.η N) ≫ S_ast.γ R R N ≫
              (W.w (S_ast.tObj R R) N).inv ≫ S_ot.tMap (S_ast.ε R) (𝟙 (S_ast.tObj R N))) := by
            rw [S_ot.tMap_comp_right, S_ot.tMap_comp_right, S_ot.tMap_comp_right]
        _ = S_ot.tMap (𝟙 L) ((S_ast.tMap (𝟙 R) (S_ast.η N) ≫ S_ast.γ R R N ≫
              S_ast.tMap (S_ast.ε R) (𝟙 N)) ≫ (W.w R N).inv) := by
            rw [← hwnat2]; simp only [Category.assoc]
        _ = S_ot.tMap (𝟙 L) (W.w R N).inv := by rw [S_ast.smc4 R N, Category.id_comp]
    simp only [← Category.assoc]
    congr 1; congr 1; congr 1
    simpa only [Category.assoc] using hfront
  rw [hlhs, hrhs] at h1
  exact h1

def tetIsoOfValidW {E : Type 1} [Category.{0} E] {R : E}
    {S_ot S_ast : RightMonoidalStruct E R} (W : ValidW S_ot S_ast) :
    TetrahedralIso S_ot S_ast := by
  let tFun : ∀ L M' N : E, S_ot.tObj L (S_ast.tObj M' N) ⟶ S_ast.tObj (S_ot.tObj L M') N :=
    fun L M' N => S_ot.tMap (𝟙 L) (W.w M' N).inv ≫ S_ot.γ L M' (S_ast.tObj R N) ≫ (W.w (S_ot.tObj L M') N).hom
  have hw_recover : ∀ L N : E, tFun L R N ≫ S_ast.tMap (S_ot.ε L) (𝟙 N) = (W.w L N).hom :=
    validW_recover W
  let H : TetrahedralHom S_ot S_ast :=
    { t := tFun
      t_nat := fun f g h => by
        dsimp [tFun]
        rw [← Category.assoc, S_ot.tMap_comp, Category.comp_id, W.w_inv_nat g h,
          show S_ot.tMap f ((W.w _ _).inv ≫ S_ot.tMap g (S_ast.tMap (𝟙 R) h)) =
            S_ot.tMap (𝟙 _) (W.w _ _).inv ≫ S_ot.tMap f (S_ot.tMap g (S_ast.tMap (𝟙 R) h)) by
            rw [S_ot.tMap_comp, Category.id_comp],
          Category.assoc, ← Category.assoc (S_ot.tMap f _),
          S_ot.γ_nat f g (S_ast.tMap (𝟙 R) h), Category.assoc,
          W.w_nat (S_ot.tMap f g) h]
        simp only [Category.assoc]
      p1 := fun K L M' N => by
        dsimp [tFun]
        have hnat1 := W.w_nat (S_ot.γ K L M') (𝟙 N)
        rw [S_ast.tMap_id] at hnat1
        calc S_ot.tMap (𝟙 K) (S_ot.tMap (𝟙 L) (W.w M' N).inv ≫
              S_ot.γ L M' (S_ast.tObj R N) ≫ (W.w (S_ot.tObj L M') N).hom) ≫
            (S_ot.tMap (𝟙 K) (W.w (S_ot.tObj L M') N).inv ≫
              S_ot.γ K (S_ot.tObj L M') (S_ast.tObj R N) ≫
              (W.w (S_ot.tObj K (S_ot.tObj L M')) N).hom) ≫
            S_ast.tMap (S_ot.γ K L M') (𝟙 N)
            = S_ot.tMap (𝟙 K) (S_ot.tMap (𝟙 L) (W.w M' N).inv) ≫
              (S_ot.tMap (𝟙 K) (S_ot.γ L M' (S_ast.tObj R N)) ≫
                S_ot.γ K (S_ot.tObj L M') (S_ast.tObj R N) ≫
                S_ot.tMap (S_ot.γ K L M') (𝟙 (S_ast.tObj R N))) ≫
              (W.w (S_ot.tObj (S_ot.tObj K L) M') N).hom := by
              simp only [Category.assoc]
              rw [← hnat1]
              have hc : S_ot.tMap (𝟙 K) (S_ot.tMap (𝟙 L) (W.w M' N).inv ≫
                  S_ot.γ L M' (S_ast.tObj R N) ≫ (W.w (S_ot.tObj L M') N).hom) ≫
                  S_ot.tMap (𝟙 K) (W.w (S_ot.tObj L M') N).inv =
                  S_ot.tMap (𝟙 K) (S_ot.tMap (𝟙 L) (W.w M' N).inv) ≫
                  S_ot.tMap (𝟙 K) (S_ot.γ L M' (S_ast.tObj R N)) := by
                rw [S_ot.tMap_comp, Category.id_comp, Category.assoc, Category.assoc,
                  Iso.hom_inv_id, Category.comp_id, S_ot.tMap_comp_right]
              rw [← Category.assoc, ← Category.assoc, hc]; simp only [Category.assoc]
          _ = S_ot.tMap (𝟙 K) (S_ot.tMap (𝟙 L) (W.w M' N).inv) ≫
              (S_ot.γ K L (S_ot.tObj M' (S_ast.tObj R N)) ≫
                S_ot.γ (S_ot.tObj K L) M' (S_ast.tObj R N)) ≫
              (W.w (S_ot.tObj (S_ot.tObj K L) M') N).hom := by rw [S_ot.smc1 K L M' (S_ast.tObj R N)]
          _ = S_ot.γ K L (S_ast.tObj M' N) ≫ S_ot.tMap (𝟙 (S_ot.tObj K L)) (W.w M' N).inv ≫
              S_ot.γ (S_ot.tObj K L) M' (S_ast.tObj R N) ≫
              (W.w (S_ot.tObj (S_ot.tObj K L) M') N).hom := by
              have hγ := S_ot.γ_nat (𝟙 K) (𝟙 L) (W.w M' N).inv
              rw [S_ot.tMap_id] at hγ
              rw [← Category.assoc (S_ot.tMap (𝟙 K) _), ← Category.assoc (S_ot.tMap (𝟙 K) _), hγ]
              simp only [Category.assoc]
      p2 := fun K L M' N => by
        dsimp [tFun]
        have hhepL := W.heptagon L M' N
        have hhepKL := W.heptagon (S_ot.tObj K L) M' N
        have hcancelL : S_ast.γ L M' N ≫ (W.w (S_ast.tObj L M') N).inv ≫
            S_ot.tMap (W.w L M').inv (𝟙 (S_ast.tObj R N)) =
            (W.w L (S_ast.tObj M' N)).inv ≫ S_ot.tMap (𝟙 L) (S_ast.γ R M' N) ≫
            S_ot.tMap (𝟙 L) (W.w (S_ast.tObj R M') N).inv ≫ S_ot.γ L (S_ast.tObj R M') (S_ast.tObj R N) := by
          have ha := congrArg (fun k =>
            (W.w L (S_ast.tObj M' N)).inv ≫ k ≫
            (W.w (S_ast.tObj L M') N).inv ≫ S_ot.tMap (W.w L M').inv (𝟙 (S_ast.tObj R N))) hhepL
          simp only [Category.assoc] at ha ⊢
          rw [← Category.assoc (W.w L (S_ast.tObj M' N)).inv (W.w L (S_ast.tObj M' N)).hom,
            Iso.inv_hom_id, Category.id_comp] at ha
          have hb : (W.w (S_ot.tObj L (S_ast.tObj R M')) N).hom ≫
              S_ast.tMap (W.w L M').hom (𝟙 N) ≫ (W.w (S_ast.tObj L M') N).inv ≫
              S_ot.tMap (W.w L M').inv (𝟙 (S_ast.tObj R N)) = 𝟙 _ := by
            have hn := W.w_inv_nat (W.w L M').hom (𝟙 N)
            rw [S_ast.tMap_id] at hn
            rw [← Category.assoc (S_ast.tMap (W.w L M').hom (𝟙 N)), hn,
              Category.assoc, S_ot.tMap_comp, Iso.hom_inv_id, Category.id_comp,
              S_ot.tMap_id, Category.comp_id, Iso.hom_inv_id]
          rw [hb, Category.comp_id] at ha
          exact ha.symm
        -- Now follow paper lines 1708-1719
        calc S_ot.tMap (𝟙 K) (S_ast.γ L M' N) ≫
              (S_ot.tMap (𝟙 K) (W.w (S_ast.tObj L M') N).inv ≫
                S_ot.γ K (S_ast.tObj L M') (S_ast.tObj R N) ≫
                (W.w (S_ot.tObj K (S_ast.tObj L M')) N).hom) ≫
              S_ast.tMap (S_ot.tMap (𝟙 K) (W.w L M').inv ≫ S_ot.γ K L (S_ast.tObj R M') ≫
                (W.w (S_ot.tObj K L) M').hom) (𝟙 N)
            = S_ot.tMap (𝟙 K) (S_ast.γ L M' N ≫ (W.w (S_ast.tObj L M') N).inv ≫
                S_ot.tMap (W.w L M').inv (𝟙 (S_ast.tObj R N))) ≫
              S_ot.γ K (S_ot.tObj L (S_ast.tObj R M')) (S_ast.tObj R N) ≫
              S_ot.tMap (S_ot.γ K L (S_ast.tObj R M')) (𝟙 (S_ast.tObj R N)) ≫
              (W.w (S_ot.tObj (S_ot.tObj K L) (S_ast.tObj R M')) N).hom ≫
              S_ast.tMap (W.w (S_ot.tObj K L) M').hom (𝟙 N) := by
              have hs1 : S_ast.tMap (S_ot.tMap (𝟙 K) (W.w L M').inv ≫
                  S_ot.γ K L (S_ast.tObj R M') ≫ (W.w (S_ot.tObj K L) M').hom) (𝟙 N) =
                  S_ast.tMap (S_ot.tMap (𝟙 K) (W.w L M').inv) (𝟙 N) ≫
                  S_ast.tMap (S_ot.γ K L (S_ast.tObj R M')) (𝟙 N) ≫
                  S_ast.tMap (W.w (S_ot.tObj K L) M').hom (𝟙 N) := by
                rw [S_ast.tMap_comp_left, S_ast.tMap_comp_left]
              rw [hs1]
              have hn1 := W.w_nat (S_ot.tMap (𝟙 K) (W.w L M').inv) (𝟙 N)
              have hn2 := W.w_nat (S_ot.γ K L (S_ast.tObj R M')) (𝟙 N)
              rw [S_ast.tMap_id] at hn1 hn2
              simp only [Category.assoc]
              rw [← Category.assoc (W.w (S_ot.tObj K (S_ast.tObj L M')) N).hom, ← hn1,
                Category.assoc, ← Category.assoc (W.w (S_ot.tObj K (S_ot.tObj L (S_ast.tObj R M'))) N).hom,
                ← hn2]
              have hγ := S_ot.γ_nat (𝟙 K) (W.w L M').inv (𝟙 (S_ast.tObj R N))
              rw [← Category.assoc (S_ot.γ K (S_ast.tObj L M') (S_ast.tObj R N)), ← hγ,
                S_ot.tMap_comp_right, S_ot.tMap_comp_right]
              simp only [Category.assoc]
          _ = S_ot.tMap (𝟙 K) (W.w L (S_ast.tObj M' N)).inv ≫
              S_ot.tMap (𝟙 K) (S_ot.tMap (𝟙 L) (S_ast.γ R M' N)) ≫
              S_ot.tMap (𝟙 K) (S_ot.tMap (𝟙 L) (W.w (S_ast.tObj R M') N).inv) ≫
              (S_ot.tMap (𝟙 K) (S_ot.γ L (S_ast.tObj R M') (S_ast.tObj R N)) ≫
                S_ot.γ K (S_ot.tObj L (S_ast.tObj R M')) (S_ast.tObj R N) ≫
                S_ot.tMap (S_ot.γ K L (S_ast.tObj R M')) (𝟙 (S_ast.tObj R N))) ≫
              (W.w (S_ot.tObj (S_ot.tObj K L) (S_ast.tObj R M')) N).hom ≫
              S_ast.tMap (W.w (S_ot.tObj K L) M').hom (𝟙 N) := by
              rw [hcancelL, S_ot.tMap_comp_right, S_ot.tMap_comp_right, S_ot.tMap_comp_right]
              simp only [Category.assoc]
          _ = S_ot.tMap (𝟙 K) (W.w L (S_ast.tObj M' N)).inv ≫
              S_ot.tMap (𝟙 K) (S_ot.tMap (𝟙 L) (S_ast.γ R M' N)) ≫
              S_ot.tMap (𝟙 K) (S_ot.tMap (𝟙 L) (W.w (S_ast.tObj R M') N).inv) ≫
              (S_ot.γ K L (S_ot.tObj (S_ast.tObj R M') (S_ast.tObj R N)) ≫
                S_ot.γ (S_ot.tObj K L) (S_ast.tObj R M') (S_ast.tObj R N)) ≫
              (W.w (S_ot.tObj (S_ot.tObj K L) (S_ast.tObj R M')) N).hom ≫
              S_ast.tMap (W.w (S_ot.tObj K L) M').hom (𝟙 N) := by
              rw [S_ot.smc1 K L (S_ast.tObj R M') (S_ast.tObj R N)]
          _ = S_ot.tMap (𝟙 K) (W.w L (S_ast.tObj M' N)).inv ≫
              S_ot.γ K L (S_ast.tObj R (S_ast.tObj M' N)) ≫
              (S_ot.tMap (𝟙 (S_ot.tObj K L)) (S_ast.γ R M' N) ≫
                S_ot.tMap (𝟙 (S_ot.tObj K L)) (W.w (S_ast.tObj R M') N).inv ≫
                S_ot.γ (S_ot.tObj K L) (S_ast.tObj R M') (S_ast.tObj R N) ≫
                (W.w (S_ot.tObj (S_ot.tObj K L) (S_ast.tObj R M')) N).hom ≫
                S_ast.tMap (W.w (S_ot.tObj K L) M').hom (𝟙 N)) := by
              have hγ1 := S_ot.γ_nat (𝟙 K) (𝟙 L) (S_ast.γ R M' N ≫ (W.w (S_ast.tObj R M') N).inv)
              rw [S_ot.tMap_id] at hγ1
              have hcombine : S_ot.tMap (𝟙 K) (S_ot.tMap (𝟙 L) (S_ast.γ R M' N)) ≫
                  S_ot.tMap (𝟙 K) (S_ot.tMap (𝟙 L) (W.w (S_ast.tObj R M') N).inv) =
                  S_ot.tMap (𝟙 K) (S_ot.tMap (𝟙 L) (S_ast.γ R M' N ≫ (W.w (S_ast.tObj R M') N).inv)) := by
                rw [S_ot.tMap_comp_right, S_ot.tMap_comp_right]
              simp only [Category.assoc]
              congr 1
              rw [← Category.assoc (S_ot.tMap (𝟙 K) _), hcombine,
                ← Category.assoc (S_ot.tMap (𝟙 K) _), hγ1, S_ot.tMap_comp_right]
              simp only [Category.assoc]
          _ = (S_ot.tMap (𝟙 K) (W.w L (S_ast.tObj M' N)).inv ≫
              S_ot.γ K L (S_ast.tObj R (S_ast.tObj M' N)) ≫
              (W.w (S_ot.tObj K L) (S_ast.tObj M' N)).hom) ≫ S_ast.γ (S_ot.tObj K L) M' N := by
              rw [hhepKL]; simp only [Category.assoc]
      tet_unit := fun M' N => by
        dsimp [tFun]
        rw [← Category.assoc, ← S_ot.η_nat (W.w M' N).inv, Category.assoc, ← Category.assoc (S_ot.η _),
          S_ot.smc2 M' (S_ast.tObj R N)]
        have hnat := W.w_nat (S_ot.η M') (𝟙 N)
        rw [S_ast.tMap_id] at hnat
        rw [hnat, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      tet_counit := fun M' N => by
        dsimp [tFun]
        rw [Category.assoc, Category.assoc, W.tetragon (S_ot.tObj M' N),
          show S_ot.tMap (𝟙 (S_ot.tObj M' N)) (S_ast.ε R) =
            S_ot.tMap (S_ot.tMap (𝟙 M') (𝟙 N)) (S_ast.ε R) by rw [S_ot.tMap_id],
          ← Category.assoc (S_ot.γ M' N (S_ast.tObj R R)),
          ← S_ot.γ_nat (𝟙 M') (𝟙 N) (S_ast.ε R), Category.assoc, S_ot.smc3 M' N,
          ← Category.assoc, S_ot.tMap_comp, Category.id_comp,
          S_ot.tMap_comp, Category.id_comp, Category.assoc, ← W.tetragon N,
          ← Category.assoc, Iso.inv_hom_id, Category.id_comp] }
  refine ⟨H, fun M' N => ?_⟩
  change IsIso (tFun M' R N ≫ S_ast.tMap (S_ot.ε M') (𝟙 N))
  rw [hw_recover M' N]
  infer_instance

-- Claim 18: Proposition 8.3
def claim_18 : Prop :=
  ∀ (E : Type 1) [Category.{0} E] (R : E) (S_ot S_ast : RightMonoidalStruct E R),
    ∃ (e : TetrahedralIso S_ot S_ast ≃ ValidW S_ot S_ast),
      (∀ (T : TetrahedralIso S_ot S_ast) (M' N : E),
        ((e T).w M' N).hom = T.t M' R N ≫ S_ast.tMap (S_ot.ε M') (𝟙 N)) ∧
      (∀ (W : ValidW S_ot S_ast) (L M' N : E),
        (e.symm W).t L M' N =
          S_ot.tMap (𝟙 L) (W.w M' N).inv ≫ S_ot.γ L M' (S_ast.tObj R N) ≫ (W.w (S_ot.tObj L M') N).hom)

theorem prove_claim_18 : claim_18 := by
  intro E _ R S_ot S_ast
  refine ⟨⟨validWOfTetIso, tetIsoOfValidW, ?_, ?_⟩, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  · intro T
    apply TetrahedralIso.ext
    funext L M' N
    exact ((prove_claim_17 E R S_ot S_ast T).2.1 L M' N).symm
  · intro W
    apply ValidW.ext
    intro M' N
    exact validW_recover W M' N

-- Helper: fusion operator for T = canonicalMonad S_ast from ValidW (Lemma 8.4)
def fusionOfValidW {E : Type 1} [Category.{0} E] {R : E}
    {S_ot S_ast : RightMonoidalStruct E R} (W : ValidW S_ot S_ast) :
    FusionOpStruct S_ot (canonicalMonad S_ast) := by
  let T := canonicalMonad S_ast
  have hwRN : ∀ N : E, S_ot.η (S_ast.tObj R N) ≫ (W.w R N).hom = 𝟙 (S_ast.tObj R N) := by
    intro N
    have h1 := (prove_claim_17 E R S_ot S_ast (tetIsoOfValidW W)).1 N
    have h2 : tetToW (tetIsoOfValidW W).toTetrahedralHom R N = (W.w R N).hom :=
      validW_recover W R N
    rwa [h2] at h1
  have hwRN_inv : ∀ N : E, S_ot.η (S_ast.tObj R N) = (W.w R N).inv := by
    intro N
    rw [← Category.comp_id (S_ot.η _), ← (W.w R N).hom_inv_id, ← Category.assoc, hwRN N,
      Category.id_comp]
  refine
    { h := fun M' N => S_ast.tMap (𝟙 R) (W.w M' N).hom ≫ S_ast.γ R M' N ≫ (W.w (S_ast.tObj R M') N).inv
      h_nat := fun f g => by
        dsimp [canonicalMonad, RightMonoidalStruct.leftTensor]
        rw [← Category.assoc, S_ast.tMap_comp, Category.id_comp, W.w_nat f g,
          S_ast.tMap_comp_right, Category.assoc, ← Category.assoc (S_ast.tMap (𝟙 R) (S_ast.tMap f g)),
          S_ast.γ_nat (𝟙 R) f g, Category.assoc, W.w_inv_nat (S_ast.tMap (𝟙 R) f) g]
        simp only [Category.assoc]
      O0 := S_ast.ε R
      h0 := fun M' N => by
        dsimp [canonicalMonad, RightMonoidalStruct.leftTensor, canonicalMu]
        have hkey : ∀ X : E,
            S_ot.tMap (𝟙 X) (S_ast.γ R R N ≫ S_ast.tMap (S_ast.ε R) (𝟙 N)) ≫ (W.w X N).hom =
            (W.w X (S_ast.tObj R N)).hom ≫ S_ast.γ X R N ≫ S_ast.tMap (S_ast.ε X) (𝟙 N) := by
          intro X
          have hhep := congrArg (fun k => k ≫ S_ast.tMap (S_ast.ε X) (𝟙 N)) (W.heptagon X R N)
          simp only [Category.assoc] at hhep
          rw [S_ast.tMap_comp, Category.id_comp, W.tetragon X, S_ast.tMap_comp_left] at hhep
          have hwn1 := W.w_nat (S_ot.tMap (𝟙 X) (S_ast.ε R)) (𝟙 N)
          have hwn2 := W.w_nat (S_ot.ε X) (𝟙 N)
          rw [S_ast.tMap_id] at hwn1 hwn2
          rw [← Category.assoc ((W.w (S_ot.tObj X (S_ast.tObj R R)) N).hom), ← hwn1,
            Category.assoc, ← hwn2] at hhep
          have hγ := S_ot.γ_nat (𝟙 X) (S_ast.ε R) (𝟙 (S_ast.tObj R N))
          rw [← Category.assoc (S_ot.γ X (S_ast.tObj R R) (S_ast.tObj R N)), ← hγ] at hhep
          simp only [Category.assoc] at hhep
          have hwinv := W.w_inv_nat (S_ast.ε R) (𝟙 N)
          rw [S_ast.tMap_id] at hwinv
          rw [← Category.assoc (S_ot.tMap (𝟙 X) (W.w (S_ast.tObj R R) N).inv),
            S_ot.tMap_comp, Category.id_comp, ← hwinv, S_ot.tMap_comp_right, Category.assoc,
            ← Category.assoc (S_ot.tMap (𝟙 X) (S_ast.γ R R N)), S_ot.tMap_comp, Category.id_comp] at hhep
          rw [← hwRN_inv N,
            ← Category.assoc (S_ot.γ X R (S_ast.tObj R N)) (S_ot.tMap (S_ot.ε X) (𝟙 (S_ast.tObj R N))),
            ← Category.assoc (S_ot.tMap (𝟙 X) (S_ot.η (S_ast.tObj R N))),
            S_ot.smc4 X (S_ast.tObj R N), Category.id_comp] at hhep
          exact hhep
        rw [← Category.assoc (S_ast.tMap (𝟙 R) (S_ot.tMap (𝟙 M') _)), S_ast.tMap_comp, Category.id_comp,
          hkey M', S_ast.tMap_comp_right, S_ast.tMap_comp_right]
        rw [← cancel_mono (W.w (S_ast.tObj R M') N).hom]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rw [hkey (S_ast.tObj R M'), ← Category.assoc (W.w (S_ast.tObj R M') (S_ast.tObj R N)).inv,
          Iso.inv_hom_id, Category.id_comp]
        congr 1
        rw [← Category.assoc (S_ast.γ R M' (S_ast.tObj R N)), ← S_ast.smc1 R M' R N,
          Category.assoc, Category.assoc, S_ast.tMap_comp, Category.id_comp,
          S_ast.smc3 R M', ← S_ast.γ_nat (𝟙 R) (S_ast.ε M') (𝟙 N)]
      h1 := fun L M' N => by
        dsimp [canonicalMonad, RightMonoidalStruct.leftTensor]
        have hhepL := W.heptagon L M' N
        have hhepTL := W.heptagon (S_ast.tObj R L) M' N
        have hhepTL_inv :
            (W.w (S_ast.tObj R L) (S_ast.tObj M' N)).hom ≫ S_ast.γ (S_ast.tObj R L) M' N ≫
              S_ast.tMap (W.w (S_ast.tObj R L) M').inv (𝟙 N) ≫
              (W.w (S_ot.tObj (S_ast.tObj R L) (S_ast.tObj R M')) N).inv =
            S_ot.tMap (𝟙 (S_ast.tObj R L)) (S_ast.γ R M' N) ≫
              S_ot.tMap (𝟙 (S_ast.tObj R L)) (W.w (S_ast.tObj R M') N).inv ≫
              S_ot.γ (S_ast.tObj R L) (S_ast.tObj R M') (S_ast.tObj R N) := by
          have h1 := congrArg (fun k => k ≫ S_ast.tMap (W.w (S_ast.tObj R L) M').inv (𝟙 N) ≫
            (W.w (S_ot.tObj (S_ast.tObj R L) (S_ast.tObj R M')) N).inv) hhepTL
          have hcancel : S_ast.tMap (W.w (S_ast.tObj R L) M').hom (𝟙 N) ≫
              S_ast.tMap (W.w (S_ast.tObj R L) M').inv (𝟙 N) = 𝟙 _ := by
            rw [S_ast.tMap_comp, Iso.hom_inv_id, Category.id_comp, S_ast.tMap_id]
          simp only [Category.assoc] at h1 ⊢
          rw [← Category.assoc (S_ast.tMap (W.w (S_ast.tObj R L) M').hom (𝟙 N)), hcancel,
            Category.id_comp, Iso.hom_inv_id, Category.comp_id] at h1
          exact h1.symm
        calc S_ast.tMap (𝟙 R) (S_ot.tMap (𝟙 L) (S_ast.tMap (𝟙 R) (W.w M' N).hom ≫
              S_ast.γ R M' N ≫ (W.w (S_ast.tObj R M') N).inv)) ≫
            S_ast.tMap (𝟙 R) (S_ot.γ L (S_ast.tObj R M') (S_ast.tObj R N)) ≫
            (S_ast.tMap (𝟙 R) (W.w (S_ot.tObj L (S_ast.tObj R M')) N).hom ≫
              S_ast.γ R (S_ot.tObj L (S_ast.tObj R M')) N ≫
              (W.w (S_ast.tObj R (S_ot.tObj L (S_ast.tObj R M'))) N).inv) ≫
            S_ot.tMap (S_ast.tMap (𝟙 R) (W.w L M').hom ≫ S_ast.γ R L M' ≫
              (W.w (S_ast.tObj R L) M').inv) (𝟙 (S_ast.tObj R N))
            = S_ast.tMap (𝟙 R) (S_ot.tMap (𝟙 L) (S_ast.tMap (𝟙 R) (W.w M' N).hom)) ≫
              S_ast.tMap (𝟙 R) (S_ot.tMap (𝟙 L) (S_ast.γ R M' N) ≫
                S_ot.tMap (𝟙 L) (W.w (S_ast.tObj R M') N).inv ≫
                S_ot.γ L (S_ast.tObj R M') (S_ast.tObj R N) ≫
                (W.w (S_ot.tObj L (S_ast.tObj R M')) N).hom ≫
                S_ast.tMap (W.w L M').hom (𝟙 N)) ≫
              S_ast.γ R (S_ast.tObj L M') N ≫
              S_ast.tMap (S_ast.γ R L M') (𝟙 N) ≫
              (W.w (S_ast.tObj (S_ast.tObj R L) M') N).inv ≫
              S_ot.tMap (W.w (S_ast.tObj R L) M').inv (𝟙 (S_ast.tObj R N)) := by
              have hinv1 := W.w_inv_nat (S_ast.tMap (𝟙 R) (W.w L M').hom) (𝟙 N)
              have hinv2 := W.w_inv_nat (S_ast.γ R L M') (𝟙 N)
              rw [S_ast.tMap_id] at hinv1 hinv2
              have hsplit : S_ot.tMap (S_ast.tMap (𝟙 R) (W.w L M').hom ≫ S_ast.γ R L M' ≫
                  (W.w (S_ast.tObj R L) M').inv) (𝟙 (S_ast.tObj R N)) =
                  S_ot.tMap (S_ast.tMap (𝟙 R) (W.w L M').hom) (𝟙 (S_ast.tObj R N)) ≫
                  S_ot.tMap (S_ast.γ R L M') (𝟙 (S_ast.tObj R N)) ≫
                  S_ot.tMap (W.w (S_ast.tObj R L) M').inv (𝟙 (S_ast.tObj R N)) := by
                rw [S_ot.tMap_comp_left, S_ot.tMap_comp_left]
              rw [hsplit]
              simp only [Category.assoc]
              rw [← Category.assoc (W.w (S_ast.tObj R (S_ot.tObj L (S_ast.tObj R M'))) N).inv,
                ← hinv1, Category.assoc,
                ← Category.assoc (W.w (S_ast.tObj R (S_ast.tObj L M')) N).inv, ← hinv2]
              have hγ := S_ast.γ_nat (𝟙 R) (W.w L M').hom (𝟙 N)
              rw [← Category.assoc (S_ast.γ R (S_ot.tObj L (S_ast.tObj R M')) N), ← hγ]
              simp only [S_ot.tMap_comp_right, S_ast.tMap_comp_right, Category.assoc]
          _ = S_ast.tMap (𝟙 R) (S_ot.tMap (𝟙 L) (S_ast.tMap (𝟙 R) (W.w M' N).hom)) ≫
              S_ast.tMap (𝟙 R) ((W.w L (S_ast.tObj M' N)).hom ≫ S_ast.γ L M' N) ≫
              S_ast.γ R (S_ast.tObj L M') N ≫ S_ast.tMap (S_ast.γ R L M') (𝟙 N) ≫
              (W.w (S_ast.tObj (S_ast.tObj R L) M') N).inv ≫
              S_ot.tMap (W.w (S_ast.tObj R L) M').inv (𝟙 (S_ast.tObj R N)) := by
              rw [hhepL]
          _ = S_ast.tMap (𝟙 R) (S_ot.tMap (𝟙 L) (S_ast.tMap (𝟙 R) (W.w M' N).hom)) ≫
              S_ast.tMap (𝟙 R) (W.w L (S_ast.tObj M' N)).hom ≫
              (S_ast.tMap (𝟙 R) (S_ast.γ L M' N) ≫ S_ast.γ R (S_ast.tObj L M') N ≫
                S_ast.tMap (S_ast.γ R L M') (𝟙 N)) ≫
              (W.w (S_ast.tObj (S_ast.tObj R L) M') N).inv ≫
              S_ot.tMap (W.w (S_ast.tObj R L) M').inv (𝟙 (S_ast.tObj R N)) := by
              rw [S_ast.tMap_comp_right]
              simp only [Category.assoc]
          _ = S_ast.tMap (𝟙 R) (S_ot.tMap (𝟙 L) (S_ast.tMap (𝟙 R) (W.w M' N).hom)) ≫
              S_ast.tMap (𝟙 R) (W.w L (S_ast.tObj M' N)).hom ≫
              S_ast.γ R L (S_ast.tObj M' N) ≫
              (W.w (S_ast.tObj R L) (S_ast.tObj M' N)).inv ≫
              ((W.w (S_ast.tObj R L) (S_ast.tObj M' N)).hom ≫ S_ast.γ (S_ast.tObj R L) M' N ≫
                S_ast.tMap (W.w (S_ast.tObj R L) M').inv (𝟙 N) ≫
                (W.w (S_ot.tObj (S_ast.tObj R L) (S_ast.tObj R M')) N).inv) := by
              rw [S_ast.smc1 R L M' N]
              have hinv := W.w_inv_nat (W.w (S_ast.tObj R L) M').inv (𝟙 N)
              rw [S_ast.tMap_id] at hinv
              simp only [Category.assoc]
              congr 1; congr 1; congr 1
              rw [← Category.assoc (W.w (S_ast.tObj R L) (S_ast.tObj M' N)).inv, Iso.inv_hom_id,
                Category.id_comp, ← hinv]
          _ = S_ast.tMap (𝟙 R) (S_ot.tMap (𝟙 L) (S_ast.tMap (𝟙 R) (W.w M' N).hom)) ≫
              (S_ast.tMap (𝟙 R) (W.w L (S_ast.tObj M' N)).hom ≫
                S_ast.γ R L (S_ast.tObj M' N) ≫ (W.w (S_ast.tObj R L) (S_ast.tObj M' N)).inv) ≫
              S_ot.tMap (𝟙 (S_ast.tObj R L)) (S_ast.γ R M' N) ≫
              S_ot.tMap (𝟙 (S_ast.tObj R L)) (W.w (S_ast.tObj R M') N).inv ≫
              S_ot.γ (S_ast.tObj R L) (S_ast.tObj R M') (S_ast.tObj R N) := by
              rw [hhepTL_inv]; simp only [Category.assoc]
          _ = (S_ast.tMap (𝟙 R) (W.w L (S_ot.tObj M' (S_ast.tObj R N))).hom ≫
                S_ast.γ R L (S_ot.tObj M' (S_ast.tObj R N)) ≫
                (W.w (S_ast.tObj R L) (S_ot.tObj M' (S_ast.tObj R N))).inv) ≫
              S_ot.tMap (𝟙 (S_ast.tObj R L)) (S_ast.tMap (𝟙 R) (W.w M' N).hom ≫
                S_ast.γ R M' N ≫ (W.w (S_ast.tObj R M') N).inv) ≫
              S_ot.γ (S_ast.tObj R L) (S_ast.tObj R M') (S_ast.tObj R N) := by
              have hwn1 := W.w_nat (𝟙 L) (W.w M' N).hom
              have hγ := S_ast.γ_nat (𝟙 R) (𝟙 L) (W.w M' N).hom
              have hwn2 := W.w_inv_nat (𝟙 (S_ast.tObj R L)) (W.w M' N).hom
              rw [S_ast.tMap_id] at hγ
              simp only [S_ot.tMap_comp_right, Category.assoc]
              rw [← Category.assoc (S_ast.tMap (𝟙 R) (S_ot.tMap (𝟙 L) _)),
                S_ast.tMap_comp, Category.id_comp, hwn1, S_ast.tMap_comp_right,
                Category.assoc,
                ← Category.assoc (S_ast.tMap (𝟙 R) (S_ast.tMap (𝟙 L) (W.w M' N).hom)), hγ,
                Category.assoc, ← Category.assoc (S_ast.tMap (𝟙 (S_ast.tObj R L)) (W.w M' N).hom),
                hwn2]
              simp only [Category.assoc]
      h2 := fun M' N => by
        dsimp [canonicalMonad, RightMonoidalStruct.leftTensor]
        rw [← Category.assoc, ← S_ast.η_nat (W.w M' N).hom, Category.assoc,
          ← Category.assoc (S_ast.η (S_ast.tObj M' N)), S_ast.smc2 M' N]
        have hinv := W.w_inv_nat (S_ast.η M') (𝟙 N)
        rw [S_ast.tMap_id] at hinv
        rw [hinv, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      h3 := fun N => by
        dsimp [canonicalMonad, RightMonoidalStruct.leftTensor, canonicalMu]
        simp only [Category.assoc]
        rw [← Category.assoc (S_ast.tMap (𝟙 R) (S_ot.η (S_ast.tObj R N))), S_ast.tMap_comp,
          Category.id_comp, hwRN N, S_ast.tMap_id, Category.id_comp]
        have hinv := W.w_inv_nat (S_ast.ε R) (𝟙 N)
        rw [S_ast.tMap_id] at hinv
        rw [← hinv, ← hwRN_inv N]
      h4 := fun M' => by
        dsimp [canonicalMonad, RightMonoidalStruct.leftTensor]
        rw [Category.assoc, Category.assoc, ← W.tetragon (S_ast.tObj R M'),
          ← Category.assoc (W.w (S_ast.tObj R M') R).inv, Iso.inv_hom_id, Category.id_comp,
          S_ast.smc3 R M', S_ast.tMap_comp, Category.id_comp, W.tetragon M',
          S_ast.tMap_comp, Category.id_comp]
      h5 := fun M' N => by
        dsimp [canonicalMonad, RightMonoidalStruct.leftTensor, canonicalMu]
        have hinv := W.w_inv_nat (canonicalMu S_ast M') (𝟙 N)
        rw [S_ast.tMap_id] at hinv
        calc S_ast.tMap (𝟙 R) (S_ast.tMap (𝟙 R) (W.w M' N).hom ≫ S_ast.γ R M' N ≫
              (W.w (S_ast.tObj R M') N).inv) ≫
            (S_ast.tMap (𝟙 R) (W.w (S_ast.tObj R M') N).hom ≫ S_ast.γ R (S_ast.tObj R M') N ≫
              (W.w (S_ast.tObj R (S_ast.tObj R M')) N).inv) ≫
            S_ot.tMap (S_ast.γ R R M' ≫ S_ast.tMap (S_ast.ε R) (𝟙 M')) (𝟙 (S_ast.tObj R N))
            = S_ast.tMap (𝟙 R) (S_ast.tMap (𝟙 R) (W.w M' N).hom) ≫
              (S_ast.tMap (𝟙 R) (S_ast.γ R M' N) ≫ S_ast.γ R (S_ast.tObj R M') N ≫
                S_ast.tMap (S_ast.γ R R M') (𝟙 N)) ≫
              S_ast.tMap (S_ast.tMap (S_ast.ε R) (𝟙 M')) (𝟙 N) ≫
              (W.w (S_ast.tObj R M') N).inv := by
              dsimp [canonicalMu] at hinv
              simp only [Category.assoc]
              rw [← hinv, S_ast.tMap_comp_left]
              have hc : S_ast.tMap (𝟙 R) (S_ast.tMap (𝟙 R) (W.w M' N).hom ≫ S_ast.γ R M' N ≫
                  (W.w (S_ast.tObj R M') N).inv) ≫
                  S_ast.tMap (𝟙 R) (W.w (S_ast.tObj R M') N).hom =
                  S_ast.tMap (𝟙 R) (S_ast.tMap (𝟙 R) (W.w M' N).hom) ≫
                  S_ast.tMap (𝟙 R) (S_ast.γ R M' N) := by
                rw [S_ast.tMap_comp, Category.id_comp, Category.assoc, Category.assoc,
                  Iso.inv_hom_id, Category.comp_id, S_ast.tMap_comp_right]
              rw [← Category.assoc (S_ast.tMap (𝟙 R) (S_ast.tMap (𝟙 R) (W.w M' N).hom ≫ _)), hc]
              simp only [Category.assoc]
          _ = S_ast.tMap (𝟙 R) (S_ast.tMap (𝟙 R) (W.w M' N).hom) ≫
              S_ast.γ R R (S_ast.tObj M' N) ≫
              (S_ast.γ (S_ast.tObj R R) M' N ≫ S_ast.tMap (S_ast.tMap (S_ast.ε R) (𝟙 M')) (𝟙 N)) ≫
              (W.w (S_ast.tObj R M') N).inv := by
              rw [S_ast.smc1 R R M' N]; simp only [Category.assoc]
          _ = (S_ast.tMap (𝟙 R) (S_ast.tMap (𝟙 R) (W.w M' N).hom) ≫
                S_ast.γ R R (S_ast.tObj M' N) ≫ S_ast.tMap (S_ast.ε R) (𝟙 (S_ast.tObj M' N))) ≫
              S_ast.γ R M' N ≫ (W.w (S_ast.tObj R M') N).inv := by
              have hγ := S_ast.γ_nat (S_ast.ε R) (𝟙 M') (𝟙 N)
              rw [S_ast.tMap_id] at hγ
              rw [← hγ]; simp only [Category.assoc]
          _ = (S_ast.γ R R (S_ot.tObj M' (S_ast.tObj R N)) ≫
                S_ast.tMap (S_ast.ε R) (𝟙 (S_ot.tObj M' (S_ast.tObj R N)))) ≫
              S_ast.tMap (𝟙 R) (W.w M' N).hom ≫ S_ast.γ R M' N ≫ (W.w (S_ast.tObj R M') N).inv := by
              have hmu_nat := (canonicalMonad S_ast).μ.naturality (W.w M' N).hom
              dsimp [canonicalMonad, RightMonoidalStruct.leftTensor, canonicalMu] at hmu_nat
              rw [hmu_nat]
              simp only [Category.assoc]
      h6 := S_ast.smc5 }

-- Claim 19: Lemma 8.4
def claim_19 : Prop :=
  ∀ (E : Type 1) [Category.{0} E] (R : E) (S_ot S_ast : RightMonoidalStruct E R)
    (W : ValidW S_ot S_ast),
    ∃ F : FusionOpStruct S_ot (canonicalMonad S_ast),
      (∀ M' N : E, F.h M' N =
        S_ast.tMap (𝟙 R) (W.w M' N).hom ≫ S_ast.γ R M' N ≫ (W.w (S_ast.tObj R M') N).inv) ∧
      F.O0 = S_ast.ε R

theorem prove_claim_19 : claim_19 := by
  intro E _ R S_ot S_ast W
  exact ⟨fusionOfValidW W, fun _ _ => rfl, rfl⟩

-- Claim 20: Proposition 8.5
def claim_20 : Prop :=
  ∀ (E : Type 1) [Category.{0} E] (R : E) (S_ot S_ast : RightMonoidalStruct E R),
    S_ot.IsOrdinaryMonoidal →
    ∀ W : ValidW S_ot S_ast,
    ∃ B : OpmonoidalMonadStruct S_ot (canonicalMonad S_ast),
      (∀ M' N : E, B.O2 M' N =
        S_ast.tMap (𝟙 R) (S_ot.tMap (𝟙 M') (S_ast.η N)) ≫
        S_ast.tMap (𝟙 R) (W.w M' N).hom ≫ S_ast.γ R M' N ≫ (W.w (S_ast.tObj R M') N).inv) ∧
      B.O0 = S_ast.ε R

theorem prove_claim_20 : claim_20 := by
  intro E _ R S_ot S_ast _ W
  exact ⟨opmonOfFusion (fusionOfValidW W), fun _ _ => rfl, rfl⟩

-- Twist isomorphism (Definition 2.4) and representability (Definition 7.3)
structure TwistIso {E : Type 1} [Category.{0} E] {R : E}
    (S S' : RightMonoidalStruct E R) : Type 1 where
  v : ∀ M' N : E, S.tObj M' N ≅ S'.tObj M' N
  v_nat : ∀ {M₁ M₂ N₁ N₂ : E} (f : M₁ ⟶ M₂) (g : N₁ ⟶ N₂),
    S.tMap f g ≫ (v M₂ N₂).hom = (v M₁ N₁).hom ≫ S'.tMap f g
  twist1 : ∀ L M' N : E,
    S.γ L M' N ≫ S.tMap (v L M').hom (𝟙 N) ≫ (v (S'.tObj L M') N).hom =
      S.tMap (𝟙 L) (v M' N).hom ≫ (v L (S'.tObj M' N)).hom ≫ S'.γ L M' N
  twist2 : ∀ N : E, S.η N ≫ (v R N).hom = S'.η N
  twist3 : ∀ M' : E, (v M' R).hom ≫ S'.ε M' = S.ε M'

def IsRepresentable {E : Type 1} [Category.{0} E] {R : E}
    (S_ot S_ast : RightMonoidalStruct E R) : Prop :=
  ∃ (O : CategoryTheory.Monad E) (B : OpmonoidalMonadStruct S_ot O),
    Nonempty (TwistIso (bimonadInduced S_ot O B) S_ast)

-- Claim 21: Theorem 8.6 (Representability Theorem)
def claim_21 : Prop :=
  ∀ (E : Type 1) [Category.{0} E] (R : E) (S_ot S_ast : RightMonoidalStruct E R),
    S_ot.IsOrdinaryMonoidal →
    (IsRepresentable S_ot S_ast ↔ Nonempty (ValidW S_ot S_ast)) ∧
    (Nonempty (ValidW S_ot S_ast) ↔ Nonempty (TetrahedralIso S_ot S_ast))

theorem prove_claim_21 : claim_21 := by
  intro E _ R S_ot S_ast hMon
  have h23 : Nonempty (ValidW S_ot S_ast) ↔ Nonempty (TetrahedralIso S_ot S_ast) :=
    ⟨fun ⟨W⟩ => ⟨tetIsoOfValidW W⟩, fun ⟨T⟩ => ⟨validWOfTetIso T⟩⟩
  refine ⟨⟨?_, ?_⟩, h23⟩
  · rintro ⟨O, B, ⟨tw⟩⟩
    -- Paper lines 1885-1917: w_{M, N} := (M ⊗ u_N^{-1}) ≫ v_{M, N} where u_N = v_{R, N}^{-1} ≫ l_{O N}
    -- Note: S_ot.η is l^{-1}, so its inverse is l!
    letI := hMon.1
    letI := hMon.2.1
    letI := hMon.2.2
    let v : ∀ M' N : E, S_ot.tObj M' (O.obj N) ≅ S_ast.tObj M' N := fun M' N => tw.v M' N
    let u : ∀ N : E, S_ast.tObj R N ≅ O.obj N := fun N =>
      (v R N).symm.trans (asIso (S_ot.η (O.obj N))).symm
    have hu_nat : ∀ {N₁ N₂ : E} (g : N₁ ⟶ N₂),
        S_ast.tMap (𝟙 R) g ≫ (u N₂).hom = (u N₁).hom ≫ O.map g := by
      intro N₁ N₂ g
      dsimp [u, Iso.symm, Iso.trans, asIso]
      have hv : S_ast.tMap (𝟙 R) g ≫ (v R N₂).inv =
          (v R N₁).inv ≫ S_ot.tMap (𝟙 R) (O.map g) := by
        rw [Iso.comp_inv_eq, Category.assoc]
        have hvn : S_ot.tMap (𝟙 R) (O.map g) ≫ (v R N₂).hom =
            (v R N₁).hom ≫ S_ast.tMap (𝟙 R) g := tw.v_nat (𝟙 R) g
        rw [hvn, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      rw [← Category.assoc, hv, Category.assoc]
      have hl : S_ot.tMap (𝟙 R) (O.map g) ≫ inv (S_ot.η (O.obj N₂)) =
          inv (S_ot.η (O.obj N₁)) ≫ O.map g := by
        rw [IsIso.comp_inv_eq, Category.assoc, S_ot.η_nat (O.map g), ← Category.assoc,
          IsIso.inv_hom_id, Category.id_comp]
      rw [hl, ← Category.assoc]
    let wIso : ∀ M' N : E, S_ot.tObj M' (S_ast.tObj R N) ≅ S_ast.tObj M' N := fun M' N =>
      { hom := S_ot.tMap (𝟙 M') (u N).hom ≫ (v M' N).hom
        inv := (v M' N).inv ≫ S_ot.tMap (𝟙 M') (u N).inv
        hom_inv_id := by
          rw [Category.assoc, ← Category.assoc (v M' N).hom, Iso.hom_inv_id, Category.id_comp,
            S_ot.tMap_comp, Category.id_comp, Iso.hom_inv_id, S_ot.tMap_id]
        inv_hom_id := by
          rw [Category.assoc, ← Category.assoc (S_ot.tMap (𝟙 M') (u N).inv), S_ot.tMap_comp,
            Category.id_comp, Iso.inv_hom_id, S_ot.tMap_id, Category.id_comp, Iso.inv_hom_id] }
    have hw_nat : ∀ {M₁ M₂ N₁ N₂ : E} (f : M₁ ⟶ M₂) (g : N₁ ⟶ N₂),
        S_ot.tMap f (S_ast.tMap (𝟙 R) g) ≫ (wIso M₂ N₂).hom = (wIso M₁ N₁).hom ≫ S_ast.tMap f g := by
      intro M₁ M₂ N₁ N₂ f g
      dsimp [wIso]
      have hvn : S_ot.tMap f (O.map g) ≫ (v M₂ N₂).hom = (v M₁ N₁).hom ≫ S_ast.tMap f g :=
        tw.v_nat f g
      rw [← Category.assoc, S_ot.tMap_comp, Category.comp_id, hu_nat g,
        show S_ot.tMap f ((u N₁).hom ≫ O.map g) =
          S_ot.tMap (𝟙 M₁) (u N₁).hom ≫ S_ot.tMap f (O.map g) by rw [S_ot.tMap_comp, Category.id_comp],
        Category.assoc, hvn, ← Category.assoc]
    -- Verify heptagon (lines 1893-1906) and tetragon (lines 1908-1916)
    have hhep : ∀ L M' N : E,
        S_ot.tMap (𝟙 L) (S_ast.γ R M' N) ≫ S_ot.tMap (𝟙 L) (wIso (S_ast.tObj R M') N).inv ≫
          S_ot.γ L (S_ast.tObj R M') (S_ast.tObj R N) ≫
          (wIso (S_ot.tObj L (S_ast.tObj R M')) N).hom ≫ S_ast.tMap (wIso L M').hom (𝟙 N) =
          (wIso L (S_ast.tObj M' N)).hom ≫ S_ast.γ L M' N := by
      intro L M' N
      let F := fusionOfOpmon B
      have htwR : S_ast.γ R M' N ≫ (v (S_ast.tObj R M') N).inv ≫ S_ot.tMap (u M').hom (𝟙 (O.obj N)) =
          (u (S_ast.tObj M' N)).hom ≫ O.map (v M' N).inv ≫ F.h M' N := by
        have ht1 : (S_ot.tMap (𝟙 R) (F.h M' N) ≫ S_ot.γ R (O.obj M') (O.obj N)) ≫
            S_ot.tMap (v R M').hom (O.map (𝟙 N)) ≫ (v (S_ast.tObj R M') N).hom =
            S_ot.tMap (𝟙 R) (O.map (v M' N).hom) ≫ (v R (S_ast.tObj M' N)).hom ≫
              S_ast.γ R M' N := tw.twist1 R M' N
        rw [O.map_id] at ht1
        have hstep1 : S_ot.tMap (𝟙 R) (O.map (v M' N).inv) ≫
            (S_ot.tMap (𝟙 R) (F.h M' N) ≫ S_ot.γ R (O.obj M') (O.obj N)) ≫
            S_ot.tMap (v R M').hom (𝟙 (O.obj N)) ≫ (v (S_ast.tObj R M') N).hom =
            (v R (S_ast.tObj M' N)).hom ≫ S_ast.γ R M' N := by
          have h2 := congrArg (fun k => S_ot.tMap (𝟙 R) (O.map (v M' N).inv) ≫ k) ht1
          rw [← Category.assoc (S_ot.tMap (𝟙 R) (O.map (v M' N).inv))
              (S_ot.tMap (𝟙 R) (O.map (v M' N).hom)), S_ot.tMap_comp,
            Category.id_comp, ← O.map_comp, Iso.inv_hom_id, O.map_id, S_ot.tMap_id,
            Category.id_comp] at h2
          exact h2
        have hstep3 := congrArg (fun k =>
          (v R (S_ast.tObj M' N)).inv ≫ k ≫ (v (S_ast.tObj R M') N).inv ≫
          S_ot.tMap (u M').hom (𝟙 (O.obj N))) hstep1.symm
        simp only [Category.assoc] at hstep3
        rw [← Category.assoc (v R (S_ast.tObj M' N)).inv, Iso.inv_hom_id, Category.id_comp] at hstep3
        rw [← Category.assoc (v (S_ast.tObj R M') N).hom, Iso.hom_inv_id, Category.id_comp] at hstep3
        rw [S_ot.tMap_comp, Category.id_comp] at hstep3
        have huv : (v R M').hom ≫ (u M').hom = inv (S_ot.η (O.obj M')) := by
          dsimp [u]; rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
        rw [huv] at hstep3
        have huv2 : (v R (S_ast.tObj M' N)).inv =
            (u (S_ast.tObj M' N)).hom ≫ S_ot.η (O.obj (S_ast.tObj M' N)) := by
          dsimp [u]; rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
        rw [huv2] at hstep3
        rw [hstep3]
        simp only [Category.assoc]
        congr 1
        rw [← Category.assoc (S_ot.η _), ← S_ot.η_nat (O.map (v M' N).inv), Category.assoc,
          ← Category.assoc (S_ot.η _), ← S_ot.η_nat (F.h M' N), Category.assoc,
          ← Category.assoc (S_ot.η _), S_ot.smc2 (O.obj M') (O.obj N), S_ot.tMap_comp,
          Category.id_comp, IsIso.hom_inv_id, S_ot.tMap_id, Category.comp_id]
      -- Now substitute htwR into LHS of heptagon!
      dsimp [wIso]
      calc S_ot.tMap (𝟙 L) (S_ast.γ R M' N) ≫
            S_ot.tMap (𝟙 L) ((v (S_ast.tObj R M') N).inv ≫ S_ot.tMap (𝟙 (S_ast.tObj R M')) (u N).inv) ≫
            S_ot.γ L (S_ast.tObj R M') (S_ast.tObj R N) ≫
            (S_ot.tMap (𝟙 (S_ot.tObj L (S_ast.tObj R M'))) (u N).hom ≫
              (v (S_ot.tObj L (S_ast.tObj R M')) N).hom) ≫
            S_ast.tMap (S_ot.tMap (𝟙 L) (u M').hom ≫ (v L M').hom) (𝟙 N)
          = S_ot.tMap (𝟙 L) (S_ast.γ R M' N ≫ (v (S_ast.tObj R M') N).inv ≫
              S_ot.tMap (u M').hom (𝟙 (O.obj N))) ≫
            S_ot.γ L (O.obj M') (O.obj N) ≫
            S_ot.tMap (v L M').hom (𝟙 (O.obj N)) ≫ (v (S_ast.tObj L M') N).hom := by
            have htw_nat : S_ot.tMap (S_ot.tMap (𝟙 L) (u M').hom ≫ (v L M').hom) (O.map (𝟙 N)) ≫
                (v (S_ast.tObj L M') N).hom =
                (v (S_ot.tObj L (S_ast.tObj R M')) N).hom ≫
                S_ast.tMap (S_ot.tMap (𝟙 L) (u M').hom ≫ (v L M').hom) (𝟙 N) :=
              tw.v_nat (S_ot.tMap (𝟙 L) (u M').hom ≫ (v L M').hom) (𝟙 N)
            rw [O.map_id] at htw_nat
            simp only [Category.assoc]
            rw [← htw_nat]
            have hs : S_ot.tMap (S_ot.tMap (𝟙 L) (u M').hom ≫ (v L M').hom) (𝟙 (O.obj N)) =
                S_ot.tMap (S_ot.tMap (𝟙 L) (u M').hom) (𝟙 (O.obj N)) ≫
                S_ot.tMap (v L M').hom (𝟙 (O.obj N)) := by
              rw [S_ot.tMap_comp, Category.id_comp]
            rw [hs]
            simp only [Category.assoc]
            have hγ1 := S_ot.γ_nat (𝟙 L) (u M').hom (u N).hom
            have h1 : S_ot.tMap (𝟙 (S_ot.tObj L (S_ast.tObj R M'))) (u N).hom ≫
                S_ot.tMap (S_ot.tMap (𝟙 L) (u M').hom) (𝟙 (O.obj N)) =
                S_ot.tMap (S_ot.tMap (𝟙 L) (u M').hom) (u N).hom := by
              rw [S_ot.tMap_comp, Category.id_comp, Category.comp_id]
            rw [← Category.assoc (S_ot.tMap (𝟙 (S_ot.tObj L (S_ast.tObj R M'))) (u N).hom), h1,
              ← Category.assoc (S_ot.γ L (S_ast.tObj R M') (S_ast.tObj R N)), ← hγ1]
            simp only [← Category.assoc]
            congr 1; congr 1; congr 1
            rw [S_ot.tMap_comp, Category.id_comp, S_ot.tMap_comp, Category.id_comp]
            congr 1
            simp only [Category.assoc]
            congr 1; congr 1
            rw [S_ot.tMap_comp, Category.id_comp, Iso.inv_hom_id]
        _ = S_ot.tMap (𝟙 L) ((u (S_ast.tObj M' N)).hom ≫ O.map (v M' N).inv ≫ F.h M' N) ≫
            S_ot.γ L (O.obj M') (O.obj N) ≫
            S_ot.tMap (v L M').hom (𝟙 (O.obj N)) ≫ (v (S_ast.tObj L M') N).hom := by
            rw [htwR]
        _ = S_ot.tMap (𝟙 L) (u (S_ast.tObj M' N)).hom ≫
            S_ot.tMap (𝟙 L) (O.map (v M' N).inv) ≫
            ((S_ot.tMap (𝟙 L) (F.h M' N) ≫ S_ot.γ L (O.obj M') (O.obj N)) ≫
              S_ot.tMap (v L M').hom (𝟙 (O.obj N)) ≫ (v (S_ast.tObj L M') N).hom) := by
            rw [S_ot.tMap_comp_right, S_ot.tMap_comp_right]; simp only [Category.assoc]
        _ = S_ot.tMap (𝟙 L) (u (S_ast.tObj M' N)).hom ≫
            S_ot.tMap (𝟙 L) (O.map (v M' N).inv) ≫
            S_ot.tMap (𝟙 L) (O.map (v M' N).hom) ≫
            (v L (S_ast.tObj M' N)).hom ≫ S_ast.γ L M' N := by
            have htw1 : (S_ot.tMap (𝟙 L) (F.h M' N) ≫ S_ot.γ L (O.obj M') (O.obj N)) ≫
                S_ot.tMap (v L M').hom (O.map (𝟙 N)) ≫ (v (S_ast.tObj L M') N).hom =
                S_ot.tMap (𝟙 L) (O.map (v M' N).hom) ≫ (v L (S_ast.tObj M' N)).hom ≫
                  S_ast.γ L M' N := tw.twist1 L M' N
            rw [O.map_id] at htw1
            rw [htw1]
        _ = (S_ot.tMap (𝟙 L) (u (S_ast.tObj M' N)).hom ≫ (v L (S_ast.tObj M' N)).hom) ≫
            S_ast.γ L M' N := by
            rw [← Category.assoc (S_ot.tMap (𝟙 L) (O.map (v M' N).inv)), S_ot.tMap_comp,
              Category.id_comp, ← O.map_comp, Iso.inv_hom_id, O.map_id, S_ot.tMap_id,
              Category.id_comp, ← Category.assoc]
    have htet : ∀ M' : E,
        (wIso M' R).hom ≫ S_ast.ε M' = S_ot.tMap (𝟙 M') (S_ast.ε R) ≫ S_ot.ε M' := by
      intro M'
      dsimp [wIso]
      have htri' : S_ot.tMap (𝟙 M') (inv (S_ot.η (O.obj R))) =
          S_ot.γ M' R (O.obj R) ≫ S_ot.tMap (S_ot.ε M') (𝟙 (O.obj R)) := by
        have hI : IsIso (S_ot.tMap (𝟙 M') (S_ot.η (O.obj R))) := by
          refine ⟨⟨S_ot.tMap (𝟙 M') (inv (S_ot.η (O.obj R))), ?_, ?_⟩⟩
          · rw [S_ot.tMap_comp, Category.id_comp, IsIso.hom_inv_id, S_ot.tMap_id]
          · rw [S_ot.tMap_comp, Category.id_comp, IsIso.inv_hom_id, S_ot.tMap_id]
        rw [← cancel_epi (S_ot.tMap (𝟙 M') (S_ot.η (O.obj R)))]
        rw [S_ot.tMap_comp, Category.id_comp, IsIso.hom_inv_id, S_ot.tMap_id,
          S_ot.smc4 M' (O.obj R)]
      rw [Category.assoc]
      calc S_ot.tMap (𝟙 M') (u R).hom ≫ (v M' R).hom ≫ S_ast.ε M'
          = S_ot.tMap (𝟙 M') (v R R).inv ≫ S_ot.tMap (𝟙 M') (inv (S_ot.η (O.obj R))) ≫
            S_ot.tMap (𝟙 M') B.O0 ≫ S_ot.ε M' := by
            have h3M : (v M' R).hom ≫ S_ast.ε M' = S_ot.tMap (𝟙 M') B.O0 ≫ S_ot.ε M' :=
              tw.twist3 M'
            rw [h3M]; dsimp [u]
            rw [S_ot.tMap_comp_right]; simp only [Category.assoc]
        _ = S_ot.tMap (𝟙 M') (v R R).inv ≫ S_ot.γ M' R (O.obj R) ≫
            S_ot.tMap (S_ot.ε M') (𝟙 (O.obj R)) ≫ S_ot.tMap (𝟙 M') B.O0 ≫ S_ot.ε M' := by
            rw [htri']; simp only [Category.assoc]
        _ = S_ot.tMap (𝟙 M') (v R R).inv ≫ S_ot.γ M' R (O.obj R) ≫
            S_ot.tMap (𝟙 (S_ot.tObj M' R)) B.O0 ≫ S_ot.ε (S_ot.tObj M' R) ≫ S_ot.ε M' := by
            congr 1; congr 1
            rw [← Category.assoc, S_ot.tMap_comp, Category.comp_id, Category.id_comp,
              show S_ot.tMap (S_ot.ε M') B.O0 = S_ot.tMap (𝟙 (S_ot.tObj M' R)) B.O0 ≫
                S_ot.tMap (S_ot.ε M') (𝟙 R) by rw [S_ot.tMap_comp, Category.id_comp, Category.comp_id],
              Category.assoc, S_ot.ε_nat (S_ot.ε M')]
        _ = S_ot.tMap (𝟙 M') ((v R R).inv ≫ S_ot.tMap (𝟙 R) B.O0 ≫ S_ot.ε R) ≫ S_ot.ε M' := by
            rw [← Category.assoc (S_ot.γ M' R (O.obj R)),
              show S_ot.tMap (𝟙 (S_ot.tObj M' R)) B.O0 = S_ot.tMap (S_ot.tMap (𝟙 M') (𝟙 R)) B.O0 by
                rw [S_ot.tMap_id],
              ← S_ot.γ_nat (𝟙 M') (𝟙 R) B.O0, Category.assoc,
              ← Category.assoc (S_ot.γ M' R R), S_ot.smc3 M' R,
              S_ot.tMap_comp_right, S_ot.tMap_comp_right]
            simp only [Category.assoc]
        _ = S_ot.tMap (𝟙 M') (S_ast.ε R) ≫ S_ot.ε M' := by
            have h3 : (v R R).hom ≫ S_ast.ε R = S_ot.tMap (𝟙 R) B.O0 ≫ S_ot.ε R := tw.twist3 R
            rw [← h3, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    exact ⟨⟨wIso, hw_nat, hhep, htet⟩⟩
  · rintro ⟨W⟩
    let T := canonicalMonad S_ast
    let F := fusionOfValidW W
    let B := opmonOfFusion F
    refine ⟨T, B, ⟨?_⟩⟩
    -- Paper lines 1922-1934: W.w itself is a TwistIso from (bimonadInduced S_ot T B) to S_ast!
    have hF_eq : fusionOfOpmon B = F := by
      apply FusionOpStruct.ext
      · funext M' N
        dsimp [fusionOfOpmon, B, opmonOfFusion]
        rw [Category.assoc, F.h0 M' N, ← Category.assoc, ← T.map_comp, S_ot.tMap_comp,
          Category.id_comp, T.left_unit N, S_ot.tMap_id, T.map_id, Category.id_comp]
      · rfl
    have hwRN : ∀ N : E, S_ot.η (S_ast.tObj R N) ≫ (W.w R N).hom = 𝟙 (S_ast.tObj R N) := by
      intro N
      have h1 := (prove_claim_17 E R S_ot S_ast (tetIsoOfValidW W)).1 N
      have h2 : tetToW (tetIsoOfValidW W).toTetrahedralHom R N = (W.w R N).hom :=
        validW_recover W R N
      rwa [h2] at h1
    refine
      { v := W.w
        v_nat := fun f g => W.w_nat f g
        twist1 := fun L M' N => by
          change (S_ot.tMap (𝟙 L) ((fusionOfOpmon B).h M' N) ≫ S_ot.γ L (S_ast.tObj R M') (S_ast.tObj R N)) ≫
              S_ot.tMap (W.w L M').hom (S_ast.tMap (𝟙 R) (𝟙 N)) ≫ (W.w (S_ast.tObj L M') N).hom =
            S_ot.tMap (𝟙 L) (S_ast.tMap (𝟙 R) (W.w M' N).hom) ≫ (W.w L (S_ast.tObj M' N)).hom ≫ S_ast.γ L M' N
          rw [hF_eq]
          dsimp [F, fusionOfValidW, T, canonicalMonad, RightMonoidalStruct.leftTensor]
          rw [S_ast.tMap_id]
          have hnat := W.w_nat (W.w L M').hom (𝟙 N)
          rw [S_ast.tMap_id] at hnat
          simp only [Category.assoc]
          rw [hnat, S_ot.tMap_comp_right, S_ot.tMap_comp_right]
          simp only [Category.assoc]
          rw [W.heptagon L M' N]
        twist2 := fun N => by
          dsimp [bimonadInduced, T, canonicalMonad, RightMonoidalStruct.leftTensor]
          rw [Category.assoc, hwRN N, Category.comp_id]
        twist3 := fun M' => by
          dsimp [bimonadInduced, B, opmonOfFusion, F, fusionOfValidW]
          exact W.tetragon M' }

-- ============================================================
-- Section 10: Corepresentability Theorem (Theorem 10.1)
-- ============================================================

-- Ordinary monoidal structure S_ot viewed on E^op (keeping tensor order: op A ⊗^op op B = op (A ⊗ B))
noncomputable def ordinaryMonoidalOp {E : Type 1} [Category.{0} E] {R : E}
    (S_ot : RightMonoidalStruct E R) (hMon : S_ot.IsOrdinaryMonoidal) :
    RightMonoidalStruct Eᵒᵖ (op R) :=
  letI := hMon.1
  letI := hMon.2.1
  letI := hMon.2.2
  { tensor :=
      { obj := fun p => op (S_ot.tObj (unop p.1) (unop p.2))
        map := fun f => (S_ot.tMap f.1.unop f.2.unop).op
        map_id := fun p => by
          change (S_ot.tMap (𝟙 (unop p.1)) (𝟙 (unop p.2))).op = _
          rw [S_ot.tMap_id]; rfl
        map_comp := fun f g => by
          change (S_ot.tMap (g.1.unop ≫ f.1.unop) (g.2.unop ≫ f.2.unop)).op =
            (S_ot.tMap f.1.unop f.2.unop).op ≫ (S_ot.tMap g.1.unop g.2.unop).op
          rw [← op_comp, S_ot.tMap_comp] }
    γ := fun L M' N => (inv (S_ot.γ (unop L) (unop M') (unop N))).op
    γ_nat' := fun f g h => by
      apply Quiver.Hom.unop_inj; dsimp
      rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
      exact S_ot.γ_nat f.unop g.unop h.unop
    η := fun A => (inv (S_ot.η (unop A))).op
    η_nat' := fun f => by
      apply Quiver.Hom.unop_inj; dsimp
      rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
      exact S_ot.η_nat f.unop
    ε := fun A => (inv (S_ot.ε (unop A))).op
    ε_nat' := fun f => by
      apply Quiver.Hom.unop_inj; dsimp
      rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
      exact S_ot.ε_nat f.unop
    smc1' := fun K L M' N => by
      apply Quiver.Hom.unop_inj; dsimp
      have h1 := S_ot.smc1 (unop K) (unop L) (unop M') (unop N)
      rw [← cancel_mono (S_ot.γ (unop K) (unop L) (S_ot.tObj (unop M') (unop N)) ≫
          S_ot.γ (S_ot.tObj (unop K) (unop L)) (unop M') (unop N))]
      have hlhs : S_ot.tMap (inv (S_ot.γ (unop K) (unop L) (unop M'))) (𝟙 (unop N)) ≫
          inv (S_ot.γ (unop K) (S_ot.tObj (unop L) (unop M')) (unop N)) ≫
          S_ot.tMap (𝟙 (unop K)) (inv (S_ot.γ (unop L) (unop M') (unop N))) ≫
          (S_ot.tMap (𝟙 (unop K)) (S_ot.γ (unop L) (unop M') (unop N)) ≫
            S_ot.γ (unop K) (S_ot.tObj (unop L) (unop M')) (unop N) ≫
            S_ot.tMap (S_ot.γ (unop K) (unop L) (unop M')) (𝟙 (unop N))) = 𝟙 _ := by
        rw [← Category.assoc (S_ot.tMap (𝟙 (unop K)) (inv (S_ot.γ (unop L) (unop M') (unop N)))),
          S_ot.tMap_comp, Category.id_comp, IsIso.inv_hom_id, S_ot.tMap_id, Category.id_comp,
          ← Category.assoc (inv (S_ot.γ (unop K) (S_ot.tObj (unop L) (unop M')) (unop N))),
          IsIso.inv_hom_id, Category.id_comp, S_ot.tMap_comp, Category.id_comp,
          IsIso.inv_hom_id, S_ot.tMap_id]
      have hrhs : (inv (S_ot.γ (S_ot.tObj (unop K) (unop L)) (unop M') (unop N)) ≫
          inv (S_ot.γ (unop K) (unop L) (S_ot.tObj (unop M') (unop N)))) ≫
          (S_ot.γ (unop K) (unop L) (S_ot.tObj (unop M') (unop N)) ≫
            S_ot.γ (S_ot.tObj (unop K) (unop L)) (unop M') (unop N)) = 𝟙 _ := by
        simp only [Category.assoc, IsIso.inv_hom_id_assoc, IsIso.inv_hom_id]
      rw [h1] at hlhs
      simpa only [Category.assoc] using hlhs.trans hrhs.symm
    smc2' := fun M' N => by
      apply Quiver.Hom.unop_inj; dsimp
      rw [← cancel_mono (S_ot.η (S_ot.tObj (unop M') (unop N)) ≫ S_ot.γ R (unop M') (unop N))]
      rw [Category.assoc, ← Category.assoc (inv (S_ot.η _)), IsIso.inv_hom_id, Category.id_comp,
        IsIso.inv_hom_id, S_ot.smc2 (unop M') (unop N), S_ot.tMap_comp, Category.id_comp,
        IsIso.inv_hom_id, S_ot.tMap_id]
    smc3' := fun M' N => by
      apply Quiver.Hom.unop_inj; dsimp
      rw [← cancel_mono (S_ot.γ (unop M') (unop N) R ≫ S_ot.ε (S_ot.tObj (unop M') (unop N)))]
      rw [Category.assoc, ← Category.assoc (inv (S_ot.γ _ _ _)), IsIso.inv_hom_id, Category.id_comp,
        IsIso.inv_hom_id, S_ot.smc3 (unop M') (unop N), S_ot.tMap_comp, Category.id_comp,
        IsIso.inv_hom_id, S_ot.tMap_id]
    smc4' := fun M' N => by
      apply Quiver.Hom.unop_inj; dsimp
      rw [Category.assoc]
      calc S_ot.tMap (inv (S_ot.ε (unop M'))) (𝟙 (unop N)) ≫
            inv (S_ot.γ (unop M') R (unop N)) ≫ S_ot.tMap (𝟙 (unop M')) (inv (S_ot.η (unop N)))
          = (S_ot.tMap (inv (S_ot.ε (unop M'))) (𝟙 (unop N)) ≫
              inv (S_ot.γ (unop M') R (unop N)) ≫ S_ot.tMap (𝟙 (unop M')) (inv (S_ot.η (unop N)))) ≫
            (S_ot.tMap (𝟙 (unop M')) (S_ot.η (unop N)) ≫
              S_ot.γ (unop M') R (unop N) ≫ S_ot.tMap (S_ot.ε (unop M')) (𝟙 (unop N))) := by
            rw [S_ot.smc4 (unop M') (unop N), Category.comp_id]
        _ = 𝟙 _ := by
            simp only [Category.assoc]
            rw [← Category.assoc (S_ot.tMap (𝟙 (unop M')) (inv (S_ot.η (unop N)))),
              S_ot.tMap_comp, Category.id_comp, IsIso.inv_hom_id, S_ot.tMap_id, Category.id_comp,
              ← Category.assoc (inv (S_ot.γ (unop M') R (unop N))), IsIso.inv_hom_id, Category.id_comp,
              S_ot.tMap_comp, Category.id_comp, IsIso.inv_hom_id, S_ot.tMap_id]
    smc5 := by
      apply Quiver.Hom.unop_inj; dsimp
      calc inv (S_ot.ε R) ≫ inv (S_ot.η R)
          = (S_ot.η R ≫ S_ot.ε R) ≫ inv (S_ot.ε R) ≫ inv (S_ot.η R) := by
              rw [S_ot.smc5, Category.id_comp]
        _ = 𝟙 R := by
              rw [Category.assoc, ← Category.assoc (S_ot.ε R), IsIso.hom_inv_id,
                Category.id_comp, IsIso.hom_inv_id] }

-- Explicit corepresentability, co-ValidW, and co-TetrahedralIso on E (Section 10.1, lines 2020-2068)
structure MonoidalComonadStruct {E : Type 1} [Category.{0} E] {R : E}
    (S_ot : RightMonoidalStruct E R) (hMon : S_ot.IsOrdinaryMonoidal)
    (C : CategoryTheory.Comonad E) : Type 1 where
  C2 : ∀ M' N : E, S_ot.tObj (C.obj M') (C.obj N) ⟶ C.obj (S_ot.tObj M' N)
  C2_nat : ∀ {M₁ M₂ N₁ N₂ : E} (f : M₁ ⟶ M₂) (g : N₁ ⟶ N₂),
    S_ot.tMap (C.map f) (C.map g) ≫ C2 M₂ N₂ = C2 M₁ N₁ ≫ C.map (S_ot.tMap f g)
  C0 : R ⟶ C.obj R
  mon1 : ∀ L M' N : E,
    letI := hMon.1
    inv (S_ot.γ (C.obj L) (C.obj M') (C.obj N)) ≫ S_ot.tMap (𝟙 (C.obj L)) (C2 M' N) ≫ C2 L (S_ot.tObj M' N) =
      S_ot.tMap (C2 L M') (𝟙 (C.obj N)) ≫ C2 (S_ot.tObj L M') N ≫ C.map (inv (S_ot.γ L M' N))
  mon2 : ∀ N : E,
    letI := hMon.2.1
    S_ot.tMap C0 (𝟙 (C.obj N)) ≫ C2 R N ≫ C.map (inv (S_ot.η N)) = inv (S_ot.η (C.obj N))
  mon3 : ∀ M' : E,
    letI := hMon.2.2
    inv (S_ot.ε (C.obj M')) ≫ S_ot.tMap (𝟙 (C.obj M')) C0 ≫ C2 M' R = C.map (inv (S_ot.ε M'))
  mon4 : ∀ M' N : E,
    C2 M' N ≫ C.δ.app (S_ot.tObj M' N) =
      S_ot.tMap (C.δ.app M') (C.δ.app N) ≫ C2 (C.obj M') (C.obj N) ≫ C.map (C2 M' N)
  mon5 : C0 ≫ C.δ.app R = C0 ≫ C.map C0
  mon6 : ∀ M' N : E, C2 M' N ≫ C.ε.app (S_ot.tObj M' N) = S_ot.tMap (C.ε.app M') (C.ε.app N)
  mon7 : C0 ≫ C.ε.app R = 𝟙 R

noncomputable def corepInduced {E : Type 1} [Category.{0} E] {R : E}
    (S_ot : RightMonoidalStruct E R) (hMon : S_ot.IsOrdinaryMonoidal)
    (C : CategoryTheory.Comonad E) (MC : MonoidalComonadStruct S_ot hMon C) :
    RightMonoidalStruct E R :=
  letI := hMon.1
  letI := hMon.2.1
  letI := hMon.2.2
  let S_ot_op := ordinaryMonoidalOp S_ot hMon
  let O_op : CategoryTheory.Monad Eᵒᵖ :=
    { toFunctor := C.toFunctor.op
      η :=
        { app := fun A => (C.ε.app (unop A)).op
          naturality := fun {_ _} f => by
            apply Quiver.Hom.unop_inj; dsimp; exact (C.ε.naturality f.unop).symm }
      μ :=
        { app := fun A => (C.δ.app (unop A)).op
          naturality := fun {_ _} f => by
            apply Quiver.Hom.unop_inj; dsimp; exact (C.δ.naturality f.unop).symm }
      assoc := fun A => by
        apply Quiver.Hom.unop_inj; dsimp; exact C.coassoc (unop A)
      left_unit := fun A => by
        apply Quiver.Hom.unop_inj; dsimp; exact C.left_counit (unop A)
      right_unit := fun A => by
        apply Quiver.Hom.unop_inj; dsimp; exact C.right_counit (unop A) }
  let B_op : OpmonoidalMonadStruct S_ot_op O_op :=
    { O2 := fun M' N => (MC.C2 (unop M') (unop N)).op
      O2_nat := fun f g => by
        apply Quiver.Hom.unop_inj
        simpa only [S_ot_op, ordinaryMonoidalOp, O_op, RightMonoidalStruct.tMap,
          RightMonoidalStruct.tObj, Functor.op_obj, Functor.op_map, Functor.id_obj,
          Functor.comp_obj, unop_comp, unop_op, unop_id, op_unop,
          Quiver.Hom.unop_op, Quiver.Hom.op_unop] using (MC.C2_nat f.unop g.unop).symm
      O0 := MC.C0.op
      opmon1 := fun L M' N => by
        apply Quiver.Hom.unop_inj
        simpa only [S_ot_op, ordinaryMonoidalOp, O_op, RightMonoidalStruct.tMap,
          RightMonoidalStruct.tObj, Functor.op_obj, Functor.op_map, Functor.id_obj,
          Functor.comp_obj, unop_comp, unop_op, unop_id, op_unop,
          Quiver.Hom.unop_op, Quiver.Hom.op_unop, Category.assoc] using
            MC.mon1 (unop L) (unop M') (unop N)
      opmon2 := fun N => by
        apply Quiver.Hom.unop_inj
        simpa only [S_ot_op, ordinaryMonoidalOp, O_op, RightMonoidalStruct.tMap,
          RightMonoidalStruct.tObj, Functor.op_obj, Functor.op_map, Functor.id_obj,
          Functor.comp_obj, unop_comp, unop_op, unop_id, op_unop,
          Quiver.Hom.unop_op, Quiver.Hom.op_unop, Category.assoc] using MC.mon2 (unop N)
      opmon3 := fun M' => by
        apply Quiver.Hom.unop_inj
        simpa only [S_ot_op, ordinaryMonoidalOp, O_op, RightMonoidalStruct.tMap,
          RightMonoidalStruct.tObj, Functor.op_obj, Functor.op_map, Functor.id_obj,
          Functor.comp_obj, unop_comp, unop_op, unop_id, op_unop,
          Quiver.Hom.unop_op, Quiver.Hom.op_unop, Category.assoc] using MC.mon3 (unop M')
      opmon4 := fun M' N => by
        apply Quiver.Hom.unop_inj
        simpa only [S_ot_op, ordinaryMonoidalOp, O_op, RightMonoidalStruct.tMap,
          RightMonoidalStruct.tObj, Functor.op_obj, Functor.op_map, Functor.id_obj,
          Functor.comp_obj, unop_comp, unop_op, unop_id, op_unop,
          Quiver.Hom.unop_op, Quiver.Hom.op_unop, Category.assoc] using
            (MC.mon4 (unop M') (unop N)).symm
      opmon5 := by
        apply Quiver.Hom.unop_inj
        simpa only [S_ot_op, ordinaryMonoidalOp, O_op, Functor.op_obj, Functor.op_map,
          Functor.id_obj, Functor.comp_obj, unop_comp, unop_op,
          Quiver.Hom.unop_op, Quiver.Hom.op_unop] using MC.mon5
      opmon6 := fun M' N => by
        apply Quiver.Hom.unop_inj
        simpa only [S_ot_op, ordinaryMonoidalOp, O_op, RightMonoidalStruct.tMap,
          RightMonoidalStruct.tObj, Functor.op_obj, Functor.op_map, Functor.id_obj,
          Functor.comp_obj, unop_comp, unop_op, op_unop,
          Quiver.Hom.unop_op, Quiver.Hom.op_unop] using MC.mon6 (unop M') (unop N)
      opmon7 := by
        apply Quiver.Hom.unop_inj
        simpa only [S_ot_op, ordinaryMonoidalOp, O_op, Functor.id_obj, unop_comp, unop_op,
          unop_id, Quiver.Hom.unop_op, Quiver.Hom.op_unop] using MC.mon7 }
  let Sdot_op := bimonadInduced S_ot_op O_op B_op
  { tensor :=
      { obj := fun p => S_ot.tObj p.2 (C.obj p.1)
        map := fun f => S_ot.tMap f.2 (C.map f.1)
        map_id := fun p => by dsimp; rw [C.map_id, S_ot.tMap_id]
        map_comp := fun f g => by dsimp; rw [C.map_comp, ← S_ot.tMap_comp] }
    γ := fun L M' N => (Sdot_op.γ (op N) (op M') (op L)).unop
    γ_nat' := fun f g h => by
      have hn := congrArg Quiver.Hom.unop (Sdot_op.γ_nat h.op g.op f.op)
      simp only [unop_comp] at hn
      exact hn.symm
    η := fun M' => (Sdot_op.ε (op M')).unop
    η_nat' := fun f => by
      have hn := congrArg Quiver.Hom.unop (Sdot_op.ε_nat f.op)
      simp only [unop_comp] at hn
      exact hn.symm
    ε := fun M' => (Sdot_op.η (op M')).unop
    ε_nat' := fun f => by
      have hn := congrArg Quiver.Hom.unop (Sdot_op.η_nat f.op)
      simp only [unop_comp] at hn
      exact hn.symm
    smc1' := fun K L M' N => by
      have h1 := congrArg Quiver.Hom.unop (Sdot_op.smc1 (op N) (op M') (op L) (op K))
      simp only [unop_comp, Category.assoc] at h1 ⊢
      exact h1
    smc2' := fun M' N => by
      have h1 := congrArg Quiver.Hom.unop (Sdot_op.smc3 (op N) (op M'))
      simp only [unop_comp] at h1
      exact h1
    smc3' := fun M' N => by
      have h1 := congrArg Quiver.Hom.unop (Sdot_op.smc2 (op N) (op M'))
      simp only [unop_comp] at h1
      exact h1
    smc4' := fun M' N => by
      have h1 := congrArg Quiver.Hom.unop (Sdot_op.smc4 (op N) (op M'))
      simp only [unop_comp, unop_id, Category.assoc] at h1 ⊢
      exact h1
    smc5 := by
      have h1 := congrArg Quiver.Hom.unop Sdot_op.smc5
      simp only [unop_comp, unop_id] at h1
      exact h1 }

def IsCorepresentable {E : Type 1} [Category.{0} E] {R : E}
    (S_ot S_ast : RightMonoidalStruct E R) (hMon : S_ot.IsOrdinaryMonoidal) : Prop :=
  ∃ (C : CategoryTheory.Comonad E) (MC : MonoidalComonadStruct S_ot hMon C),
    Nonempty (TwistIso S_ast (corepInduced S_ot hMon C MC))

structure CoValidW {E : Type 1} [Category.{0} E] {R : E}
    (S_ot S_ast : RightMonoidalStruct E R) (hMon : S_ot.IsOrdinaryMonoidal) : Type 1 where
  w : ∀ M' N : E, S_ast.tObj N M' ≅ S_ot.tObj M' (S_ast.tObj N R)
  w_nat : ∀ {M₁ M₂ N₁ N₂ : E} (f : M₁ ⟶ M₂) (g : N₁ ⟶ N₂),
    S_ast.tMap g f ≫ (w M₂ N₂).hom = (w M₁ N₁).hom ≫ S_ot.tMap f (S_ast.tMap g (𝟙 R))
  coheptagon : ∀ L M' N : E,
    letI := hMon.1
    S_ast.γ N M' L ≫ (w L (S_ast.tObj N M')).hom =
      S_ast.tMap (𝟙 N) (w L M').hom ≫ (w (S_ot.tObj L (S_ast.tObj M' R)) N).hom ≫
      inv (S_ot.γ L (S_ast.tObj M' R) (S_ast.tObj N R)) ≫
      S_ot.tMap (𝟙 L) (w (S_ast.tObj M' R) N).inv ≫
      S_ot.tMap (𝟙 L) (S_ast.γ N M' R)
  cotetragon : ∀ M' : E,
    letI := hMon.2.2
    S_ast.η M' ≫ (w M' R).hom = inv (S_ot.ε M') ≫ S_ot.tMap (𝟙 M') (S_ast.η R)

structure CoTetrahedralIso {E : Type 1} [Category.{0} E] {R : E}
    (S_ot S_ast : RightMonoidalStruct E R) (hMon : S_ot.IsOrdinaryMonoidal) : Type 1 where
  t : ∀ L M' N : E, S_ast.tObj N (S_ot.tObj L M') ⟶ S_ot.tObj L (S_ast.tObj N M')
  t_nat : ∀ {L L' M₁ M₂ N N' : E} (f : L ⟶ L') (g : M₁ ⟶ M₂) (h : N ⟶ N'),
    S_ast.tMap h (S_ot.tMap f g) ≫ t L' M₂ N' = t L M₁ N ≫ S_ot.tMap f (S_ast.tMap h g)
  p1 : ∀ K L M' N : E,
    letI := hMon.1
    S_ast.tMap (𝟙 N) (inv (S_ot.γ K L M')) ≫ t K (S_ot.tObj L M') N ≫ S_ot.tMap (𝟙 K) (t L M' N) =
      t (S_ot.tObj K L) M' N ≫ inv (S_ot.γ K L (S_ast.tObj N M'))
  p2 : ∀ K L M' N : E,
    S_ast.tMap (𝟙 N) (t K L M') ≫ t K (S_ast.tObj M' L) N ≫ S_ot.tMap (𝟙 K) (S_ast.γ N M' L) =
      S_ast.γ N M' (S_ot.tObj K L) ≫ t K L (S_ast.tObj N M')
  tri1 : ∀ M' N : E,
    letI := hMon.2.1
    t R M' N ≫ inv (S_ot.η (S_ast.tObj N M')) = S_ast.tMap (𝟙 N) (inv (S_ot.η M'))
  tri2 : ∀ M' N : E,
    S_ast.η (S_ot.tObj M' N) ≫ t M' N R = S_ot.tMap (𝟙 M') (S_ast.η N)
  w_isIso : ∀ M' N : E,
    letI := hMon.2.2
    IsIso (S_ast.tMap (𝟙 N) (inv (S_ot.ε M')) ≫ t M' R N)

-- Claim 22: Theorem 10.1 (Corepresentability Theorem)
def claim_22 : Prop :=
  ∀ (E : Type 1) [Category.{0} E] (R : E) (S_ot S_ast : RightMonoidalStruct E R)
    (hMon : S_ot.IsOrdinaryMonoidal),
    (IsCorepresentable S_ot S_ast hMon ↔ Nonempty (CoValidW S_ot S_ast hMon)) ∧
    (Nonempty (CoValidW S_ot S_ast hMon) ↔ Nonempty (CoTetrahedralIso S_ot S_ast hMon))

theorem prove_claim_22 : claim_22 := by
  intro E _ R S_ot S_ast hMon
  have := hMon.1
  have := hMon.2.1
  have := hMon.2.2
  let S_ot_op := ordinaryMonoidalOp S_ot hMon
  have hMon_op : S_ot_op.IsOrdinaryMonoidal :=
    ⟨fun L M' N => by dsimp [S_ot_op, ordinaryMonoidalOp]; infer_instance,
     fun A => by dsimp [S_ot_op, ordinaryMonoidalOp]; infer_instance,
     fun A => by dsimp [S_ot_op, ordinaryMonoidalOp]; infer_instance⟩
  have h86 := prove_claim_21 Eᵒᵖ (op R) S_ot_op S_ast.opRev hMon_op
  -- Translate each of the 3 conditions between E and E^op!
  have hCorep_iff : IsCorepresentable S_ot S_ast hMon ↔ IsRepresentable S_ot_op S_ast.opRev := by
    constructor
    · rintro ⟨C, MC, ⟨tw⟩⟩
      let O_op : CategoryTheory.Monad Eᵒᵖ :=
        { toFunctor := C.toFunctor.op
          η :=
            { app := fun A => (C.ε.app (unop A)).op
              naturality := fun {_ _} f => by
                apply Quiver.Hom.unop_inj; dsimp; exact (C.ε.naturality f.unop).symm }
          μ :=
            { app := fun A => (C.δ.app (unop A)).op
              naturality := fun {_ _} f => by
                apply Quiver.Hom.unop_inj; dsimp; exact (C.δ.naturality f.unop).symm }
          assoc := fun A => by apply Quiver.Hom.unop_inj; dsimp; exact C.coassoc (unop A)
          left_unit := fun A => by apply Quiver.Hom.unop_inj; dsimp; exact C.left_counit (unop A)
          right_unit := fun A => by apply Quiver.Hom.unop_inj; dsimp; exact C.right_counit (unop A) }
      let B_op : OpmonoidalMonadStruct S_ot_op O_op :=
        { O2 := fun M' N => (MC.C2 (unop M') (unop N)).op
          O2_nat := fun f g => by
            apply Quiver.Hom.unop_inj
            simpa only [S_ot_op, ordinaryMonoidalOp, O_op, RightMonoidalStruct.tMap,
              RightMonoidalStruct.tObj, Functor.op_obj, Functor.op_map, Functor.id_obj,
              Functor.comp_obj, unop_comp, unop_op, unop_id, op_unop,
              Quiver.Hom.unop_op, Quiver.Hom.op_unop] using (MC.C2_nat f.unop g.unop).symm
          O0 := MC.C0.op
          opmon1 := fun L M' N => by
            apply Quiver.Hom.unop_inj
            simpa only [S_ot_op, ordinaryMonoidalOp, O_op, RightMonoidalStruct.tMap,
              RightMonoidalStruct.tObj, Functor.op_obj, Functor.op_map, Functor.id_obj,
              Functor.comp_obj, unop_comp, unop_op, unop_id, op_unop,
              Quiver.Hom.unop_op, Quiver.Hom.op_unop, Category.assoc] using
                MC.mon1 (unop L) (unop M') (unop N)
          opmon2 := fun N => by
            apply Quiver.Hom.unop_inj
            simpa only [S_ot_op, ordinaryMonoidalOp, O_op, RightMonoidalStruct.tMap,
              RightMonoidalStruct.tObj, Functor.op_obj, Functor.op_map, Functor.id_obj,
              Functor.comp_obj, unop_comp, unop_op, unop_id, op_unop,
              Quiver.Hom.unop_op, Quiver.Hom.op_unop, Category.assoc] using MC.mon2 (unop N)
          opmon3 := fun M' => by
            apply Quiver.Hom.unop_inj
            simpa only [S_ot_op, ordinaryMonoidalOp, O_op, RightMonoidalStruct.tMap,
              RightMonoidalStruct.tObj, Functor.op_obj, Functor.op_map, Functor.id_obj,
              Functor.comp_obj, unop_comp, unop_op, unop_id, op_unop,
              Quiver.Hom.unop_op, Quiver.Hom.op_unop, Category.assoc] using MC.mon3 (unop M')
          opmon4 := fun M' N => by
            apply Quiver.Hom.unop_inj
            simpa only [S_ot_op, ordinaryMonoidalOp, O_op, RightMonoidalStruct.tMap,
              RightMonoidalStruct.tObj, Functor.op_obj, Functor.op_map, Functor.id_obj,
              Functor.comp_obj, unop_comp, unop_op, unop_id, op_unop,
              Quiver.Hom.unop_op, Quiver.Hom.op_unop, Category.assoc] using
                (MC.mon4 (unop M') (unop N)).symm
          opmon5 := by
            apply Quiver.Hom.unop_inj
            simpa only [S_ot_op, ordinaryMonoidalOp, O_op, Functor.op_obj, Functor.op_map,
              Functor.id_obj, Functor.comp_obj, unop_comp, unop_op,
              Quiver.Hom.unop_op, Quiver.Hom.op_unop] using MC.mon5
          opmon6 := fun M' N => by
            apply Quiver.Hom.unop_inj
            simpa only [S_ot_op, ordinaryMonoidalOp, O_op, RightMonoidalStruct.tMap,
              RightMonoidalStruct.tObj, Functor.op_obj, Functor.op_map, Functor.id_obj,
              Functor.comp_obj, unop_comp, unop_op, op_unop,
              Quiver.Hom.unop_op, Quiver.Hom.op_unop] using MC.mon6 (unop M') (unop N)
          opmon7 := by
            apply Quiver.Hom.unop_inj
            simpa only [S_ot_op, ordinaryMonoidalOp, O_op, Functor.id_obj, unop_comp, unop_op,
              unop_id, Quiver.Hom.unop_op, Quiver.Hom.op_unop] using MC.mon7 }
      refine ⟨O_op, B_op, ⟨?_⟩⟩
      exact
        { v := fun M' N => (tw.v (unop N) (unop M')).op
          v_nat := fun f g => by
            apply Quiver.Hom.unop_inj
            simp only [unop_comp]
            exact (tw.v_nat g.unop f.unop).symm
          twist1 := fun L M' N => by
            apply Quiver.Hom.unop_inj
            simp only [Iso.op_hom]
            let S' := corepInduced S_ot hMon C MC
            have h1 := tw.v_nat (𝟙 (unop N)) (tw.v (unop M') (unop L)).hom
            have h2 := tw.v_nat (tw.v (unop N) (unop M')).hom (𝟙 (unop L))
            have ht := tw.twist1 (unop N) (unop M') (unop L)
            have hL : ((bimonadInduced S_ot_op O_op B_op).γ L M' N ≫
                (bimonadInduced S_ot_op O_op B_op).tMap (tw.v (unop M') (unop L)).hom.op (𝟙 N) ≫
                (tw.v (unop N) (unop (S_ast.opRev.tObj L M'))).hom.op).unop =
                (tw.v (unop N) (S_ast.tObj (unop M') (unop L))).hom ≫
                S'.tMap (𝟙 (unop N)) (tw.v (unop M') (unop L)).hom ≫ S'.γ (unop N) (unop M') (unop L) := by
              rw [unop_comp]
              erw [unop_comp, Quiver.Hom.unop_op, Category.assoc]
              rfl
            have hR : ((bimonadInduced S_ot_op O_op B_op).tMap (𝟙 L) (tw.v (unop N) (unop M')).hom.op ≫
                (tw.v (unop (S_ast.opRev.tObj M' N)) (unop L)).hom.op ≫ S_ast.opRev.γ L M' N).unop =
                S_ast.γ (unop N) (unop M') (unop L) ≫
                (tw.v (S_ast.tObj (unop N) (unop M')) (unop L)).hom ≫
                S'.tMap (tw.v (unop N) (unop M')).hom (𝟙 (unop L)) := by
              rw [unop_comp]
              erw [unop_comp, Quiver.Hom.unop_op, Category.assoc]
              rfl
            exact hL.trans ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ S'.γ (unop N) (unop M') (unop L)) h1.symm).trans
                ((Category.assoc _ _ _).trans
                  (ht.symm.trans
                    ((congrArg (S_ast.γ (unop N) (unop M') (unop L) ≫ ·) h2).trans hR.symm)))))
          twist2 := fun N => by
            apply Quiver.Hom.unop_inj
            simp only [Iso.op_hom]
            exact tw.twist3 (unop N)
          twist3 := fun M' => by
            apply Quiver.Hom.unop_inj
            simp only [Iso.op_hom]
            exact tw.twist2 (unop M') }
    · rintro ⟨O_op, B_op, ⟨tw⟩⟩
      let C : CategoryTheory.Comonad E :=
        { toFunctor := O_op.toFunctor.unop
          ε :=
            { app := fun A => (O_op.η.app (op A)).unop
              naturality := fun {_ _} f => by
                have hn := congrArg Quiver.Hom.unop (O_op.η.naturality f.op)
                simpa using hn.symm }
          δ :=
            { app := fun A => (O_op.μ.app (op A)).unop
              naturality := fun {_ _} f => by
                have hn := congrArg Quiver.Hom.unop (O_op.μ.naturality f.op)
                simpa using hn.symm }
          coassoc := fun A => by
            have ha := congrArg Quiver.Hom.unop (O_op.assoc (op A))
            simpa using ha
          left_counit := fun A => by
            dsimp
            rw [← unop_comp, O_op.left_unit (op A)]
            rfl
          right_counit := fun A => by
            dsimp
            rw [← unop_comp, O_op.right_unit (op A)]
            rfl }
      let MC : MonoidalComonadStruct S_ot hMon C :=
        { C2 := fun M' N => (B_op.O2 (op M') (op N)).unop
          C2_nat := fun f g => by
            have hn := congrArg Quiver.Hom.unop (B_op.O2_nat f.op g.op)
            simpa only [S_ot_op, ordinaryMonoidalOp, C, RightMonoidalStruct.tMap,
              RightMonoidalStruct.tObj, Functor.unop_obj, Functor.unop_map, Functor.id_obj,
              Functor.comp_obj, unop_comp, unop_op, unop_id, op_unop,
              Quiver.Hom.unop_op, Quiver.Hom.op_unop] using hn.symm
          C0 := B_op.O0.unop
          mon1 := fun L M' N => by
            have h1 := congrArg Quiver.Hom.unop (B_op.opmon1 (op L) (op M') (op N))
            simpa only [S_ot_op, ordinaryMonoidalOp, C, RightMonoidalStruct.tMap,
              RightMonoidalStruct.tObj, Functor.unop_obj, Functor.unop_map, Functor.id_obj,
              Functor.comp_obj, unop_comp, unop_op, unop_id, op_unop,
              Quiver.Hom.unop_op, Quiver.Hom.op_unop, Category.assoc] using h1
          mon2 := fun N => by
            have h2 := congrArg Quiver.Hom.unop (B_op.opmon2 (op N))
            simpa only [S_ot_op, ordinaryMonoidalOp, C, RightMonoidalStruct.tMap,
              RightMonoidalStruct.tObj, Functor.unop_obj, Functor.unop_map, Functor.id_obj,
              Functor.comp_obj, unop_comp, unop_op, unop_id, op_unop,
              Quiver.Hom.unop_op, Quiver.Hom.op_unop, Category.assoc] using h2
          mon3 := fun M' => by
            have h3 := congrArg Quiver.Hom.unop (B_op.opmon3 (op M'))
            simpa only [S_ot_op, ordinaryMonoidalOp, C, RightMonoidalStruct.tMap,
              RightMonoidalStruct.tObj, Functor.unop_obj, Functor.unop_map, Functor.id_obj,
              Functor.comp_obj, unop_comp, unop_op, unop_id, op_unop,
              Quiver.Hom.unop_op, Quiver.Hom.op_unop, Category.assoc] using h3
          mon4 := fun M' N => by
            have h4 := congrArg Quiver.Hom.unop (B_op.opmon4 (op M') (op N))
            simpa only [S_ot_op, ordinaryMonoidalOp, C, RightMonoidalStruct.tMap,
              RightMonoidalStruct.tObj, Functor.unop_obj, Functor.unop_map, Functor.id_obj,
              Functor.comp_obj, unop_comp, unop_op, unop_id, op_unop,
              Quiver.Hom.unop_op, Quiver.Hom.op_unop, Category.assoc] using h4.symm
          mon5 := by
            have h5 := congrArg Quiver.Hom.unop B_op.opmon5
            simpa only [S_ot_op, ordinaryMonoidalOp, C, Functor.unop_obj, Functor.unop_map,
              Functor.id_obj, Functor.comp_obj, unop_comp, unop_op,
              Quiver.Hom.unop_op, Quiver.Hom.op_unop] using h5
          mon6 := fun M' N => by
            have h6 := congrArg Quiver.Hom.unop (B_op.opmon6 (op M') (op N))
            simpa only [S_ot_op, ordinaryMonoidalOp, C, RightMonoidalStruct.tMap,
              RightMonoidalStruct.tObj, Functor.unop_obj, Functor.unop_map, Functor.id_obj,
              Functor.comp_obj, unop_comp, unop_op, op_unop,
              Quiver.Hom.unop_op, Quiver.Hom.op_unop] using h6
          mon7 := by
            have h7 := congrArg Quiver.Hom.unop B_op.opmon7
            simpa only [S_ot_op, ordinaryMonoidalOp, C, Functor.id_obj, unop_comp, unop_op,
              unop_id, Quiver.Hom.unop_op, Quiver.Hom.op_unop] using h7 }
      refine ⟨C, MC, ⟨?_⟩⟩
      exact
        { v := fun M' N => (tw.v (op N) (op M')).unop
          v_nat := fun f g => by
            have hn := congrArg Quiver.Hom.unop (tw.v_nat g.op f.op)
            simp only [unop_comp] at hn
            exact hn.symm
          twist1 := fun L M' N => by
            let S' := corepInduced S_ot hMon C MC
            have h1 := congrArg Quiver.Hom.unop (tw.v_nat (tw.v (op N) (op M')).hom (𝟙 (op L)))
            have h2 := congrArg Quiver.Hom.unop (tw.v_nat (𝟙 (op N)) (tw.v (op M') (op L)).hom)
            have ht := congrArg Quiver.Hom.unop (tw.twist1 (op N) (op M') (op L))
            simp only [unop_comp, Category.assoc] at h1 h2 ht
            have hv1 : S_ast.tMap (𝟙 L) (tw.v (op N) (op M')).hom.unop ≫
                (tw.v (op (S'.tObj M' N)) (op L)).hom.unop =
                (tw.v (op (S_ast.tObj M' N)) (op L)).hom.unop ≫
                S'.tMap (𝟙 L) (tw.v (op N) (op M')).hom.unop := h1.symm
            have hv2 : S_ast.tMap (tw.v (op M') (op L)).hom.unop (𝟙 N) ≫
                (tw.v (op N) (op (S'.tObj L M'))).hom.unop =
                (tw.v (op N) (op (S_ast.tObj L M'))).hom.unop ≫
                S'.tMap (tw.v (op M') (op L)).hom.unop (𝟙 N) := h2.symm
            have ht' : (tw.v (op (S_ast.tObj M' N)) (op L)).hom.unop ≫
                S'.tMap (𝟙 L) (tw.v (op N) (op M')).hom.unop ≫ S'.γ L M' N =
                S_ast.γ L M' N ≫ (tw.v (op N) (op (S_ast.tObj L M'))).hom.unop ≫
                S'.tMap (tw.v (op M') (op L)).hom.unop (𝟙 N) := ht
            exact (congrArg (S_ast.γ L M' N ≫ ·) hv2).trans
              (ht'.symm.trans ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ S'.γ L M' N) hv1.symm).trans (Category.assoc _ _ _))))
          twist2 := fun N => by
            have ht := congrArg Quiver.Hom.unop (tw.twist3 (op N))
            simp only [unop_comp] at ht
            exact ht
          twist3 := fun M' => by
            have ht := congrArg Quiver.Hom.unop (tw.twist2 (op M'))
            simp only [unop_comp] at ht
            exact ht }
  have hW_iff : Nonempty (CoValidW S_ot S_ast hMon) ↔ Nonempty (ValidW S_ot_op S_ast.opRev) := by
    constructor
    · rintro ⟨W⟩
      refine ⟨⟨fun M' N => (W.w (unop M') (unop N)).op, ?_, ?_, ?_⟩⟩
      · intro M₁ M₂ N₁ N₂ f g
        apply Quiver.Hom.unop_inj
        simpa only [S_ot_op, ordinaryMonoidalOp, RightMonoidalStruct.opRev,
          RightMonoidalStruct.tMap, RightMonoidalStruct.tObj, unop_comp, unop_op, unop_id,
          op_unop, Quiver.Hom.unop_op, Quiver.Hom.op_unop, Iso.op_hom] using
            (W.w_nat f.unop g.unop).symm
      · intro L M' N
        apply Quiver.Hom.unop_inj
        simpa only [S_ot_op, ordinaryMonoidalOp, RightMonoidalStruct.opRev,
          RightMonoidalStruct.tMap, RightMonoidalStruct.tObj, unop_comp, unop_op, unop_id,
          op_unop, Quiver.Hom.unop_op, Quiver.Hom.op_unop, Iso.op_hom, Iso.op_inv,
          Category.assoc] using (W.coheptagon (unop L) (unop M') (unop N)).symm
      · intro M'
        apply Quiver.Hom.unop_inj
        simpa only [S_ot_op, ordinaryMonoidalOp, RightMonoidalStruct.opRev,
          RightMonoidalStruct.tMap, RightMonoidalStruct.tObj, unop_comp, unop_op, unop_id,
          op_unop, Quiver.Hom.unop_op, Quiver.Hom.op_unop, Iso.op_hom] using
            W.cotetragon (unop M')
    · rintro ⟨W⟩
      refine ⟨⟨fun M' N => (W.w (op M') (op N)).unop, ?_, ?_, ?_⟩⟩
      · intro M₁ M₂ N₁ N₂ f g
        have hn := congrArg Quiver.Hom.unop (W.w_nat f.op g.op)
        simpa only [S_ot_op, ordinaryMonoidalOp, RightMonoidalStruct.opRev,
          RightMonoidalStruct.tMap, RightMonoidalStruct.tObj, unop_comp, unop_op, unop_id,
          op_unop, Quiver.Hom.unop_op, Quiver.Hom.op_unop, Iso.unop_hom] using hn.symm
      · intro L M' N
        have hh := congrArg Quiver.Hom.unop (W.heptagon (op L) (op M') (op N))
        simpa only [S_ot_op, ordinaryMonoidalOp, RightMonoidalStruct.opRev,
          RightMonoidalStruct.tMap, RightMonoidalStruct.tObj, unop_comp, unop_op, unop_id,
          op_unop, Quiver.Hom.unop_op, Quiver.Hom.op_unop, Iso.unop_hom, Iso.unop_inv,
          Category.assoc] using hh.symm
      · intro M'
        have ht := congrArg Quiver.Hom.unop (W.tetragon (op M'))
        simpa only [S_ot_op, ordinaryMonoidalOp, RightMonoidalStruct.opRev,
          RightMonoidalStruct.tMap, RightMonoidalStruct.tObj, unop_comp, unop_op, unop_id,
          op_unop, Quiver.Hom.unop_op, Quiver.Hom.op_unop, Iso.unop_hom] using ht
  have hT_iff : Nonempty (CoTetrahedralIso S_ot S_ast hMon) ↔
      Nonempty (TetrahedralIso S_ot_op S_ast.opRev) := by
    constructor
    · rintro ⟨T⟩
      refine ⟨⟨⟨fun L M' N => (T.t (unop L) (unop M') (unop N)).op, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩⟩
      · intro L L' M₁ M₂ N N' f g h
        apply Quiver.Hom.unop_inj
        simpa only [S_ot_op, ordinaryMonoidalOp, RightMonoidalStruct.opRev,
          RightMonoidalStruct.tMap, RightMonoidalStruct.tObj, unop_comp, unop_op, unop_id,
          op_unop, Quiver.Hom.unop_op, Quiver.Hom.op_unop] using
            (T.t_nat f.unop g.unop h.unop).symm
      · intro K L M' N
        apply Quiver.Hom.unop_inj
        simpa only [S_ot_op, ordinaryMonoidalOp, RightMonoidalStruct.opRev,
          RightMonoidalStruct.tMap, RightMonoidalStruct.tObj, unop_comp, unop_op, unop_id,
          op_unop, Quiver.Hom.unop_op, Quiver.Hom.op_unop, Category.assoc] using
            T.p1 (unop K) (unop L) (unop M') (unop N)
      · intro K L M' N
        apply Quiver.Hom.unop_inj
        simpa only [S_ot_op, ordinaryMonoidalOp, RightMonoidalStruct.opRev,
          RightMonoidalStruct.tMap, RightMonoidalStruct.tObj, unop_comp, unop_op, unop_id,
          op_unop, Quiver.Hom.unop_op, Quiver.Hom.op_unop, Category.assoc] using
            T.p2 (unop K) (unop L) (unop M') (unop N)
      · intro M' N
        apply Quiver.Hom.unop_inj
        simpa only [S_ot_op, ordinaryMonoidalOp, RightMonoidalStruct.opRev,
          RightMonoidalStruct.tMap, RightMonoidalStruct.tObj, unop_comp, unop_op, unop_id,
          op_unop, Quiver.Hom.unop_op, Quiver.Hom.op_unop] using T.tri1 (unop M') (unop N)
      · intro M' N
        apply Quiver.Hom.unop_inj
        simpa only [S_ot_op, ordinaryMonoidalOp, RightMonoidalStruct.opRev,
          RightMonoidalStruct.tMap, RightMonoidalStruct.tObj, unop_comp, unop_op, unop_id,
          op_unop, Quiver.Hom.unop_op, Quiver.Hom.op_unop] using T.tri2 (unop M') (unop N)
      · intro M' N
        have := T.w_isIso (unop M') (unop N)
        change IsIso (S_ast.tMap (𝟙 (unop N)) (inv (S_ot.ε (unop M'))) ≫ T.t (unop M') R (unop N)).op
        infer_instance
    · rintro ⟨T⟩
      refine ⟨⟨fun L M' N => (T.t (op L) (op M') (op N)).unop, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro L L' M₁ M₂ N N' f g h
        have hn := congrArg Quiver.Hom.unop (T.t_nat f.op g.op h.op)
        simpa only [S_ot_op, ordinaryMonoidalOp, RightMonoidalStruct.opRev,
          RightMonoidalStruct.tMap, RightMonoidalStruct.tObj, unop_comp, unop_op, unop_id,
          op_unop, Quiver.Hom.unop_op, Quiver.Hom.op_unop] using hn.symm
      · intro K L M' N
        have hp := congrArg Quiver.Hom.unop (T.p1 (op K) (op L) (op M') (op N))
        simpa only [S_ot_op, ordinaryMonoidalOp, RightMonoidalStruct.opRev,
          RightMonoidalStruct.tMap, RightMonoidalStruct.tObj, unop_comp, unop_op, unop_id,
          op_unop, Quiver.Hom.unop_op, Quiver.Hom.op_unop, Category.assoc] using hp
      · intro K L M' N
        have hp := congrArg Quiver.Hom.unop (T.p2 (op K) (op L) (op M') (op N))
        simpa only [S_ot_op, ordinaryMonoidalOp, RightMonoidalStruct.opRev,
          RightMonoidalStruct.tMap, RightMonoidalStruct.tObj, unop_comp, unop_op, unop_id,
          op_unop, Quiver.Hom.unop_op, Quiver.Hom.op_unop, Category.assoc] using hp
      · intro M' N
        have hu := congrArg Quiver.Hom.unop (T.tet_unit (op M') (op N))
        simpa only [S_ot_op, ordinaryMonoidalOp, RightMonoidalStruct.opRev,
          RightMonoidalStruct.tMap, RightMonoidalStruct.tObj, unop_comp, unop_op, unop_id,
          op_unop, Quiver.Hom.unop_op, Quiver.Hom.op_unop] using hu
      · intro M' N
        have hc := congrArg Quiver.Hom.unop (T.tet_counit (op M') (op N))
        simpa only [S_ot_op, ordinaryMonoidalOp, RightMonoidalStruct.opRev,
          RightMonoidalStruct.tMap, RightMonoidalStruct.tObj, unop_comp, unop_op, unop_id,
          op_unop, Quiver.Hom.unop_op, Quiver.Hom.op_unop] using hc
      · intro M' N
        let f := tetToW T.toTetrahedralHom (op M') (op N)
        have : IsIso f := T.w_isIso (op M') (op N)
        change IsIso f.unop
        exact ⟨⟨(inv f).unop, by rw [← unop_comp, IsIso.inv_hom_id]; rfl,
          by rw [← unop_comp, IsIso.hom_inv_id]; rfl⟩⟩
  exact ⟨hCorep_iff.trans (h86.1.trans hW_iff.symm), hW_iff.trans (h86.2.trans hT_iff.symm)⟩

end Audit.A3451
