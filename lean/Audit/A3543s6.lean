import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3543s6

open CategoryTheory

def ExactAt {C : Type} [Category.{0} C] [Preadditive C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  f ≫ g = 0 ∧ ∀ {T : C} (t : T ⟶ Y), t ≫ g = 0 → ∃ s : T ⟶ X, s ≫ f = t

def IsShortExact {C : Type} [Category.{0} C] [Preadditive C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  Mono f ∧ Epi g ∧ ExactAt f g

def IsTorsionPair {C : Type} [Category.{0} C] [Abelian C] (X Y : C → Prop) : Prop :=
  (∀ {A B : C}, X A → Y B → ∀ f : A ⟶ B, f = 0) ∧
  ∀ A : C, ∃ XA YA : C, X XA ∧ Y YA ∧ ∃ f : XA ⟶ A, ∃ g : A ⟶ YA, IsShortExact f g

def IsTTFTriple {C : Type} [Category.{0} C] [Abelian C] (X Y Z : C → Prop) : Prop :=
  IsTorsionPair X Y ∧ IsTorsionPair Y Z

def IsDivisible {C : Type} [Category.{0} C] [Abelian C] (X : C → Prop) (W : C) : Prop :=
  ∀ {K M N : C} (f : K ⟶ M) (g : M ⟶ N), IsShortExact f g → X N → ∀ k : K ⟶ W, ∃ m : M ⟶ W, f ≫ m = k

def IsCodivisible {C : Type} [Category.{0} C] [Abelian C] (Y : C → Prop) (W : C) : Prop :=
  ∀ {K M N : C} (f : K ⟶ M) (g : M ⟶ N), IsShortExact f g → Y K → ∀ n : W ⟶ N, ∃ m : W ⟶ M, m ≫ g = n

def StronglyHereditaryProperty {C : Type} [Category.{0} C] [Abelian C] (X Y : C → Prop) : Prop :=
  ∃ (L : C ⥤ C) (φ : Functor.id C ⟶ L),
    (∀ A : C, X (Limits.kernel (φ.app A))) ∧
    (∀ A : C, X (Limits.cokernel (φ.app A))) ∧
    (∀ A : C, Y (L.obj A)) ∧
    (∀ A : C, IsDivisible X (L.obj A))

def StronglyCohereditaryProperty {C : Type} [Category.{0} C] [Abelian C] (X Y : C → Prop) : Prop :=
  ∃ (Cc : C ⥤ C) (ψ : Cc ⟶ Functor.id C),
    (∀ A : C, Y (Limits.kernel (ψ.app A))) ∧
    (∀ A : C, Y (Limits.cokernel (ψ.app A))) ∧
    (∀ A : C, X (Cc.obj A)) ∧
    (∀ A : C, IsCodivisible Y (Cc.obj A))

def StronglyHereditaryTorsionPair {C : Type} [Category.{0} C] [Abelian C] (X Y : C → Prop) : Prop :=
  IsTorsionPair X Y ∧ StronglyHereditaryProperty X Y

def StronglyCohereditaryTorsionPair {C : Type} [Category.{0} C] [Abelian C] (X Y : C → Prop) : Prop :=
  IsTorsionPair X Y ∧ StronglyCohereditaryProperty X Y

def IsSerreSubcategory {C : Type} [Category.{0} C] [Abelian C] (Y : C → Prop) : Prop :=
  (∀ {A B : C} (f : A ⟶ B), Mono f → Y B → Y A) ∧
  (∀ {A B : C} (f : A ⟶ B), Epi f → Y A → Y B) ∧
  (∀ {A B Cc : C} (f : A ⟶ B) (g : B ⟶ Cc), IsShortExact f g → Y A → Y Cc → Y B)

def IsQuotientFunctor {C D : Type} [Category.{0} C] [Abelian C] [Category.{0} D] [Abelian D]
    (Y : C → Prop) (jstar : C ⥤ D) : Prop :=
  (∀ A : C, Y A ↔ Limits.IsZero (jstar.obj A)) ∧
  (∀ d : D, ∃ c : C, Nonempty (jstar.obj c ≅ d)) ∧
  (∀ {A B Cc : C} (f : A ⟶ B) (g : B ⟶ Cc),
    IsShortExact f g → IsShortExact (jstar.map f) (jstar.map g))

def IsLocalisingSubcategory {C : Type} [Category.{0} C] [Abelian C] (Y : C → Prop) : Prop :=
  IsSerreSubcategory Y ∧
  ∃ (D : Type) (_ : Category.{0} D) (_ : Abelian D) (jstar : C ⥤ D) (jright : D ⥤ C),
    IsQuotientFunctor Y jstar ∧ Nonempty (Adjunction jstar jright)

def IsColocalisingSubcategory {C : Type} [Category.{0} C] [Abelian C] (Y : C → Prop) : Prop :=
  IsSerreSubcategory Y ∧
  ∃ (D : Type) (_ : Category.{0} D) (_ : Abelian D) (jstar : C ⥤ D) (jleft : D ⥤ C),
    IsQuotientFunctor Y jstar ∧ Nonempty (Adjunction jleft jstar)

def claim_1 : Prop :=
  ∀ {C : Type} [Category.{0} C] [Abelian C] (X Y Z : C → Prop),
    IsTTFTriple X Y Z →
    (IsLocalisingSubcategory Y ↔ StronglyHereditaryTorsionPair Y Z) ∧
    (IsColocalisingSubcategory Y ↔ StronglyCohereditaryTorsionPair X Y)

end Audit.A3543s6
