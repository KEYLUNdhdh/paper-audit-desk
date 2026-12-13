import Mathlib

set_option autoImplicit false

namespace Audit.A3056s3

open CategoryTheory

def IsEpiMap {C : Type*} [Category C] {X Y : C} (f : X ⟶ Y) : Prop :=
  ∀ {Z : C} (a b : Y ⟶ Z), f ≫ a = f ≫ b → a = b

def IsMonoMap {C : Type*} [Category C] {X Y : C} (f : X ⟶ Y) : Prop :=
  ∀ {Z : C} (a b : Z ⟶ X), a ≫ f = b ≫ f → a = b

def IsExtensionClosed (A : Type) [Ring A] (S : Set (ModuleCat A)) : Prop :=
  ∀ {X Y Z : ModuleCat A} {f : X ⟶ Y} {g : Y ⟶ Z} (hg : f ≫ g = 0),
    (ShortComplex.mk f g hg).Exact → IsMonoMap f → IsEpiMap g →
    X ∈ S → Z ∈ S → Y ∈ S

def IsWideSubcat (A : Type) [Ring A] (W : Set (ModuleCat A)) : Prop :=
  (∀ {X Y : ModuleCat A} (f : X ⟶ Y), X ∈ W → Y ∈ W →
    CategoryTheory.Limits.kernel f ∈ W) ∧
  (∀ {X Y : ModuleCat A} (f : X ⟶ Y), X ∈ W → Y ∈ W →
    CategoryTheory.Limits.cokernel f ∈ W) ∧
  IsExtensionClosed A W

def IsTorsionSubcat (A : Type) [Ring A] (T : Set (ModuleCat A)) : Prop :=
  (∀ {X Y : ModuleCat A} (f : X ⟶ Y), IsEpiMap f → X ∈ T → Y ∈ T) ∧
  IsExtensionClosed A T

inductive GenPred (A : Type) [Ring A] (W : Set (ModuleCat A)) : ModuleCat A → Prop
  | mem {X : ModuleCat A} (h : X ∈ W) : GenPred A W X
  | quot {X Y : ModuleCat A} (h : GenPred A W Y) (f : Y ⟶ X)
      (hf : IsEpiMap f) : GenPred A W X
  | biprod {X Y : ModuleCat A} (hX : GenPred A W X) (hY : GenPred A W Y) :
      GenPred A W (CategoryTheory.Limits.biprod X Y)

inductive FiltPred (A : Type) [Ring A] (W : Set (ModuleCat A)) : ModuleCat A → Prop
  | ofGen {X : ModuleCat A} (h : GenPred A W X) : FiltPred A W X
  | ext {X Y Z : ModuleCat A} {f : X ⟶ Y} {g : Y ⟶ Z} (hg : f ≫ g = 0)
      (hexact : (ShortComplex.mk f g hg).Exact)
      (hmono : IsMonoMap f) (hepi : IsEpiMap g)
      (hX : FiltPred A W X) (hZ : FiltPred A W Z) : FiltPred A W Y

def genSubcat (A : Type) [Ring A] (W : Set (ModuleCat A)) : Set (ModuleCat A) :=
  {X | GenPred A W X}

def filtSubcat (A : Type) [Ring A] (W : Set (ModuleCat A)) : Set (ModuleCat A) :=
  {X | FiltPred A W X}

def torsionOfWide (A : Type) [Ring A] (W : Set (ModuleCat A)) : Set (ModuleCat A) :=
  filtSubcat A (genSubcat A W)

def alphaSubcat (A : Type) [Ring A] (T : Set (ModuleCat A)) : Set (ModuleCat A) :=
  {X | X ∈ T ∧ ∀ {Y : ModuleCat A} (g : Y ⟶ X), Y ∈ T →
    CategoryTheory.Limits.kernel g ∈ T}

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (A : Type) [Ring A] [Algebra K A]
    [FiniteDimensional K A] (W : Set (ModuleCat A)),
    IsWideSubcat A W →
    W = alphaSubcat A (torsionOfWide A W) ∧
    (∀ (W₁ W₂ : Set (ModuleCat A)), IsWideSubcat A W₁ → IsWideSubcat A W₂ →
      torsionOfWide A W₁ = torsionOfWide A W₂ → W₁ = W₂)

end Audit.A3056s3
