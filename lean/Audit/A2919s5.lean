import Mathlib

set_option autoImplicit false

namespace Audit.A2919s5

open CategoryTheory
def InAdd {A : Type} [Ring A] (T X : ModuleCat A) : Prop :=
  ∃ (ι : Type) (f : X ⟶ ModuleCat.of A (ι → ↥T)) (g : ModuleCat.of A (ι → ↥T) ⟶ X), f ≫ g = 𝟙 X
def InGen {A : Type} [Ring A] (T X : ModuleCat A) : Prop :=
  ∃ (ι : Type) (f : ModuleCat.of A (ι → ↥T) ⟶ X), Function.Surjective f
def InPres {A : Type} [Ring A] (T X : ModuleCat A) : Prop :=
  ∃ (Y Z : ModuleCat A), InAdd T Y ∧ InAdd T Z ∧ ∃ (d : Z ⟶ Y) (e : Y ⟶ X) (h : d ≫ e = 0), Epi e ∧ (ShortComplex.mk d e h).Exact
def Ext1Vanish {A : Type} [Ring A] (T X : ModuleCat A) : Prop :=
  ∀ (E : ModuleCat A) (i : X ⟶ E) (p : E ⟶ T) (h : i ≫ p = 0), Mono i → Epi p → (ShortComplex.mk i p h).Exact → ∃ s : T ⟶ E, s ≫ p = 𝟙 T
def IsQuasitilting {A : Type} [Ring A] (T : ModuleCat A) : Prop :=
  (∀ X, InPres T X ↔ InGen T X) ∧ ∀ X, InGen T X → Ext1Vanish T X
def IsFinendo {A : Type} [Ring A] (T : ModuleCat A) : Prop :=
  Module.Finite (Module.End A ↥T) ↥T
def IsStarModule {A : Type} [Ring A] (T : ModuleCat A) : Prop :=
  (∀ X, InGen T X ↔ InPres T X) ∧
  ∀ {X Y E : ModuleCat A} (i : X ⟶ E) (p : E ⟶ Y) (h : i ≫ p = 0), Mono i → Epi p → (ShortComplex.mk i p h).Exact → InGen T E → ∀ g : T ⟶ Y, ∃ f : T ⟶ E, f ≫ p = g
def IsLeftGenApproximation {A : Type} [Ring A] (T : ModuleCat A) {M B : ModuleCat A} (φ : M ⟶ B) : Prop :=
  InGen T B ∧ ∀ {Y : ModuleCat A}, InGen T Y → ∀ g : M ⟶ Y, ∃ h : B ⟶ Y, φ ≫ h = g
def claim_1 : Prop :=
  ∀ {A : Type} [Ring A] (T : ModuleCat A),
    ((IsFinendo T ∧ IsQuasitilting T) ↔
     ((∀ X, InGen T X → Ext1Vanish T X) ∧
      ∃ (T0 T1 : ModuleCat A), InAdd T T0 ∧ InAdd T T1 ∧ ∃ (φ : ModuleCat.of A A ⟶ T0) (ψ : T0 ⟶ T1) (h : φ ≫ ψ = 0), Epi ψ ∧ (ShortComplex.mk φ ψ h).Exact ∧ IsLeftGenApproximation T φ))

end Audit.A2919s5
