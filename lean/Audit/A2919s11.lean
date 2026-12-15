import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2919s11

universe u
open CategoryTheory
def GenMem {A : Type u} [Ring A] (T X : ModuleCat.{u,u} A) : Prop :=
  ∃ I : Type u, ∃ f : ModuleCat.of A (DirectSum I fun _ => ↥T) ⟶ X, Function.Surjective ⇑f
def AddMem {A : Type u} [Ring A] (T X : ModuleCat.{u,u} A) : Prop :=
  ∃ I : Type u, ∃ a : X ⟶ ModuleCat.of A (DirectSum I fun _ => ↥T),
    ∃ b : ModuleCat.of A (DirectSum I fun _ => ↥T) ⟶ X, a ≫ b = 𝟙 X
def Perp1Mem {A : Type u} [Ring A] (T X : ModuleCat.{u,u} A) : Prop :=
  ∀ (Y : ModuleCat.{u,u} A) (f : X ⟶ Y) (g : Y ⟶ T), Function.Injective ⇑f → Function.Surjective ⇑g →
    (∀ y : ↥Y, g y = 0 ↔ ∃ x : ↥X, f x = y) → ∃ s : Y ⟶ X, f ≫ s = 𝟙 X
def PresMem {A : Type u} [Ring A] (T X : ModuleCat.{u,u} A) : Prop :=
  ∃ Y : ModuleCat.{u,u} A, AddMem T Y ∧ ∃ f : Y ⟶ X, Function.Surjective ⇑f ∧
    ∃ K : ModuleCat.{u,u} A, GenMem T K ∧ ∃ incl : K ⟶ Y, Function.Injective ⇑incl ∧
      ∀ y : ↥Y, f y = 0 ↔ ∃ k : ↥K, incl k = y
def IsFinendo {A : Type u} [Ring A] (T : ModuleCat.{u,u} A) : Prop :=
  ∀ (I : Type u) (X : I → ModuleCat.{u,u} A), (∀ i : I, GenMem T (X i)) →
    GenMem T (ModuleCat.of A (∀ i : I, ↥(X i)))
def IsQuasitilting {A : Type u} [Ring A] (T : ModuleCat.{u,u} A) : Prop :=
  (∀ X : ModuleCat.{u,u} A, GenMem T X → Perp1Mem T X) ∧
  ∀ X : ModuleCat.{u,u} A, GenMem T X ↔ PresMem T X
def IsFaithful {A : Type u} [Ring A] (T : ModuleCat.{u,u} A) : Prop :=
  ∀ a : A, (∀ x : ↥T, a • x = 0) → a = 0
structure ProjPres {A : Type u} [Ring A] (T : ModuleCat.{u,u} A) where
  Pminus : ModuleCat.{u,u} A
  P0 : ModuleCat.{u,u} A
  map : Pminus ⟶ P0
  epi : P0 ⟶ T
  projMinus : Module.Projective A ↥Pminus
  proj0 : Module.Projective A ↥P0
  epiSurj : Function.Surjective ⇑epi
  kerEq : ∀ y : ↥P0, epi y = 0 ↔ ∃ x : ↥Pminus, map x = y
def DsigmaMem {A : Type u} [Ring A] {T : ModuleCat.{u,u} A} (σ : ProjPres T) (X : ModuleCat.{u,u} A) : Prop :=
  ∀ f : σ.Pminus ⟶ X, ∃ g : σ.P0 ⟶ X, σ.map ≫ g = f
def IsSiltingWrt {A : Type u} [Ring A] {T : ModuleCat.{u,u} A} (σ : ProjPres T) : Prop :=
  ∀ X : ModuleCat.{u,u} A, GenMem T X ↔ DsigmaMem σ X
def IsSilting {A : Type u} [Ring A] (T : ModuleCat.{u,u} A) : Prop :=
  ∃ σ : ProjPres T, IsSiltingWrt σ
def IsTilting {A : Type u} [Ring A] (T : ModuleCat.{u,u} A) : Prop :=
  ∀ X : ModuleCat.{u,u} A, GenMem T X ↔ Perp1Mem T X
def IsFaithfulSilting {A : Type u} [Ring A] (T : ModuleCat.{u,u} A) : Prop :=
  IsFaithful T ∧ IsSilting T
def IsFinendoQuasitilting {A : Type u} [Ring A] (T : ModuleCat.{u,u} A) : Prop :=
  IsFinendo T ∧ IsQuasitilting T
def IsFaithfulFinendoQuasitilting {A : Type u} [Ring A] (T : ModuleCat.{u,u} A) : Prop :=
  IsFaithful T ∧ IsFinendoQuasitilting T
def claim_1 : Prop :=
  ∀ (A : Type u) [Ring A] (T : ModuleCat.{u,u} A),
    (IsSilting T → IsFinendoQuasitilting T) ∧
    ((IsTilting T ↔ IsFaithfulSilting T) ∧ (IsTilting T ↔ IsFaithfulFinendoQuasitilting T))

end Audit.A2919s11
