import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2919s10

universe u
open CategoryTheory
def GenMem {A : Type u} [Ring A] (T X : ModuleCat.{u,u} A) : Prop :=
  ∃ I : Type u, ∃ f : ModuleCat.of A (DirectSum I fun _ => ↥T) ⟶ X, Function.Surjective ⇑f
def Perp1Mem {A : Type u} [Ring A] (T X : ModuleCat.{u,u} A) : Prop :=
  ∀ (Y : ModuleCat.{u,u} A) (f : X ⟶ Y) (g : Y ⟶ T), Function.Injective ⇑f → Function.Surjective ⇑g →
    (∀ y : ↥Y, g y = 0 ↔ ∃ x : ↥X, f x = y) → ∃ s : Y ⟶ X, f ≫ s = 𝟙 X
def TcircMem {A : Type u} [Ring A] (T X : ModuleCat.{u,u} A) : Prop :=
  ∀ f : T ⟶ X, f = 0
def IsTorsionPair {A : Type u} [Ring A] (P Q : ModuleCat.{u,u} A → Prop) : Prop :=
  (∀ X Y : ModuleCat.{u,u} A, P X → Q Y → ∀ f : X ⟶ Y, f = 0) ∧
  ∀ M : ModuleCat.{u,u} A, ∃ Y Z : ModuleCat.{u,u} A, P Y ∧ Q Z ∧
    ∃ f : Y ⟶ M, ∃ g : M ⟶ Z, Function.Injective ⇑f ∧ Function.Surjective ⇑g ∧
      (∀ z : ↥M, g z = 0 ↔ ∃ y : ↥Y, f y = z)
def IsTorsionClass {A : Type u} [Ring A] (P : ModuleCat.{u,u} A → Prop) : Prop :=
  ∃ Q : ModuleCat.{u,u} A → Prop, IsTorsionPair P Q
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
def IsTilting {A : Type u} [Ring A] (T : ModuleCat.{u,u} A) : Prop :=
  ∀ X : ModuleCat.{u,u} A, GenMem T X ↔ Perp1Mem T X
def IsPartialTilting {A : Type u} [Ring A] (T : ModuleCat.{u,u} A) : Prop :=
  IsTorsionClass (Perp1Mem T) ∧ Perp1Mem T T
def IsPartialSiltingWrt {A : Type u} [Ring A] {T : ModuleCat.{u,u} A} (σ : ProjPres T) : Prop :=
  IsTorsionClass (DsigmaMem σ) ∧ DsigmaMem σ T
def IsSiltingWrt {A : Type u} [Ring A] {T : ModuleCat.{u,u} A} (σ : ProjPres T) : Prop :=
  ∀ X : ModuleCat.{u,u} A, GenMem T X ↔ DsigmaMem σ X
def IsSilting {A : Type u} [Ring A] (T : ModuleCat.{u,u} A) : Prop :=
  ∃ σ : ProjPres T, IsSiltingWrt σ
def ProjDimAtMostOne {A : Type u} [Ring A] (T : ModuleCat.{u,u} A) : Prop :=
  ∃ σ : ProjPres T, Function.Injective ⇑σ.map
def IsSincere {A : Type u} [Ring A] (T : ModuleCat.{u,u} A) : Prop :=
  ∀ P : ModuleCat.{u,u} A, Module.Projective A ↥P → (∃ p : ↥P, p ≠ 0) → ∃ f : P ⟶ T, f ≠ 0
def IsSincereSilting {A : Type u} [Ring A] (T : ModuleCat.{u,u} A) : Prop :=
  IsSilting T ∧ IsSincere T
def claim_1 : Prop :=
  ∀ (A : Type u) [Ring A] (T : ModuleCat.{u,u} A),
    ((IsTilting T ↔ ∃ σ : ProjPres T, Function.Injective ⇑σ.map ∧ IsSiltingWrt σ) ∧
     (IsPartialTilting T ↔ ∃ σ : ProjPres T, Function.Injective ⇑σ.map ∧ IsPartialSiltingWrt σ)) ∧
    (ProjDimAtMostOne T → (IsTilting T ↔ IsSincereSilting T))

end Audit.A2919s10
