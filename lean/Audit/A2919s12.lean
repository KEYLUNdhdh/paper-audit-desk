import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2919s12

universe u
open CategoryTheory
def GenMem {A : Type u} [Ring A] (T X : ModuleCat.{u,u} A) : Prop :=
  ∃ I : Type u, ∃ f : ModuleCat.of A (DirectSum I fun _ => ↥T) ⟶ X, Function.Surjective ⇑f
def AddMem {A : Type u} [Ring A] (T X : ModuleCat.{u,u} A) : Prop :=
  ∃ I : Type u, ∃ a : X ⟶ ModuleCat.of A (DirectSum I fun _ => ↥T),
    ∃ b : ModuleCat.of A (DirectSum I fun _ => ↥T) ⟶ X, a ≫ b = 𝟙 X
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
def IsPartialSiltingWrt {A : Type u} [Ring A] {T : ModuleCat.{u,u} A} (σ : ProjPres T) : Prop :=
  IsTorsionClass (DsigmaMem σ) ∧ DsigmaMem σ T
def IsSiltingWrt {A : Type u} [Ring A] {T : ModuleCat.{u,u} A} (σ : ProjPres T) : Prop :=
  ∀ X : ModuleCat.{u,u} A, GenMem T X ↔ DsigmaMem σ X
def HasS3 {A : Type u} [Ring A] {T : ModuleCat.{u,u} A} (σ : ProjPres T) : Prop :=
  ∃ T0 T1 : ModuleCat.{u,u} A, AddMem T T0 ∧ AddMem T T1 ∧
    ∃ φ : ModuleCat.of A A ⟶ T0, ∃ π : T0 ⟶ T1, Function.Surjective ⇑π ∧
      (∀ a : A, π (φ a) = 0) ∧
      (∀ y : ↥T0, π y = 0 ↔ ∃ a : A, φ a = y) ∧
      ∀ X : ModuleCat.{u,u} A, DsigmaMem σ X → ∀ f : ModuleCat.of A A ⟶ X,
        ∃ g : T0 ⟶ X, φ ≫ g = f
def claim_1 : Prop :=
  ∀ (A : Type u) [Ring A] (T : ModuleCat.{u,u} A) (σ : ProjPres T),
    IsSiltingWrt σ ↔ (IsPartialSiltingWrt σ ∧ HasS3 σ)

end Audit.A2919s12
