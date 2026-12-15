import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2919s1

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
def claim_1 : Prop :=
  ∀ (A : Type u) [Ring A] (T : ModuleCat.{u,u} A),
    (∀ X : ModuleCat.{u,u} A, GenMem T X → Perp1Mem T X) →
    IsTorsionPair (GenMem T) (TcircMem T)

end Audit.A2919s1
