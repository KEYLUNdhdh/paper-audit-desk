import Mathlib

set_option autoImplicit false

namespace Audit.A3056s1

def IsIsomorphismClosed {R : Type} [Ring R] (𝒞 : ModuleCat.{0} R → Prop) : Prop :=
  ∀ {X Y : ModuleCat.{0} R} (_ : X ≅ Y), 𝒞 X → 𝒞 Y

def IsExtensionClosed {R : Type} [Ring R] (𝒞 : ModuleCat.{0} R → Prop) : Prop :=
  ∀ {X Y Z : ModuleCat.{0} R} {f : X ⟶ Y} {g : Y ⟶ Z},
    Function.Injective ⇑f → Function.Surjective ⇑g →
    (∀ y : Y, (∃ x : X, f x = y) ↔ g y = 0) →
    𝒞 X → 𝒞 Z → 𝒞 Y

def IsWide {R : Type} [Ring R] (𝒞 : ModuleCat.{0} R → Prop) : Prop :=
  IsIsomorphismClosed 𝒞 ∧
  (∀ {X Y : ModuleCat.{0} R} (f : X ⟶ Y), 𝒞 X → 𝒞 Y → 𝒞 (CategoryTheory.Limits.kernel f)) ∧
  (∀ {X Y : ModuleCat.{0} R} (f : X ⟶ Y), 𝒞 X → 𝒞 Y → 𝒞 (CategoryTheory.Limits.cokernel f)) ∧
  IsExtensionClosed 𝒞

def IsTorsionClass {R : Type} [Ring R] (𝒞 : ModuleCat.{0} R → Prop) : Prop :=
  (∀ {X Y : ModuleCat.{0} R} (f : X ⟶ Y), 𝒞 X → Function.Surjective ⇑f → 𝒞 Y) ∧
  IsExtensionClosed 𝒞

def Gen {R : Type} [Ring R] (𝒞 : ModuleCat.{0} R → Prop) (X : ModuleCat.{0} R) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (Y : ι → ModuleCat.{0} R),
    (∀ i, 𝒞 (Y i)) ∧ ∃ f : ModuleCat.of R (∀ i, Y i) ⟶ X, Function.Surjective ⇑f

inductive Filt {R : Type} [Ring R] (𝒞 : ModuleCat.{0} R → Prop) : ModuleCat.{0} R → Prop where
  | of_mem {X : ModuleCat.{0} R} : 𝒞 X → Filt 𝒞 X
  | ext {X Y Z : ModuleCat.{0} R} {f : X ⟶ Y} {g : Y ⟶ Z} :
      Function.Injective ⇑f → Function.Surjective ⇑g →
      (∀ y : Y, (∃ x : X, f x = y) ↔ g y = 0) →
      Filt 𝒞 X → Filt 𝒞 Z → Filt 𝒞 Y

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (A : Type) [Ring A] [Algebra K A]
    [FiniteDimensional K A] (𝒲 : ModuleCat.{0} A → Prop),
    (∀ X : ModuleCat.{0} A, 𝒲 X → Module.Finite A X) → IsWide 𝒲 →
    IsTorsionClass (Filt (Gen 𝒲))

end Audit.A3056s1
