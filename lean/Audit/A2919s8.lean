import Mathlib

set_option autoImplicit false

namespace Audit.A2919s8

open CategoryTheory

universe u

abbrev ModObj (A : Type u) [Ring A] := ModuleCat.{u} Aᵐᵒᵖ

def CopObj {A : Type u} [Ring A] {ι : Type u} (Y : ι → ModObj A) : ModObj A :=
  ModuleCat.of Aᵐᵒᵖ (DirectSum ι fun i => ↥(Y i))

def InAdd {A : Type u} [Ring A] (T X : ModObj A) : Prop :=
  ∃ (ι : Type u) (f : X ⟶ CopObj (fun _ : ι => T))
    (g : CopObj (fun _ : ι => T) ⟶ X), f ≫ g = 𝟙 X

def InGen {A : Type u} [Ring A] (T X : ModObj A) : Prop :=
  ∃ (ι : Type u) (f : CopObj (fun _ : ι => T) ⟶ X),
    Function.Surjective (fun x => f x)

def InPres {A : Type u} [Ring A] (T X : ModObj A) : Prop :=
  ∃ (ι κ : Type u)
    (f : CopObj (fun _ : ι => T) ⟶ CopObj (fun _ : κ => T))
    (g : CopObj (fun _ : κ => T) ⟶ X),
    Function.Surjective (fun x => g x) ∧
    ∀ y, g y = 0 → ∃ u, f u = y

def ExtVanishes {A : Type u} [Ring A] (M X : ModObj A) : Prop :=
  ∀ (E : ModObj A) (i : X ⟶ E) (p : E ⟶ M),
    Function.Injective (fun x => i x) →
    Function.Surjective (fun x => p x) →
    (∀ e, p e = 0 → ∃ x, i x = e) →
    ∃ s : E ⟶ X, i ≫ s = 𝟙 X

def ExtProjIn {A : Type u} [Ring A] (𝒯 : ModObj A → Prop) (M : ModObj A) : Prop :=
  ∀ X, 𝒯 X → ExtVanishes M X

def Finendo {A : Type u} [Ring A] (T : ModObj A) : Prop :=
  ∃ (n : ℕ) (x : Fin n → ↥T), ∀ y : ↥T,
    ∃ r : Fin n → Module.End Aᵐᵒᵖ ↥T, y = ∑ i, (r i) (x i)

def Quasitilting {A : Type u} [Ring A] (T : ModObj A) : Prop :=
  ExtProjIn (fun X => InGen T X) T ∧ ∀ X, InGen T X ↔ InPres T X

def FinendoQuasitilting {A : Type u} [Ring A] (T : ModObj A) : Prop :=
  Finendo T ∧ Quasitilting T

def IsTorsionClass {A : Type u} [Ring A] (𝒯 : ModObj A → Prop) : Prop :=
  (∀ X Y, 𝒯 Y → (∃ f : Y ⟶ X, Function.Surjective (fun x => f x)) → 𝒯 X) ∧
  (∀ X Y Z (f : X ⟶ Y) (g : Y ⟶ Z), 𝒯 X → 𝒯 Z →
    Function.Injective (fun x => f x) →
    Function.Surjective (fun x => g x) →
    (∀ y, g y = 0 → ∃ x, f x = y) → 𝒯 Y) ∧
  (∀ (ι : Type u) (Y : ι → ModObj A), (∀ i, 𝒯 (Y i)) →
    𝒯 (CopObj Y))

def LeftApprox {A : Type u} [Ring A] (𝒯 : ModObj A → Prop)
    {M B : ModObj A} (φ : M ⟶ B) : Prop :=
  𝒯 B ∧ ∀ (C : ModObj A) (g : M ⟶ C), 𝒯 C → ∃ h : B ⟶ C, φ ≫ h = g

def ApproxProp {A : Type u} [Ring A] (𝒯 : ModObj A → Prop) : Prop :=
  ∀ M : ModObj A, ∃ (B C : ModObj A) (φ : M ⟶ B) (ψ : B ⟶ C),
    LeftApprox 𝒯 φ ∧ ExtProjIn 𝒯 C ∧
    Function.Surjective (fun x => ψ x) ∧
    ∀ b, ψ b = 0 → ∃ m, φ m = b

def finendoSetoid (A : Type u) [Ring A] :
    Setoid {T : ModObj A // FinendoQuasitilting T} :=
  ⟨fun a b => ∀ X, InAdd a.1 X ↔ InAdd b.1 X,
    ⟨fun _ X => Iff.rfl, fun h X => (h X).symm,
      fun h₁ h₂ X => (h₁ X).trans (h₂ X)⟩⟩

def claim_1 : Prop :=
  ∀ (A : Type u) [Ring A],
    Nonempty (Quotient (finendoSetoid A) ≃
      {𝒯 : ModObj A → Prop // IsTorsionClass 𝒯 ∧ ApproxProp 𝒯})

end Audit.A2919s8
