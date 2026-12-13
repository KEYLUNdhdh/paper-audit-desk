import Mathlib

set_option autoImplicit false

namespace Audit.A3056s2

def IsWide {A : Type} [Ring A] (W : ModuleCat.{0} A → Prop) : Prop :=
  (∀ X : ModuleCat.{0} A, W X → Module.Finite A X) ∧
  (∀ X Y : ModuleCat.{0} A, W X → (∃ e : X ≃ₗ[A] Y, True) → W Y) ∧
  (∀ X Y : ModuleCat.{0} A, ∀ f : X →ₗ[A] Y, W X → W Y →
    W (ModuleCat.of A (LinearMap.ker f))) ∧
  (∀ X Y : ModuleCat.{0} A, ∀ f : X →ₗ[A] Y, W X → W Y →
    W (ModuleCat.of A (Y ⧸ LinearMap.range f))) ∧
  (∀ X M N : ModuleCat.{0} A, ∀ f : M →ₗ[A] X, ∀ g : X →ₗ[A] N,
    W M → W N → Module.Finite A X → Function.Injective f →
    Function.Surjective g →
    (∀ x : X, g x = 0 ↔ ∃ m : M, f m = x) → W X)

def InGen {A : Type} [Ring A] (W : ModuleCat.{0} A → Prop)
    (X : ModuleCat.{0} A) : Prop :=
  ∃ n : ℕ, ∃ Y : Fin n → ModuleCat.{0} A,
    (∀ i : Fin n, W (Y i)) ∧
    ∃ f : (∀ i : Fin n, Y i) →ₗ[A] X, Function.Surjective f

inductive InFilt {A : Type} [Ring A] (C : ModuleCat.{0} A → Prop) :
    ModuleCat.{0} A → Prop where
  | mem {X : ModuleCat.{0} A} (h : C X) : InFilt C X
  | ext {X M N : ModuleCat.{0} A} (hM : InFilt C M) (hN : InFilt C N)
      (f : M →ₗ[A] X) (g : X →ₗ[A] N) (hf : Function.Injective f)
      (hg : Function.Surjective g)
      (hker : ∀ x : X, g x = 0 ↔ ∃ m : M, f m = x) : InFilt C X

def claim_1 : Prop :=
  ∀ {K A : Type} [Field K] [IsAlgClosed K] [Ring A] [Algebra K A]
      [FiniteDimensional K A] (Wcal : ModuleCat.{0} A → Prop),
    IsWide Wcal →
    ∀ (W : ModuleCat.{0} A) (S : Submodule A W), Wcal W →
      InFilt (InGen Wcal) (ModuleCat.of A S) → Wcal (ModuleCat.of A S)

end Audit.A3056s2
