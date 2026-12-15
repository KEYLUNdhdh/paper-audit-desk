import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2919s5

def IsAdd {R : Type} [Ring R] (T M : ModuleCat.{0} R) : Prop :=
  ∃ (ι : Type) (N : ModuleCat.{0} R),
    Nonempty ((DirectSum ι fun _ : ι => ↥T) ≃ₗ[R] (↥M × ↥N))

def IsGen {R : Type} [Ring R] (T M : ModuleCat.{0} R) : Prop :=
  ∃ (P : ModuleCat.{0} R), IsAdd T P ∧
    ∃ f : ↥P →ₗ[R] ↥M, Function.Surjective f

def IsPres {R : Type} [Ring R] (T M : ModuleCat.{0} R) : Prop :=
  ∃ (P₀ P₁ : ModuleCat.{0} R), IsAdd T P₀ ∧ IsAdd T P₁ ∧
    ∃ f : ↥P₁ →ₗ[R] ↥P₀,
      Nonempty (↥M ≃ₗ[R] (↥P₀ ⧸ LinearMap.range f))

def ExtProjectiveInGen {R : Type} [Ring R] (T : ModuleCat.{0} R) : Prop :=
  ∀ (M E : ModuleCat.{0} R), IsGen T M →
    ∀ (f : ↥M →ₗ[R] ↥E) (g : ↥E →ₗ[R] ↥T),
      Function.Injective f → Function.Surjective g →
      LinearMap.ker g = LinearMap.range f →
      ∃ s : ↥T →ₗ[R] ↥E, g ∘ₗ s = LinearMap.id

def IsQuasitilting {R : Type} [Ring R] (T : ModuleCat.{0} R) : Prop :=
  (∀ M : ModuleCat.{0} R, IsPres T M ↔ IsGen T M) ∧ ExtProjectiveInGen T

def IsFinendo {R : Type} [Ring R] (T : ModuleCat.{0} R) : Prop :=
  ∃ s : Finset ↥T, ∀ x : ↥T,
    ∃ c : ↥T → (↥T →ₗ[R] ↥T), x = ∑ t ∈ s, c t t

def IsFinendoQuasitilting {R : Type} [Ring R] (T : ModuleCat.{0} R) : Prop :=
  IsFinendo T ∧ IsQuasitilting T

def claim_1 : Prop :=
  ∀ (A : Type) [Ring A] (T : ModuleCat.{0} Aᵐᵒᵖ),
    (IsFinendoQuasitilting T ↔
      (ExtProjectiveInGen T ∧
        ∃ (T₀ T₁ : ModuleCat.{0} Aᵐᵒᵖ), IsAdd T T₀ ∧ IsAdd T T₁ ∧
          ∃ (φ : A →ₗ[Aᵐᵒᵖ] ↥T₀) (ψ : ↥T₀ →ₗ[Aᵐᵒᵖ] ↥T₁),
            LinearMap.ker ψ = LinearMap.range φ ∧ Function.Surjective ψ ∧
            ∀ (M : ModuleCat.{0} Aᵐᵒᵖ), IsGen T M →
              ∀ h : A →ₗ[Aᵐᵒᵖ] ↥M,
                ∃ k : ↥T₀ →ₗ[Aᵐᵒᵖ] ↥M, k ∘ₗ φ = h))

end Audit.A2919s5
