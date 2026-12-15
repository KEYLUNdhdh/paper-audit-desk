import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2964s1

def twistedMul {K : Type} [Group K] [Fintype K] [DecidableEq K] (α : K → K → ℂ) (f g : K → ℂ) : K → ℂ :=
  fun c => ∑ a : K, ∑ b : K, if a * b = c then α a b * f a * g b else 0

def basisElt {K : Type} [DecidableEq K] (a : K) : K → ℂ :=
  fun b => if b = a then 1 else 0

def IsIrredCharTwisted {K : Type} [Group K] [Fintype K] [DecidableEq K] (α : K → K → ℂ) (χ : K → ℂ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ ρ : (K → ℂ) → Matrix (Fin n) (Fin n) ℂ,
    (∀ f g : K → ℂ, ρ (twistedMul α f g) = ρ f * ρ g) ∧
    (∀ S : Submodule ℂ (Fin n → ℂ), (∀ v : Fin n → ℂ, v ∈ S → ∀ f : K → ℂ, Matrix.mulVec (ρ f) v ∈ S) → S = ⊥ ∨ S = ⊤) ∧
    (∀ a : K, χ a = Matrix.trace (ρ (basisElt a)))

def claim_1 : Prop :=
  ∀ (K : Type) [Group K] [Fintype K] [DecidableEq K] (α : K → K → ℂ) (χ₁ χ₂ : K → ℂ),
    (∃ n : ℕ, 0 < n ∧ ∀ a b : K, (α a b) ^ n = 1) →
    (∀ a b c : K, α a b * α (a * b) c = α b c * α a (b * c)) →
    (∀ a b : K, ‖α a b‖ = 1) →
    IsIrredCharTwisted α χ₁ →
    IsIrredCharTwisted α χ₂ →
    (1 / (Fintype.card K : ℂ)) * (∑ a : K, χ₁ a * starRingEnd ℂ (χ₂ a)) = if χ₁ = χ₂ then 1 else 0

end Audit.A2964s1
