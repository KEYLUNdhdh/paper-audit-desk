import Mathlib

set_option autoImplicit false

namespace Audit.A3140s9

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F],
    Fintype.card F = 3 ^ 6 →
    ∃ (trace : F → ZMod 3) (beta : F),
      beta ≠ 0 ∧
      (∀ x : F, x ≠ 0 → ∃ y : ℕ, beta ^ y = x) ∧
      ∃ (C₁ : Finset F)
        (word₁ : F → F → ZMod 3)
        (dimension₁ minimumDistance₁ : ℕ)
        (weights₁ multiplicities₁ : List ℕ),
        C₁.card = 224 ∧
        dimension₁ = 6 ∧
        minimumDistance₁ = 144 ∧
        weights₁ = [144, 162] ∧
        multiplicities₁ = [504, 224] ∧
        (∀ b : F, ∀ d ∈ C₁, word₁ b d = trace (b * d)) ∧
      ∃ (C₂ : Finset F)
        (word₂ : F → F → ZMod 3)
        (dimension₂ minimumDistance₂ : ℕ)
        (weights₂ multiplicities₂ : List ℕ),
        C₂.card = 260 ∧
        dimension₂ = 6 ∧
        minimumDistance₂ = 162 ∧
        weights₂ = [162, 180] ∧
        multiplicities₂ = [260, 468] ∧
        (∀ b : F, ∀ d ∈ C₂, word₂ b d = trace (b * d))

end Audit.A3140s9
