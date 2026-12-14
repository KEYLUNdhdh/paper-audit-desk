import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1983s1

def claim_1 : Prop :=
  ∀ (n : ℕ), n ≥ 3 →
    ∃ (G : SimpleGraph (Fin n))
      (X₁ X₂ X₃ : Finset (Fin n)),
      (∀ v : Fin n,
        (v ∈ X₁ ∧ v ∉ X₂ ∧ v ∉ X₃) ∨
        (v ∉ X₁ ∧ v ∈ X₂ ∧ v ∉ X₃) ∨
        (v ∉ X₁ ∧ v ∉ X₂ ∧ v ∈ X₃)) ∧
      ∀ vₗ vₘ vₜ : Fin n,
        ((vₗ ∈ X₁ ∧ vₘ ∈ X₁ ∧ vₜ ∈ X₂) ∨
         (vₗ ∈ X₁ ∧ vₘ ∈ X₁ ∧ vₜ ∈ X₃) ∨
         (vₗ ∈ X₂ ∧ vₘ ∈ X₂ ∧ vₜ ∈ X₁) ∨
         (vₗ ∈ X₂ ∧ vₘ ∈ X₂ ∧ vₜ ∈ X₃) ∨
         (vₗ ∈ X₃ ∧ vₘ ∈ X₃ ∧ vₜ ∈ X₁) ∨
         (vₗ ∈ X₃ ∧ vₘ ∈ X₃ ∧ vₜ ∈ X₂)) →
          G.Adj vₜ vₗ ∨ G.Adj vₜ vₘ

end Audit.A1983s1
