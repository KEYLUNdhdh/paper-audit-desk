import Mathlib

set_option autoImplicit false

namespace Audit.A3254s2

def claim_1 : Prop :=
  ∀ {α γ : Type} (X : Set α) (Y Z : Set γ) (φ : α → γ),
    Set.Finite X → Set.Finite Y → Y ⊆ Z →
    (Set.ncard {p : α × γ | p.1 ∈ X ∧ p.2 ∈ Y ∧ φ p.1 = p.2} : ℝ) ≤
      (Set.ncard Y : ℝ) ^ ((1 : ℝ) / 2) *
        (Set.ncard {p : α × α | p.1 ∈ X ∧ p.2 ∈ X ∧ φ p.1 = φ p.2} : ℝ) ^ ((1 : ℝ) / 2)

end Audit.A3254s2
