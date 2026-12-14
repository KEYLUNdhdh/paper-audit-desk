import Mathlib

set_option autoImplicit false

namespace Audit.A3271s31

def claim_1 : Prop :=
  ∀ (m : ℕ) (A : Finset (Fin m)) (Chat AA : ℝ)
    (chat a : Fin m → ℝ) (γhat Cplus : ℝ),
    (∀ j ∈ A, |chat j| = Chat) →
    (∀ j ∈ A, ∀ γ : ℝ, |chat j - γ * a j| = Chat - γ * AA) →
    γhat = ⨅ j ∈ Aᶜ, ⨅ _ : (0 : ℝ) < (Chat - chat j) / (AA - a j),
      (Chat - chat j) / (AA - a j) ∨
    0 < γhat →
    (∀ j ∉ A, ∀ γ : ℝ,
      γ = (Chat - chat j) / (AA - a j) → AA - a j ≠ 0 →
      chat j - γ * a j = Chat - γ * AA) ∧
    (∀ j ∉ A, ∀ γ : ℝ,
      γ = (Chat + chat j) / (AA + a j) → AA + a j ≠ 0 →
      -(chat j - γ * a j) = Chat - γ * AA) ∧
    (0 < γhat ∧
     (∀ γ : ℝ, 0 < γ → γ < γhat → ∀ j ∉ A,
       |chat j - γ * a j| < Chat - γ * AA) ∧
     (∃ jhat ∉ A, |chat jhat - γhat * a jhat| = Chat - γhat * AA ∧
       (A ∪ {jhat} : Finset (Fin m)) = A ∪ {jhat}) ∧
     Cplus = Chat - γhat * AA)

end Audit.A3271s31
