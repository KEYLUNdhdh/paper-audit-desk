import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3277s2

def claim_1 : Prop :=
  ∀ {Z : Type*} [AddCommGroup Z] {A B : Set Z} {G : Set (Z × Z)},
    (∀ p : Z × Z, p ∈ G → p.1 ∈ A ∧ p.2 ∈ B) →
    ∀ (a₀ b₀ b₀' a₁ b₁ b₁' a₂ b₂ b₂' a₃ b₃ b₃' : Z),
      (a₀, b₀) ∈ G → (a₀, b₀') ∈ G →
      (a₁, b₁) ∈ G → (a₁, b₁') ∈ G →
      (a₂, b₂) ∈ G → (a₂, b₂') ∈ G →
      (a₃, b₃) ∈ G → (a₃, b₃') ∈ G →
      (a₀ + b₀, a₀ + b₀') = (a₁ + b₁, a₁ + b₁') →
      (b₁, b₁') = (b₂, b₂') →
      (a₂ + b₂, b₂') = (a₃ + b₃, b₃') →
      a₀ + b₀ = a₁ + b₁ ∧ a₀ + b₀' = a₁ + b₁' ∧ b₁ = b₂ ∧ b₂ = b₂'

end Audit.A3277s2
