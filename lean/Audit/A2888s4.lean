import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2888s4

def claim_1 : Prop :=
  ∀ (n : ℕ) (s : Fin n)
    (A : (Fin n → Option (ℝ × Finset (Fin n))) → Prop)
    (p_idm : (Fin n → Option (ℝ × Finset (Fin n))) → Fin n → ℝ)
    (i : Fin n), i ≠ s →
    ∀ (a₁ a₂ : Fin n → Option (ℝ × Finset (Fin n))),
      A a₁ → A a₂ →
      (∀ j : Fin n, j ≠ i → a₁ j = a₂ j) →
      ((a₁ i = none ∧ a₂ i = none) ∨
       (∃ told : Finset (Fin n), ∃ v₁ v₂ : ℝ,
         a₁ i = some (v₁, told) ∧ a₂ i = some (v₂, told))) →
      p_idm a₁ i = p_idm a₂ i

end Audit.A2888s4
