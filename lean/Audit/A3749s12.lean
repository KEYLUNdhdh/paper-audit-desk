import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3749s12

def claim_1 : Prop :=
  ∀ (α β : Type) [DecidableEq α] [DecidableEq β] (A : Finset α) (B : Finset β)
    (R : α → β → Prop) [DecidableRel R] (X : ℝ),
    (B.card : ℝ) ≤ X →
    (∃ c : ℝ, 0 < c ∧ c * X ≤ (((A ×ˢ B).filter fun p => R p.1 p.2).card : ℝ)) →
    ∃ c : ℝ, 0 < c ∧ c * (X ^ 2 / (B.card : ℝ)) ≤
      ((((A ×ˢ A) ×ˢ B).filter fun t => t.1.2 ≠ t.1.1 ∧ R t.1.1 t.2 ∧ R t.1.2 t.2).card : ℝ)

end Audit.A3749s12
