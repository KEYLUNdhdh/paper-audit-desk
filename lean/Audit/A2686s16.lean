import Mathlib

set_option autoImplicit false

namespace Audit.A2686s16

def claim_1 : Prop :=
  ∀ (α β : Type) (X : Finset α) (Lset : Finset β) (d : α → ℕ) (v : ℝ),
    0 < Lset.card →
    v = ∑ x ∈ X, (d x : ℝ) →
    (∑ x ∈ X, ((d x).choose 2 : ℝ)) ≤ ((Lset.card.choose 2 : ℕ) : ℝ) →
    (Lset.card : ℝ) ^ 2 ≥ v * (v / (Lset.card : ℝ) - 1)

end Audit.A2686s16
