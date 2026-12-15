import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s3

def claim_1 : Prop :=
  ∀ {α β : Type} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (T : Finset β) (ρ : α → β),
    T.Nonempty →
    let P : Finset (α × α) :=
      Finset.filter (fun p => ρ p.1 = ρ p.2) (S.product S)
    (P.card : ℝ) ≥ (S.card : ℝ) ^ 2 / (T.card : ℝ)

end Audit.A3490s3
