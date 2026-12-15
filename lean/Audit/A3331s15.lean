import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3331s15

noncomputable def claim_1 : Prop :=
  ∀ α β : ℂ,
    (∀ n : ℕ, α ≠ -(n : ℂ)) →
    (∀ n : ℕ, β ≠ -(n : ℂ)) →
    Complex.Gamma α * Complex.Gamma β / Complex.Gamma (α + β) =
      (α + β) / (α * β) *
        ∏' n : ℕ,
          (1 + (α + β) / ((n : ℂ) + 1)) /
            ((1 + α / ((n : ℂ) + 1)) * (1 + β / ((n : ℂ) + 1)))

end Audit.A3331s15
