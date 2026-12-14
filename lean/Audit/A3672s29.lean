import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s29

open Filter
def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop,
      ∃ (G : SimpleGraph (Fin n)) (σ : Fin n → ℝ) (E : ℝ),
        E = ∑ i, σ i ∧
        (1 - ε) * ((n : ℝ) / 2) * (1 + Real.sqrt (n : ℝ)) ≤ E

end Audit.A3672s29
