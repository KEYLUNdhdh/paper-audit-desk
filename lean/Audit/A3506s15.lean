import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3506s15

def claim_1 : Prop :=
  ∀ (ϵ : ℝ) (k : ℕ),
    0 < ϵ → ϵ < 1 → k = Nat.ceil (2 / ϵ) → ϵ > 1 / k

end Audit.A3506s15
