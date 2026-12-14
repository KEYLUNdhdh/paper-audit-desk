import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s4

def claim_1 : Prop :=
  ∀ (n d : ℕ) (F : Type) [Field F] [Fintype F]
    (W : Submodule F (Fin n → F)) (μ ε₀ : ℝ) (pY : Submodule F (Fin n → F) → ℝ),
    Nat.Prime (Fintype.card F) →
    (n : ℝ) ^ ((n : ℝ) / 2) < (Fintype.card F : ℝ) →
    μ = 1 / 4 - ε₀ / 100 → 0 ≤ d → d ≤ n →
    Module.finrank F W = d → 0 ≤ pY W →
    pY W ≤ (1 - μ) ^ (n - d)

end Audit.A3562s4
