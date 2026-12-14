import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3522s7

def claim_1 : Prop :=
  ∀ (n r : ℕ), 0 < n → 0 < r →
  ∀ (G : SimpleGraph (Fin n)), G.Connected →
  ∃ (S : Finset (Fin n)),
    (∀ v : Fin n, ∃ w ∈ S, G.dist v w ≤ (r : ℕ∞)) ∧
    S.card ≤ Nat.ceil ((n : ℚ) / (r + 1 : ℚ))

end Audit.A3522s7
