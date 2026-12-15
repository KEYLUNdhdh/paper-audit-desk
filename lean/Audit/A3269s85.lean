import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3269s85

def claim_1 : Prop :=
  ∀ (p q n k : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F] [Fact p.Prime],
    CharP F p → Fintype.card F = q →
    ∀ (D : Finset F), D.card = n → 0 < n → q ≥ n → n ≥ q - 1 → q > 5 →
    ∀ (u : Fin n → F) (du dist : ℕ),
      du = k + 1 → 2 < k → k < q - 3 → ¬ dist = n - k

end Audit.A3269s85
