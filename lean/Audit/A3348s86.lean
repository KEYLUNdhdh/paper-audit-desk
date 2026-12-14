import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s86

def claim_1 : Prop :=
  ∀ (p q n k : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F] [Fact p.Prime],
    CharP F p → Fintype.card F = q →
    ∀ (D : Finset F), D.card = n → 0 < n → q ≥ n → n ≥ q - 1 → q > 5 →
    ∀ (u : Fin n → F) (du dist : ℕ),
      du = k + 1 → 2 < k → k < q - 3 →
      ((¬ dist = n - k) ↔ ∀ b : F, ∃ x : Fin (k + 1) → F,
        Function.Injective x ∧ (∀ i, x i ∈ D) ∧ ∑ i, x i = b)

end Audit.A3348s86
