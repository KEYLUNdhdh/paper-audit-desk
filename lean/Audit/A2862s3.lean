import Mathlib

set_option autoImplicit false

namespace Audit.A2862s3

def claim_1 : Prop :=
  ∀ (Mat C : Type) (cup : C → C → C) (degc : C → ℤ) (CremStar : C → C)
    (Delta : Mat → C) (Trunc : ℕ → Mat → Mat) (U : ℕ → Mat)
    (mu : Mat → ℕ → ℤ) (rank : Mat → ℕ) (simple : Mat → Prop)
    (OnE : Mat → ℕ → Prop),
    ∀ (n r k : ℕ) (M : Mat),
      rank M = r + 1 → OnE M n → simple M → k ≤ r →
      mu M k = degc (cup (Delta (Trunc (n - k) (U n))) (CremStar (Delta (Trunc k M))))

end Audit.A2862s3
