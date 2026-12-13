import Mathlib

set_option autoImplicit false

namespace Audit.A2862s6

def claim_1 : Prop :=
  ∀ (Mat C : Type) (cup : C → C → C) (powC : C → ℕ → C) (degc : C → ℤ)
    (CremStar : C → C) (Delta : Mat → C) (alpha : C)
    (mu : Mat → ℕ → ℤ) (rank : Mat → ℕ) (simple : Mat → Prop)
    (OnE : Mat → ℕ → Prop),
    ∀ (n r k : ℕ) (M : Mat),
      rank M = r + 1 → OnE M n → simple M → k ≤ r →
      mu M k = degc (cup (cup (powC alpha (r - k)) (powC (CremStar alpha) k)) (Delta M))

end Audit.A2862s6
