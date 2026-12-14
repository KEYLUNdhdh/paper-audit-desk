import Mathlib

set_option autoImplicit false

namespace Audit.A3348s79

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (p q n k m : ℕ) [CharP F p] [Fact p.Prime],
    q = Fintype.card F → p = ringChar F → 0 < n → 1 ≤ k → k ≤ n →
    ∀ (D : Finset F), D.card = n →
    ∀ (u : Polynomial F), u.Monic → u.natDegree = k + m → 0 ≤ m → m ≤ n - k →
    ∃ b : Fin (k + m) → F,
      u = Polynomial.X ^ (k + m) +
        ∑ j : Fin (k + m), Polynomial.C ((-1 : F) ^ (j.val + 1) * b j) *
          Polynomial.X ^ (k + m - (j.val + 1))

end Audit.A3348s79
