import Mathlib

set_option autoImplicit false

namespace Audit.A3348s91

def claim_1 : Prop :=
  ∀ (p q k : ℕ) [NeZero k] (F : Type) [Field F] [Fintype F] [DecidableEq F]
      (y x x' : Fin k → F),
    Nat.Prime p → CharP F p → Fintype.card F = q → 0 < k → p ∣ k →
    (∀ i, i ≠ 0 → x 0 - x i = y i) →
    (∀ i, i ≠ 0 → x' 0 - x' i = y i) →
    x 0 = x' 0 → x = x'

end Audit.A3348s91
