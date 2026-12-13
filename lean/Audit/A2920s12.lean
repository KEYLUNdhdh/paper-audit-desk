import Mathlib

set_option autoImplicit false

namespace Audit.A2920s12

noncomputable def numRep (a b c n : Nat) : Nat :=
  Nat.card { t : Nat × Nat × Nat // t.1 * a + t.2.1 * b + t.2.2 * c = n }

noncomputable def syl1 (a b c : Nat) : Nat :=
  Nat.card { n : Nat // numRep a b c n ≤ 1 }

def claim_1 : Prop :=
  ∀ i k : Nat, 3 ≤ i → 3 ≤ k →
    (i + 2 ≤ k →
      (syl1 (Nat.fib i) (Nat.fib (i + 2)) (Nat.fib (i + k)) : ℚ) =
        (1 / 2) * (3 * (Nat.fib i : ℚ) * (Nat.fib (i + 2) : ℚ) - (Nat.fib i : ℚ) - (Nat.fib (i + 2) : ℚ) + 1)) ∧
    ((k = i ∨ k = i + 1) →
      (syl1 (Nat.fib i) (Nat.fib (i + 2)) (Nat.fib (2 * i + 1)) : ℚ) =
        (1 / 2) * (3 * (Nat.fib i : ℚ) * (Nat.fib (i + 2) : ℚ) - (Nat.fib i : ℚ) - (Nat.fib (i + 2) : ℚ) + 1) -
          (2 * (Nat.fib i : ℚ) - (Nat.fib k : ℚ)) * (Nat.fib (k - 2) : ℚ)) ∧
    (∀ r : Nat, r = (Nat.fib i - 1) / Nat.fib k → 1 ≤ r → k ≤ i - 1 →
      (syl1 (Nat.fib i) (Nat.fib (i + 2)) (Nat.fib (i + k)) : ℚ) =
        (1 / 2) * (((Nat.fib i : ℚ) + 2 * (Nat.fib k : ℚ) - 1) * (Nat.fib (i + 2) : ℚ) - (Nat.fib i : ℚ) + 1) -
          ((r : ℚ) * (Nat.fib i : ℚ) - (((r : ℚ) - 1) * ((r : ℚ) + 2) / 2) * (Nat.fib k : ℚ)) * (Nat.fib (k - 2) : ℚ))

end Audit.A2920s12
