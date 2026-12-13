import Mathlib

set_option autoImplicit false

namespace Audit.A2920s15

def fib : Nat → Nat
| 0 => 0
| 1 => 1
| n + 2 => fib (n + 1) + fib n
noncomputable def repC (a b c : Nat) (n : Int) : Nat :=
  Nat.card { t : Nat × Nat × Nat // ((a * t.1 + b * t.2.1 + c * t.2.2 : Nat) : Int) = n }
noncomputable def gp (a b c p : Nat) : Int :=
  sSup { n : Int | repC a b c n ≤ p }
noncomputable def np (a b c p : Nat) : Nat :=
  Nat.card { n : Int // repC a b c n ≤ p }
noncomputable def claim_1 : Prop :=
  ∀ i k p : Nat, 3 ≤ i → 3 ≤ k →
    let r : Nat := (fib i - 1) / fib k;
    p ≤ r →
    (np (fib i) (fib (i + 2)) (fib (i + k)) p : ℚ) =
      (1 / 2 : ℚ) * (((fib i : ℚ) + 2 * (p : ℚ) * (fib k : ℚ) - 1) * (fib (i + 2) : ℚ) - (fib i : ℚ) + 1)
      - (1 / 2 : ℚ) * (2 * (r : ℚ) * (fib i : ℚ) - ((r : ℚ) + (p : ℚ) + 1) * ((r : ℚ) - (p : ℚ)) * (fib k : ℚ)) * (fib (k - 2) : ℚ)

end Audit.A2920s15
