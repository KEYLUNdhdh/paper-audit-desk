import Mathlib

set_option autoImplicit false

namespace Audit.A2920s6

def fib : Nat → Nat
| 0 => 0
| 1 => 1
| n + 2 => fib (n + 1) + fib n
noncomputable def repC (a b c : Nat) (n : Int) : Nat :=
  Nat.card { t : Nat × Nat × Nat // ((a * t.1 + b * t.2.1 + c * t.2.2 : Nat) : Int) = n }
noncomputable def gp (a b c p : Nat) : Int :=
  sSup { n : Int | repC a b c n ≤ p }
noncomputable def claim_1 : Prop :=
  ∀ i k p : Nat, 3 ≤ i → 3 ≤ k →
    let r : Int := (((fib i - 1) / fib k : Nat) : Int);
    (p : Int) ≤ r → ¬ (r = 0 ∧ p = 0) →
    gp (fib i) (fib (i + 2)) (fib (i + k)) p =
      if ((fib i : Int) - r * (fib k : Int)) * (fib (i + 2) : Int) ≥ (fib (k - 2) : Int) * (fib i : Int)
      then ((fib i : Int) - r * (fib k : Int) - 1) * (fib (i + 2) : Int) + (r + (p : Int)) * (fib (i + k) : Int) - (fib i : Int)
      else ((fib k : Int) - 1) * (fib (i + 2) : Int) + (r + (p : Int) - 1) * (fib (i + k) : Int) - (fib i : Int)

end Audit.A2920s6
