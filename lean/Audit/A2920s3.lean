import Mathlib

set_option autoImplicit false

namespace Audit.A2920s3

def fib : Nat → Nat
| 0 => 0
| 1 => 1
| n + 2 => fib (n + 1) + fib n
noncomputable def repC (a b c : Nat) (n : Int) : Nat :=
  Nat.card { t : Nat × Nat × Nat // ((a * t.1 + b * t.2.1 + c * t.2.2 : Nat) : Int) = n }
noncomputable def gp (a b c p : Nat) : Int :=
  sSup { n : Int | repC a b c n ≤ p }
noncomputable def claim_1 : Prop :=
  ∀ i : Nat, 3 ≤ i →
    (∀ k : Nat, k ≥ i + 2 →
      gp (fib i) (fib (i + 2)) (fib (i + k)) 1 =
        (2 * (fib i : Int) - 1) * (fib (i + 2) : Int) - (fib i : Int)) ∧
    gp (fib i) (fib (i + 2)) (fib (2 * i + 1)) 1 =
      ((fib (i - 2) : Int) - 1) * (fib (i + 2) : Int) + (fib (2 * i + 1) : Int) - (fib i : Int) ∧
    gp (fib i) (fib (i + 2)) (fib (2 * i)) 1 =
      ((fib i : Int) - 1) * (fib (i + 2) : Int) + (fib (2 * i) : Int) - (fib i : Int) ∧
    ∀ k : Nat, 3 ≤ k →
      let r : Int := (((fib i - 1) / fib k : Nat) : Int);
      1 ≤ r → k ≤ i - 1 →
      gp (fib i) (fib (i + 2)) (fib (i + k)) 1 =
        if ((fib i : Int) - r * (fib k : Int)) * (fib (i + 2) : Int) ≥ (fib (k - 2) : Int) * (fib i : Int)
        then ((fib i : Int) - r * (fib k : Int) - 1) * (fib (i + 2) : Int) + (r + 1) * (fib (i + k) : Int) - (fib i : Int)
        else ((fib k : Int) - 1) * (fib (i + 2) : Int) + r * (fib (i + k) : Int) - (fib i : Int)

end Audit.A2920s3
