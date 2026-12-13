import Mathlib

set_option autoImplicit false

namespace Audit.A2920s11

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)
termination_by n => n
decreasing_by
  all_goals omega

def lucas : Nat → Nat
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas n + lucas (n + 1)
termination_by n => n
decreasing_by
  all_goals omega

def claim_1 : Prop :=
  ∀ (gp : Nat → Nat → Nat → Nat → Nat)
    (i k p : Nat),
    3 ≤ i ∧ 3 ≤ k ∧ p = 0 ∧
    Nat.gcd (lucas i) (lucas (i + 2)) = 1 ∧
    let r := (lucas i - 1) / fib k
    r ≥ p ∧ (r ≠ 0 ∨ p ≠ 0) →
      gp p (lucas i) (lucas (i + 2)) (lucas (i + k)) =
        ite
          ((lucas i - r * fib k) * lucas (i + 2) ≥ fib (k - 2) * lucas i)
          ((lucas i - r * fib k - 1) * lucas (i + 2) +
            (r + p) * lucas (i + k) - lucas i)
          ((fib k - 1) * lucas (i + 2) +
            (r + p - 1) * lucas (i + k) - lucas i)

end Audit.A2920s11
