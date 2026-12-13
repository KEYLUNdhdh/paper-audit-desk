import Mathlib

set_option autoImplicit false

namespace Audit.A2920s8

def fib : Nat → Nat
| 0 => 0
| 1 => 1
| n + 2 => fib (n + 1) + fib n
def luc : Nat → Nat
| 0 => 2
| 1 => 1
| n + 2 => luc (n + 1) + luc n
noncomputable def repC (a b c : Nat) (n : Int) : Nat :=
  Nat.card { t : Nat × Nat × Nat // ((a * t.1 + b * t.2.1 + c * t.2.2 : Nat) : Int) = n }
noncomputable def gp (a b c p : Nat) : Int :=
  sSup { n : Int | repC a b c n ≤ p }
noncomputable def claim_1 : Prop :=
  ∀ i : Nat, 3 ≤ i →
    (∀ k : Nat, k ≥ i + 4 →
      gp (luc i) (luc (i + 2)) (luc (i + k)) 1 =
        (2 * (luc i : Int) - 1) * (luc (i + 2) : Int) - (luc i : Int)) ∧
    gp (luc i) (luc (i + 2)) (luc (2 * i + 3)) 1 =
      ((fib (i + 3) : Int) - 1) * (luc (i + 2) : Int) - (luc i : Int) ∧
    gp (luc i) (luc (i + 2)) (luc (2 * i + 2)) 1 =
      (3 * (fib (i - 1) : Int) - 1) * (luc (i + 2) : Int) + (luc (2 * i + 2) : Int) - (luc i : Int) ∧
    ∀ k : Nat, 3 ≤ k →
      let r : Int := (((luc i - 1) / fib k : Nat) : Int);
      1 ≤ r → k ≤ i + 1 →
      gp (luc i) (luc (i + 2)) (luc (i + k)) 1 =
        if ((luc i : Int) - r * (fib k : Int)) * (luc (i + 2) : Int) ≥ (fib (k - 2) : Int) * (luc i : Int)
        then ((luc i : Int) - r * (fib k : Int) - 1) * (luc (i + 2) : Int) + (r + 1) * (luc (i + k) : Int) - (luc i : Int)
        else ((fib k : Int) - 1) * (luc (i + 2) : Int) + r * (luc (i + k) : Int) - (luc i : Int)

end Audit.A2920s8
