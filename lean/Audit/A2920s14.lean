import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2920s14

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

def F (n : Nat) : Nat := fib n

def nP3 (p a₁ a₂ a₃ : Nat) : Nat := 0

def rF (i k : Nat) : Nat := (F i - 1) / F k

def claim_1 : Prop :=
  ∀ i k : Nat, i ≥ 3 → k ≥ 1 →
    (k ≥ i + 3 →
      nP3 3 (F i) (F (i + 2)) (F (i + k)) =
        (7 * F i * F (i + 2) - F i - F (i + 2) + 1) / 2) ∧
    (k = 2 * i + 2 →
      nP3 3 (F i) (F (i + 2)) (F (2 * i + 2)) =
        (F i - 1) * F (i + 2) + F (2 * i + 2) - F i) ∧
    (k = 2 * i + 1 →
      nP3 3 (F i) (F (i + 2)) (F (2 * i + 1)) =
        (F i + F (i - 2) - 1) * F (i + 2) + F (2 * i + 1) - F i) ∧
    (k = 2 * i →
      nP3 3 (F i) (F (i + 2)) (F (2 * i)) =
        ((5 * F i - 1) * F (i + 2) - F i + 1) / 2
          - 2 * F i * F (i - 2)) ∧
    (k = 2 * i - 1 → i ≥ 4 →
      nP3 3 (F i) (F (i + 2)) (F (2 * i - 1)) =
        ((F i + 4 * F (i - 1) - 1) * F (i + 2) - F i + 1) / 2
          - 2 * F (i - 1) * F (i - 3)) ∧
    (k = 2 * i - 2 → i ≥ 5 →
      nP3 3 (F i) (F (i + 2)) (F (2 * i - 2)) =
        ((3 * F i - 1) * F (i + 2) - F i + 1) / 2
          - (8 * F i - 15 * F (i - 2)) * F (i - 4)) ∧
    (rF i k ≥ 3 → k ≤ i - 3 →
      nP3 3 (F i) (F (i + 2)) (F (i + k)) =
        ((F i + 6 * F k - 1) * F (i + 2) - F i + 1) / 2
          - ((2 * rF i k * F i - (rF i k + 4) * (rF i k - 3) * F k)
            * F (k - 2)) / 2)

end Audit.A2920s14
