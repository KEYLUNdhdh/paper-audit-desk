import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2920s15

def fib : ℕ → ℕ
| 0 => 0
| 1 => 1
| n + 2 => fib (n + 1) + fib n

def numReps (a b c n : ℕ) : ℕ :=
  (Finset.filter (fun p : ℕ × ℕ × ℕ => a * p.1 + b * p.2.1 + c * p.2.2 = n)
    (Finset.product (Finset.range (n + 1)) (Finset.product (Finset.range (n + 1)) (Finset.range (n + 1))))).card

def nSylFib (a b c p : ℕ) : ℕ :=
  (Finset.filter (fun n : ℕ => numReps a b c n ≤ p) (Finset.range (a * b * c))).card

def claim_1 : Prop :=
  ∀ i k p : ℕ, i ≥ 3 → p ≥ 0 →
  let r := (fib i - 1) / fib k
  r ≥ p →
  nSylFib (fib i) (fib (i + 2)) (fib (i + k)) p =
    ((fib i + 2 * p * fib k - 1) * fib (i + 2) - fib i + 1) / 2
    - (2 * r * fib i - (r + p + 1) * (r - p) * fib k) * fib (k - 2) / 2

end Audit.A2920s15
