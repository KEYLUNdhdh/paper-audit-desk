import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2920s6

def fib : ℕ → ℕ
| 0 => 0
| 1 => 1
| n + 2 => fib (n + 1) + fib n

def numReps (a b c n : ℕ) : ℕ :=
  (Finset.filter (fun p : ℕ × ℕ × ℕ => a * p.1 + b * p.2.1 + c * p.2.2 = n)
    (Finset.product (Finset.range (n + 1)) (Finset.product (Finset.range (n + 1)) (Finset.range (n + 1))))).card

def gPFib (a b c p : ℕ) : ℕ :=
  (Finset.filter (fun n : ℕ => numReps a b c n ≤ p) (Finset.range (a * b * c))).sup id

def claim_1 : Prop :=
  ∀ i k p : ℕ, i ≥ 3 → p ≥ 0 →
  let r := (fib i - 1) / fib k
  r ≥ p → (r, p) ≠ (0, 0) →
  gPFib (fib i) (fib (i + 2)) (fib (i + k)) p =
    if (fib i - r * fib k) * fib (i + 2) ≥ fib (k - 2) * fib i then
      (fib i - r * fib k - 1) * fib (i + 2) + (r + p) * fib (i + k) - fib i
    else
      (fib k - 1) * fib (i + 2) + (r + p - 1) * fib (i + k) - fib i

end Audit.A2920s6
