import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2920s11

def fib : ℕ → ℕ
| 0 => 0
| 1 => 1
| n + 2 => fib (n + 1) + fib n

def luc : ℕ → ℕ
| 0 => 2
| 1 => 1
| n + 2 => luc (n + 1) + luc n

def numReps (a b c n : ℕ) : ℕ :=
  (Finset.filter (fun p : ℕ × ℕ × ℕ => a * p.1 + b * p.2.1 + c * p.2.2 = n)
    (Finset.product (Finset.range (n + 1)) (Finset.product (Finset.range (n + 1)) (Finset.range (n + 1))))).card

def gpLucas (a b c p : ℕ) : ℕ :=
  (Finset.filter (fun n : ℕ => numReps a b c n ≤ p) (Finset.range (a * b * c))).sup id

def claim_1 : Prop :=
  ∀ i k p : ℕ, i ≥ 3 → p ≥ 0 →
  let r := (luc i - 1) / fib k
  r ≥ p → (r, p) ≠ (0, 0) →
  gpLucas (luc i) (luc (i + 2)) (luc (i + k)) p =
    if (luc i - r * fib k) * luc (i + 2) ≥ fib (k - 2) * luc i then
      (luc i - r * fib k - 1) * luc (i + 2) + (r + p) * luc (i + k) - luc i
    else
      (fib k - 1) * luc (i + 2) + (r + p - 1) * luc (i + k) - luc i

end Audit.A2920s11
