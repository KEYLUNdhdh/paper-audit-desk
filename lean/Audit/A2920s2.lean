import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2920s2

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

def g0Lucas (a b c : ℕ) : ℕ :=
  (Finset.filter (fun n : ℕ => numReps a b c n ≤ 0) (Finset.range (a * b * c))).sup id

def claim_1 : Prop :=
  ∀ i k : ℕ, i ≥ 3 → k ≥ 3 →
  let r := (luc i - 1) / fib k
  g0Lucas (luc i) (luc (i + 2)) (luc (i + k)) =
    if r = 0 ∨ (r ≥ 1 ∧ (luc i - r * fib k) * luc (i + 2) > fib (k - 2) * luc i) then
      (luc i - 1) * luc (i + 2) - luc i * (r * fib (k - 2) + 1)
    else
      (r * fib k - 1) * luc (i + 2) - luc i * ((r - 1) * fib (k - 2) + 1)

end Audit.A2920s2
