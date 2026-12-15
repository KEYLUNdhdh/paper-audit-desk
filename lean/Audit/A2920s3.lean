import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2920s3

def fib : ℕ → ℕ
| 0 => 0
| 1 => 1
| n + 2 => fib (n + 1) + fib n

def numReps (a b c n : ℕ) : ℕ :=
  (Finset.filter (fun p : ℕ × ℕ × ℕ => a * p.1 + b * p.2.1 + c * p.2.2 = n)
    (Finset.product (Finset.range (n + 1)) (Finset.product (Finset.range (n + 1)) (Finset.range (n + 1))))).card

def g1Fib (a b c : ℕ) : ℕ :=
  (Finset.filter (fun n : ℕ => numReps a b c n ≤ 1) (Finset.range (a * b * c))).sup id

def claim_1 : Prop :=
  ∀ i : ℕ, i ≥ 3 →
  (∀ k : ℕ, k ≥ i + 2 →
    g1Fib (fib i) (fib (i + 2)) (fib (i + k)) = (2 * fib i - 1) * fib (i + 2) - fib i) ∧
  (g1Fib (fib i) (fib (i + 2)) (fib (2 * i + 1)) = (fib (i - 2) - 1) * fib (i + 2) + fib (2 * i + 1) - fib i) ∧
  (g1Fib (fib i) (fib (i + 2)) (fib (2 * i)) = (fib i - 1) * fib (i + 2) + fib (2 * i) - fib i) ∧
  (∀ k : ℕ,
    let r := (fib i - 1) / fib k
    r ≥ 1 →
    g1Fib (fib i) (fib (i + 2)) (fib (i + k)) =
      if (fib i - r * fib k) * fib (i + 2) ≥ fib (k - 2) * fib i then
        (fib i - r * fib k - 1) * fib (i + 2) + (r + 1) * fib (i + k) - fib i
      else
        (fib k - 1) * fib (i + 2) + r * fib (i + k) - fib i)

end Audit.A2920s3
