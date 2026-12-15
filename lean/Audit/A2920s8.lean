import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2920s8

def lucas : ℕ → ℕ
| 0 => 2
| 1 => 1
| (n + 2) => lucas (n + 1) + lucas n

def rep_count (a₁ a₂ a₃ n : ℕ) : ℕ :=
  (Finset.filter (fun t : ℕ × ℕ × ℕ => a₁ * t.1 + a₂ * t.2.1 + a₃ * t.2.2 = n)
    (Finset.product (Finset.range (n + 1))
      (Finset.product (Finset.range (n + 1)) (Finset.range (n + 1))))).card

noncomputable def g_p (a₁ a₂ a₃ p : ℕ) : ℕ :=
  sSup {n : ℕ | rep_count a₁ a₂ a₃ n ≤ p}

def r_val (i k : ℕ) : ℕ := (lucas i - 1) / Nat.fib k

def claim_1 : Prop :=
  ∀ i k : ℕ, i ≥ 3 → k ≥ 3 →
    (k ≥ i + 4 → g_p (lucas i) (lucas (i + 2)) (lucas (i + k)) 1 = (2 * lucas i - 1) * lucas (i + 2) - lucas i) ∧
    (g_p (lucas i) (lucas (i + 2)) (lucas (2 * i + 3)) 1 = (Nat.fib (i + 3) - 1) * lucas (i + 2) - lucas i) ∧
    (g_p (lucas i) (lucas (i + 2)) (lucas (2 * i + 2)) 1 = (3 * Nat.fib (i - 1) - 1) * lucas (i + 2) + lucas (2 * i + 2) - lucas i) ∧
    (r_val i k ≥ 1 → k ≤ i + 1 →
      ((lucas i - r_val i k * Nat.fib k) * lucas (i + 2) ≥ Nat.fib (k - 2) * lucas i →
        g_p (lucas i) (lucas (i + 2)) (lucas (i + k)) 1 =
          (lucas i - r_val i k * Nat.fib k - 1) * lucas (i + 2) + (r_val i k + 1) * lucas (i + k) - lucas i) ∧
      ((lucas i - r_val i k * Nat.fib k) * lucas (i + 2) < Nat.fib (k - 2) * lucas i →
        g_p (lucas i) (lucas (i + 2)) (lucas (i + k)) 1 =
          (Nat.fib k - 1) * lucas (i + 2) + r_val i k * lucas (i + k) - lucas i))

end Audit.A2920s8
