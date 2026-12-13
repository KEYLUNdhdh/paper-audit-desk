import Mathlib

set_option autoImplicit false

namespace Audit.A2920s2

def fib : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

def luc : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | n + 2 => luc (n + 1) + luc n

def rep0 (a b c n : ℤ) : Prop :=
  ∃ x y z : ℕ, (x : ℤ) * a + (y : ℤ) * b + (z : ℤ) * c = n

def claim_1 : Prop :=
  ∀ i k : ℕ, 3 ≤ i → 3 ≤ k →
    ∀ G : ℤ,
      (¬ rep0 (luc i) (luc (i + 2)) (luc (i + k)) G ∧
        ∀ m : ℤ, G < m → rep0 (luc i) (luc (i + 2)) (luc (i + k)) m) →
      let r : ℤ := (luc i - 1) / fib k
      G =
        if r = 0 ∨ (r ≥ 1 ∧ (luc i - r * fib k) * luc (i + 2) > fib (k - 2) * luc i) then
          (luc i - 1) * luc (i + 2) - luc i * (r * fib (k - 2) + 1)
        else
          (r * fib k - 1) * luc (i + 2) - luc i * ((r - 1) * fib (k - 2) + 1)

end Audit.A2920s2
