import Mathlib

set_option autoImplicit false

namespace Audit.A2920s14

def Fib (n : ℕ) : ℚ := (Nat.fib n : ℚ)

noncomputable def repCount (a b c m : ℕ) : ℕ :=
  Nat.card { t : ℕ × ℕ × ℕ // a * t.1 + b * t.2.1 + c * t.2.2 = m }

noncomputable def nSyl (p a b c : ℕ) : ℚ :=
  (({m : ℕ | repCount a b c m ≤ p}).ncard : ℚ)

def claim_1 : Prop :=
  ∀ i k : ℕ, 3 ≤ i → 3 ≤ k →
    (k ≥ i + 3 →
      nSyl 3 (Nat.fib i) (Nat.fib (i + 2)) (Nat.fib (i + k)) =
        (1 / 2) * (7 * Fib i * Fib (i + 2) - Fib i - Fib (i + 2) + 1)) ∧
    (nSyl 3 (Nat.fib i) (Nat.fib (i + 2)) (Nat.fib (2 * i + 2)) =
      (Fib i - 1) * Fib (i + 2) + Fib (2 * i + 2) - Fib i) ∧
    (nSyl 3 (Nat.fib i) (Nat.fib (i + 2)) (Nat.fib (2 * i + 1)) =
      (Fib i + Fib (i - 2) - 1) * Fib (i + 2) + Fib (2 * i + 1) - Fib i) ∧
    (nSyl 3 (Nat.fib i) (Nat.fib (i + 2)) (Nat.fib (2 * i)) =
      (1 / 2) * ((5 * Fib i - 1) * Fib (i + 2) - Fib i + 1) -
        2 * Fib i * Fib (i - 2)) ∧
    (4 ≤ i →
      nSyl 3 (Nat.fib i) (Nat.fib (i + 2)) (Nat.fib (2 * i - 1)) =
        (1 / 2) * ((Fib i + 4 * Fib (i - 1) - 1) * Fib (i + 2) - Fib i + 1) -
          2 * Fib (i - 1) * Fib (i - 3)) ∧
    (5 ≤ i →
      nSyl 3 (Nat.fib i) (Nat.fib (i + 2)) (Nat.fib (2 * i - 2)) =
        (1 / 2) * ((3 * Fib i - 1) * Fib (i + 2) - Fib i + 1) -
          (8 * Fib i - 15 * Fib (i - 2)) * Fib (i - 4)) ∧
    (let r := (Nat.fib i - 1) / Nat.fib k;
     r ≥ 3 → k ≤ i - 3 →
      nSyl 3 (Nat.fib i) (Nat.fib (i + 2)) (Nat.fib (i + k)) =
        (1 / 2) * ((Fib i + 6 * Fib k - 1) * Fib (i + 2) - Fib i + 1) -
          (1 / 2) * (2 * (r : ℚ) * Fib i -
            ((r : ℚ) + 4) * ((r : ℚ) - 3) * Fib k) * Fib (k - 2))

end Audit.A2920s14
