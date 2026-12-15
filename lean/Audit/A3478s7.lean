import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s7

open Filter Asymptotics
def claim_1 : Prop :=
  ∀ (a : ℕ) (b h : ℤ) (eps : ℝ) (Hminus Hplus H : ℕ)
    (g1 g2 : ℕ → ℂ) (Expect : (ℕ → ℂ) → ℂ),
    1 ≤ a →
    h ≠ 0 →
    0 < eps →
    Hminus ≤ H →
    H ≤ Hplus →
    1 < H →
    (∀ n : ℕ, ‖g1 n‖ = 1) →
    (∀ n : ℕ, ‖g2 n‖ = 1) →
    (∀ m n : ℕ, m ≠ 0 → n ≠ 0 → g1 (m * n) = g1 m * g1 n) →
    (∀ m n : ℕ, m ≠ 0 → n ≠ 0 → g2 (m * n) = g2 m * g2 n) →
    (∃ c : ℝ, 0 < c ∧ c * eps ≤ ‖Expect (fun n : ℕ =>
      (if (n : ℤ) % (a : ℤ) = b % (a : ℤ) then (1 : ℂ) else 0) *
        g1 n * g2 ((n : ℤ) + h).toNat)‖) →
    ∃ C : ℝ, 0 < C ∧ C * eps * ((H : ℝ) / Real.log (H : ℝ)) ≤
      ‖Expect (fun n : ℕ =>
        ∑ p ∈ Finset.filter
            (fun p : ℕ => Nat.Prime p ∧
              (eps ^ 2 / 2) * (H : ℝ) ≤ (p : ℝ) ∧
              (p : ℝ) ≤ eps ^ 2 * (H : ℝ))
            (Finset.range (Nat.ceil (eps ^ 2 * (H : ℝ)) + 1)),
          ∑ j ∈ Finset.filter
              (fun j : ℕ => 1 ≤ (j : ℤ) + (p : ℤ) * h ∧
                (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ))
              (Finset.Icc 1 H),
            (starRingEnd ℂ) (g1 p) * (starRingEnd ℂ) (g2 p) *
              (if ((a : ℤ) * (n : ℤ) + (j : ℤ)) % ((a : ℤ) * (p : ℤ)) =
                  ((p : ℤ) * b) % ((a : ℤ) * (p : ℤ)) then (1 : ℂ) else 0) *
              g1 (a * n + j) *
              g2 (((a : ℤ) * (n : ℤ) + (j : ℤ) + (p : ℤ) * h).toNat))‖

end Audit.A3478s7
