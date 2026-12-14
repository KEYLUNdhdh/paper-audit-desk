import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s7

noncomputable def primeSet₂ (eps : ℝ) (H : ℕ) : Finset ℕ :=
  (Finset.range (Nat.ceil (eps ^ 2 * (H : ℝ)) + 1)).filter
    (fun p => Nat.Prime p ∧ eps ^ 2 / 2 * (H : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ eps ^ 2 * (H : ℝ))
noncomputable def interval₂ (x omega : ℝ) : Finset ℕ :=
  (Finset.range (Nat.ceil x + 1)).filter (fun n => x / omega < (n : ℝ) ∧ (n : ℝ) ≤ x)
noncomputable def logExpect₂ (x omega : ℝ) (F : ℕ → ℂ) : ℂ :=
  (∑ n ∈ interval₂ x omega, (((n : ℝ)⁻¹ : ℝ) : ℂ) * F n) /
    (∑ n ∈ interval₂ x omega, (((n : ℝ)⁻¹ : ℝ) : ℂ))
noncomputable def claim_1 : Prop :=
  ∀ (a : ℕ) (b h : ℤ) (eps : ℝ), ∃ A0 : ℝ,
    ∀ (A x omega : ℝ) (Hminus Hplus H : ℕ) (g1 g2 : ℕ → ℂ),
      1 ≤ a → h ≠ 0 → 0 < eps → A0 ≤ A → 2 ≤ Hminus → Hminus ≤ H → H ≤ Hplus →
      x / Real.log x ≤ x → omega ≤ x / Real.log x → A ≤ omega →
      (∀ m n : ℕ, m ≠ 0 → n ≠ 0 → g1 (m * n) = g1 m * g1 n) →
      (∀ m n : ℕ, m ≠ 0 → n ≠ 0 → g2 (m * n) = g2 m * g2 n) →
      (∀ n : ℕ, n ≠ 0 → ‖g1 n‖ = 1) →
      (∀ n : ℕ, n ≠ 0 → ‖g2 n‖ = 1) →
      (∃ c0 : ℝ, 0 < c0 ∧ c0 * eps ≤
        ‖logExpect₂ x omega (fun n => if (n : ℤ) ≡ b [ZMOD (a : ℤ)]
          then g1 n * g2 (Int.toNat ((n : ℤ) + h)) else 0)‖) →
      ∃ C : ℝ, 0 < C ∧ C * (eps * (H : ℝ) / Real.log (H : ℝ)) ≤
        ‖logExpect₂ x omega (fun n =>
          ∑ p ∈ primeSet₂ eps H, (star (g1 p) * star (g2 p)) *
            ∑ j ∈ Finset.Icc 1 H,
              (if (1 ≤ (j : ℤ) + (p : ℤ) * h ∧
                    (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ) ∧
                    (a : ℤ) * (n : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)])
               then g1 (a * n + j) *
                    g2 (Int.toNat ((a : ℤ) * (n : ℤ) + (j : ℤ) + (p : ℤ) * h))
               else 0))‖

end Audit.A3478s7
