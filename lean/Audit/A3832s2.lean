import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3832s2

noncomputable def claim_1 : Prop :=
  ∀ (N T n : ℕ) (G : ℕ → ℝ),
    0 < N → 0 < T → 2 ≤ n →
    (∀ m, 0 ≤ G m) →
    (∀ k : ℕ, 1 ≤ k → k ≤ n →
      (N : ℝ) ^ k * (T : ℝ) ^ (2 * n - k) *
      (Finset.Ico 0 k).prod (fun j => (2 * n - 2 * j - 1 : ℝ)) *
      (G 2) ^ (k - 1 : ℤ) * G (2 * n - 2 * k + 2) < 0 ∨
      0 ≤ (N : ℝ) ^ k * (T : ℝ) ^ (2 * n - k) *
      (Finset.Ico 0 k).prod (fun j => (2 * n - 2 * j - 1 : ℝ)) *
      (G 2) ^ (k - 1 : ℤ) * G (2 * n - 2 * k + 2)) →
    ∀ k : ℕ, 1 ≤ k → k ≤ n - 1 →
      let f := fun j : ℕ =>
        (N : ℝ) ^ j * (T : ℝ) ^ (2 * n - j) *
        (Finset.Ico 0 j).prod (fun i => (2 * n - 2 * i - 1 : ℝ)) *
        (G 2) ^ (j - 1 : ℤ) * G (2 * n - 2 * j + 2)
      f (k + 1) - f k ≥ f k - f (k - 1)

end Audit.A3832s2
