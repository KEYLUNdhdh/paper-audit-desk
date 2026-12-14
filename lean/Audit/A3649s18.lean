import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s18

def has_two_low_degree {n : ℕ} (deg : Fin n → ℕ) (d : ℕ) : Prop :=
  ∃ (S : Finset (Fin n)), S.card = 2 ∧
    (∀ v ∈ S, deg v = d) ∧
    (∀ v ∉ S, deg v = d + 1)

def claim_1 : Prop :=
  ∀ (n : ℕ) (hn : n ≥ 4) (deg : Fin n → ℕ) (m : ℕ) (μ : ℝ),
  has_two_low_degree deg (n - 2) →
  (∑ v : Fin n, (deg v : ℕ)) = 2 * m →
  μ = ((n : ℝ) - 3 + Real.sqrt ((n : ℝ) ^ 2 + 2 * (n : ℝ) - 7)) / 2 →
  (2 * m = n ^ 2 - n - 2) →
  (μ - 2 * (m : ℝ) / (n : ℝ)) =
    (Real.sqrt ((n : ℝ) ^ 2 + 2 * (n : ℝ) - 7) - ((n : ℝ) + 1 - 4 / (n : ℝ))) / 2 ∧
  (μ - 2 * (m : ℝ) / (n : ℝ)) =
    (4 * (n : ℝ) - 8) / ((n : ℝ) ^ 2 * (Real.sqrt ((n : ℝ) ^ 2 + 2 * (n : ℝ) - 7) + ((n : ℝ) + 1 - 4 / (n : ℝ)))) ∧
  (μ - 2 * (m : ℝ) / (n : ℝ)) >
    (4 * (n : ℝ) - 8) / ((n : ℝ) ^ 2 * ((n : ℝ) + 1 + ((n : ℝ) + 1 - 4 / (n : ℝ)))) ∧
  (μ - 2 * (m : ℝ) / (n : ℝ)) ≥ (2 * (n : ℝ) - 4) / ((n : ℝ) * ((n : ℝ) ^ 2 + (n : ℝ) - 2)) ∧
  (μ - 2 * (m : ℝ) / (n : ℝ)) ≥ 1 / ((n : ℝ) ^ 2 + (n : ℝ) - 2) ∧
  1 / ((n : ℝ) ^ 2 + (n : ℝ) - 2) = 1 / (2 * (m : ℝ) + 2 * (n : ℝ))

end Audit.A3649s18
