import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s32

def parity_bracket (r : ℤ) : ℝ :=
  if Even r then 0 else 1

noncomputable def lambda_ij (m n : ℕ) (r₁ r₂ : ℕ) (i j : ℕ) : ℝ :=
  2 * (Real.cos (((2 * (i : ℝ) - parity_bracket r₁) * Real.pi) / (m : ℝ)) +
       Real.cos (((2 * (j : ℝ) - parity_bracket r₂) * Real.pi) / (n : ℝ)) - 1)

noncomputable def lambda_ij_L (m n : ℕ) (r₁ r₂ : ℕ) (i j : ℕ) : ℝ :=
  8 - 2 * (Real.cos (((2 * (i : ℝ) - parity_bracket r₁) * Real.pi) / (m : ℝ)) +
           Real.cos (((2 * (j : ℝ) - parity_bracket r₂) * Real.pi) / (n : ℝ)))

noncomputable def toroidal_line_energy (m n : ℕ) (r₁ r₂ : ℕ) : ℝ :=
  4 * (m : ℝ) * (n : ℝ) + 2 * ∑ i ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 n,
    |Real.cos (((2 * (i : ℝ) - parity_bracket r₁) * Real.pi) / (m : ℝ)) +
     Real.cos (((2 * (j : ℝ) - parity_bracket r₂) * Real.pi) / (n : ℝ)) - 1|

def claim_1 : Prop :=
  ∀ (m n r₁ r₂ : ℕ),
    0 ≤ r₁ → r₁ ≤ m →
    0 ≤ r₂ → r₂ ≤ n →
    m ≥ 1 → n ≥ 1 →
    (∀ i j : ℕ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n →
      (Even (r₁ : ℤ) ∧ Even (r₂ : ℤ) ∧ i = m ∧ j = n → lambda_ij m n r₁ r₂ i j = 2) ∧
      (¬ (Even (r₁ : ℤ) ∧ Even (r₂ : ℤ) ∧ i = m ∧ j = n) → lambda_ij m n r₁ r₂ i j < 2)) ∧
    (∀ i j : ℕ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n →
      (Even (r₁ : ℤ) ∧ Even (r₂ : ℤ) ∧ i = m ∧ j = n → lambda_ij_L m n r₁ r₂ i j = 4) ∧
      (¬ (Even (r₁ : ℤ) ∧ Even (r₂ : ℤ) ∧ i = m ∧ j = n) → lambda_ij_L m n r₁ r₂ i j > 4))

end Audit.A3636s32
