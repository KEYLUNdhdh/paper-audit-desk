import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3374s32

noncomputable def bracketParity (r : ℕ) : ℝ :=
  if r % 2 = 0 then 0 else 1

noncomputable def toroidalLineEigen (m n r1 r2 i j : ℕ) : ℝ :=
  2 * (Real.cos (((2 * (i : ℝ) - bracketParity r1) * Real.pi) / (m : ℝ)) +
    Real.cos (((2 * (j : ℝ) - bracketParity r2) * Real.pi) / (n : ℝ)) - 1)

noncomputable def toroidalLineLapEigen (m n r1 r2 i j : ℕ) : ℝ :=
  8 - 2 * (Real.cos (((2 * (i : ℝ) - bracketParity r1) * Real.pi) / (m : ℝ)) +
    Real.cos (((2 * (j : ℝ) - bracketParity r2) * Real.pi) / (n : ℝ)))

noncomputable def claim_1 : Prop :=
  ∀ m n r1 r2 : ℕ, r1 ≤ m → r2 ≤ n →
    (∀ i j : ℕ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n →
      toroidalLineEigen m n r1 r2 i j =
        2 * (Real.cos (((2 * (i : ℝ) - bracketParity r1) * Real.pi) / (m : ℝ)) +
          Real.cos (((2 * (j : ℝ) - bracketParity r2) * Real.pi) / (n : ℝ)) - 1)) ∧
    (∀ i j : ℕ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n →
      toroidalLineEigen m n r1 r2 i j < 2 ∨
        (Even r1 ∧ Even r2 ∧ i = m ∧ j = n)) ∧
    ((Even r1 ∧ Even r2) → toroidalLineEigen m n r1 r2 m n = 2) ∧
    (∃ extra : Fin (m * n) → ℝ, ∀ k : Fin (m * n), extra k = 2) ∧
    (∀ i j : ℕ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n →
      toroidalLineLapEigen m n r1 r2 i j =
        8 - 2 * (Real.cos (((2 * (i : ℝ) - bracketParity r1) * Real.pi) / (m : ℝ)) +
          Real.cos (((2 * (j : ℝ) - bracketParity r2) * Real.pi) / (n : ℝ)))) ∧
    (∀ i j : ℕ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n →
      toroidalLineLapEigen m n r1 r2 i j > 4 ∨
        (Even r1 ∧ Even r2 ∧ i = m ∧ j = n)) ∧
    ((Even r1 ∧ Even r2) → toroidalLineLapEigen m n r1 r2 m n = 4) ∧
    (∃ extraL : Fin (m * n) → ℝ, ∀ k : Fin (m * n), extraL k = 4) ∧
    (∃ E EL : ℝ,
      E = 4 * (m : ℝ) * (n : ℝ) +
        2 * ∑ i ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 n,
          |Real.cos (((2 * (i : ℝ) - bracketParity r1) * Real.pi) / (m : ℝ)) +
            Real.cos (((2 * (j : ℝ) - bracketParity r2) * Real.pi) / (n : ℝ)) - 1| ∧
      EL = 4 * (m : ℝ) * (n : ℝ) +
        2 * ∑ i ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 n,
          |Real.cos (((2 * (i : ℝ) - bracketParity r1) * Real.pi) / (m : ℝ)) +
            Real.cos (((2 * (j : ℝ) - bracketParity r2) * Real.pi) / (n : ℝ)) - 1| ∧
      E = EL)

end Audit.A3374s32
