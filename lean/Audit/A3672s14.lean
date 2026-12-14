import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s14

def entriesSum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, A i j
def sqSum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2
def claim_1 : Prop :=
  ∀ (m n : ℕ), 2 ≤ m → m ≤ n →
    ∀ (A : Matrix (Fin m) (Fin n) ℝ) (α : ℝ),
      (∀ i j, 0 ≤ A i j) →
      (∀ i j, A i j ≤ α) →
      (∃ i j, A i j = α) →
      entriesSum A ≥ (n : ℝ) * α →
      ∀ (σ : Fin m → ℝ) (E : ℝ), E = ∑ i, σ i →
        E ≤ entriesSum A / Real.sqrt ((m : ℝ) * (n : ℝ)) +
            Real.sqrt (((m : ℝ) - 1) * (sqSum A - entriesSum A ^ 2 / ((m : ℝ) * (n : ℝ)))) ∧
        E ≤ α * Real.sqrt (n : ℝ) * ((m : ℝ) + Real.sqrt (m : ℝ)) / 2

end Audit.A3672s14
