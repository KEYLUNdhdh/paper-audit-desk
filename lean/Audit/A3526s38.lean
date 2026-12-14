import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s38

def claim_1 : Prop :=
  ∀ (k s Gcard Rcard : ℕ) (gi ri : ℕ → ℕ),
    2 ≤ k → 0 < s →
    (∑ i ∈ Finset.Icc 1 (k - 1), gi i) = Gcard →
    (∑ i ∈ Finset.Icc 1 (k - 1), ri i) = Rcard →
    (∀ i ∈ Finset.Icc 1 (k - 1),
      ((i + 1 : ℝ) / ((i : ℝ) * s)) * (gi i : ℝ) ≤ (ri i : ℝ)) →
    ((k : ℝ) / (((k : ℝ) - 1) * s) > 1 / (s : ℝ) ∧
      (∀ i ∈ Finset.Icc 1 (k - 1),
        (k : ℝ) / (((k : ℝ) - 1) * s) ≤ ((i + 1 : ℝ) / ((i : ℝ) * s))) ∧
      (k : ℝ) / (((k : ℝ) - 1) * s) * (Gcard : ℝ) ≤ (Rcard : ℝ))

end Audit.A3526s38
