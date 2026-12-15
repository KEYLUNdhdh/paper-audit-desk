import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4011s1

open Filter Finset MeasureTheory
open scoped Topology

noncomputable def oddValue (j : ℕ) : ℝ :=
  ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ (2*j+1)

noncomputable def oddDim (n : ℕ) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ
    (insert (1 : ℝ) (oddValue '' Set.Icc 1 n)))

def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N < n →
    (1-ε) / (1+Real.log 2) * Real.log n ≤ (oddDim n : ℝ)

end Audit.A4011s1
