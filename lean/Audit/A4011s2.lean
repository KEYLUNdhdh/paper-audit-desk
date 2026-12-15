import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4011s2

open Filter Finset MeasureTheory
open scoped Topology

noncomputable def oddValue (j : ℕ) : ℝ :=
  ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ (2*j+1)

def claim_1 : Prop :=
  {j : ℕ | 1 ≤ j ∧ Irrational (oddValue j)}.Infinite

end Audit.A4011s2
