import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4011s16

open Filter Finset MeasureTheory
open scoped Topology

noncomputable def oddValue (j : ℕ) : ℝ :=
  ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ (2*j+1)

noncomputable def oddDim (n : ℕ) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ
    (insert (1 : ℝ) (oddValue '' Set.Icc 1 n)))

noncomputable def entropyF (a r : ℕ) : ℝ :=
  let x : ℝ := a
  let y : ℝ := r
  (x-2*y)*Real.log 2 + (y*x+x-y)*Real.log (y*x+x-y)
    - (y*x+y)*Real.log (y*x+y) - (x-2*y)*Real.log (x-2*y)

noncomputable def growthG (a r : ℕ) : ℝ :=
  (a:ℝ) + ((a:ℝ)-2*r)*Real.log 2 + (2*(r:ℝ)+1)*Real.log (2*(r:ℝ)+1)

def nearestR (a r : ℕ) : Prop :=
  1 ≤ r ∧ 2*r < a ∧ ∀ j : ℕ, 1 ≤ j → 2*j < a →
    |(r:ℝ) - a / (Real.log a)^2| ≤ |(j:ℝ) - a / (Real.log a)^2|

def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ a : ℕ, N ≤ a → 3 ≤ a → Odd a →
    (∃ r, nearestR a r) ∧
    ∀ r, nearestR a r →
      |(a:ℝ) * Real.log r / (a * Real.log a) - 1| < ε ∧
      |(r:ℝ) * Real.log r / a| < ε ∧
      entropyF a r / growthG a r ≤ (oddDim ((a-1)/2) : ℝ) ∧
      |(entropyF a r / growthG a r) / (Real.log a / (1+Real.log 2)) - 1| < ε

end Audit.A4011s16
