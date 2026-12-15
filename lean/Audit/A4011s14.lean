import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4011s14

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

def claim_1 : Prop :=
  ∀ a : ℕ, 3 ≤ a → Odd a → ∀ r : ℕ, 1 ≤ r → 2*r < a →
    entropyF a r / growthG a r ≤ (oddDim ((a-1)/2) : ℝ)

end Audit.A4011s14
