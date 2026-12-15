import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4011s15

open Filter Finset MeasureTheory
open scoped Topology

noncomputable def entropyF (a r : ℕ) : ℝ :=
  let x : ℝ := a
  let y : ℝ := r
  (x-2*y)*Real.log 2 + (y*x+x-y)*Real.log (y*x+x-y)
    - (y*x+y)*Real.log (y*x+y) - (x-2*y)*Real.log (x-2*y)

noncomputable def growthG (a r : ℕ) : ℝ :=
  (a:ℝ) + ((a:ℝ)-2*r)*Real.log 2 + (2*(r:ℝ)+1)*Real.log (2*(r:ℝ)+1)

def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ a r : ℕ,
    N ≤ a → N ≤ r → 3 ≤ a → Odd a → 1 ≤ r → 2*r < a →
      |entropyF a r - a * Real.log r| ≤ C * (a + r * Real.log r) ∧
      |growthG a r - (1+Real.log 2) * a| ≤ C * (r * Real.log r)

end Audit.A4011s15
