import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4011s17

open Filter Finset MeasureTheory
open scoped Topology

def sharedDen (n : ℕ) : ℕ :=
  (Icc 1 n).lcm id

def claim_1 : Prop :=
  Tendsto (fun n : ℕ => Real.log (sharedDen n) / n) atTop (𝓝 1)

end Audit.A4011s17
