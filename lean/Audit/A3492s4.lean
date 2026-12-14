import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3492s4

noncomputable def harmK (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, (1 : ℝ) / ((i : ℝ) + 1)
noncomputable def claim_1 : Prop :=
  ∀ (k Q : ℕ) (expectedCacheMissesOfMarker : ℝ),
    expectedCacheMissesOfMarker = (Q : ℝ) * harmK k

end Audit.A3492s4
