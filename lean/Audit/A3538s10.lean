import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3538s10

noncomputable def claim_1 : Prop :=
  ∀ x : Real, -1 < x →
    Real.log ((10 : Real) ^ (x + 1) - 1) / Real.log 2 <
      (x + 1) * Real.log 10 / Real.log 2

end Audit.A3538s10
