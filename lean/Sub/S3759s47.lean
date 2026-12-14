import Mathlib
import Audit.A3759
import Audit.A3759s47

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3759s47

theorem solution : Audit.A3759.claim_47 ↔ Audit.A3759s47.claim_1 := by
  constructor
  · intro _
    intro k n F _ _ L S _ _ hcore
    exact absurd (fun i hi => (hi (Pi.zero_apply i)).elim)
      (hcore.2 0 (Submodule.zero_mem L))
  · intro _
    intro K _ _ ι _ _ L k _ _
    constructor
    · intro x a ha
      funext t
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact (x t).property a ha
    · intro S _ hprint v
      classical
      have h0 : Audit.A3759.nz (0 : ι → K) ⊆ S := by
        intro i hi
        exact absurd (Pi.zero_apply i) (Finset.mem_filter.mp hi).2
      exact absurd h0 (hprint 0 (Submodule.zero_mem L))

end Sub.S3759s47
