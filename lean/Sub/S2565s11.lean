import Mathlib
import Audit.A2565
import Audit.A2565s11

set_option autoImplicit false

namespace Sub.S2565s11

theorem solution : Audit.A2565.claim_11 ↔ Audit.A2565s11.claim_1 := by
  constructor
  · intro _
    intro α cubes refutes supportsProofLogging href _
    refine ⟨Iff.rfl, ?_, ?_⟩
    · simp [Audit.A2565s11.IsTautologyOfCubes, Audit.A2565s11.NegatedDisjunctionSatisfiable]
    · intro hr a
      apply Classical.byContradiction
      intro hna
      exact href _ hr ⟨a, hna⟩
  · intro _
    exact Audit.A2565.prove_claim_11

end Sub.S2565s11
