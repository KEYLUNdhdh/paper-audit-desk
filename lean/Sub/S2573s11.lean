import Mathlib
import Audit.A2573
import Audit.A2573s11

set_option autoImplicit false

namespace Sub.S2573s11

theorem solution : Audit.A2573.claim_11 ↔ Audit.A2573s11.claim_1 := by
  refine ⟨fun _ => ?_, fun _ => Audit.A2573.prove_claim_11⟩
  intro α cubes refutes supportsProofLogging sound_of_logging
  refine ⟨⟨fun h => h, fun h => h⟩, ?_⟩
  intro hsup href τ
  exact Classical.byContradiction fun hτ => sound_of_logging hsup _ href ⟨τ, hτ⟩

end Sub.S2573s11
