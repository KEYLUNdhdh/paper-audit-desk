import Mathlib
import Audit.A3040
import Audit.A3040s1

set_option autoImplicit false

namespace Sub.S3040s1

theorem solution : Audit.A3040.claim_1 ↔ Audit.A3040s1.claim_1 := by
  have hA : Audit.A3040.claim_1 := Audit.A3040.prove_claim_1
  have hB : Audit.A3040s1.claim_1 := by
    intro n α α'
    unfold Audit.A3040s1.SameCycleType
    rw [← Equiv.Perm.isConj_iff_cycleType_eq, isConj_iff]
    constructor
    · rintro ⟨σ, hσ⟩
      exact ⟨σ, hσ.symm⟩
    · rintro ⟨σ, hσ⟩
      exact ⟨σ, hσ.symm⟩
  exact ⟨fun _ => hB, fun _ => hA⟩

end Sub.S3040s1
