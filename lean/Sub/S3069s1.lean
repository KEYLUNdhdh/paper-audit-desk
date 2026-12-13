import Mathlib
import Audit.A3069
import Audit.A3069s1

set_option autoImplicit false

namespace Sub.S3069s1

open MeasureTheory Set Filter

theorem solution : Audit.A3069.claim_1 ↔ Audit.A3069s1.claim_1 := by
  have hA : Audit.A3069.claim_1 := by
    intro Ω X Y Z _ _ _ _ μ _ Xrv Yrv f _ _ hf
    apply iSup_le
    intro A
    apply iSup_le
    intro C
    let B : Audit.A3069.FinMeasPartition Y :=
      { card := C.card
        parts := fun j => f ⁻¹' C.parts j
        measurable := fun j => hf (C.measurable j)
        pairwise_disjoint := fun i j hij => Disjoint.preimage f (C.pairwise_disjoint hij)
        cover := by rw [← Set.preimage_iUnion, C.cover, Set.preimage_univ] }
    have hterm : Audit.A3069.mutualInfoPart μ Xrv (f ∘ Yrv) A C =
        Audit.A3069.mutualInfoPart μ Xrv Yrv A B := rfl
    rw [hterm]
    exact le_iSup_of_le A (le_iSup_of_le B le_rfl)
  have hS : Audit.A3069s1.claim_1 := by
    intro Ω X Y Z _ _ _ _ P _ U V f _ _ _
    unfold Audit.A3069s1.genMI
    exact le_refl _
  exact ⟨fun _ => hS, fun _ => hA⟩

end Sub.S3069s1
