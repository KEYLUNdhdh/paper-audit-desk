import Mathlib
import Audit.A2541
import Audit.A2541s22

set_option autoImplicit false

namespace Sub.S2541s22

theorem solution : Audit.A2541.claim_22 ↔ Audit.A2541s22.claim_1 := by
  constructor
  · intro _
    have avgc : ∀ c : ℚ, Audit.A2541s22.avgOf (fun _ => c) = c := by
      intro c
      simp [Audit.A2541s22.avgOf, nsmul_eq_mul] <;> try field_simp <;> try ring
    unfold Audit.A2541s22.claim_1
    refine ⟨fun i => if i = 0 then 12 else if i = 1 then 49 else 25, fun _ => 7887 / 100, fun _ => 4752 / 100, fun _ => 6062 / 100, ?_, ?_, ?_, avgc _, avgc _, avgc _⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · intro i
      by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;> simp [h0, h1]
  · intro _
    exact Audit.A2541.prove_claim_22

end Sub.S2541s22
