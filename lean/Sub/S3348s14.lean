import Mathlib
import Audit.A3348
import Audit.A3348s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3348s14

theorem solution : Audit.A3348.claim_14 ↔ Audit.A3348s14.claim_1 := by
  have aux : ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F],
      (∑ a ∈ Audit.A3348.nzS F, a) = ∑ a : {x : F // x ≠ 0}, (a : F) := by
    intro F a b c
    let e : {x : F // x ≠ 0} ≃ {x : F // x ∈ Audit.A3348.nzS F} :=
      Equiv.subtypeEquivRight (fun x => by simp [Audit.A3348.nzS, Audit.A3348.fullS])
    calc (∑ a ∈ Audit.A3348.nzS F, a)
        = ∑ a : {x : F // x ∈ Audit.A3348.nzS F}, (a : F) :=
          (Finset.sum_attach _ _).symm
      _ = ∑ a : {x : F // x ≠ 0}, (a : F) :=
          Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  constructor
  · intro h F a b c
    have hF := h F
    have hA := aux F
    exact ⟨hF.1.trans hA, hA.symm.trans hF.2⟩
  · intro h F a b c
    have hF := h F
    have hA := aux F
    exact ⟨hF.1.trans hA.symm, hA.trans hF.2⟩

end Sub.S3348s14
