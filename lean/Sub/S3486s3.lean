import Mathlib
import Audit.A3486
import Audit.A3486s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3486s3

theorem solution : Audit.A3486.claim_3 ↔ Audit.A3486s3.claim_1 := by
  have h1 : ¬ Audit.A3486.claim_3 := by
    intro h
    have hlt := h 1 1 0 1 ∅ ∅ ∅ (fun x => Fin.elim0 x.1) le_rfl
      ⟨fun _ hx => by simp at hx,
       fun v => Fin.elim0 v,
       fun x => Fin.elim0 x.1⟩
      ⟨zero_lt_one,
       fun _ hx => by simp at hx,
       fun _ _ => by simp⟩
    simp [Audit.A3486.extNewEdges] at hlt
  have h2 : ¬ Audit.A3486s3.claim_1 := by
    intro h
    have hlt := h 1 1 0 1 ∅ ∅ (fun x => Fin.elim0 x) ∅ le_rfl
      (fun _ hx => by simp at hx)
      (Finset.empty_subset _)
      (fun x hx => by simp at hx)
      (Finset.empty_subset _)
      (fun _ _ => by simp)
    simp [Audit.A3486s3.embHitsC] at hlt
  exact iff_of_false h1 h2

end Sub.S3486s3
