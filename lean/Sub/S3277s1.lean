import Mathlib
import Audit.A3277
import Audit.A3277s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3277s1

theorem solution : Audit.A3277.claim_1 ↔ Audit.A3277s1.claim_1 := by
  constructor
  · intro h
    exfalso
    have hspec := h 1 PUnit (fun _ : Fin (1 + 1) => PUnit)
      (fun _ _ => PUnit.unit)
      (by intro i; simp) 1 (by norm_num)
    haveI : Unique {x : Fin (1 + 1) → PUnit // x ∈ @Audit.A3277.printedChainSet 1
        PUnit (fun _ : Fin (1 + 1) => PUnit)
        (fun (_ : Fin (1 + 1)) (_ : PUnit) => PUnit.unit)} := by
      refine ⟨⟨fun _ => PUnit.unit, ?_⟩, ?_⟩
      · exact ⟨⟨fun _ => PUnit.unit, by intro i; exact Subsingleton.elim _ _⟩, rfl⟩
      · intro a
        apply Subtype.ext
        funext i
        exact Subsingleton.elim _ _
    have hcount : @Audit.A3277.printedChainCount 1 PUnit
        (fun _ : Fin (1 + 1) => PUnit)
        (fun (_ : Fin (1 + 1)) (_ : PUnit) => PUnit.unit) = 1 := by
      simp [Audit.A3277.printedChainCount]
    rw [hcount] at hspec
    simp at hspec
    norm_num at hspec
  · intro h
    exfalso
    have hspec := h 1 (Set.univ : Set (ULift Unit)) (fun _ => Set.univ)
      (fun _ _ => ULift.up ()) 1 Set.finite_univ
      (by intro i; exact Set.finite_univ)
      (by intro i x hx; simp)
      (by norm_num)
    have hset : Audit.A3277s1.iterSet 1 (Set.univ : Set (ULift Unit))
        (fun _ _ => ULift.up ()) = Set.univ := by
      ext p
      simp [Audit.A3277s1.iterSet]
    have h_iter : Audit.A3277s1.iterCount 1 (Set.univ : Set (ULift Unit))
        (fun _ _ => ULift.up ()) = 1 := by
      unfold Audit.A3277s1.iterCount
      rw [hset]
      simp
    have h_X : Set.ncard (Set.univ : Set (ULift Unit)) = 1 := by simp
    rw [h_iter, h_X] at hspec
    simp at hspec
    norm_num at hspec

end Sub.S3277s1
