import Mathlib
import Audit.A3680
import Audit.A3680s25

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3680s25

theorem solution : Audit.A3680.claim_25 ↔ Audit.A3680s25.claim_1 := by
  apply iff_of_false
  · intro h
    let C : Fin 0 → Fin 0 → ZMod 2 := fun i => Fin.elim0 i
    have hgp : Audit.A3680.graphGP C := by
      intro I J _
      constructor
      · intro a b _
        funext i
        exact Fin.elim0 i.val
      · intro y
        exact ⟨0, by funext i; exact Fin.elim0 i.val⟩
    have helim : Audit.A3680.eliminated C ∅ ∅ := by
      refine ⟨0, ?_, ?_⟩
      · simp [Audit.A3680.nz]
      · simp [Audit.A3680.unionN, Audit.A3680.combine, Audit.A3680.nz]
    have h1 := h (ZMod 2) (Fin 0) 0 C hgp ∅ ∅ helim ∅ (by simp)
    simp [Audit.A3680.nbr] at h1
  · intro h
    have hgp : Audit.A3680s25.inGeneralPosition (fun i : Fin 0 => fun _ : Fin 0 => (0 : ZMod 2)) (fun i : Fin 0 => (∅ : Finset (Fin 0))) := by
      intro I J _
      haveI : IsEmpty I := ⟨fun i => Fin.elim0 i.val⟩
      exact linearIndependent_empty_type
    have h1 := h (ZMod 2) 0 0 (fun i : Fin 0 => (∅ : Finset (Fin 0))) (fun i : Fin 0 => fun _ : Fin 0 => (0 : ZMod 2)) (by intro j; exact Fin.elim0 j) hgp ∅ 0 ∅ ⟨by simp, by simp [Audit.A3680s25.isEliminated, Audit.A3680s25.suppFinset]⟩ ∅ (by simp)
    simp [Audit.A3680s25.gammaJ] at h1

end Sub.S3680s25
