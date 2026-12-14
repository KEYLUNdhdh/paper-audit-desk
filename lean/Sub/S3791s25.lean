import Mathlib
import Audit.A3791
import Audit.A3791s25

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3791s25

theorem solution : Audit.A3791.claim_25 ↔ Audit.A3791s25.claim_1 := by
  constructor
  · intro hA
    exfalso
    have hGP : Audit.A3791.graphGP (fun (_ : Fin 0) (_ : Fin 0) => (0 : ZMod 2)) := by
      intro I J hP
      refine ⟨?_, ?_⟩
      · intro a b _
        funext i
        exact Fin.elim0 i.1
      · intro y
        refine ⟨0, ?_⟩
        funext i
        exact Fin.elim0 i.1
    have hElim : Audit.A3791.eliminated (fun (_ : Fin 0) (_ : Fin 0) => (0 : ZMod 2)) ∅ ∅ := by
      refine ⟨fun _ => 0, ?_, ?_⟩
      · simp [Audit.A3791.nz]
      · simp [Audit.A3791.unionN, Audit.A3791.nz, Audit.A3791.combine]
    have hgt := hA (ZMod 2) (Fin 0) 0 (fun _ _ => (0 : ZMod 2)) hGP ∅ ∅ hElim ∅ (Finset.empty_subset ∅)
    simp [Audit.A3791.nbr] at hgt
  · intro hB
    exfalso
    have hGP : Audit.A3791s25.inGeneralPosition (fun (_ : Fin 0) (_ : Fin 0) => (0 : ZMod 2)) (fun _ => ∅) := by
      intro I J hmatch
      rw [Fintype.linearIndependent_iff]
      intro g _
      intro i
      exact Fin.elim0 i.1
    have hSupp : ∀ j : Fin 0, Audit.A3791s25.suppFinset ((fun (_ : Fin 0) (_ : Fin 0) => (0 : ZMod 2)) j) = (fun _ => (∅ : Finset (Fin 0))) j := by
      intro j
      simp [Audit.A3791s25.suppFinset]
    have hElim : Audit.A3791s25.isEliminated (fun (_ : Fin 0) (_ : Fin 0) => (0 : ZMod 2)) (fun _ => ∅) ∅ (fun _ => 0) ∅ := by
      refine ⟨?_, ?_⟩
      · intro j hj
        simp at hj
      · simp [Audit.A3791s25.suppFinset]
    have hlt := hB (ZMod 2) 0 0 (fun _ => ∅) (fun _ _ => (0 : ZMod 2)) hSupp hGP ∅ (fun _ => 0) ∅ hElim ∅ (Finset.empty_subset ∅)
    simp [Audit.A3791s25.gammaJ] at hlt

end Sub.S3791s25
