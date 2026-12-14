import Mathlib
import Audit.A3713
import Audit.A3713s25

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3713s25

theorem solution : Audit.A3713.claim_25 ↔ Audit.A3713s25.claim_1 := by
  have h1 : ¬ Audit.A3713.claim_25 := by
    intro h
    have hgp : Audit.A3713.graphGP (K := ZMod 2) (ι := Fin 0) (k := 0) (fun _ _ => 0) := by
      intro I J _
      constructor
      · intro a b _
        funext ⟨i, _⟩
        exact Fin.elim0 i
      · intro b
        refine ⟨0, ?_⟩
        funext ⟨i, _⟩
        exact Fin.elim0 i
    have helim : Audit.A3713.eliminated (K := ZMod 2) (ι := Fin 0) (k := 0) (fun _ _ => 0) ∅ ∅ := by
      refine ⟨fun _ => 0, ?_, ?_⟩
      · simp [Audit.A3713.nz]
      · simp [Audit.A3713.unionN, Audit.A3713.combine, Audit.A3713.nz]
    have hres := h (ZMod 2) (Fin 0) 0 (fun _ _ => 0) hgp ∅ ∅ helim ∅ (Finset.empty_subset ∅)
    simp [Audit.A3713.nbr] at hres
  have h2 : ¬ Audit.A3713s25.claim_1 := by
    intro h
    have hpos : Audit.A3713s25.inGeneralPosition (F := ZMod 2) (k := 0) (h := 0) (fun _ _ => 0) (fun _ => ∅) := by
      intro I J _
      refine Fintype.linearIndependent_iff.mpr ?_
      intro g _ ⟨i, _⟩
      exact Fin.elim0 i
    have helim : Audit.A3713s25.isEliminated (F := ZMod 2) (k := 0) (h := 0) (fun _ _ => 0) (fun _ => ∅) ∅ (fun _ => 0) ∅ := by
      constructor
      · intro j hj
        simp at hj
      · simp [Audit.A3713s25.suppFinset]
    have hres := h (ZMod 2) 0 0 (fun _ => ∅) (fun _ _ => 0) (fun j => Fin.elim0 j) hpos ∅ (fun _ => 0) ∅ helim ∅ (Finset.empty_subset ∅)
    simp [Audit.A3713s25.gammaJ] at hres
  exact ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩

end Sub.S3713s25
