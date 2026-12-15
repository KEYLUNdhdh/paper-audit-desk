import Mathlib
import Audit.A3835
import Audit.A3835s52

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3835s52

theorem solution : Audit.A3835.claim_52 ↔ Audit.A3835s52.claim_1 := by
  have hconn : (⊥ : SimpleGraph (Fin 1)).Connected := by
    constructor
    intro u v
    have huv : u = v := Subsingleton.elim u v
    subst huv
    exact SimpleGraph.Reachable.refl _
  have hA : ¬ Audit.A3835.claim_52 := by
    intro h
    have hsrg : (⊥ : SimpleGraph (Fin 1)).IsSRGWith (Fintype.card (Fin 1)) 0 0 0 := by
      refine ⟨by simp, ?_, ?_, ?_⟩
      · intro v
        simp
      · intro i j hij
        simp [SimpleGraph.commonNeighbors]
      · intro i j hij hadj
        exact (hij (Subsingleton.elim i j)).elim
    have hcon := h (Fin 1) ⊥ 0 0 0 le_rfl hconn hsrg
    have hm : (⊥ : SimpleGraph (Fin 1)).maxDegree = 0 := by
      simp [SimpleGraph.maxDegree]
    have hin := hcon.1
    rw [hm] at hin
    simp only [Audit.A3835.coeffA, Audit.A3835.coeffB] at hin
    norm_num at hin
  have hB : ¬ Audit.A3835s52.claim_1 := by
    intro h
    have hreg : ∀ u : Fin 1, Audit.A3835s52.vertexDegreeCount (⊥ : SimpleGraph (Fin 1)) u = 0 := by
      intro u
      simp [Audit.A3835s52.vertexDegreeCount]
    have hcommon : ∀ u v : Fin 1, u ≠ v →
        ((⊥ : SimpleGraph (Fin 1)).Adj u v → Audit.A3835s52.commonNeighborCount (⊥ : SimpleGraph (Fin 1)) u v = 0) ∧
        (¬ (⊥ : SimpleGraph (Fin 1)).Adj u v → Audit.A3835s52.commonNeighborCount (⊥ : SimpleGraph (Fin 1)) u v = 0) := by
      intro u v huv
      exact (huv (Subsingleton.elim u v)).elim
    have hcon := h 1 0 0 0 ⊥ le_rfl hconn hreg hcommon
    have hin := hcon.1
    norm_num at hin
  exact iff_of_false hA hB

end Sub.S3835s52
