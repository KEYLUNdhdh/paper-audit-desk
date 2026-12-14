import Mathlib
import Audit.A3379
import Audit.A3379s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3379s3

theorem degOf_eq_card {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (v : Fin n) :
    Audit.A3379.degOf T v = (T.neighborFinset v).card := by
  unfold Audit.A3379.degOf
  congr 1
  ext u
  simp [SimpleGraph.mem_neighborFinset]

theorem solution : Audit.A3379.claim_3 ↔ Audit.A3379s3.claim_1 := by
  classical
  constructor
  · intro h k l n hk hl hn T _ hT hleaf
    have hleaf' : (Finset.univ.filter (fun v => Audit.A3379.degOf T v = 1)).card ≤ l := by
      have e : (Finset.univ.filter (fun v => Audit.A3379.degOf T v = 1)) =
          Finset.univ.filter (fun v : Fin n => (T.neighborFinset v).card = 1) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [degOf_eq_card]
      rw [e]
      exact hleaf
    obtain ⟨m, V, hV, hdisj, hbound⟩ := h k l n hk hl hn T hT hleaf'
    refine ⟨m, hbound, V, ?_, ?_⟩
    · intro j
      obtain ⟨hinj, hadj, hdeg⟩ := hV j
      refine ⟨hinj, hadj, ?_⟩
      intro t
      rw [← degOf_eq_card]
      exact hdeg t
    · intro i j hij a b hab
      exact hij (hdisj i j a b hab)
  · intro h k l n hk hl hn T hT hleaf
    have hleaf' : (Finset.univ.filter (fun v : Fin n => (T.neighborFinset v).card = 1)).card ≤ l := by
      have e : (Finset.univ.filter (fun v => Audit.A3379.degOf T v = 1)) =
          Finset.univ.filter (fun v : Fin n => (T.neighborFinset v).card = 1) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [degOf_eq_card]
      rw [← e]
      exact hleaf
    obtain ⟨m, hbound, F, hF, hdisj⟩ := h k l n hk hl hn T hT hleaf'
    refine ⟨m, F, ?_, ?_, hbound⟩
    · intro j
      obtain ⟨hinj, hadj, hdeg⟩ := hF j
      refine ⟨hinj, hadj, ?_⟩
      intro t
      rw [degOf_eq_card]
      exact hdeg t
    · intro j j' i i' hab
      by_contra hne
      exact hdisj j j' hne i i' hab

end Sub.S3379s3
