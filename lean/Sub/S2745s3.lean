import Mathlib
import Audit.A2745
import Audit.A2745s3

set_option autoImplicit false

namespace Sub.S2745s3

theorem solution : Audit.A2745.claim_3 ↔ Audit.A2745s3.claim_1 := by
  have hL : ¬ Audit.A2745.claim_3 := Audit.A2745.refute_claim_3
  have hR : ¬ Audit.A2745s3.claim_1 := by
    intro h
    have hne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      intro he
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v (0 : Fin 2)) he
      simp at h0
    let P : Finset (EuclideanSpace ℝ (Fin 2)) :=
      {0, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}
    have hcard : P.card = 2 := Finset.card_pair hne
    have hnc : Audit.A2745s3.noncollinearSet P := by
      refine ⟨0, by simp [P], 0, by simp [P],
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ), by simp [P], ?_⟩
      intro hm
      have hset : ({(0 : EuclideanSpace ℝ (Fin 2)), 0} :
          Set (EuclideanSpace ℝ (Fin 2))) = {0} := by simp
      rw [hset] at hm
      have heq : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) =
          (0 : EuclideanSpace ℝ (Fin 2)) := by
        simpa using hm
      exact hne heq.symm
    obtain ⟨p, hp, hineq⟩ := h 2 P hcard hnc
    have hle : Audit.A2745s3.incidentLineNumber P p ≤ 1 := by
      unfold Audit.A2745s3.incidentLineNumber
      have hsub : {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) |
          ∃ q ∈ P, q ≠ p ∧ L = affineSpan ℝ {p, q}} ⊆
          {affineSpan ℝ ({(0 : EuclideanSpace ℝ (Fin 2)),
            EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} :
            Set (EuclideanSpace ℝ (Fin 2)))} := by
        intro L hLmem
        obtain ⟨q, hq, hqp, rfl⟩ := hLmem
        have hp' : p = 0 ∨ p = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
          simpa [P] using hp
        have hq' : q = 0 ∨ q = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
          simpa [P] using hq
        rcases hp' with rfl | rfl <;> rcases hq' with rfl | rfl
        · exact absurd rfl hqp
        · rfl
        · rw [Set.mem_singleton_iff, Set.pair_comm]
        · exact absurd rfl hqp
      calc Set.ncard {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) |
              ∃ q ∈ P, q ≠ p ∧ L = affineSpan ℝ {p, q}}
          ≤ Set.ncard {affineSpan ℝ ({(0 : EuclideanSpace ℝ (Fin 2)),
              EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} :
              Set (EuclideanSpace ℝ (Fin 2)))} :=
            Set.ncard_le_ncard hsub (Set.finite_singleton _)
        _ = 1 := Set.ncard_singleton _
    have hleR : (Audit.A2745s3.incidentLineNumber P p : ℝ) ≤ 1 := by
      exact_mod_cast hle
    push_cast at hineq
    linarith
  exact ⟨fun hl => (hL hl).elim, fun hr => (hR hr).elim⟩

end Sub.S2745s3
