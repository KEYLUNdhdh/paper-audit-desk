import Mathlib
import Audit.A3036
import Audit.A3036s5

set_option autoImplicit false

namespace Sub.S3036s5

theorem solution : Audit.A3036.claim_5 ↔ Audit.A3036s5.claim_1 := by
  have hnot5 : ¬ Audit.A3036.claim_5 := Audit.A3036.refute_claim_5
  have hnot1 : ¬ Audit.A3036s5.claim_1 := by
    intro h
    have hconn : (SimpleGraph.completeGraph (Fin 2)).Connected := by simp
    have hcard : Nat.card (Fin 2) = 2 := by simp
    have hedge : Nat.card ↥(SimpleGraph.completeGraph (Fin 2)).edgeSet = 1 := by
      rw [Nat.card_eq_fintype_card]
      decide
    obtain ⟨hrec, hclosed⟩ := h (Fin 2) (SimpleGraph.completeGraph (Fin 2)) hconn 1 (fun _ => 0)
    rw [hcard, hedge] at hclosed
    norm_num at hclosed
  exact iff_of_false hnot5 hnot1

end Sub.S3036s5
