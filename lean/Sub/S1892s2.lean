import Mathlib
import Audit.A1892
import Audit.A1892s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1892s2

theorem solution : Audit.A1892.claim_2 ↔ Audit.A1892s2.claim_1 := by
  have hnot2 : ¬ Audit.A1892.claim_2 := by
    intro h
    have h2 := h 2 3 (by norm_num) (by norm_num)
    have hdeg : Audit.A1892.degreeProduct 3 (Audit.A1892.starEdge 2) = 8 := by
      decide
    rw [hdeg] at h2
    norm_num at h2
  have hnot1 : ¬ Audit.A1892s2.claim_1 := by
    intro h
    have hstar : Audit.A1892s2.IsKStar (⊤ : SimpleGraph (Fin 3)) 2 := by
      intro u v huv
      simp only [SimpleGraph.top_adj]
      refine ⟨fun _ => ?_, fun _ => huv⟩
      fin_cases u <;> fin_cases v <;> simp_all
    have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := by
      refine ⟨fun u v => ?_⟩
      by_cases huv : u = v
      · cases huv
        exact SimpleGraph.Reachable.refl _
      · apply SimpleGraph.Adj.reachable
        rw [SimpleGraph.top_adj]
        exact huv
    have hdegv : ∀ v : Fin 3, Audit.A1892s2.degOf (⊤ : SimpleGraph (Fin 3)) v = 2 := by
      intro v
      unfold Audit.A1892s2.degOf
      have e : { w // (⊤ : SimpleGraph (Fin 3)).Adj v w } ≃ { w // w ≠ v } := by
        refine Equiv.subtypeEquivRight ?_
        intro w
        simp only [SimpleGraph.top_adj]
        exact ne_comm
      rw [Nat.card_congr e, Nat.card_eq_fintype_card]
      fin_cases v <;> decide
    have hprod : Audit.A1892s2.prod1c (⊤ : SimpleGraph (Fin 3)) 1 = 8 := by
      unfold Audit.A1892s2.prod1c
      rw [Fin.prod_univ_three]
      simp only [hdegv]
      norm_num
    have h1 := h 3 2 1 (⊤ : SimpleGraph (Fin 3)) (by norm_num) (by norm_num) (by norm_num) hconn hstar
    rw [hprod] at h1
    norm_num [Real.one_rpow, Real.rpow_one] at h1
  exact iff_of_false hnot2 hnot1

end Sub.S1892s2
