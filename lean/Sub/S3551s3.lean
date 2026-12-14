import Mathlib
import Audit.A3551
import Audit.A3551s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3551s3

theorem solution : Audit.A3551.claim_3 ↔ Audit.A3551s3.claim_1 := by
  have hnot1 : ¬ Audit.A3551s3.claim_1 := by
    intro h
    have hcard :
        ((({({0, 1, 2} : Finset (Fin 3))} : Finset (Finset (Fin 3))).filter
          (fun f => ¬ f ⊆ (∅ : Finset (Fin 3)))).card : ℝ) = 1 := by
      have h1 :
          (({({0, 1, 2} : Finset (Fin 3))} : Finset (Finset (Fin 3))).filter
            (fun f => ¬ f ⊆ (∅ : Finset (Fin 3)))).card = 1 := by decide
      rw [h1]
      norm_num
    have hspec := h 1 3 3 (-1)
      ({({0, 1, 2} : Finset (Fin 3))} : Finset (Finset (Fin 3)))
      (∅ : Finset (Fin 3)) (fun _ => 0) (∅ : Finset (Finset (Fin 1)))
      (by norm_num)
      (by
        intro e he
        simp only [Finset.mem_singleton] at he
        subst he
        decide)
      (by simp)
      (by
        intro x hx
        simp at hx)
      (by simp)
      (by
        intro f hf
        have hle : f.card ≤ 1 := by
          have hle1 := Finset.card_le_univ f
          simpa using hle1
        have hf2 : f.card = 2 := by
          have htmp := hf
          norm_num at htmp ⊢
          omega
        omega)
    rw [hcard] at hspec
    simp only [Nat.cast_one, one_pow, mul_one] at hspec
    have hge : (0 : ℝ) ≤
        ((Audit.A3551s3.embHitsC 1 3 3 (∅ : Finset (Finset (Fin 1)))
          ({({0, 1, 2} : Finset (Fin 3))} : Finset (Finset (Fin 3)))
          (∅ : Finset (Fin 3)) (fun _ => 0)).card : ℝ) :=
      Nat.cast_nonneg _
    linarith
  have hnot3 : ¬ Audit.A3551.claim_3 := by
    intro h
    have hnew :
        Audit.A3551.extNewEdges
          ({({0} : Finset (Fin 1))} : Finset (Finset (Fin 1)))
          ({0} : Finset (Fin 1)) = ∅ := by decide
    have hspec := h 1 1 1 2
      ({({0} : Finset (Fin 1))} : Finset (Finset (Fin 1)))
      ({({0} : Finset (Fin 1))} : Finset (Finset (Fin 1)))
      ({0} : Finset (Fin 1))
      (fun _ => 0)
      (by norm_num)
      (by
        refine ⟨?_, ?_, ?_⟩
        · intro e he
          simp only [Finset.mem_singleton] at he
          subst he
          decide
        · intro v
          refine ⟨{0}, by simp, ?_⟩
          simp only [Finset.mem_singleton]
          exact Subsingleton.elim v 0
        · intro a b _
          apply Subtype.ext
          exact Subsingleton.elim a.1 b.1)
      (by
        refine ⟨by norm_num, ?_, ?_⟩
        · intro e he
          simp only [Finset.mem_singleton] at he
          subst he
          decide
        · intro S hS
          have hS0 : S = ∅ := Finset.card_eq_zero.mp (by simpa using hS)
          subst hS0
          norm_num)
    simp [hnew] at hspec
  exact iff_of_false hnot3 hnot1

end Sub.S3551s3
