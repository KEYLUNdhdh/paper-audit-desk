import Mathlib
import Audit.A3442
import Audit.A3442s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3442s3

theorem solution : Audit.A3442.claim_3 ↔ Audit.A3442s3.claim_1 := by
  have hA : ¬ Audit.A3442.claim_3 := by
    intro h
    have hlt := h 2 0 0 1 ∅ ∅ ∅ (fun x => False.elim (Finset.notMem_empty _ x.2)) (by norm_num)
    have hext : Audit.A3442.IsExtension 2 0 0 ∅ ∅ (fun x => False.elim (Finset.notMem_empty _ x.2)) := by
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        simp at he
      · intro v
        exact Fin.elim0 v
      · intro a b hab
        exact False.elim (Finset.notMem_empty _ a.2)
    have hbound : Audit.A3442.IsCBounded 2 0 ∅ 1 := by
      refine ⟨?_, ?_, ?_⟩
      · norm_num
      · intro e he
        simp at he
      · intro S hS
        have hS0 : S = ∅ := Finset.eq_empty_of_forall_notMem (fun x => Fin.elim0 x)
        rw [hS0] at hS
        simp at hS
    specialize hlt hext hbound
    simp only [Audit.A3442.extNewEdges, Finset.empty_sdiff, Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul] at hlt
    exact absurd hlt (not_lt_of_ge (Nat.cast_nonneg _))
  have hB : ¬ Audit.A3442s3.claim_1 := by
    intro h
    have hcB : Audit.A3442s3.cBoundedC 0 2 1 ∅ := by
      intro f hf
      have hf0 : f = ∅ := Finset.eq_empty_of_forall_notMem (fun x => Fin.elim0 x)
      rw [hf0] at hf
      simp at hf
    have hlt := h 0 2 0 1 ∅ ∅ (fun x => Fin.elim0 x) ∅ (by norm_num)
      (by intro e he; simp at he) (by simp)
      (by intro x hx; simp at hx) (by intro e he; simp at he) hcB
    simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul] at hlt
    exact absurd hlt (not_lt_of_ge (Nat.cast_nonneg _))
  constructor
  · intro h
    exact absurd h hA
  · intro h
    exact absurd h hB

end Sub.S3442s3
