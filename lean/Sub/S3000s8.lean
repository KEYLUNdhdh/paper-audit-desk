import Mathlib
import Audit.A3000
import Audit.A3000s8

set_option autoImplicit false

namespace Sub.S3000s8

theorem solution : Audit.A3000.claim_8 ↔ Audit.A3000s8.claim_1 := by
  have hL : ∀ (n : ℕ) (f : Finset (Finset (Fin n))),
      Audit.A3000.LubellMass n f = Audit.A3000s8.lubellMass n f := by
    intro n f
    rfl
  have hI : ∀ (n : ℕ) (f : Finset (Finset (Fin n))) (A : Finset (Fin n)),
      Audit.A3000.intervalMass n f A = Audit.A3000s8.lubellBA ∅ A f := by
    intro n f A
    unfold Audit.A3000.intervalMass Audit.A3000s8.lubellBA
    apply Finset.sum_congr
    · ext x
      simp
    · intro x _
      simp
  have hU : ∀ (n : ℕ) (f : Finset (Finset (Fin n))) (B : Finset (Fin n)),
      Audit.A3000.upperMass n f B = Audit.A3000s8.lubellBA B Finset.univ f := by
    intro n f B
    unfold Audit.A3000.upperMass Audit.A3000s8.lubellBA
    apply Finset.sum_congr
    · ext x
      simp
    · intro x hx
      have hxB : B ⊆ x := (Finset.mem_filter.mp hx).2.1
      have h1 : ((Finset.univ : Finset (Fin n)) \ B).card = n - B.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin]
      have h2 : (x \ B).card = x.card - B.card := Finset.card_sdiff_of_subset hxB
      rw [h1, h2]
  constructor
  · intro h n f
    obtain ⟨A, hA, B, hB, h1, h2⟩ := h n f
    refine ⟨A, hA, B, hB, ?_, ?_⟩
    · have e := h1
      rw [hL n f, hI n f A] at e
      exact e
    · have e := h2
      rw [hL n f, hU n f B] at e
      exact e
  · intro h n f
    obtain ⟨A, hA, B, hB, h1, h2⟩ := h n f
    refine ⟨A, hA, B, hB, ?_, ?_⟩
    · have e := h1
      rw [← hL n f, ← hI n f A] at e
      exact e
    · have e := h2
      rw [← hL n f, ← hU n f B] at e
      exact e

end Sub.S3000s8
