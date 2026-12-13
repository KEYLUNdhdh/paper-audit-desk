import Mathlib
import Audit.A2546
import Audit.A2546s8

set_option autoImplicit false

namespace Sub.S2546s8

open Finset

theorem solution : Audit.A2546.claim_8 ↔ Audit.A2546s8.claim_1 := by
  constructor
  · intro _h8
    intro m k hm _hp
    have hV : (Audit.A2546s8.Vset m).card = m := by
      simp [Audit.A2546s8.Vset]
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro A B hU hD w
      constructor
      · intro hw
        unfold Audit.A2546s8.Cut at hw
        obtain ⟨⟨a, b⟩, hp, rfl⟩ := mem_image.mp hw
        obtain ⟨ha, hb⟩ := mem_product.mp hp
        have haV : a ∈ Audit.A2546s8.Vset m := by
          rw [← hU]
          exact mem_union_left B ha
        have hbV : b ∈ Audit.A2546s8.Vset m := by
          rw [← hU]
          exact mem_union_right A hb
        have hab : a ≠ b := by
          intro e
          apply disjoint_left.mp hD ha
          rw [e]
          exact hb
        refine ⟨?_, a, ha, b, hb, rfl⟩
        show ({a, b} : Finset ℕ) ∈ Audit.A2546s8.Wset m
        unfold Audit.A2546s8.Wset
        rw [mem_powersetCard]
        refine ⟨?_, card_pair hab⟩
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact haV
        · exact hbV
      · intro hw
        obtain ⟨_, a, ha, b, hb, rfl⟩ := hw
        unfold Audit.A2546s8.Cut
        exact mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, rfl⟩
    · intro S
      constructor
      · intro hS
        unfold Audit.A2546s8.Kfamily at hS
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hS
        obtain ⟨hAsub, hAcard⟩ := mem_powersetCard.mp hA
        have hDiff : (Audit.A2546s8.Vset m \ A).card = 2 * k := by
          rw [card_sdiff_of_subset hAsub, hV, hAcard, hm]
          omega
        exact ⟨A, hAsub, hAcard, hDiff, rfl⟩
      · intro hS
        obtain ⟨A, hAsub, hAcard, _, rfl⟩ := hS
        unfold Audit.A2546s8.Kfamily
        exact mem_image.mpr ⟨A, mem_powersetCard.mpr ⟨hAsub, hAcard⟩, rfl⟩
    · intro S hS
      unfold Audit.A2546s8.Kfamily at hS
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hS
      obtain ⟨hAsub, hAcard⟩ := mem_powersetCard.mp hA
      have hDiff : (Audit.A2546s8.Vset m \ A).card = 2 * k := by
        rw [card_sdiff_of_subset hAsub, hV, hAcard, hm]
        omega
      have sep : ∀ i ∈ A, ∀ j ∈ Audit.A2546s8.Vset m \ A, i ≠ j := by
        intro i hi j hj e
        exact (mem_sdiff.mp hj).2 (e ▸ hi)
      refine ⟨?_, ?_⟩
      · intro w hw
        unfold Audit.A2546s8.Cut at hw
        obtain ⟨⟨a, b⟩, hp, rfl⟩ := mem_image.mp hw
        obtain ⟨ha, hb⟩ := mem_product.mp hp
        obtain ⟨hbV, hbA⟩ := mem_sdiff.mp hb
        have haV : a ∈ Audit.A2546s8.Vset m := hAsub ha
        have hab : a ≠ b := sep a ha b hb
        show ({a, b} : Finset ℕ) ∈ Audit.A2546s8.Wset m
        unfold Audit.A2546s8.Wset
        rw [mem_powersetCard]
        refine ⟨?_, card_pair hab⟩
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact haV
        · exact hbV
      · unfold Audit.A2546s8.Cut
        rw [card_image_of_injOn, card_product, hAcard, hDiff, hm,
          show (4 * k) ^ 2 = 2 * k * (2 * k) * 4 by ring,
          Nat.mul_div_cancel _ (by decide)]
        rintro ⟨i, j⟩ u ⟨l, r⟩ v e
        obtain ⟨a, b⟩ := mem_product.mp u
        obtain ⟨c, d⟩ := mem_product.mp v
        change ({i, j} : Finset ℕ) = {l, r} at e
        have hi : i ∈ ({l, r} : Finset ℕ) := e ▸ mem_insert_self i _
        have hj : j ∈ ({l, r} : Finset ℕ) := e ▸ (by simp : j ∈ ({i, j} : Finset ℕ))
        simp [sep i a r d] at hi
        simp [Ne.symm (sep l c j b)] at hj
        exact Prod.ext hi hj
    · unfold Audit.A2546s8.Wset
      rw [card_powersetCard, hV, Nat.choose_two_right]
  · intro _
    exact Audit.A2546.prove_claim_8

end Sub.S2546s8
