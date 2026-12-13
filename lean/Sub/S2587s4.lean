import Mathlib
import Audit.A2587
import Audit.A2587s4

set_option autoImplicit false

namespace Sub.S2587s4

theorem solution : Audit.A2587.claim_4 ↔ Audit.A2587s4.claim_1 := by
  have hL : Audit.A2587.claim_4 := Audit.A2587.prove_claim_4
  have hR : Audit.A2587s4.claim_1 := by
    have hmul_one : ∀ a : Audit.A2587s4.U, Audit.A2587s4.mulU a Audit.A2587s4.oneU = a := by
      intro a
      apply Subtype.ext
      show a.1 * (1 : ℝ) = a.1
      exact mul_one a.1
    have hone_left : ∀ (S : Audit.A2587s4.U → Audit.A2587s4.U → Audit.A2587s4.U), Audit.A2587s4.IsTNorm S → ∀ c : Audit.A2587s4.U, S Audit.A2587s4.oneU c = c := by
      intro S hS c
      unfold Audit.A2587s4.IsTNorm at hS
      obtain ⟨hcomm, -, -, hid⟩ := hS
      rw [hcomm Audit.A2587s4.oneU c]
      exact hid c
    have hzero_val : ∀ (S : Audit.A2587s4.U → Audit.A2587s4.U → Audit.A2587s4.U), Audit.A2587s4.IsTNorm S → ∀ (p q : Audit.A2587s4.U), p.1 = 0 → q.1 = 0 → (S p q).1 = 0 := by
      intro S hS p q hp hq
      unfold Audit.A2587s4.IsTNorm at hS
      obtain ⟨-, -, hmono, hid⟩ := hS
      have hle : (S p q).1 ≤ (S p Audit.A2587s4.oneU).1 := hmono p q Audit.A2587s4.oneU (by rw [hq]; exact zero_le_one)
      rw [hid p, hp] at hle
      exact le_antisymm hle (S p q).2.1
    unfold Audit.A2587s4.claim_1
    intro T F hG
    unfold Audit.A2587s4.IsGenPseudo at hG
    obtain ⟨hTnorm, hHom⟩ := hG
    have hTcopy := hTnorm
    unfold Audit.A2587s4.IsTNorm at hTcopy
    obtain ⟨hTcomm, -, -, hTid⟩ := hTcopy
    have hform : ∀ (S : Audit.A2587s4.U → Audit.A2587s4.U → Audit.A2587s4.U) (a b c : Audit.A2587s4.U), Audit.A2587s4.IsTNorm S → (∀ x y lam : Audit.A2587s4.U, S (Audit.A2587s4.mulU lam x) (Audit.A2587s4.mulU lam y) = F lam (S x y)) → c.1 = b.1 / a.1 → a.1 ≠ 0 → S a b = F a c := by
      intro S a b c hS hHomS hc ha0
      have hmulac : Audit.A2587s4.mulU a c = b := by
        apply Subtype.ext
        show a.1 * c.1 = b.1
        rw [hc]
        exact mul_div_cancel₀ b.1 ha0
      have hh := hHomS Audit.A2587s4.oneU c a
      rw [hmul_one a, hmulac, hone_left S hS c] at hh
      exact hh
    constructor
    · intro F2 hF2
      unfold Audit.A2587s4.IsGenPseudo at hF2
      obtain ⟨-, hHom2⟩ := hF2
      funext lam
      funext z
      have e1 := hHom2 z Audit.A2587s4.oneU lam
      have e2 := hHom z Audit.A2587s4.oneU lam
      rw [hmul_one lam, hTid z] at e1 e2
      rw [← e1, e2]
    · intro T2 hT2
      unfold Audit.A2587s4.IsGenPseudo at hT2
      obtain ⟨hT2norm, hHomT2⟩ := hT2
      have hT2copy := hT2norm
      unfold Audit.A2587s4.IsTNorm at hT2copy
      obtain ⟨hT2comm, -, -, -⟩ := hT2copy
      funext a
      funext b
      rcases le_total b.1 a.1 with hab | hab
      · by_cases ha0 : a.1 = 0
        · have hb0 : b.1 = 0 := le_antisymm (by linarith) b.2.1
          apply Subtype.ext
          rw [hzero_val T2 hT2norm a b ha0 hb0, hzero_val T hTnorm a b ha0 hb0]
        · have hapos : (0 : ℝ) < a.1 := lt_of_le_of_ne a.2.1 (fun hh => ha0 hh.symm)
          have hex : ∃ c : Audit.A2587s4.U, c.1 = b.1 / a.1 := ⟨⟨b.1 / a.1, Set.mem_Icc.mpr ⟨div_nonneg b.2.1 hapos.le, div_le_one_of_le₀ hab hapos.le⟩⟩, rfl⟩
          obtain ⟨c, hc⟩ := hex
          rw [hform T2 a b c hT2norm hHomT2 hc ha0, hform T a b c hTnorm hHom hc ha0]
      · by_cases hb0 : b.1 = 0
        · have ha0 : a.1 = 0 := le_antisymm (by linarith) a.2.1
          apply Subtype.ext
          rw [hzero_val T2 hT2norm a b ha0 hb0, hzero_val T hTnorm a b ha0 hb0]
        · have hbpos : (0 : ℝ) < b.1 := lt_of_le_of_ne b.2.1 (fun hh => hb0 hh.symm)
          have hex : ∃ c : Audit.A2587s4.U, c.1 = a.1 / b.1 := ⟨⟨a.1 / b.1, Set.mem_Icc.mpr ⟨div_nonneg a.2.1 hbpos.le, div_le_one_of_le₀ hab hbpos.le⟩⟩, rfl⟩
          obtain ⟨c, hc⟩ := hex
          have e1 := hform T2 b a c hT2norm hHomT2 hc hb0
          have e2 := hform T b a c hTnorm hHom hc hb0
          rw [hT2comm a b, hTcomm a b, e1, e2]
  exact ⟨fun _ => hR, fun _ => hL⟩

end Sub.S2587s4
