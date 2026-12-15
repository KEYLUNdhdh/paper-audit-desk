import Mathlib
import Audit.A3475
import Audit.A3475s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3475s10

theorem solution : Audit.A3475.claim_10 ↔ Audit.A3475s10.claim_1 := by
  constructor
  · intro h m K _ _ _ hcard t ht c hc0 hc1 htr htr'
    by_cases hm : 0 < m
    · rw [one_div] at htr'
      have h2 := h m hm K hcard t c ht hc0 hc1 htr htr'
      rw [hcard]
      have h3 : Audit.A3475.cDiffUniformity
          (fun x : K => if x = t then 0 else if x = 0 then t ^ (2 ^ m - 2) else x ^ (2 ^ m - 2)) c ≤ 3 := h2
      unfold Audit.A3475.cDiffUniformity at h3
      rw [Finset.sup_le_iff] at h3
      intro a b
      exact h3 (a, b) (Finset.mem_univ _)
    · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
      have hlt : 1 < Fintype.card K := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
      subst hm0
      rw [hcard] at hlt
      norm_num at hlt
  · intro h m hm F _ _ _ hcard t c ht hc0 hc1 htr htr'
    have h2 := h m F hcard t ht c hc0 hc1 htr (by rw [one_div]; exact htr')
    rw [hcard] at h2
    have h3 : ∀ a b : F, (Finset.univ.filter
        (fun x : F => (fun x : F => if x = t then 0 else if x = 0 then t ^ (2 ^ m - 2) else x ^ (2 ^ m - 2)) (x + a)
          - c * (fun x : F => if x = t then 0 else if x = 0 then t ^ (2 ^ m - 2) else x ^ (2 ^ m - 2)) x = b)).card ≤ 3 := h2
    intro Ffn
    have h4 : Audit.A3475.cDiffUniformity Ffn c ≤ 3 := by
      unfold Audit.A3475.cDiffUniformity
      rw [Finset.sup_le_iff]
      intro ab _
      exact h3 ab.1 ab.2
    exact h4

end Sub.S3475s10
