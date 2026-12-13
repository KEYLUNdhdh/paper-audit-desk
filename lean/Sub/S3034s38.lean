import Mathlib
import Audit.A3034
import Audit.A3034s38

set_option autoImplicit false

namespace Sub.S3034s38

open Complex

theorem solution : Audit.A3034.claim_38 ↔ Audit.A3034s38.claim_1 := by
  have hdeg : ∀ lam s, Audit.A3034s38.degGamma lam s = Audit.A3034.dgamma lam s := by
    intro lam s
    rw [Audit.A3034s38.degGamma, Audit.A3034.dgamma, Audit.A3034.param]
    ring
  constructor
  · intro h lam s hlam0 hlam1 hs0 hs1
    have hg : Audit.A3034.good lam := ⟨hlam0, hlam1⟩
    have hr : Audit.A3034.regD lam s := Audit.A3034.strip_reg ⟨hs0, hs1⟩
    have he := h lam hg s hr
    rw [hdeg, hdeg]
    exact he
  · intro h l hl s hs
    have he := h (1 / 3) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [hdeg, hdeg] at he
    have hl3 : Audit.A3034.good (1 / 3) := by norm_num [Audit.A3034.good]
    have hstrip : Audit.A3034.stripG (1 / 3) 1 := by norm_num [Audit.A3034.stripG]
    have hd := (Audit.A3034.prove_claim_4 _ hl3 _ (Audit.A3034.strip_reg hstrip)).2.2.2.2
    have hp : Audit.A3034.param (1 / 3) - 1 = 2 := by norm_num [Audit.A3034.param]
    have hp2 : ((1 / 3 : ℝ) : ℂ)⁻¹ - 1 = 2 := by norm_num
    rw [hp2, cpow_neg, cpow_neg, cpow_one, cpow_two, Audit.A3034.d_one hl3] at he
    rw [hp, cpow_one, cpow_two, Audit.A3034.d_one hl3] at hd
    norm_num at hd he
    have hx : (-36 : ℂ) = 0 := by linear_combination he - 81 * hd
    norm_num at hx

end Sub.S3034s38
