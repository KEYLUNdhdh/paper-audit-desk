import Mathlib
import Audit.A3034
import Audit.A3034s7

set_option autoImplicit false

namespace Sub.S3034s7

theorem solution : Audit.A3034.claim_7 ↔ Audit.A3034s7.claim_1 := by
  constructor
  · intro h lam hl0 hl1 s hs
    have hpar : Audit.A3034.param lam = 1 / (lam : ℂ) := (one_div (lam : ℂ)).symm
    have hreg : Audit.A3034.regD lam s := by
      rw [Audit.A3034.regD_iff]
      constructor
      · intro k
        exact (hs k).1
      · intro k
        rw [hpar]
        exact (hs k).2.1
    have hne : s ≠ Audit.A3034.param lam - 1 := by
      intro he
      apply (hs 0).2.2.2
      rw [hpar] at he
      push_cast
      linear_combination he
    have he := h lam ⟨hl0, hl1⟩ s ⟨hreg, hne⟩
    unfold Audit.A3034.dgamma Audit.A3034.middleLine at he
    rw [hpar] at he
    constructor
    · rw [show -(s + 1) = -s - 1 by ring,
        show (1 / (lam : ℂ)) - (s + 1) = (1 / (lam : ℂ)) - s - 1 by ring]
    · linear_combination he
  · intro h l hl s hs
    obtain ⟨hl0, hl1⟩ := hl
    have hpar : Audit.A3034.param l = 1 / (l : ℂ) := (one_div (l : ℂ)).symm
    have hreg := (Audit.A3034.regD_iff l s).mp hs.1
    have hreg1 := (Audit.A3034.regD_iff l (s + 1)).mp (Audit.A3034.d_shift_reg hs)
    have ha2 : ∀ n : ℕ, s ≠ 1 / (l : ℂ) + (n : ℂ) := by
      intro n
      rw [← hpar]
      exact hreg.2 n
    have ha4 : ∀ n : ℕ, s + 1 ≠ 1 / (l : ℂ) + (n : ℂ) := by
      intro n
      rw [← hpar]
      exact hreg1.2 n
    have h1 := h l hl0 hl1 s (fun n => ⟨hreg.1 n, ha2 n, hreg1.1 n, ha4 n⟩)
    have he := h1.2
    unfold Audit.A3034.dgamma Audit.A3034.middleLine
    rw [hpar]
    linear_combination he

end Sub.S3034s7
