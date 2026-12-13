import Mathlib
import Audit.A2720
import Audit.A2720s10

set_option autoImplicit false

namespace Sub.S2720s10

theorem solution : Audit.A2720.claim_10 ↔ Audit.A2720s10.claim_1 := by
  have h10 : ¬ Audit.A2720.claim_10 := by
    intro h
    have hli : LinearIndependent (ZMod 2) (fun j : Fin 0 => (0 : ZMod 2)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      exact (Nat.not_lt_zero _ i.2).elim
    have h1 := h (ZMod 2) 0 (fun j : Fin 0 => (0 : ZMod 2)) hli 0 (by norm_num)
    simp [Audit.A2720.xPoly] at h1
  have hs10 : ¬ Audit.A2720s10.claim_1 := by
    intro h
    have hder : ∀ l : ℕ, Polynomial.derivative ((fun l => if l = 0 then Polynomial.X else 0) l)
        = Polynomial.C (∏ j ∈ Finset.Ico 1 (2 ^ l), (fun _ => (0 : ZMod 2)) j) := by
      intro l
      by_cases hl : l = 0
      · subst hl
        simp
      · have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.2 hl
        have h2l : 2 ≤ 2 ^ l := by
          calc (2 : ℕ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hl1
        have hmem : 1 ∈ Finset.Ico 1 (2 ^ l) := by
          simp only [Finset.mem_Ico]
          omega
        have hprod : (∏ j ∈ Finset.Ico 1 (2 ^ l), (fun _ => (0 : ZMod 2)) j) = 0 :=
          Finset.prod_eq_zero hmem rfl
        simp [hl, hprod]
    have h2 := h (ZMod 2) 1 le_rfl (fun _ => (0 : ZMod 2))
      (fun l => if l = 0 then Polynomial.X else 0) 0 (by norm_num) hder
    have hA := h2.1
    simp [Audit.A2720s10.Xpoly, Audit.A2720s10.normW, Audit.A2720s10.bitCoeff] at hA
  exact iff_of_false h10 hs10

end Sub.S2720s10
