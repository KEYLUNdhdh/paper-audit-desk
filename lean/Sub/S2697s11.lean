import Mathlib
import Audit.A2697
import Audit.A2697s11

set_option autoImplicit false

namespace Sub.S2697s11

theorem auxlemma {R : Type*} [Ring R] {m : ℕ}
    (N : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (hN : ∀ i j : Fin (m + 1), ¬ i < j → N i j = 0) :
    N ^ (m + 1) = 0 := by
  have key : ∀ k : ℕ, ∀ i j : Fin (m + 1), j.val < i.val + k → (N ^ k) i j = 0 := by
    intro k
    induction k with
    | zero =>
      intro i j hj
      have hij : i ≠ j := by
        intro h
        subst h
        simp at hj
      simp [pow_zero, Matrix.one_apply_ne hij]
    | succ k ih =>
      intro i j hj
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro l _
      by_cases hl : l.val < i.val + k
      · rw [ih i l hl, zero_mul]
      · have hlj : N l j = 0 := by
          apply hN
          intro hlt
          have h1 : l.val < j.val := hlt
          omega
        rw [hlj, mul_zero]
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  have hk := key (m + 1) i j (by omega)
  simpa using hk

theorem solution : Audit.A2697.claim_11 ↔ Audit.A2697s11.claim_1 := by
  constructor
  · intro _ p m _hp N hN
    exact auxlemma N (fun i j hij => hN i j (le_of_not_gt hij))
  · intro _ R _ m N hN
    exact auxlemma N hN

end Sub.S2697s11
