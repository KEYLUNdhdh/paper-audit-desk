import Mathlib
import Audit.A2450
import Audit.A2450s2

set_option autoImplicit false

namespace Sub.S2450s2

theorem solution : Audit.A2450.claim_2 ↔ Audit.A2450s2.claim_1 := by
  have hL : ∀ n : ℕ, Audit.A2450s2.L n = Audit.A2450.decLen n := by
    have h : ∀ n : ℕ, Audit.A2450s2.digitLengthAux n = Audit.A2450.decLen n := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        by_cases hn : n = 0
        · subst hn
          simp [Audit.A2450.decLen, Audit.A2450s2.digitLengthAux]
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
          have hlt : (k + 1) / 10 < k + 1 := Nat.div_lt_self (by omega) (by norm_num)
          have ih' := ih ((k + 1) / 10) hlt
          have h1 : Audit.A2450s2.digitLengthAux (k + 1) =
              Audit.A2450s2.digitLengthAux ((k + 1) / 10) + 1 := by
            simp [Audit.A2450s2.digitLengthAux]
          have h2 : Audit.A2450.decLen (k + 1) =
              Audit.A2450.decLen ((k + 1) / 10) + 1 := by
            unfold Audit.A2450.decLen
            rw [Nat.digits_def' (by norm_num : (1 : ℕ) < 10) (by omega : 0 < k + 1)]
            simp
          rw [h1, ih', h2]
    intro n
    exact h n
  unfold Audit.A2450.claim_2 Audit.A2450s2.claim_1
  constructor
  · intro h m n hmn
    rw [hL m, hL n]
    exact h m n hmn
  · intro h m n hmn
    rw [← hL m, ← hL n]
    exact h m n hmn

end Sub.S2450s2
