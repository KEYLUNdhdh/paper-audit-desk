import Mathlib
import Audit.A3538
import Audit.A3538s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3538s3

theorem solution : Audit.A3538.claim_3 ↔ Audit.A3538s3.claim_1 := by
  have haux : ∀ n : Nat, n ≠ 0 →
      Audit.A3538s3.digitLengthAux n =
        Audit.A3538s3.digitLengthAux (n / 10) + 1 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp only [Audit.A3538s3.digitLengthAux]
  have hEq : ∀ n : Nat, Audit.A3538s3.L n = Audit.A3538.decLen n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : n = 0
    · subst hn
      simp [Audit.A3538s3.L, Audit.A3538.decLen, Audit.A3538s3.digitLengthAux]
    · have hlt : n / 10 < n := by
        apply Nat.div_lt_self <;> omega
      have hdig : Nat.digits 10 n =
          (n % 10) :: Nat.digits 10 (n / 10) := by
        apply Nat.digits_eq_cons_digits_div <;> omega
      have hih := ih (n / 10) hlt
      unfold Audit.A3538s3.L Audit.A3538.decLen at hih ⊢
      rw [haux n hn, hdig]
      simp [hih]
  constructor
  · intro h n ℓ hnl
    have hh := h n ℓ hnl.1 hnl.2
    rwa [hEq n]
  · intro h n ℓ hn hℓ
    have hh := h n ℓ ⟨hn, hℓ⟩
    rwa [hEq n] at hh

end Sub.S3538s3
