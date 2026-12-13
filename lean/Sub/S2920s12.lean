import Mathlib
import Audit.A2920
import Audit.A2920s12

set_option autoImplicit false

namespace Sub.S2920s12

theorem solution : Audit.A2920.claim_12 ↔ Audit.A2920s12.claim_1 := by
  constructor
  · intro h
    have h12 : ¬ Audit.A2920.claim_12 := by
      intro hc
      have hi := hc 3 (by norm_num)
      have h3 := hi.2.1 3 (Or.inl rfl)
      have h4 := hi.2.1 4 (Or.inr rfl)
      have hr :
          (1 / 2 : ℚ) *
              (3 * (Nat.fib 3 : ℚ) * (Nat.fib 5 : ℚ) -
                (Nat.fib 3 : ℚ) - (Nat.fib 5 : ℚ) + 1) -
            (2 * (Nat.fib 3 : ℚ) - (Nat.fib 3 : ℚ)) * (Nat.fib (3 - 2) : ℚ) =
          (1 / 2 : ℚ) *
              (3 * (Nat.fib 3 : ℚ) * (Nat.fib 5 : ℚ) -
                (Nat.fib 3 : ℚ) - (Nat.fib 5 : ℚ) + 1) -
            (2 * (Nat.fib 3 : ℚ) - (Nat.fib 4 : ℚ)) * (Nat.fib (4 - 2) : ℚ) :=
        h3.symm.trans h4
      norm_num [Nat.fib] at hr
    exact h12.elim h
  · intro h
    have h12 : ¬ Audit.A2920s12.claim_1 := by
      intro hc
      have hi3 := hc 3 3 (by norm_num) (by norm_num)
      have hi4 := hc 3 4 (by norm_num) (by norm_num)
      have h3 := hi3.2.1 (Or.inl rfl)
      have h4 := hi4.2.1 (Or.inr rfl)
      have hr :
          (1 / 2) *
              (3 * (Nat.fib 3 : ℚ) * (Nat.fib 5 : ℚ) -
                (Nat.fib 3 : ℚ) - (Nat.fib 5 : ℚ) + 1) -
            (2 * (Nat.fib 3 : ℚ) - (Nat.fib 3 : ℚ)) * (Nat.fib (3 - 2) : ℚ) =
          (1 / 2) *
              (3 * (Nat.fib 3 : ℚ) * (Nat.fib 5 : ℚ) -
                (Nat.fib 3 : ℚ) - (Nat.fib 5 : ℚ) + 1) -
            (2 * (Nat.fib 3 : ℚ) - (Nat.fib 4 : ℚ)) * (Nat.fib (4 - 2) : ℚ) :=
        h3.symm.trans h4
      norm_num [Nat.fib] at hr
    exact h12.elim h

end Sub.S2920s12
