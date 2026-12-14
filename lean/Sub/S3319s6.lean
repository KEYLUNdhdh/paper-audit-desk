import Mathlib
import Audit.A3319
import Audit.A3319s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3319s6

theorem solution : Audit.A3319.claim_6 ↔ Audit.A3319s6.claim_1 := by
  constructor
  · intro h n i _ _ _
    dsimp only
    exact h _ _
  · intro _ n k
    by_cases hk : k ≤ n
    · calc
        n.choose k ≤ ∑ j ∈ Finset.range (n + 1), n.choose j :=
          Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        _ = 2 ^ n := Nat.sum_range_choose n
    · have hz : n.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hz]
      exact Nat.zero_le _

end Sub.S3319s6
