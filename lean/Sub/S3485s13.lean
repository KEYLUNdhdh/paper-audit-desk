import Mathlib
import Audit.A3485
import Audit.A3485s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3485s13

theorem solution : Audit.A3485.claim_13 ↔ Audit.A3485s13.claim_1 := by
  constructor
  · intro _ n χ a ha
    have hne : ¬IsUnit (a : ZMod n) := by
      intro hunit
      have hnat : IsUnit ((a.natAbs : ZMod n)) := by
        rcases a with k | k
        · simpa using hunit
        · simpa using hunit.neg
      have hcop : Nat.Coprime a.natAbs n := (ZMod.isUnit_iff_coprime _ _).mp hnat
      have hgcd : Nat.gcd a.natAbs n = 1 := hcop
      omega
    exact χ.map_nonunit hne
  · intro h n k hn χ w
    unfold Audit.A3485.oneTotal
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases hac : a.Coprime n
    · rw [if_pos hac]
    · rw [if_neg hac]
      have ha0 : 0 < a := (Finset.mem_Ioc.mp ha).1
      have hpos : 0 < Nat.gcd a n := Nat.gcd_pos_of_pos_left n ha0
      have hne1 : Nat.gcd a n ≠ 1 := hac
      have hg : Nat.gcd (Int.natAbs ((a : ℤ))) n > 1 := by
        simp only [Int.natAbs_natCast]
        omega
      have hχ : χ (a : ZMod n) = 0 := by
        have hχ0 := h n χ ((a : ℤ)) hg
        simpa using hχ0
      simp [hχ]

end Sub.S3485s13
