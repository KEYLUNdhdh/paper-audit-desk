import Audit.A1983
import Audit.A1983s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4001

open Audit.A1983 Audit.A1983s1
open scoped Classical
open Finset SimpleGraph Matrix

theorem same_edge {m i j : ℕ} (hi : 1 ≤ i) (him : i ≤ m) (hj : 1 ≤ j) (hjm : j ≤ m) :
    cycleComplementEdge m i j ↔ offCycle m i j := by
  unfold cycleComplementEdge offCycle
  rcases him.eq_or_lt with rfl | hi'
  · rw [Nat.mod_self]
    rcases hjm.eq_or_lt with rfl | hj'
    · simp
    · rw [Nat.mod_eq_of_lt hj']
      omega
  · rw [Nat.mod_eq_of_lt hi']
    rcases hjm.eq_or_lt with rfl | hj'
    · rw [Nat.mod_self]
      omega
    · rw [Nat.mod_eq_of_lt hj']
      omega

theorem solution : Audit.A1983.claim_1 ↔ Audit.A1983s1.claim_1 := by
  constructor
  · intro h m hm b c a hb hb' hc hc' ha ha' hbc hba hca he hd
    have hm' : 4 ≤ m := by omega
    rw [← same_edge ha ha' hb hb', ← same_edge ha ha' hc hc']
    exact h m a b c hm' ha ha' hb hb' hc hc' (Ne.symm hba) (Ne.symm hca) hbc he hd
  · intro h m a b c hm ha ha' hb hb' hc hc' hab hac hbc he hd
    rw [same_edge ha ha' hb hb', same_edge ha ha' hc hc']
    exact h m (by omega) b c a hb hb' hc hc' ha ha' hbc (Ne.symm hab) (Ne.symm hac) he hd

end Sub.S4001
