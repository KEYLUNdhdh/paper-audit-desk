import Mathlib
import Audit.A3526
import Audit.A3526s40

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3526s40

theorem solution : Audit.A3526.claim_40 ↔ Audit.A3526s40.claim_1 := by
  constructor
  · intro h n k s _hn hk hs hkn
    have hle : (n - s - 1).choose (k - 1) ≤ (n - 1).choose (k - 1) :=
      Nat.choose_le_choose _ (by omega)
    have h1 := h n k s hk hs hkn
    rw [← Nat.add_sub_assoc hle] at h1
    exact h1
  · intro h n k s hk hs hkn
    have hn : 0 < n := Nat.lt_of_lt_of_le (Nat.mul_pos hk (Nat.succ_pos s)) hkn
    have hle : (n - s - 1).choose (k - 1) ≤ (n - 1).choose (k - 1) :=
      Nat.choose_le_choose _ (by omega)
    have h1 := h n k s hn hk hs hkn
    rw [Nat.add_sub_assoc hle] at h1
    exact h1

end Sub.S3526s40
