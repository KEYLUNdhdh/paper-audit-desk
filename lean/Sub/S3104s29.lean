import Mathlib
import Audit.A3104
import Audit.A3104s29

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3104s29

theorem solution : Audit.A3104.claim_29 ↔ Audit.A3104s29.claim_1 := by
  constructor
  · intro h
    exfalso
    have hp : IsPrimePow 3 := Nat.prime_three.isPrimePow
    have htab : Audit.A3104.qTab134 3 8 1 :=
      Or.inl ⟨8, 1, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num, by norm_num⟩
    have hcon := h 3 hp 8 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) htab
    have hsing := hcon.2.2.2
    have hcast1 : ((8 + 1 : ℕ) : ℤ) = 9 := by norm_num
    have hcast2 : ((1 + 1 : ℕ) : ℤ) = 2 := by norm_num
    rw [Audit.A3104.singletonEq, hcast1, hcast2] at hsing
    norm_num at hsing
  · intro h
    exfalso
    have h0 := (h 0 0 0).1
    norm_num at h0

end Sub.S3104s29
