import Mathlib
import Audit.A3539
import Audit.A3539s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3539s7

theorem solution : Audit.A3539.claim_7 ↔ Audit.A3539s7.claim_1 := by
  have key : ∀ (n a : ℕ) (h : Nat.Coprime a n),
      orderOf (ZMod.unitOfCoprime a h) = orderOf (a : ZMod n) := by
    intro n a h
    apply Nat.dvd_antisymm
    · rw [orderOf_dvd_iff_pow_eq_one, Units.ext_iff, Units.val_pow_eq_pow_val,
        ZMod.coe_unitOfCoprime, Units.val_one]
      exact pow_orderOf_eq_one (a : ZMod n)
    · rw [orderOf_dvd_iff_pow_eq_one]
      have hv := congrArg Units.val (pow_orderOf_eq_one (ZMod.unitOfCoprime a h))
      simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at hv
      exact hv
  constructor
  · intro h m1 m2 hm1 hm2 h12 a ha0 ha1 ha2
    have ha1' : Nat.Coprime a m1 := ha1.symm
    have ha2' : Nat.Coprime a m2 := ha2.symm
    have ha12' : Nat.Coprime a (m1 * m2) := Nat.Coprime.mul_right ha1' ha2'
    have hresult := h m1 m2 a hm1 hm2 h12 ha1' ha2' ha12' (by omega)
    rw [key (m1 * m2) a ha12', key m1 a ha1', key m2 a ha2'] at hresult
    exact hresult
  · intro h m1 m2 a hm1 hm2 h12 ha1 ha2 ha12 ha
    have hresult := h m1 m2 hm1 hm2 h12 a (by omega) ha1.symm ha2.symm
    rw [key (m1 * m2) a ha12, key m1 a ha1, key m2 a ha2]
    exact hresult

end Sub.S3539s7
