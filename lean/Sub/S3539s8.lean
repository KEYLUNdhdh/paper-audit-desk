import Mathlib
import Audit.A3539
import Audit.A3539s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3539s8

theorem solution : Audit.A3539.claim_8 ↔ Audit.A3539s8.claim_1 := by
  have hord_eq : ∀ {a n : ℕ} (hcop : Nat.Coprime a n),
      orderOf (a : ZMod n) = orderOf (ZMod.unitOfCoprime a hcop) := by
    intro a n hcop
    apply Nat.dvd_antisymm
    · rw [orderOf_dvd_iff_pow_eq_one]
      have h := congrArg Units.val (pow_orderOf_eq_one (ZMod.unitOfCoprime a hcop))
      simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at h
      exact h
    · rw [orderOf_dvd_iff_pow_eq_one]
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one]
      exact pow_orderOf_eq_one (a : ZMod n)
  constructor
  · intro h q p k0 k1 k2 hex hp hpodd hpdvd hk0 hk1 hk2 k hkpos
    obtain ⟨r, e, hr, hrodd, he, hq⟩ := hex
    have hqodd : Odd q := by
      rw [hq]
      exact hrodd.pow
    have hcop2 : Nat.Coprime q 2 := by
      rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
      intro hdvd
      exact Nat.not_even_iff_odd.mpr hqodd (even_iff_two_dvd.mpr hdvd)
    have hcop : Nat.Coprime q (2 ^ k) := by
      apply Nat.Coprime.pow_right
      exact hcop2
    have hspec := h q p r e hr hrodd he hq hp hpodd hpdvd k hkpos hcop
    have hmord : Audit.A3539s8.mord q (2 ^ k) =
        orderOf (ZMod.unitOfCoprime q hcop) := hord_eq hcop
    refine ⟨?_, ?_⟩
    · rintro ⟨hk1le, hkle⟩
      rw [hmord]
      apply hspec.1
      rw [← hk0]
      exact hkle
    · intro hklt
      rw [hmord]
      have hklt' : (q - 1).factorization 2 < k := by
        rw [← hk0]
        exact hklt
      have h2 := hspec.2 hklt'
      rw [← hk0] at h2
      exact h2
  · intro h q p r e hr hrodd he hq hp hpodd hpdvd k hk1 hcop
    have hspec := h q p (Nat.factorization (q - 1) 2) (Nat.factorization (q - 1) p)
      (Nat.factorization (q + 1) p) ⟨r, e, hr, hrodd, he, hq⟩ hp hpodd hpdvd rfl rfl rfl k hk1
    have hmord : Audit.A3539s8.mord q (2 ^ k) =
        orderOf (ZMod.unitOfCoprime q hcop) := hord_eq hcop
    refine ⟨?_, ?_⟩
    · intro hkle
      have hm := hspec.1 ⟨hk1, hkle⟩
      rw [hmord] at hm
      exact hm
    · intro hklt
      have hm := hspec.2 hklt
      rw [hmord] at hm
      exact hm

end Sub.S3539s8
