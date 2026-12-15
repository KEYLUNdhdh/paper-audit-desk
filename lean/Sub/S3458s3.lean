import Mathlib
import Audit.A3458
import Audit.A3458s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3458s3

theorem solution : Audit.A3458.claim_3 ↔ Audit.A3458s3.claim_1 := by
  constructor
  · intro h W i1 i2 i3 E q hq hE
    have h2 := h W E q hq hE
    simp only [] at h2
    obtain ⟨hInt, hInt2, hInt3⟩ := h2
    constructor
    · refine ⟨(LinearMap.trace ℂ W E ^ q - (Module.finrank ℂ W : ℂ)) / (q : ℂ), hInt2, ?_⟩
      have hq0 : (q : ℂ) ≠ 0 := by
        exact_mod_cast hq.ne_zero
      field_simp
    · intro ht
      obtain ⟨z, hz⟩ := ht
      have := hInt3 ⟨z, hz⟩
      refine ⟨(LinearMap.trace ℂ W E - (Module.finrank ℂ W : ℂ)) / (q : ℂ), this, ?_⟩
      have hq0 : (q : ℂ) ≠ 0 := by
        exact_mod_cast hq.ne_zero
      field_simp
  · intro h W i1 i2 i3 E q hq hE
    have h2 := h W E q hq hE
    obtain ⟨hA, hB⟩ := h2
    obtain ⟨x, hxInt, hxEq⟩ := hA
    have hq0 : (q : ℂ) ≠ 0 := by
      exact_mod_cast hq.ne_zero
    have hInt2 : IsIntegral ℤ ((LinearMap.trace ℂ W E ^ q - (Module.finrank ℂ W : ℂ)) / (q : ℂ)) := by
      have : (LinearMap.trace ℂ W E ^ q - (Module.finrank ℂ W : ℂ)) / (q : ℂ) = x := by
        rw [hxEq]
        field_simp
      rw [this]
      exact hxInt
    have htInt : IsIntegral ℤ (LinearMap.trace ℂ W E) := by
      have hfin : IsIntegral ℤ ((Module.finrank ℂ W : ℂ)) := by
        have : ((Module.finrank ℂ W : ℂ)) = algebraMap ℤ ℂ (Module.finrank ℂ W : ℤ) := by
          simp
        rw [this]
        exact isIntegral_algebraMap
      have hqx : IsIntegral ℤ ((q : ℂ) * x) := by
        have hqint : IsIntegral ℤ ((q : ℂ)) := by
          have : ((q : ℂ)) = algebraMap ℤ ℂ (q : ℤ) := by simp
          rw [this]
          exact isIntegral_algebraMap
        exact hqint.mul hxInt
      have hpow : IsIntegral ℤ (LinearMap.trace ℂ W E ^ q) := by
        have : LinearMap.trace ℂ W E ^ q = (Module.finrank ℂ W : ℂ) + (q : ℂ) * x := by
          linear_combination hxEq
        rw [this]
        exact hfin.add hqx
      exact IsIntegral.of_pow hq.pos hpow
    refine ⟨htInt, hInt2, ?_⟩
    intro ht
    obtain ⟨z, hz⟩ := ht
    have := hB ⟨z, hz⟩
    obtain ⟨y, hyInt, hyEq⟩ := this
    have : (LinearMap.trace ℂ W E - (Module.finrank ℂ W : ℂ)) / (q : ℂ) = y := by
      rw [hyEq]
      field_simp
    rw [this]
    exact hyInt

end Sub.S3458s3
