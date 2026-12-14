import Mathlib
import Audit.A3394
import Audit.A3394s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3394s5

theorem solution : Audit.A3394.claim_5 ↔ Audit.A3394s5.claim_1 := by
  constructor
  · intro h K _ _ _ m k hm hk hgcd hcard w hw3 hw1
    have hprim : IsPrimitiveRoot w 3 := by
      rw [IsPrimitiveRoot.iff_def]
      refine ⟨hw3, fun l hl => ?_⟩
      have hmod : w ^ (l % 3) = 1 := by
        have h1 : w ^ l = w ^ (3 * (l / 3) + l % 3) := by rw [Nat.div_add_mod]
        rw [h1, pow_add, pow_mul, hw3, one_pow, one_mul] at hl
        exact hl
      have hlt : l % 3 < 3 := Nat.mod_lt l (by decide)
      interval_cases h : l % 3
      · exact Nat.dvd_of_mod_eq_zero h
      · simp at hmod
        exact absurd hmod hw1
      · have hw2 : w ^ 2 = 1 := hmod
        have hw1' : w = 1 := by
          calc w = w * 1 := (mul_one w).symm
          _ = w * w ^ 2 := by rw [hw2]
          _ = w ^ 3 := by ring
          _ = 1 := hw3
        exact absurd hw1' hw1
    have hres := h m k hm hk (Nat.coprime_iff_gcd_eq_one.mpr hgcd) K hcard w hprim
    simpa [Audit.A3394.deltaF, Audit.A3394s5.deltaF, Fintype.card_subtype] using hres
  · intro h m k hm hk hcop F _ _ _ hcard w hprim
    have hw3 : w ^ 3 = 1 := hprim.pow_eq_one
    have hw1 : w ≠ 1 := hprim.ne_one (by decide)
    have hres := h F m k hm hk (Nat.coprime_iff_gcd_eq_one.mp hcop) hcard w hw3 hw1
    simpa [Audit.A3394.deltaF, Audit.A3394s5.deltaF, Fintype.card_subtype] using hres

end Sub.S3394s5
