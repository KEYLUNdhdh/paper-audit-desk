import Mathlib
import Audit.A3394
import Audit.A3394s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3394s8

theorem solution : Audit.A3394.claim_8 ↔ Audit.A3394s8.claim_1 := by
  constructor
  · intro h
    intro K _ _ _ m k p hm hk hp hodd hcop hmod hcard b w hw3 hwne hb
    have hprim : IsPrimitiveRoot w 3 := by
      refine ⟨hw3, ?_⟩
      intro l hl
      have hlt : l % 3 < 3 := Nat.mod_lt l (by norm_num)
      have hdecomp : w ^ (l % 3) = 1 := by
        have h1 : l = l % 3 + 3 * (l / 3) := (Nat.mod_add_div l 3).symm
        have hl2 := hl
        rw [h1, pow_add, pow_mul, hw3, one_pow, mul_one] at hl2
        exact hl2
      have hcases : l % 3 = 0 ∨ l % 3 = 1 ∨ l % 3 = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · exact Nat.dvd_of_mod_eq_zero h0
      · rw [h1, pow_one] at hdecomp
        exact absurd hdecomp hwne
      · rw [h2] at hdecomp
        have h3 : w ^ 3 = w := by
          have htmp := pow_succ w 2
          rw [hdecomp, one_mul] at htmp
          exact htmp
        have hw1 : w = 1 := h3.symm.trans hw3
        exact absurd hw1 hwne
    have heq : Audit.A3394s8.deltaF (fun x : K => x ^ (k * (p ^ m - 1))) 1 b = Audit.A3394.deltaF k (p ^ m) b := by
      unfold Audit.A3394s8.deltaF Audit.A3394.deltaF
      rw [← Fintype.card_coe]
      apply Fintype.card_congr
      apply Equiv.subtypeEquivRight
      intro x
      simp
    have hmain := h p m k hp (Nat.odd_iff.mpr hodd) hm hk hcop hmod K hcard w b hprim hb
    show Audit.A3394s8.deltaF (fun x : K => x ^ (k * (p ^ m - 1))) 1 b ≠ 2
    rw [heq]
    exact hmain
  · intro h
    intro p m k hp hodd hm hk hcop hmod K _ _ _ hcard w b hprim hb
    have hw3 : w ^ 3 = 1 := hprim.pow_eq_one
    have hwne : w ≠ 1 := by
      intro hw
      have hdvd : 3 ∣ 1 := hprim.2 1 (by simp [hw])
      norm_num at hdvd
    have heq : Audit.A3394s8.deltaF (fun x : K => x ^ (k * (p ^ m - 1))) 1 b = Audit.A3394.deltaF k (p ^ m) b := by
      unfold Audit.A3394s8.deltaF Audit.A3394.deltaF
      rw [← Fintype.card_coe]
      apply Fintype.card_congr
      apply Equiv.subtypeEquivRight
      intro x
      simp
    have hmain := h K m k p hm hk hp (Nat.odd_iff.mp hodd) hcop hmod hcard b w hw3 hwne hb
    have hmain2 : Audit.A3394s8.deltaF (fun x : K => x ^ (k * (p ^ m - 1))) 1 b ≠ 2 := hmain
    rw [heq] at hmain2
    exact hmain2

end Sub.S3394s8
