import Mathlib
import Audit.A3306
import Audit.A3306s35

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3306s35

open Finset
open scoped BigOperators

theorem solution : Audit.A3306.claim_35 ↔ Audit.A3306s35.claim_1 := by
  have hexp : ∀ q : ℕ, (-27:ℤ)^q = (-1)^q * 3^(3*q) := by
    intro q
    rw [neg_pow, show (27:ℤ) = 3^3 from by norm_num, ← pow_mul]
  constructor
  · intro h n
    constructor
    · intro hn
      obtain ⟨q, hq⟩ := hn
      subst hq
      have h2 := (h q).1
      simp only [Audit.A3306.stepsL,
        show (3*(2*q+1)+1)/3 = 2*q+1 from by omega, mul_zero, add_zero] at h2
      rw [hexp] at h2
      rw [show (2*q+1+1)/2 = q+1 from by omega,
          show (3*(2*q+1)-1)/2 = 3*q+1 from by omega]
      rw [h2, pow_succ, pow_succ]
      ring
    · intro hn
      obtain ⟨q, hq⟩ := hn
      have hq2 : n = 2*q := by omega
      subst hq2
      have h2 := (h q).2
      simp only [Audit.A3306.stepsL,
        show (3*(2*q)+1)/3 = 2*q from by omega, mul_zero, add_zero] at h2
      rw [hexp] at h2
      rw [show (2*q)/2 = q from by omega, show (3*(2*q))/2 = 3*q from by omega]
      exact h2
  · intro h q
    constructor
    · have ho : Odd (2*q+1) := ⟨q, by omega⟩
      have h2 := (h (2*q+1)).1 ho
      simp only [Audit.A3306.stepsL,
        show (3*(2*q+1)+1)/3 = 2*q+1 from by omega, mul_zero, add_zero]
      rw [hexp, h2]
      rw [show (2*q+1+1)/2 = q+1 from by omega,
          show (3*(2*q+1)-1)/2 = 3*q+1 from by omega]
      rw [pow_succ, pow_succ]
      ring
    · have he : Even (2*q) := ⟨q, by omega⟩
      have h2 := (h (2*q)).2 he
      simp only [Audit.A3306.stepsL,
        show (3*(2*q)+1)/3 = 2*q from by omega, mul_zero, add_zero]
      rw [hexp, h2]
      rw [show (2*q)/2 = q from by omega, show (3*(2*q))/2 = 3*q from by omega]

end Sub.S3306s35
