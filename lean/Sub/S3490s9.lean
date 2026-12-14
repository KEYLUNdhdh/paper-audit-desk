import Mathlib
import Audit.A3490
import Audit.A3490s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3490s9

theorem solution : Audit.A3490.claim_9 ↔ Audit.A3490s9.claim_1 := by
  have hchar (t : ZMod 3) :
      Audit.A3490.charF3 t = Audit.A3490s9.eVal t := by
    unfold Audit.A3490.charF3 Audit.A3490s9.eVal
    split
    · simp
    · split
      · apply Complex.ext <;> simp [Complex.ofReal] <;> norm_num
      · apply Complex.ext <;> simp [Complex.ofReal] <;> norm_num

  have hdot {N : ℕ} (a x : Fin N → ZMod 3) :
      Audit.A3490.dotF3 a x = Audit.A3490s9.dot3 a x := by
    unfold Audit.A3490.dotF3 Audit.A3490s9.dot3
    rfl

  have hsum {N : ℕ} (A : Finset (Fin N → ZMod 3))
      (x : Fin N → ZMod 3) :
      (∑ a ∈ A, Audit.A3490.charF3 (Audit.A3490.dotF3 a x)) =
        ∑ a ∈ A, Audit.A3490s9.eVal (Audit.A3490s9.dot3 a x) := by
    simp [hchar, hdot]

  have hfourier {N : ℕ} (A : Finset (Fin N → ZMod 3))
      (x : Fin N → ZMod 3) :
      Audit.A3490.fourierSet A x = Audit.A3490s9.hatA A x := by
    unfold Audit.A3490.fourierSet Audit.A3490s9.hatA
    congr 1
    exact hsum A x

  have hpow (N : ℕ) :
      ((3 : ℝ) ^ N)⁻¹ = (3 : ℝ) ^ (-(N : ℤ)) := by
    calc
      ((3 : ℝ) ^ N)⁻¹ = ((3 : ℝ) ^ (N : ℤ))⁻¹ := by
        rw [zpow_natCast]
      _ = (3 : ℝ) ^ (-(N : ℤ)) := by
        rw [zpow_neg]

  unfold Audit.A3490.claim_9 Audit.A3490s9.claim_1
  constructor
  · intro h N A
    simpa only [hfourier, hpow] using h N A
  · intro h N A
    simpa only [← hfourier, ← hpow] using h (N := N) A

end Sub.S3490s9
