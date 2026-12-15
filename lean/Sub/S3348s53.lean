import Mathlib
import Audit.A3348
import Audit.A3348s53

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3348s53

theorem solution : Audit.A3348.claim_53 ↔ Audit.A3348s53.claim_1 := by
  constructor
  · intro h n a hpos hlog
    have h1 := h n a hpos
    have hlog' : ∀ j, j + 2 ≤ n →
        (Real.log (a j) + Real.log (a (j + 2))) / 2 ≤ Real.log (a (j + 1)) := by
      intro j hj
      have hs := hlog (j + 1) (Nat.succ_pos j) (by omega)
      simpa using hs
    have hlc : Audit.A3348.logConcS n a := h1.1.mp hlog'
    have hpeak : Audit.A3348.peakS n a := h1.2 hlc
    refine ⟨?_, hpeak⟩
    intro i hi hin
    have h2 := hlc (i - 1) (by omega)
    have e1 : i - 1 + 1 = i := by omega
    have e2 : i - 1 + 2 = i + 1 := by omega
    rw [e1, e2] at h2
    rw [pow_two]
    exact h2
  · intro h
    intro n f hpos
    have key : ∀ j, j + 2 ≤ n →
        ((Real.log (f j) + Real.log (f (j + 2))) / 2 ≤ Real.log (f (j + 1)) ↔
          f j * f (j + 2) ≤ f (j + 1) * f (j + 1)) := by
      intro j hj
      have h0 : 0 < f j := hpos j (by omega)
      have h1 : 0 < f (j + 1) := hpos (j + 1) (by omega)
      have h2 : 0 < f (j + 2) := hpos (j + 2) hj
      have hm1 : Real.log (f j * f (j + 2)) = Real.log (f j) + Real.log (f (j + 2)) :=
        Real.log_mul (ne_of_gt h0) (ne_of_gt h2)
      have hm2 : Real.log (f (j + 1) * f (j + 1)) = Real.log (f (j + 1)) + Real.log (f (j + 1)) :=
        Real.log_mul (ne_of_gt h1) (ne_of_gt h1)
      have hmono : Real.log (f j * f (j + 2)) ≤ Real.log (f (j + 1) * f (j + 1)) ↔
          f j * f (j + 2) ≤ f (j + 1) * f (j + 1) :=
        Real.log_le_log_iff (mul_pos h0 h2) (mul_pos h1 h1)
      rw [hm1, hm2] at hmono
      constructor
      · intro hh
        apply hmono.mp
        linarith
      · intro hh
        have hs := hmono.mpr hh
        linarith
    have hlogcond : (∀ j, j + 2 ≤ n →
        (Real.log (f j) + Real.log (f (j + 2))) / 2 ≤ Real.log (f (j + 1))) ↔
        Audit.A3348.logConcS n f := by
      constructor
      · intro hh j hj
        exact (key j hj).mp (hh j hj)
      · intro hh j hj
        exact (key j hj).mpr (hh j hj)
    refine ⟨hlogcond, ?_⟩
    intro hlc
    have hlog' : ∀ i, 0 < i → i < n →
        (Real.log (f (i - 1)) + Real.log (f (i + 1))) / 2 ≤ Real.log (f i) := by
      intro i hi hin
      have hh := hlc (i - 1) (by omega)
      have hkey := (key (i - 1) (by omega)).mpr hh
      have e1 : i - 1 + 1 = i := by omega
      have e2 : i - 1 + 2 = i + 1 := by omega
      rw [e1, e2] at hkey
      exact hkey
    have h2 := h n f hpos hlog'
    exact h2.2

end Sub.S3348s53
