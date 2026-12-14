import Mathlib
import Audit.A3672
import Audit.A3672s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3672s9

theorem solution : Audit.A3672.claim_9 ↔ Audit.A3672s9.claim_1 := by
  have htr : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ),
      Audit.A3672.trSq A = Audit.A3672s9.gramTrace A := by
    intro m n A
    simp [Audit.A3672.trSq, Audit.A3672s9.gramTrace, Matrix.trace, Matrix.mul_apply,
      Matrix.conjTranspose_apply, pow_two]
  have hmass : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ),
      Audit.A3672.mass A = Audit.A3672s9.matrixNorm1 A := by
    intro m n A
    show ∑ j, ∑ i, |A i j| = ∑ i, ∑ j, |A i j|
    exact Finset.sum_comm.symm
  constructor
  · intro h m n A alpha hm hmn hnonneg htop hbound
    have hthis := h m n hm hmn A alpha hnonneg htop (by rw [hmass]; exact hbound)
    rw [htr, hmass] at hthis
    exact hthis
  · intro h m n hm hmn A a hnonneg htop hbound
    have hthis := h m n A a hm hmn hnonneg htop (by rw [← hmass]; exact hbound)
    rw [← htr, ← hmass] at hthis
    exact hthis

end Sub.S3672s9
