import Mathlib
import Audit.A3671
import Audit.A3671s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3671s3

theorem solution : Audit.A3671.claim_3 ↔ Audit.A3671s3.claim_1 := by
  have hterm : ∀ (n : ℕ) (b : Fin n → Fin n → Bool),
      (Matrix.det (Audit.A3671.signMatrix b)) ^ 2 =
        (((Matrix.det (fun i j : Fin n => if b i j then (1 : ℤ) else (-1 : ℤ))) : ℤ) : ℝ) ^ 2 := by
    intro n b
    have h1 : Audit.A3671.signMatrix b =
        (fun i j : Fin n => (((if b i j then (1 : ℤ) else (-1 : ℤ)) : ℤ) : ℝ)) := by
      funext i j
      cases hb : b i j <;> simp [Audit.A3671.signMatrix, Audit.A3671.signEntry, hb]
    have h2 : Matrix.det (fun i j : Fin n => (((if b i j then (1 : ℤ) else (-1 : ℤ)) : ℤ) : ℝ)) =
        (((Matrix.det (fun i j : Fin n => if b i j then (1 : ℤ) else (-1 : ℤ))) : ℤ) : ℝ) :=
      (RingHom.map_det (Int.castRingHom ℝ) _).symm
    rw [h1, h2]
  constructor
  · intro h n
    have hn := h n
    rw [Finset.sum_congr rfl (fun b _ => hterm n b)] at hn
    have hpos : (0 : ℝ) < 2 ^ (n * n) := by positivity
    have hnn : n ^ 2 = n * n := by ring
    rw [hnn] at hn
    rw [div_eq_iff (ne_of_gt hpos)]
    exact hn
  · intro h n
    have hn := h n
    have hpos : (0 : ℝ) < 2 ^ (n * n) := by positivity
    rw [div_eq_iff (ne_of_gt hpos)] at hn
    have hnn : n ^ 2 = n * n := by ring
    rw [hnn, Finset.sum_congr rfl (fun b _ => hterm n b)]
    exact hn

end Sub.S3671s3
