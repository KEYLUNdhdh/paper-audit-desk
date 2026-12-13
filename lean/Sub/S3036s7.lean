import Mathlib
import Audit.A3036
import Audit.A3036s7

set_option autoImplicit false

namespace Sub.S3036s7

theorem solution : Audit.A3036.claim_7 ↔ Audit.A3036s7.claim_1 := by
  constructor
  · intro hA
    intro α G hconn f N0 E0 n hn hrec
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    subst hk
    have key : ∀ k : ℕ, (∀ m : ℕ, 0 < m → m ≤ k + 1 → f m = 6 * f (m - 1) - 2 * (3 : ℝ) ^ (m - 1) * N0 * E0 + (5 * (3 : ℝ) ^ (2 * m - 2) + (3 : ℝ) ^ (m - 1)) * E0 ^ 2) → f (k + 1) = (6 : ℝ) ^ (k + 1) * f 0 + (2 * (3 : ℝ) ^ (k + 1 - 1) - 4 * (6 : ℝ) ^ (k + 1 - 1)) * N0 * E0 + (5 * (3 : ℝ) ^ (2 * (k + 1) - 1) - 8 * (6 : ℝ) ^ (k + 1 - 1) - (3 : ℝ) ^ (k + 1 - 1)) * E0 ^ 2 := by
      intro k
      induction k with
      | zero =>
        intro hrec0
        have h1 := hrec0 1 (by omega) (by omega)
        norm_num at h1 ⊢
        linarith
      | succ k ih =>
        intro hrecs
        have ih' := ih (fun m hm hle => hrecs m hm (by omega))
        have hstep := hrecs (k + 1 + 1) (by omega) (by omega)
        have a1 : k + 1 + 1 - 1 = k + 1 := by omega
        have a2 : 2 * (k + 1 + 1) - 2 = 2 * k + 2 := by omega
        rw [a1, a2] at hstep
        have b1 : k + 1 - 1 = k := by omega
        have b2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        rw [b1, b2] at ih'
        have c1 : k + 1 + 1 - 1 = k + 1 := by omega
        have c2 : 2 * (k + 1 + 1) - 1 = 2 * k + 3 := by omega
        rw [c1, c2, hstep, ih']
        simp only [pow_succ]
        ring
    exact key k hrec
  · intro hB
    intro Kf N0 E0 hrec k
    have hconn : (SimpleGraph.completeGraph (Fin 2)).Connected := by simp
    have hrecB : ∀ m : ℕ, 0 < m → m ≤ k + 1 → Kf m = 6 * Kf (m - 1) - 2 * (3 : ℝ) ^ (m - 1) * N0 * E0 + (5 * (3 : ℝ) ^ (2 * m - 2) + (3 : ℝ) ^ (m - 1)) * E0 ^ 2 := by
      intro m hm0 hmle
      have hkm := hrec (m - 1)
      have e : m - 1 + 1 = m := by omega
      rw [e] at hkm
      have e2 : 2 * (m - 1) = 2 * m - 2 := by omega
      rw [e2] at hkm
      exact hkm
    have hres := hB (SimpleGraph.completeGraph (Fin 2)) hconn Kf N0 E0 (k + 1) (by omega) hrecB
    have e1 : k + 1 - 1 = k := by omega
    have e2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [e1, e2] at hres
    exact hres

end Sub.S3036s7
