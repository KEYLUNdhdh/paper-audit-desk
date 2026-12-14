import Mathlib
import Audit.A3306
import Audit.A3306s40

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3306s40

theorem solution : Audit.A3306.claim_40 ↔ Audit.A3306s40.claim_1 := by
  have homega : Audit.A3306.omegaL = Audit.A3306s40.omegaC := by rfl
  have hD : Audit.A3306.D3L = Audit.A3306s40.sqrtNegThree := by rfl
  have keyS : ∀ n : ℕ, -8 * (Audit.A3306.stepsL 3 2 (3 * n + 2) : ℂ) =
      (∑ k ∈ Finset.range (n + 1), (Nat.choose (3 * n + 2) (3 * k + 2) : ℂ) *
        ((-1 : ℂ) ^ ((k : ℤ) - 1)) * 8) := by
    intro n
    have hd : (3 * n + 2) / 3 = n := by omega
    unfold Audit.A3306.stepsL
    rw [hd]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hzneg : ((-1 : ℂ) ^ (-1 : ℤ)) = -1 := by norm_num [zpow_neg_one]
    have hz : ((-1 : ℂ) ^ ((k : ℤ) - 1)) = - ((-1 : ℂ) ^ k) := by
      have hne : (-1 : ℂ) ≠ 0 := by norm_num
      rw [show ((k : ℤ) - 1) = (k : ℤ) + (-1 : ℤ) by ring, zpow_add₀ hne,
        zpow_natCast, hzneg]
      ring
    rw [hz]
    push_cast
    ring
  have keyM : ∀ n : ℕ, -8 * Audit.A3306.complexMeanL (3 * n + 2) 2 (-1) =
      (-8 / 3 : ℂ) * (∑ j ∈ Finset.range 3, Audit.A3306s40.omegaC ^ j *
        (1 - Audit.A3306s40.omegaC ^ j) ^ (3 * n + 2)) := by
    intro n
    have hsum : (∑ j ∈ Finset.range 3, (Audit.A3306.omegaL ^ j) ^ (3 - 2) *
        (1 + Audit.A3306.omegaL ^ j * (-1)) ^ (3 * n + 2)) =
        (∑ j ∈ Finset.range 3, Audit.A3306s40.omegaC ^ j *
        (1 - Audit.A3306s40.omegaC ^ j) ^ (3 * n + 2)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [homega]
      have hb : (1 + Audit.A3306s40.omegaC ^ j * (-1)) =
          1 - Audit.A3306s40.omegaC ^ j := by ring
      simp only [show ((3 : ℕ) - 2) = 1 from rfl, pow_one, hb]
    unfold Audit.A3306.complexMeanL
    rw [hsum]
    ring
  constructor
  · intro h
    intro n
    obtain ⟨h1, h2, h3⟩ := h n
    have e1 := h1
    rw [keyS n, keyM n] at e1
    have e2 := h2
    rw [keyS n, homega, hD] at e2
    have e3 := h3
    rw [keyS n, homega, hD] at e3
    exact ⟨e1, e1.symm.trans e2, e2.symm.trans e3⟩
  · intro h
    intro n
    obtain ⟨h1, h2, h3⟩ := h n
    have e1 := h1
    rw [← keyS n, ← keyM n] at e1
    have e2 := h1.trans h2
    rw [← keyS n, ← homega, ← hD] at e2
    have e3 := (h1.trans h2).trans h3
    rw [← keyS n, ← homega, ← hD] at e3
    exact ⟨e1, e2, e3⟩

end Sub.S3306s40
