import Mathlib
import Audit.A3526
import Audit.A3526s31

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3526s31

theorem solution : Audit.A3526.claim_31 ↔ Audit.A3526s31.claim_1 := by
  have hphi : ∀ (k i : ℕ), Audit.A3526.phiApp k i (1666 / 1000 : ℝ) = Audit.A3526s31.phi k i Audit.A3526s31.c_val := by
    intro k i
    simp only [Audit.A3526.phiApp, Audit.A3526s31.phi, Audit.A3526s31.c_val]
    ring
  have hrho : ∀ (k i : ℕ), 1 ≤ i → (if i ≤ 2 then (0 : ℝ) else if i = 3 then 6 / 10 else 1) = Audit.A3526s31.rho k i := by
    intro k i hi
    have hiff : i ≤ 2 ↔ i = 1 ∨ i = 2 := by omega
    simp only [Audit.A3526s31.rho]
    by_cases h2 : i ≤ 2
    · rw [if_pos h2, if_pos (hiff.mp h2)]
    · rw [if_neg h2, if_neg (fun hh => h2 (hiff.mpr hh))]
  have hsum1 : ∀ k : ℕ, (∑ i ∈ Finset.Icc 1 (k - 1), (if i ≤ 2 then (0 : ℝ) else if i = 3 then 6 / 10 else 1) * Audit.A3526.phiApp k i (1666 / 1000 : ℝ)) = Audit.A3526s31.sum_phi k := by
    intro k
    simp only [Audit.A3526s31.sum_phi]
    apply Finset.sum_congr rfl
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    rw [hrho k i hi1, hphi k i]
  have hsum2 : ∀ k : ℕ, (∑ i ∈ Finset.Icc 1 (k - 1), ((i : ℝ) + 1) / (i : ℝ) * (if i ≤ 2 then (0 : ℝ) else if i = 3 then 6 / 10 else 1) * Audit.A3526.phiApp k i (1666 / 1000 : ℝ)) = Audit.A3526s31.sum_phi_weighted k := by
    intro k
    simp only [Audit.A3526s31.sum_phi_weighted]
    apply Finset.sum_congr rfl
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    rw [hrho k i hi1, hphi k i]
  have hq1 : ∀ k : ℕ, Audit.A3526.q1Ratio (1666 / 1000 : ℝ) k = Audit.A3526s31.consistency_lhs k := by
    intro k
    simp only [Audit.A3526.q1Ratio, Audit.A3526s31.consistency_lhs, Audit.A3526s31.c_val, neg_div]
  have hq2 : ∀ k : ℕ, Audit.A3526.q2Ratio (1666 / 1000 : ℝ) k (fun j => if j ≤ 2 then (0 : ℝ) else if j = 3 then 6 / 10 else 1) = Audit.A3526s31.consistency_rhs k := by
    intro k
    simp only [Audit.A3526.q2Ratio, Audit.A3526s31.consistency_rhs, hsum1 k, hsum2 k]
  have hrob : ∀ k : ℕ, ((1666 / 1000 : ℝ) - 1) * (k : ℝ) / ((1666 / 1000 : ℝ) ^ 2 * ((k : ℝ) - 1)) - (1 : ℝ) / 10 ^ 6 = Audit.A3526s31.robustness_rhs k := by
    intro k
    have h : (1 : ℝ) / 10 ^ 6 = Audit.A3526s31.delta_val := by
      simp only [Audit.A3526s31.delta_val]
      norm_num
    simp only [Audit.A3526s31.robustness_rhs, Audit.A3526s31.c_val, h]
  constructor
  · intro h k hk4 hk10
    obtain ⟨h1, h2⟩ := h k hk4 hk10
    rw [Audit.A3526.isConsistent, hq1 k, hq2 k] at h1
    rw [Audit.A3526.isRobust, hsum1 k, hrob k] at h2
    simp only [Audit.A3526s31.consistency_rhs, Audit.A3526s31.sum_phi] at *
    constructor
    · linarith
    · linarith
  · intro h k hk4 hk10
    obtain ⟨h1, h2⟩ := h k hk4 hk10
    rw [Audit.A3526.isConsistent, hq1 k, hq2 k]
    rw [Audit.A3526.isRobust, hsum1 k, hrob k]
    simp only [Audit.A3526s31.consistency_rhs, Audit.A3526s31.sum_phi] at *
    constructor
    · linarith
    · linarith

end Sub.S3526s31
