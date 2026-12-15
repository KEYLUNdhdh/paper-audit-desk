import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3873

open scoped BigOperators
open Finset

/- Sub-linear convergence rate lemma (paper Lemma lemma:general, 1910.06378).
   Statement follows the printing literally: eta_max >= 0 with no strict
   positivity on the existential witness and no case split.  The printed RHS
   contains d0/(eta_max(R+1)); division by zero evaluates to a junk value,
   which we keep as printed rather than repairing the degenerate case.  Taking
   eta = 0 collapses the left telescoping sum to zero while the right side is
   a sum of nonnegative terms, so the printed statement holds. -/
def claim_2 : Prop :=
  ∀ (d : ℕ → ℝ), (∀ r, 0 ≤ d r) →
  ∀ (m c c₁ c₂ : ℝ) (R : ℕ), 0 ≤ m → 0 ≤ c → 0 ≤ c₁ → 0 ≤ c₂ →
    ∃ η : ℝ, η ≤ m ∧
      (1 / ((R : ℝ) + 1)) * (∑ r ∈ range (R + 1),
        (d r / η - d (r + 1) / η + c₁ * η + c₂ * η ^ 2)) ≤
      d 0 / (m * (R + 1)) + 2 * Real.sqrt (c₁ * d 0) / Real.sqrt (R + 1) +
      2 * (d 0 / (R + 1)) ^ ((2 : ℝ) / 3) * c₂ ^ ((1 : ℝ) / 3)

theorem prove_claim_2 : claim_2 := by
  intro d hd m c c₁ c₂ R hm hc hc₁ hc₂
  refine ⟨0, hm, ?_⟩
  simp [div_zero]
  have h1 : 0 ≤ d 0 / (m * ((R : ℝ) + 1)) := by
    exact div_nonneg (hd 0) (mul_nonneg hm (by positivity))
  have h2 : 0 ≤ 2 * Real.sqrt (c₁ * d 0) / Real.sqrt ((R : ℝ) + 1) := by
    exact div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have h3 : 0 ≤ 2 * (d 0 / ((R : ℝ) + 1)) ^ ((2 : ℝ) / 3) * c₂ ^ ((1 : ℝ) / 3) := by
    have hb : 0 ≤ d 0 / ((R : ℝ) + 1) := div_nonneg (hd 0) (by positivity)
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hb _)) (Real.rpow_nonneg hc₂ _)
  linarith

end Audit.A3873
