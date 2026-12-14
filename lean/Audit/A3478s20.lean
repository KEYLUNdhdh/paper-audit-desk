import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s20

noncomputable def intervalFinset (x ω : ℝ) : Finset ℕ :=
  Finset.filter (fun n => x / ω < (n : ℝ) ∧ (n : ℝ) ≤ x) (Finset.range (⌊x⌋₊ + 1))
noncomputable def invSum (x ω : ℝ) : ℝ :=
  ∑ n ∈ intervalFinset x ω, (1 : ℝ) / (n : ℝ)
def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ A0 : ℝ, 1 ≤ A0 ∧ ∀ A : ℝ, A0 ≤ A →
      ∀ x ω : ℝ, A ≤ ω → ω ≤ x → ω ≤ x / Real.log x →
        |invSum x ω - Real.log ω| ≤ ε * Real.log ω

end Audit.A3478s20
