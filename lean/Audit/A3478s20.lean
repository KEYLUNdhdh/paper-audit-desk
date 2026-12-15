import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s20

noncomputable def logSum (x ω : ℝ) : ℝ :=
  ∑ n ∈ Finset.filter (fun n : ℕ => x / ω < (n : ℝ) ∧ (n : ℝ) ≤ x) (Finset.Icc 1 ⌊x⌋₊), (1 / (n : ℝ))

def claim_1 : Prop :=
  ∃ c : ℝ → ℝ, Filter.Tendsto c Filter.atTop (nhds 0) ∧
    ∀ᶠ A : ℝ in Filter.atTop, ∀ x ω : ℝ,
      A ≤ ω ∧ ω ≤ x ∧ ω ≤ x / Real.log x →
      |logSum x ω - Real.log ω| ≤ |c A| * Real.log ω

end Audit.A3478s20
