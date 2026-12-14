import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1984s1

noncomputable def gamma25_SO_red (n : ℕ) : ℝ :=
  (1 : ℝ) * Real.sqrt ((1 - 1 : ℝ)^2 + (4 - 1 : ℝ)^2)
  + (3 : ℝ) * Real.sqrt ((2 - 1 : ℝ)^2 + (3 - 1 : ℝ)^2)
  + (7 : ℝ) * Real.sqrt ((2 - 1 : ℝ)^2 + (4 - 1 : ℝ)^2)
  + ((n : ℝ) - 9) * Real.sqrt ((2 - 1 : ℝ)^2 + (2 - 1 : ℝ)^2)

/-- Table 7, γ₂₅: SO_red(G) = √2 n + 16.116 (as printed in arXiv:2103.05995v2). -/
def claim_1 : Prop :=
  ∀ n : ℕ, n ≥ 9 → gamma25_SO_red n = Real.sqrt 2 * (n : ℝ) + 16.116

end Audit.A1984s1
