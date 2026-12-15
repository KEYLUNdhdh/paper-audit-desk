import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3825s18

def claim_1 : Prop :=
  ∀ (n : ℕ) (Hval HNR δ3 ε s : ℝ) (dimT : ℕ → ℕ) (cond : Prop),
    s ≥ 1 - ε →
    Hval ≤ Filter.limUnder Filter.atTop (fun m : ℕ => (dimT (m * n) : ℝ) / (m : ℝ)) ∧
    Filter.limUnder Filter.atTop (fun m : ℕ => (dimT (m * n) : ℝ) / (m : ℝ)) ≤
      (n : ℝ) * (HNR + δ3)

end Audit.A3825s18
