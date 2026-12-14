import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3790s10

def claim_1 : Prop :=
  ∀ (G V : Type) (w : G → ℝ) (R : V → V → ℝ) (n : ℝ) (w_max : ℝ)
    (connected : Prop) (positive_weights : Prop) (n_positive : 0 < n)
    (w_max_positive : 0 < w_max),
    connected → positive_weights →
    ∀ u v : V, R u v ≥ 2 / (n * w_max)

end Audit.A3790s10
