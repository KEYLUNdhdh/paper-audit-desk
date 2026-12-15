import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3761s51

def claim_1 : Prop :=
  ∀ (Δ : ℕ) (d : ℕ → ℕ) (V1 : Finset ℕ) (E2neighbors : ℕ → Finset ℕ),
    (∀ v ∈ V1, (E2neighbors v).card = d v - 1) →
    ∀ v ∈ V1,
      (1 : ℝ) / ((Δ : ℝ) * (d v : ℝ)) =
        ∑ u ∈ E2neighbors v,
          (1 : ℝ) / ((Δ : ℝ) * (d v : ℝ) * ((d v : ℝ) - 1))

end Audit.A3761s51
