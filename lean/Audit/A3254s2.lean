import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3254s2

def claim_1 : Prop :=
  ∀ (X Z : Type) (Y : Set Z) (f : X → Z) (hX : Finite X) (hY : Y.Finite),
    (Set.ncard {p : X × Z | p.2 ∈ Y ∧ f p.1 = p.2} : ℝ) ≤
      (Y.ncard : ℝ) ^ (1 / 2 : ℝ) *
        (Set.ncard {p : X × X | f p.1 = f p.2} : ℝ) ^ (1 / 2 : ℝ)

end Audit.A3254s2
