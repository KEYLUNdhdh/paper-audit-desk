import Mathlib

set_option autoImplicit false

namespace Audit.A2897s22

def claim_1 : Prop :=
  ∀ (n : ℕ), 5 ≤ n →
    ∀ (d δ : ℚ) (I I' : Finset (Fin (n - 1))),
      d + δ ≤ (I.card + I'.card : ℕ) →
      (n - 1 : ℚ) < d + δ →
      ∃ j ∈ I ∩ I', True

end Audit.A2897s22
