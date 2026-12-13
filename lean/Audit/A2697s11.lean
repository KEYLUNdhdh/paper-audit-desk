import Mathlib

set_option autoImplicit false

namespace Audit.A2697s11

def claim_1 : Prop :=
  ∀ (p m : ℕ), Nat.Prime p →
    ∀ N : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod p),
      (∀ i j : Fin (m + 1), j ≤ i → N i j = 0) →
      N ^ (m + 1) = 0

end Audit.A2697s11
