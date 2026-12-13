import Mathlib

set_option autoImplicit false

namespace Audit.A2697s12

def claim_1 : Prop :=
  ∀ (p m : ℕ), Nat.Prime p → m < p →
    ∀ N : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod p),
      (∀ i j : Fin (m + 1), j ≤ i → N i j = 0) →
      (1 + N) ^ p = 1 + N ^ p ∧ (1 + N) ^ p = 1 ∧ orderOf (1 + N) = p

end Audit.A2697s12
