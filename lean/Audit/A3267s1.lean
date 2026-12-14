import Mathlib

set_option autoImplicit false

namespace Audit.A3267s1

def claim_1 : Prop :=
  ∀ (N p : Nat), p.Prime →
    ∀ g : GL (Fin N) ℝ,
      g ^ p = 1 →
      ∀ k : Nat, 0 < k → k < p → g ^ k ≠ 1 →
        p ≤ N + 1

end Audit.A3267s1
