import Mathlib

set_option autoImplicit false

namespace Audit.A2515s7

def claim_1 : Prop :=
  ∀ (u x : ℂ), u ≠ 1 → ∀ (N n : ℕ) (H : ℕ → ℕ → ℂ → ℂ → ℂ),
    H n N x u =
      ∑ l ∈ Finset.range (n + 1),
        (Nat.choose n l : ℂ) * x ^ (n - l) * H l N 0 u

end Audit.A2515s7
