import Mathlib

set_option autoImplicit false

namespace Audit.A3319s7

def f (k ℓ : Nat) : Nat :=
  (Nat.choose (k + ℓ - 4) (k - 2)) + 1

noncomputable def claim_1 : Prop :=
  ∀ (n i K : Nat),
    K = Nat.ceil (((n : ℝ) ^ (2 / 3 : ℝ))) →
    2 ≤ i * K →
    i * K ≤ n →
    f (i * K) (n - i * K + K) =
      (Nat.choose (n + K - 4) (i * K - 2)) + 1

end Audit.A3319s7
