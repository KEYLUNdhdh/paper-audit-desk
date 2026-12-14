import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s40

def claim_1 : Prop :=
  ∀ n k s : ℕ, 0 < n → 0 < k → 0 < s → n ≥ k * (s + 1) →
    n.choose k - (n - s).choose k =
      (n - 1).choose k - (n - s - 1).choose k +
        (n - 1).choose (k - 1) - (n - s - 1).choose (k - 1)

end Audit.A3526s40
