import Mathlib

set_option autoImplicit false

namespace Audit.A2450s6

def claim_1 : Prop :=
  ∀ (xs : List ℝ),
    xs ≠ [] →
    (∀ x ∈ xs, 2 ≤ x) →
    xs.foldl (fun s x => s + x) 0 ≤
      xs.foldl (fun p x => p * x) 1

end Audit.A2450s6
