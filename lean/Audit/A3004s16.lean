import Mathlib

set_option autoImplicit false

namespace Audit.A3004s16

def claim_1 : Prop :=
  ∀ (A : Type) [Ring A] (l : ℕ) (U : ℕ → A),
    1 - ((List.range l).map (fun j => U (j + 1))).prod =
      ∑ j ∈ Finset.Icc 1 l,
        ((List.range (j - 1)).map (fun h => U (h + 1))).prod * (1 - U j)

end Audit.A3004s16
