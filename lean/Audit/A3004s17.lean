import Mathlib

set_option autoImplicit false

namespace Audit.A3004s17

def claim_1 : Prop :=
  ∀ (A : Type) [Ring A] (K L : ℕ) (U : ℕ → A),
    1 - ((List.range' K (L + 1 - K)).map U).prod =
      ∑ p ∈ Finset.Icc K L,
        (1 - U p) * ((List.range' (p + 1) (L - p)).map U).prod

end Audit.A3004s17
