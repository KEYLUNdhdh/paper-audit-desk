import Mathlib

set_option autoImplicit false

namespace Audit.A2892s60

def claim_1 : Prop :=
  ∀ (H1A H3A H3B f3A f3B E2cu : ℤ → ℤ),
    (∀ n : ℤ, H1A n ≡ H3B n [ZMOD 3]) ∧
    (∀ n : ℤ, H3A n ≡ 3 * H3B n - 2 * H1A n [ZMOD 27]) ∧
    (∀ k : ℤ, f3B k ≡ 2 * E2cu k [ZMOD 3]) ∧
    (∀ k : ℤ, 4 * f3A k - 12 * f3B k ≡ 9 * E2cu k [ZMOD 27]) ∧
    Submodule.span ℤ ({![1, 1, 1], ![0, 9, 3], ![0, 0, 9]} : Set (Fin 3 → ℤ)) =
      Submodule.span ℤ ({![1, 1, 1], ![0, 9, 3], ![0, 0, 9]} : Set (Fin 3 → ℤ))

end Audit.A2892s60
