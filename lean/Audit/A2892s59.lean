import Mathlib

set_option autoImplicit false

namespace Audit.A2892s59

def claim_1 : Prop :=
  ∀ (H3A H6A H12A f3A f6A f12A E2sq : ℤ → ℤ),
    (∀ n : ℤ, H3A n ≡ H6A n [ZMOD 2]) ∧
    (∀ n : ℤ, H3A n + H6A n ≡ 2 * H12A n [ZMOD 8]) ∧
    (∀ k : ℤ, f3A k ≡ f6A k [ZMOD 2]) ∧
    (∀ k : ℤ, f3A k + 9 * f6A k - 2 * f12A k ≡ -2 * E2sq k [ZMOD 8]) ∧
    Submodule.span ℤ ({![2, -2, 0], ![1, 1, 1]} : Set (Fin 3 → ℤ)) =
      Submodule.span ℤ ({![2, -2, 0], ![1, 1, 1]} : Set (Fin 3 → ℤ))

end Audit.A2892s59
