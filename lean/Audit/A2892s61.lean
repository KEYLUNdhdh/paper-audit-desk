import Mathlib

set_option autoImplicit false

namespace Audit.A2892s61

def claim_1 : Prop :=
  ∀ (H1A H2A H2B H4A H4B H4C H8A f1A f2A f2B f4A f4B f4C f8A E2sq : ℤ → ℤ),
    (∀ n : ℤ, H4C n ≡ H8A n [ZMOD 2]) ∧
    (∀ n : ℤ, H4B n ≡ 2 * H8A n - H4C n [ZMOD 4]) ∧
    (∀ n : ℤ, H4A n ≡ H4B n + 2 * H4C n - 2 * H8A n [ZMOD 8]) ∧
    (∀ n : ℤ, H2B n ≡ 3 * H4A n + 4 * H4B n + 2 * H4C n + 8 * H8A n [ZMOD 16]) ∧
    (∀ n : ℤ, H2A n ≡ -H2B n + 4 * H4A n + 6 * H4B n - 8 * H8A n [ZMOD 64]) ∧
    (∀ n : ℤ, H1A n ≡ 7 * H2A n - 6 * H2B n + 8 * H4A n + 24 * H4B n + 32 * H4C n - 64 * H8A n [ZMOD 1024]) ∧
    (∀ k : ℤ, 2 * f4C k ≡ 2 * f8A k + E2sq k [ZMOD 4]) ∧
    (∀ k : ℤ, f4B k ≡ 2 * f8A k - f4C k [ZMOD 4]) ∧
    (∀ k : ℤ, f4A k ≡ f4B k + 2 * f4C k - 2 * f8A k [ZMOD 8]) ∧
    (∀ k : ℤ, f2B k ≡ 3 * f4A k + 4 * f4B k + 2 * f4C k + 8 * f8A k + 8 * E2sq k [ZMOD 16]) ∧
    (∀ k : ℤ, f2A k ≡ -f2B k + 4 * f4A k + 6 * f4B k - 8 * f8A k [ZMOD 64]) ∧
    (∀ k : ℤ, 7 * f2A k - 6 * f2B k + 8 * f4A k + 24 * f4B k + 32 * f4C k - 64 * f8A k ≡ 0 [ZMOD 1024]) ∧
    Submodule.span ℤ ({![1, 1, 1, 1, 1, 1, 1], ![-22, -6, 2, 2, -2, 2, 0], ![44, 12, 28, 4, 4, 0, 0], ![-24, 8, 24, 8, 0, 0, 0], ![-208, -16, 16, 0, 0, 0, 0], ![448, 64, 0, 0, 0, 0, 0]} : Set (Fin 7 → ℤ)) =
      Submodule.span ℤ ({![1, 1, 1, 1, 1, 1, 1], ![-22, -6, 2, 2, -2, 2, 0], ![44, 12, 28, 4, 4, 0, 0], ![-24, 8, 24, 8, 0, 0, 0], ![-208, -16, 16, 0, 0, 0, 0], ![448, 64, 0, 0, 0, 0, 0]} : Set (Fin 7 → ℤ))

end Audit.A2892s61
