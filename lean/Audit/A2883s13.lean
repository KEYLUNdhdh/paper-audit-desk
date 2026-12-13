import Mathlib

set_option autoImplicit false

namespace Audit.A2883s13

def foolingPairs (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  ∃ i j : Fin n → Fin n,
    (∀ k : Fin n, M (i k) (j k) ≠ 0) ∧
    ∀ k l : Fin n, k ≠ l → M (i k) (j l) * M (i l) (j k) = 0

def claim_1 : Prop :=
  ∀ n : ℕ, ∀ M : Matrix (Fin n) (Fin n) ℚ,
    foolingPairs n M →
    ∃ A : Matrix (Fin n) (Fin n) ℚ,
      (∃ i j : Fin n → Fin n, ∀ a b : Fin n, A a b = M (i a) (j b)) ∧
      (∀ k : Fin n, A k k ≠ 0) ∧
      ∀ k l : Fin n, k ≠ l → A k l * A l k = 0

end Audit.A2883s13
