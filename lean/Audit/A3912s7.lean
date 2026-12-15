import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3912s7

def claim_1 : Prop :=
  ∀ (q p : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F],
    Fintype.card F = q →
    q % 3 = 2 →
    Odd q →
    Nat.Prime p →
    CharP F p →
    (∃ r : ℕ, 0 < r ∧ q = p ^ r) →
    ∀ a : Fin (q - 1) → F,
      Function.Injective a →
      (∀ x : F, x ≠ 0 → ∃ i : Fin (q - 1), a i = x) →
      ∏ j : Fin (q - 1), a j = -1

end Audit.A3912s7
