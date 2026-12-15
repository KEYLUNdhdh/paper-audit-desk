import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3912s1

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
      Matrix.det (Matrix.of fun i j : Fin (q - 1) =>
        (a i ^ 2 - a i * a j + a j ^ 2)⁻¹)
        = (-1 : F) ^ ((q + 1) / 2) * (2 : F) ^ ((q - 2) / 3)

end Audit.A3912s1
