import Mathlib

set_option autoImplicit false

namespace Audit.A2823s2

noncomputable def tprod {F : Type} [Field F] {k m : ℕ} (M N : Matrix (Fin k) (Fin m) F) : F :=
  Matrix.trace (M * N.transpose)
def claim_1 : Prop :=
  ∀ (q k m : ℕ) (F : Type) [Field F] [Finite F],
    (∃ p n : ℕ, Nat.Prime p ∧ 0 < n ∧ p ^ n = q) → Nat.card F = q → 0 < k → 0 < m →
    ∀ M N : Matrix (Fin k) (Fin m) F,
      tprod M N = ∑ i : Fin m, ∑ a : Fin k, M a i * N a i

end Audit.A2823s2
