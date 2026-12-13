import Mathlib

set_option autoImplicit false

namespace Audit.A2823s18

noncomputable def maxrk {F : Type} [Field F] {k m : ℕ} (C : Submodule F (Matrix (Fin k) (Fin m) F)) : ℕ :=
  sSup {r | ∃ M ∈ C, Matrix.rank M = r}
def claim_1 : Prop :=
  ∀ (q k m : ℕ) (F : Type) [Field F] [Finite F],
    (∃ p n : ℕ, Nat.Prime p ∧ 0 < n ∧ p ^ n = q) → Nat.card F = q → 0 < k → 0 < m →
    (∀ C : Submodule F (Matrix (Fin k) (Fin m) F),
      Module.finrank F C ≤ max k m * maxrk C) ∧
    ∀ D : ℕ, 0 ≤ D → D ≤ min k m →
      ∃ C : Submodule F (Matrix (Fin k) (Fin m) F),
        maxrk C = D ∧ Module.finrank F C = max k m * D

end Audit.A2823s18
