import Mathlib

set_option autoImplicit false

namespace Audit.A2823s21

noncomputable def minrk {F : Type} [Field F] {k m : ℕ} (C : Submodule F (Matrix (Fin k) (Fin m) F)) : ℕ :=
  sInf {r | ∃ M ∈ C, Matrix.rank M = r ∧ 0 < r}
noncomputable def maxrk {F : Type} [Field F] {k m : ℕ} (C : Submodule F (Matrix (Fin k) (Fin m) F)) : ℕ :=
  sSup {r | ∃ M ∈ C, Matrix.rank M = r}
noncomputable def IsMRD {F : Type} [Field F] {k m : ℕ} (C : Submodule F (Matrix (Fin k) (Fin m) F)) : Prop :=
  C = ⊥ ∨ Module.finrank F C = max k m * (min k m - minrk C + 1)
noncomputable def IsOptimalAnticode {F : Type} [Field F] {k m : ℕ} (C : Submodule F (Matrix (Fin k) (Fin m) F)) : Prop :=
  Module.finrank F C = max k m * maxrk C
def claim_1 : Prop :=
  ∀ (q k m : ℕ) (F : Type) [Field F] [Finite F],
    (∃ p n : ℕ, Nat.Prime p ∧ 0 < n ∧ p ^ n = q) → Nat.card F = q → 0 < k → 0 < m →
    ∀ D : ℕ, 0 ≤ D → D ≤ min k m - 1 →
    ∀ C : Submodule F (Matrix (Fin k) (Fin m) F), Module.finrank F C = max k m * D →
      (IsOptimalAnticode C ↔
        ∀ Dc : Submodule F (Matrix (Fin k) (Fin m) F), Dc ≠ ⊥ → IsMRD Dc → minrk Dc = D + 1 →
          C ⊓ Dc = ⊥)

end Audit.A2823s21
