import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2823s21

variable {F : Type} [Field F]

noncomputable def IsMinrk {k m : ℕ} (C : Submodule F (Matrix (Fin k) (Fin m) F)) (d : ℕ) : Prop :=
  (∃ M : Matrix (Fin k) (Fin m) F, M ∈ C ∧ Matrix.rank M = d) ∧ 0 < d ∧
    ∀ M : Matrix (Fin k) (Fin m) F, M ∈ C → 0 < Matrix.rank M → d ≤ Matrix.rank M

noncomputable def IsMaxrk {k m : ℕ} (C : Submodule F (Matrix (Fin k) (Fin m) F)) (e : ℕ) : Prop :=
  (∃ M : Matrix (Fin k) (Fin m) F, M ∈ C ∧ Matrix.rank M = e) ∧
    ∀ M : Matrix (Fin k) (Fin m) F, M ∈ C → Matrix.rank M ≤ e

noncomputable def IsMRD (k m : ℕ) (C : Submodule F (Matrix (Fin k) (Fin m) F)) : Prop :=
  C = ⊥ ∨ ∀ d : ℕ, IsMinrk C d → Module.finrank F C = max k m * (min k m - d + 1)

noncomputable def IsOptimalAnticode (k m : ℕ) (C : Submodule F (Matrix (Fin k) (Fin m) F)) : Prop :=
  ∃ e : ℕ, IsMaxrk C e ∧ Module.finrank F C = max k m * e

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k m : ℕ),
    0 < k → 0 < m →
    ∀ D : ℕ, D ≤ min k m - 1 →
      ∀ C : Submodule F (Matrix (Fin k) (Fin m) F),
        Module.finrank F C = max k m * D →
          (IsOptimalAnticode k m C ↔
            ∀ Dc : Submodule F (Matrix (Fin k) (Fin m) F),
              Dc ≠ ⊥ → IsMRD k m Dc → IsMinrk Dc (D + 1) → C ⊓ Dc = ⊥)

end Audit.A2823s21
