import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2823s18

noncomputable def maxrk {F : Type*} [Field F] (k m : ℕ)
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) : ℕ :=
  ⨆ M : C, Matrix.rank (M : Matrix (Fin k) (Fin m) F)

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F] (k m : ℕ), 0 < k → 0 < m →
    (∀ C : Submodule F (Matrix (Fin k) (Fin m) F),
      Module.finrank F C ≤ max k m * maxrk k m C) ∧
    (∀ D : ℕ, D ≤ min k m →
      ∃ C : Submodule F (Matrix (Fin k) (Fin m) F),
        maxrk k m C = D ∧ Module.finrank F C = max k m * D)

end Audit.A2823s18
