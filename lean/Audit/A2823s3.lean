import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2823s3

noncomputable def minrkMat (F : Type) [Field F] (k m : ℕ)
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) : ℕ :=
  sInf { r | ∃ M ∈ C, M ≠ 0 ∧ Matrix.rank M = r }

noncomputable def claim_1 : Prop :=
  ∀ (q k m : ℕ) (F : Type) [Field F] [Fintype F],
    Fintype.card F = q → IsPrimePow q → 0 < k → 0 < m →
    (∀ (C : Submodule F (Matrix (Fin k) (Fin m) F)), C ≠ ⊥ →
      (Module.finrank F C : ℤ) ≤
        (max k m : ℤ) * ((min k m : ℤ) - (minrkMat F k m C : ℤ) + 1)) ∧
    (∀ d : ℕ, 1 ≤ d → d ≤ min k m →
      ∃ C : Submodule F (Matrix (Fin k) (Fin m) F), C ≠ ⊥ ∧
        minrkMat F k m C = d ∧
        (Module.finrank F C : ℤ) = (max k m : ℤ) * ((min k m : ℤ) - (d : ℤ) + 1))

end Audit.A2823s3
