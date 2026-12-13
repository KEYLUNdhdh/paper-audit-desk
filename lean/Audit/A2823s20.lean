import Mathlib

set_option autoImplicit false

namespace Audit.A2823s20

noncomputable def minrk {F : Type} [Field F] {k m : ℕ} (C : Submodule F (Matrix (Fin k) (Fin m) F)) : ℕ :=
  sInf {r | ∃ M ∈ C, Matrix.rank M = r ∧ 0 < r}
noncomputable def rankDist {F : Type} [Field F] {k m : ℕ} (C : Submodule F (Matrix (Fin k) (Fin m) F)) (i : ℕ) : ℕ :=
  Nat.card {M : Matrix (Fin k) (Fin m) F // M ∈ C ∧ Matrix.rank M = i}
noncomputable def IsMRD {F : Type} [Field F] {k m : ℕ} (C : Submodule F (Matrix (Fin k) (Fin m) F)) : Prop :=
  C = ⊥ ∨ Module.finrank F C = max k m * (min k m - minrk C + 1)
def claim_1 : Prop :=
  ∀ (q k m : ℕ) (F : Type) [Field F] [Finite F],
    (∃ p n : ℕ, Nat.Prime p ∧ 0 < n ∧ p ^ n = q) → Nat.card F = q → 0 < k → 0 < m →
    ∀ C : Submodule F (Matrix (Fin k) (Fin m) F), ∀ d : ℕ,
      C ≠ ⊥ → IsMRD C → minrk C = d →
      ∀ ℓ : ℕ, 0 ≤ ℓ → ℓ ≤ min k m - d → 0 < rankDist C (d + ℓ)

end Audit.A2823s20
