import Mathlib

set_option autoImplicit false

namespace Audit.A2823s3

noncomputable def rk {𝕜 : Type*} [Field 𝕜] {k m : ℕ} (M : Matrix (Fin k) (Fin m) 𝕜) : ℕ := Matrix.rank M
noncomputable def minrk {𝕜 : Type*} [Field 𝕜] {k m : ℕ} (C : Submodule 𝕜 (Matrix (Fin k) (Fin m) 𝕜)) : ℕ := sInf {r : ℕ | ∃ M ∈ C, rk M = r ∧ 0 < r}
noncomputable def claim_1 : Prop := ∀ (q k m : ℕ), 1 ≤ k → 1 ≤ m → (∃ p t : ℕ, Nat.Prime p ∧ 0 < t ∧ q = p ^ t) → ∀ (𝕜 : Type*) [Field 𝕜] [Fintype 𝕜], Nat.card 𝕜 = q → ∀ C : Submodule 𝕜 (Matrix (Fin k) (Fin m) 𝕜), C ≠ ⊥ → Module.finrank 𝕜 C ≤ max k m * (min k m - minrk C + 1) ∧ ∀ d : ℕ, 1 ≤ d → d ≤ min k m → ∃ C : Submodule 𝕜 (Matrix (Fin k) (Fin m) 𝕜), C ≠ ⊥ ∧ minrk C = d ∧ Module.finrank 𝕜 C = max k m * (min k m - d + 1)

end Audit.A2823s3
