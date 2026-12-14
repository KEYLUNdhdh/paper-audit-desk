import Mathlib

set_option autoImplicit false

namespace Audit.A3264s1

def claim_1 : Prop :=
  ∀ (E : Type*) [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
    (E_ZZ : Submodule ℤ E)
    (H H_class : (E_ZZ →ₗ[ℤ] E_ZZ) → ℝ)
    (h_pos : ∀ φ : E_ZZ →ₗ[ℤ] E_ZZ, H_class φ > 0 → H φ > 0)
    (h_equiv : ∃ (a b : ℝ), a > 0 ∧ b > 0 ∧ ∀ φ : E_ZZ →ₗ[ℤ] E_ZZ,
      a * H_class φ ≤ H φ ∧ H φ ≤ b * H_class φ),
    ∃ (C : ℝ), C > 0 ∧
    ∀ (φ : E_ZZ →ₗ[ℤ] E_ZZ), (1 / C) * H_class φ ≤ H φ ∧ H φ ≤ C * H_class φ

end Audit.A3264s1
