import Mathlib

set_option autoImplicit false

namespace Audit.A2887s8

def rowNext {d : ℕ} (lam : Fin d → ℕ) (i : Fin d) : ℕ :=
  if h : i.val + 1 < d then lam ⟨i.val + 1, h⟩ else 0
noncomputable def denomFactor {d : ℕ} (lam : Fin d → ℕ) (i : Fin d) : ℝ :=
  (Nat.factorial (lam i) : ℝ) * Real.sqrt ((i.val + 1 : ℝ) ^ (lam i - rowNext lam i))
noncomputable def claim_1 : Prop :=
  ∀ (d n : ℕ) (lam : Fin d → ℕ),
    (∀ i j : Fin d, i ≤ j → lam j ≤ lam i) →
    (∑ i : Fin d, lam i) = n →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
      (yLam : E →ₗ[ℂ] E) (fzero veczero : E),
      veczero =
        (((∏ i : Fin d, denomFactor lam i)⁻¹ : ℝ) : ℂ) • (yLam fzero)

end Audit.A2887s8
