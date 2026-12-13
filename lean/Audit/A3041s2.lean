import Mathlib

set_option autoImplicit false

namespace Audit.A3041s2

def claim_1 : Prop :=
  ∀ (k t n : ℕ) (ι : Type) (hι : Fintype ι),
    @Fintype.card ι hι = k →
    ∀ (w : Fin t → (ι ⊕ ι))
      (prim : (Fin t → (ι ⊕ ι)) → ℤ)
      (critCard : (Fin t → (ι ⊕ ι)) → ℕ)
      (expVal : ℕ → (Fin t → (ι ⊕ ι)) → ℝ),
      prim w = 0 → t ^ 2 < n →
      expVal n w ≤ 1 + (1 / ((n : ℝ) ^ (prim w - 1))) * ((critCard w : ℝ) + (t : ℝ) ^ (2 + 2 * prim w) / ((n : ℝ) - (t : ℝ) ^ 2))

end Audit.A3041s2
