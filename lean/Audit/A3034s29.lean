import Mathlib

set_option autoImplicit false

namespace Audit.A3034s29

def dfall (x : ℂ) (lam : ℝ) (n : ℕ) : ℂ :=
  ∏ i ∈ Finset.range n, (x - (i : ℂ) * (lam : ℂ))

noncomputable def GammaLam (lam : ℝ) (s : ℂ) : ℂ :=
  (lam : ℂ) ^ (-s) * Complex.Gamma s * Complex.Gamma (1 / (lam : ℂ) - s) / Complex.Gamma (1 / (lam : ℂ))

noncomputable def BetaFun (a b : ℂ) : ℂ :=
  Complex.Gamma a * Complex.Gamma b / Complex.Gamma (a + b)

noncomputable def BetaLam (lam : ℝ) (a b : ℂ) : ℂ :=
  GammaLam lam a * GammaLam lam b / GammaLam lam (a + b)

def claim_1 : Prop :=
  ∀ lam : ℝ, 0 < lam → lam < 1 →
    ∀ m n : ℕ, 0 < m → 0 < n →
      BetaLam lam (m : ℂ) (n : ℂ) =
        dfall 1 lam (m + n + 1) / (dfall 1 lam (m + 1) * dfall 1 lam (n + 1)) *
          BetaFun (m : ℂ) (n : ℂ)

end Audit.A3034s29
