import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3679s23

noncomputable def EkSq (N : ℕ) (p : Fin N → ℝ) (gk : Fin N → ℝ → ℝ) (w : ℝ) : ℝ :=
  ∑ k : Fin N, p k * (gk k w) ^ 2

noncomputable def EkVar (N : ℕ) (p : Fin N → ℝ) (gk : Fin N → ℝ → ℝ) (g : ℝ → ℝ) (w : ℝ) : ℝ :=
  ∑ k : Fin N, p k * (gk k w - g w) ^ 2

noncomputable def Bval (N : ℕ) (p : Fin N → ℝ) (gk : Fin N → ℝ → ℝ) (g : ℝ → ℝ) (w : ℝ) : ℝ :=
  if EkSq N p gk w = (g w) ^ 2 then 1
  else Real.sqrt (EkSq N p gk w / (g w) ^ 2)

def claim_1 : Prop :=
  ∀ (N : ℕ) (p : Fin N → ℝ) (gk : Fin N → ℝ → ℝ) (g : ℝ → ℝ)
    (ε Bε σ : ℝ),
    (∀ k : Fin N, 0 ≤ p k) →
    (∑ k : Fin N, p k) = 1 →
    (∀ w : ℝ, g w = ∑ k : Fin N, p k * gk k w) →
    0 < ε →
    (∀ w : ℝ, ε < (g w) ^ 2 → Bval N p gk g w ≤ Bε) →
    (∀ w : ℝ, EkVar N p gk g w ≤ σ ^ 2) →
    ∀ w : ℝ, Bε ≤ EkVar N p gk g w

end Audit.A3679s23
