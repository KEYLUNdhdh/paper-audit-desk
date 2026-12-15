import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3041s2

def Word (ι : Type) (t : ℕ) : Type := Fin t → ι ⊕ ι

def claim_1 : Prop :=
  ∀ (ι : Type) (t n : ℕ) (w : Word ι t)
    (expectedFixed : ℕ → Word ι t → ℝ)
    (critCard : Word ι t → ℕ)
    (primRank : Word ι t → ℕ)
    (reducesToOne : Word ι t → Prop),
    primRank w = 0 →
    reducesToOne w →
    t ^ 2 < n →
    expectedFixed n w ≤ 1 + 1 / (n : ℝ) ^ ((primRank w : ℤ) - 1) * ((critCard w : ℝ) + (t : ℝ) ^ (2 + 2 * primRank w) / ((n : ℝ) - (t : ℝ) ^ 2))

end Audit.A3041s2
