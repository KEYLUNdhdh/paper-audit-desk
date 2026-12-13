import Mathlib

set_option autoImplicit false

namespace Audit.A3221s1

def IsDiffPriv {Dom Rang : Type} (prob : Dom → Set Rang → ℝ) (adj : Dom → Dom → Prop) (eps delta : ℝ) : Prop :=
  ∀ d d' : Dom, adj d d' → ∀ S : Set Rang, prob d S ≤ Real.exp eps * prob d' S + delta
def claim_1 : Prop :=
  ∃ c₁ c₂ : ℝ, ∀ (Dom Rang : Type) (adj : Dom → Dom → Prop)
    (Alg : ℝ → ℕ → ℝ → Dom → Set Rang → ℝ)
    (isPrivSGD : (ℝ → ℕ → ℝ → Dom → Set Rang → ℝ) → Prop),
    isPrivSGD Alg →
    ∀ (L N q eps delta sigma : ℝ) (T : ℕ),
      q = L / N →
      0 < delta →
      eps < c₁ * q ^ 2 * (T : ℝ) →
      c₂ * (q * Real.sqrt ((T : ℝ) * Real.log (1 / delta)) / eps) ≤ sigma →
      IsDiffPriv (Alg q T sigma) adj eps delta

end Audit.A3221s1
