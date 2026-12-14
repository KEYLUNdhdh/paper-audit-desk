import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3221s1

def IsDifferentiallyPrivate {D R : Type*} (Adjacent : D → D → Prop) (P : D → Set R → ℝ) (ε δ : ℝ) : Prop :=
  ∀ d d' : D, Adjacent d d' → ∀ S : Set R, P d S ≤ Real.exp ε * P d' S + δ
def claim_1 : Prop :=
  ∀ {D R : Type*} (Adjacent : D → D → Prop) (Mech : ℝ → D → Set R → ℝ),
    ∃ c1 c2 : ℝ, ∀ (L N T : ℕ) (q ε δ σ : ℝ), q = (L : ℝ) / (N : ℝ) → δ > 0 →
      ε < c1 * q ^ 2 * (T : ℝ) →
      c2 * q * Real.sqrt ((T : ℝ) * Real.log (1 / δ)) / ε ≤ σ →
      IsDifferentiallyPrivate Adjacent (Mech σ) ε δ

end Audit.A3221s1
