import Mathlib

set_option autoImplicit false

namespace Audit.A2789s1

noncomputable def ratioToReal (α : ℕ → ENNReal) (m : ℕ) : ℝ :=
  ENNReal.toReal (α m) / (m : ℝ)

noncomputable def extendedRatio (α : ℕ → ENNReal) (m : ℕ) : ENNReal :=
  α m / (m : ENNReal)

noncomputable def extendedInfRatio (α : ℕ → ENNReal) : ENNReal :=
  sInf (Set.range (extendedRatio α))

def FiniteIndices (α : ℕ → ENNReal) : Set ℕ :=
  {m : ℕ | α m ≠ (⊤ : ENNReal)}

def HasLimitOnSet (f : ℕ → ℝ) (S : Set ℕ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ m : ℕ, N ≤ m → m ∈ S →
    |f m - L| < ε

def claim_1 : Prop :=
  ∀ (α : ℕ → ENNReal),
    (∀ p q : ℕ, α (p + q) ≤ α p + α q) →
    (FiniteIndices α).Nonempty →
    (∀ a b : ℕ, a ∈ FiniteIndices α → b ∈ FiniteIndices α →
      a + b ∈ FiniteIndices α) ∧
    ∃ L : ℝ,
      HasLimitOnSet (ratioToReal α) (FiniteIndices α) L ∧
      ENNReal.ofReal L = extendedInfRatio α

end Audit.A2789s1
