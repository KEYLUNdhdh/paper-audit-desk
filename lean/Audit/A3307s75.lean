import Mathlib

set_option autoImplicit false

namespace Audit.A3307s75

noncomputable def upperDensInit4 (A : Set ℕ) : ℝ :=
  Filter.limsup
    (fun N => (((Set.Icc 1 N) ∩ A).ncard : ℝ) / (N : ℝ))
    Filter.atTop

def qYes : Prop :=
  ∀ A : Set ℕ, 0 < upperDensInit4 A →
    ∃ t : ℕ, ∃ B : Set ℕ, B.Infinite ∧
      ∀ b₁ : ℕ, b₁ ∈ B → ∀ b₂ : ℕ, b₂ ∈ B → b₁ ≠ b₂ →
        t + (b₁ + b₂) ∈ A

def erdosSumsetConjecture : Prop :=
  ∀ A : Set ℕ, 0 < upperDensInit4 A →
    ∃ B : Set ℕ, ∃ C : Set ℕ, B.Infinite ∧ C.Infinite ∧
      ∀ b : ℕ, b ∈ B → ∀ c : ℕ, c ∈ C → b + c ∈ A

def claim_1 : Prop :=
  qYes → erdosSumsetConjecture

end Audit.A3307s75
