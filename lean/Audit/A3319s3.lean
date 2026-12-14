import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3319s3

def turn (p q r : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

def GeneralPosition (P : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P,
    p ≠ q → q ≠ r → p ≠ r → turn p q r ≠ 0

def ConvexPosition (X : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ X, ∃ a b : ℝ, ∀ q ∈ X,
    q ≠ p → a * p.1 + b * p.2 > a * q.1 + b * q.2

def IsCup (X : Finset (ℝ × ℝ)) : Prop :=
  ConvexPosition X ∧
    ∃ p ∈ X, ∃ q ∈ X,
      p ≠ q ∧ ∀ r ∈ X, r ≠ p → r ≠ q → turn p q r < 0

def IsCap (X : Finset (ℝ × ℝ)) : Prop :=
  ConvexPosition X ∧
    ∃ p ∈ X, ∃ q ∈ X,
      p ≠ q ∧ ∀ r ∈ X, r ≠ p → r ≠ q → turn p q r > 0

def ContainsCupOrCap (k ℓ : ℕ) (P : Finset (ℝ × ℝ)) : Prop :=
  (∃ X : Finset (ℝ × ℝ), X ⊆ P ∧ X.card = k ∧ IsCup X) ∨
  (∃ Y : Finset (ℝ × ℝ), Y ⊆ P ∧ Y.card = ℓ ∧ IsCap Y)

def admissible (k ℓ N : ℕ) : Prop :=
  0 < N ∧ ∀ P : Finset (ℝ × ℝ),
    P.card = N → GeneralPosition P → ContainsCupOrCap k ℓ P

noncomputable def f (k ℓ : ℕ) : ℕ :=
  sInf {N : ℕ | admissible k ℓ N}

def claim_1 : Prop :=
  ∀ k ℓ : ℕ,
    f k ℓ = Nat.choose (k + ℓ - 4) (k - 2) + 1

end Audit.A3319s3
