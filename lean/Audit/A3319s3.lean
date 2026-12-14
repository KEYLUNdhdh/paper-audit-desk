import Mathlib

set_option autoImplicit false

namespace Audit.A3319s3

def CollinearPt (p q r : ℝ × ℝ) : Prop :=
  (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1)
def GeneralPosition (X : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ X, ∀ q ∈ X, ∀ r ∈ X, p ≠ q → p ≠ r → q ≠ r → ¬ CollinearPt p q r
def CupForm (X : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ X, ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ q ∈ X, a * p.1 + b * p.2 ≤ a * q.1 + b * q.2
def CapForm (X : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ X, ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ q ∈ X, a * q.1 + b * q.2 ≤ a * p.1 + b * p.2
def ContainsCupOrCap (X : Finset (ℝ × ℝ)) (k ℓ : ℕ) : Prop :=
  (∃ Y ⊆ X, Y.card = k ∧ CupForm Y) ∨ (∃ Y ⊆ X, Y.card = ℓ ∧ CapForm Y)
def CupCapThreshold (k ℓ N : ℕ) : Prop :=
  ∀ X : Finset (ℝ × ℝ), X.card = N → GeneralPosition X → ContainsCupOrCap X k ℓ
def fVal (k ℓ : ℕ) : ℕ :=
  Nat.choose (k + ℓ - 4) (k - 2) + 1
def claim_1 : Prop :=
  ∀ k ℓ : ℕ, IsLeast {N : ℕ | CupCapThreshold k ℓ N} (fVal k ℓ) ∧ fVal k ℓ = Nat.choose (k + ℓ - 4) (k - 2) + 1

end Audit.A3319s3
