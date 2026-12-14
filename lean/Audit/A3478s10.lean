import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s10

noncomputable def intervalFinset (x ω : ℝ) : Finset ℕ :=
  Finset.filter (fun n => x / ω < (n : ℝ) ∧ (n : ℝ) ≤ x) (Finset.range (⌊x⌋₊ + 1))
noncomputable def happ (f : ℕ → ℂ) (k : ℤ) : ℂ :=
  if 0 ≤ k then f k.toNat else 0
noncomputable def sumTerm (g1 g2 : ℕ → ℂ) (a1 a2 : ℕ) (b1 b2 : ℤ) (x ω : ℝ) : ℂ :=
  ∑ n ∈ intervalFinset x ω,
    (happ g1 ((a1 : ℤ) * (n : ℤ) + b1) * happ g2 ((a2 : ℤ) * (n : ℤ) + b2)) / (n : ℂ)
def IsMult (f : ℕ → ℂ) : Prop :=
  ∀ a b : ℕ, Nat.Coprime a b → f (a * b) = f a * f b
def IsCompleteMult (f : ℕ → ℂ) : Prop :=
  ∀ a b : ℕ, f (a * b) = f a * f b
def IsDirChar (q : ℕ) (χ : ℕ → ℂ) : Prop :=
  (∀ n : ℕ, χ (n + q) = χ n) ∧ (∀ a b : ℕ, χ (a * b) = χ a * χ b) ∧
  χ 1 = 1 ∧ (∀ n : ℕ, ¬ Nat.Coprime n q → χ n = 0)
noncomputable def primesLe (x : ℝ) : Finset ℕ :=
  Finset.filter (fun p => p.Prime ∧ (p : ℝ) ≤ x) (Finset.range (⌊x⌋₊ + 1))
noncomputable def pretSum (g1 : ℕ → ℂ) (χ : ℕ → ℂ) (t x : ℝ) : ℝ :=
  ∑ p ∈ primesLe x,
    (1 - (g1 p * star (χ p) * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))).re) / (p : ℝ)
def Nonpret (g1 : ℕ → ℂ) (A x : ℝ) : Prop :=
  ∀ (q : ℕ) (χ : ℕ → ℂ) (t : ℝ),
    1 ≤ q → (q : ℝ) ≤ A → IsDirChar q χ → |t| ≤ A * x → A ≤ pretSum g1 χ t x
def EllGen : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ a1 a2 : ℕ, 1 ≤ a1 → 1 ≤ a2 →
      ∀ b1 b2 : ℤ, (a1 : ℤ) * b2 - (a2 : ℤ) * b1 ≠ 0 →
        ∃ A0 : ℝ, 1 ≤ A0 ∧ ∀ A : ℝ, A0 ≤ A →
          ∀ x ω : ℝ, ∀ g1 g2 : ℕ → ℂ,
            ω ≤ x → A ≤ ω → IsMult g1 → IsMult g2 →
            (∀ n : ℕ, ‖g1 n‖ ≤ 1) → (∀ n : ℕ, ‖g2 n‖ ≤ 1) →
            Nonpret g1 A x →
            ‖sumTerm g1 g2 a1 a2 b1 b2 x ω‖ ≤ ε * Real.log ω
def EllSpec : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ a1 a2 : ℕ, 1 ≤ a1 → 1 ≤ a2 →
      ∀ b1 b2 : ℤ, (a1 : ℤ) * b2 - (a2 : ℤ) * b1 ≠ 0 →
        ∃ A0 : ℝ, 1 ≤ A0 ∧ ∀ A : ℝ, A0 ≤ A →
          ∀ x ω : ℝ, ∀ g1 g2 : ℕ → ℂ,
            ω ≤ x → A ≤ ω → IsMult g1 → IsMult g2 →
            (∀ n : ℕ, ‖g1 n‖ = 1) → (∀ n : ℕ, ‖g2 n‖ = 1) →
            IsCompleteMult g1 → Nonpret g1 A x →
            ‖sumTerm g1 g2 a1 a2 b1 b2 x ω‖ ≤ ε * Real.log ω
def claim_1 : Prop := EllSpec → EllGen

end Audit.A3478s10
