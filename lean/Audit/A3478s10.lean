import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s10

noncomputable def evalInt (g : ℕ → ℂ) (z : ℤ) : ℂ :=
  if 0 < z then g (Int.toNat z) else 0
noncomputable def sumExpr (a₁ a₂ : ℕ) (b₁ b₂ : ℤ) (x ω : ℝ) (g₁ g₂ : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc (⌊x / ω⌋₊ + 1) ⌊x⌋₊,
    evalInt g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * evalInt g₂ ((a₂ : ℤ) * (n : ℤ) + b₂) / (n : ℂ)
noncomputable def pretSum (g₁ : ℕ → ℂ) (x : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) : ℝ :=
  ∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 ⌊x⌋₊),
    (1 - (g₁ p * star (χ (p : ZMod q)) * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))).re) / (p : ℝ)
noncomputable def statementWith (P : (ℕ → ℂ) → (ℕ → ℂ) → Prop) (a₁ a₂ : ℕ) (b₁ b₂ : ℤ) (eps : ℝ) : Prop :=
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ x ω : ℝ, A ≤ ω → ω ≤ x → ∀ g₁ g₂ : ℕ → ℂ,
    (∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → g₁ (m * n) = g₁ m * g₁ n) →
    (∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → g₂ (m * n) = g₂ m * g₂ n) →
    (∀ n : ℕ, 0 < n → ‖g₁ n‖ ≤ 1) →
    (∀ n : ℕ, 0 < n → ‖g₂ n‖ ≤ 1) →
    (∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ), (q : ℝ) ≤ A → |t| ≤ A * x →
      A ≤ pretSum g₁ x q χ t) →
    P g₁ g₂ →
    ‖sumExpr a₁ a₂ b₁ b₂ x ω g₁ g₂‖ ≤ eps * Real.log ω
noncomputable def claim_1 : Prop :=
  ∀ (a₁ a₂ : ℕ) (b₁ b₂ : ℤ) (eps : ℝ),
    0 < a₁ → 0 < a₂ → 0 < eps →
    (a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁ ≠ 0 →
    statementWith
      (fun g₁ g₂ =>
        (∀ n : ℕ, 0 < n → ‖g₁ n‖ = 1) ∧
        (∀ n : ℕ, 0 < n → ‖g₂ n‖ = 1) ∧
        (∀ m n : ℕ, 0 < m → 0 < n → g₁ (m * n) = g₁ m * g₁ n))
      a₁ a₂ b₁ b₂ eps →
    statementWith (fun g₁ g₂ => True) a₁ a₂ b₁ b₂ eps

end Audit.A3478s10
