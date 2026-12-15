import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3789s65

def eSeq (i : ℕ) : ℕ → ℚ := fun j => if j = i then 1 else 0

def updA (ρ : ℕ → ℚ) (δ Δ : ℕ) : ℕ → ℚ :=
  fun k => ρ k - ρ δ * eSeq δ k - ((δ : ℚ) / (Δ : ℚ)) * ρ δ * eSeq Δ k

def updB (ρ : ℕ → ℚ) (δ Δ : ℕ) : ℕ → ℚ :=
  fun k => ρ k - ((Δ : ℚ) / (δ : ℚ)) * ρ Δ * eSeq δ k - ρ Δ * eSeq Δ k

def PKb (a b : ℕ) (lam : ℝ) : ℝ := (1 + lam) ^ a + (1 + lam) ^ b - 1

def claim_1 : Prop :=
  ∃ F : (ℕ → ℚ) → ℝ → ℝ,
    ∀ (ρ : ℕ → ℚ) (lam : ℝ) (δ Δ : ℤ),
      0 < lam →
      (∀ i : ℕ, 0 ≤ ρ i) →
      (∃ N : ℕ, ∀ i : ℕ, N < i → ρ i = 0) →
      ((δ = -1 ∧ ∀ i : ℕ, ρ i = 0) ∨
        (0 ≤ δ ∧ ρ δ.toNat ≠ 0 ∧ ∀ i : ℕ, i < δ.toNat → ρ i = 0)) →
      ((Δ = -1 ∧ ∀ i : ℕ, ρ i = 0) ∨
        (0 ≤ Δ ∧ ρ Δ.toNat ≠ 0 ∧ ∀ i : ℕ, ρ i ≠ 0 → i ≤ Δ.toNat)) →
      ((δ = -1 → F ρ lam = (2 : ℝ) ^ ((ρ 0 : ℚ) : ℝ)) ∧
        ((δ ≠ -1 ∧ (δ : ℚ) * ρ δ.toNat ≤ (Δ : ℚ) * ρ Δ.toNat) →
          F ρ lam =
            (PKb δ.toNat Δ.toNat lam) ^ (((ρ δ.toNat : ℚ) : ℝ) / (Δ : ℝ)) *
              F (updA ρ δ.toNat Δ.toNat) lam) ∧
        ((δ ≠ -1 ∧ (Δ : ℚ) * ρ Δ.toNat ≤ (δ : ℚ) * ρ δ.toNat) →
          F ρ lam =
            (PKb δ.toNat Δ.toNat lam) ^ (((ρ Δ.toNat : ℚ) : ℝ) / (δ : ℝ)) *
              F (updB ρ δ.toNat Δ.toNat) lam))

end Audit.A3789s65
