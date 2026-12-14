import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3757s65

def IsMinMax (ρ : ℕ → ℚ) (δ Δ : ℤ) : Prop :=
  (δ = -1 ∧ Δ = -1 ∧ ∀ i, ρ i = 0) ∨
    (0 ≤ δ ∧ 0 ≤ Δ ∧ ρ δ.toNat ≠ 0 ∧ ρ Δ.toNat ≠ 0 ∧
      (∀ i, ρ i ≠ 0 → δ.toNat ≤ i) ∧
      (∀ i, ρ i ≠ 0 → i ≤ Δ.toNat))
def claim_1 : Prop :=
  ∀ (ρ : ℕ → ℚ) (δ Δ : ℤ) (lam : ℝ) (F : (ℕ → ℚ) → ℝ → ℝ),
    (∀ i, 0 ≤ ρ i) →
    (∃ N : ℕ, ∀ i, N < i → ρ i = 0) →
    IsMinMax ρ δ Δ →
    0 < lam →
    (δ = -1 → F ρ lam = (2 : ℝ) ^ (ρ 0 : ℝ)) ∧
    ((δ ≠ -1 ∧ (δ : ℚ) * ρ δ.toNat ≤ (Δ : ℚ) * ρ Δ.toNat) →
      F ρ lam =
        (((1 + lam) ^ δ.toNat + (1 + lam) ^ Δ.toNat - 1) ^
          ((ρ δ.toNat : ℝ) / (Δ : ℝ))) *
        F (fun i => ρ i - ρ δ.toNat * (if i = δ.toNat then 1 else 0) -
          ((δ : ℚ) / (Δ : ℚ) * ρ δ.toNat) * (if i = Δ.toNat then 1 else 0)) lam) ∧
    ((δ ≠ -1 ∧ (Δ : ℚ) * ρ Δ.toNat ≤ (δ : ℚ) * ρ δ.toNat) →
      F ρ lam =
        (((1 + lam) ^ δ.toNat + (1 + lam) ^ Δ.toNat - 1) ^
          ((ρ Δ.toNat : ℝ) / (δ : ℝ))) *
        F (fun i => ρ i - ((Δ : ℚ) / (δ : ℚ) * ρ Δ.toNat) *
            (if i = δ.toNat then 1 else 0) -
          ρ Δ.toNat * (if i = Δ.toNat then 1 else 0)) lam)

end Audit.A3757s65
