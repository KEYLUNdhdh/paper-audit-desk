import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3757s66

def IsMinMax (ρ : ℕ → ℚ) (δ Δ : ℤ) : Prop :=
  (δ = -1 ∧ Δ = -1 ∧ ∀ i, ρ i = 0) ∨
    (0 ≤ δ ∧ 0 ≤ Δ ∧ ρ δ.toNat ≠ 0 ∧ ρ Δ.toNat ≠ 0 ∧
      (∀ i, ρ i ≠ 0 → δ.toNat ≤ i) ∧
      (∀ i, ρ i ≠ 0 → i ≤ Δ.toNat))
def supportSet (ρ : ℕ → ℚ) : Set ℕ :=
  {i | ρ i ≠ 0}
def upd1 (ρ : ℕ → ℚ) (δ Δ : ℤ) : ℕ → ℚ :=
  fun i => ρ i - ρ δ.toNat * (if i = δ.toNat then 1 else 0) -
    ((δ : ℚ) / (Δ : ℚ) * ρ δ.toNat) * (if i = Δ.toNat then 1 else 0)
def upd2 (ρ : ℕ → ℚ) (δ Δ : ℤ) : ℕ → ℚ :=
  fun i => ρ i - ((Δ : ℚ) / (δ : ℚ) * ρ Δ.toNat) *
      (if i = δ.toNat then 1 else 0) -
    ρ Δ.toNat * (if i = Δ.toNat then 1 else 0)
def claim_1 : Prop :=
  ∀ (ρ : ℕ → ℚ) (δ Δ : ℤ) (lam : ℝ),
    (∀ i, 0 ≤ ρ i) →
    (∃ N : ℕ, ∀ i, N < i → ρ i = 0) →
    IsMinMax ρ δ Δ →
    0 < lam →
    ((δ ≠ -1 ∧ (δ : ℚ) * ρ δ.toNat ≤ (Δ : ℚ) * ρ Δ.toNat) →
      supportSet (upd1 ρ δ Δ) ⊂ supportSet ρ ∧
        (supportSet (upd1 ρ δ Δ)).ncard < (supportSet ρ).ncard) ∧
    ((δ ≠ -1 ∧ (Δ : ℚ) * ρ Δ.toNat ≤ (δ : ℚ) * ρ δ.toNat) →
      supportSet (upd2 ρ δ Δ) ⊂ supportSet ρ ∧
        (supportSet (upd2 ρ δ Δ)).ncard < (supportSet ρ).ncard)

end Audit.A3757s66
