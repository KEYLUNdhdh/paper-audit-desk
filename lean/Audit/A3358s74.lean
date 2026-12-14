import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3358s74

def EquiangularChoice (n : ℕ) (d : Fin n → ℝ) (A₀ : Finset (Fin n))
    (w : Fin n → ℝ) (S : Fin n → Fin n → ℝ)
    (L : (Fin n → ℝ) → ℝ) (a : ℝ) : Prop :=
  (∀ j ∈ A₀, d j = S j j * w j) ∧
  (∀ j ∉ A₀, d j = 0) ∧
  L d = a

def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n →
    ∀ (ΔS ΔT C A : ℝ) (d : Fin n → ℝ)
      (A₀ : Finset (Fin n)) (w : Fin n → ℝ)
      (S : Fin n → Fin n → ℝ) (L : (Fin n → ℝ) → ℝ),
      A ≤ L d →
      ΔS = -2 * C * ΔT + (L d) ^ 2 * (ΔT) ^ 2 →
      ΔS ≥ -2 * C * ΔT + A ^ 2 * (ΔT) ^ 2 ∧
      (EquiangularChoice n d A₀ w S L A →
        ΔS = -2 * C * ΔT + A ^ 2 * (ΔT) ^ 2)

end Audit.A3358s74
