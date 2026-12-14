import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s21

def IsCompleteMult (f : ℕ → ℂ) : Prop :=
  ∀ a b : ℕ, f (a * b) = f a * f b
noncomputable def PHFinset (ε : ℝ) (H : ℕ) : Finset ℕ :=
  Finset.filter (fun p => p.Prime ∧ ε ^ 2 / 2 * (H : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ ε ^ 2 * (H : ℝ))
    (Finset.range (⌊ε ^ 2 * (H : ℝ)⌋₊ + 1))
noncomputable def SH (ε : ℝ) (H : ℕ) (g1 g2 : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ p ∈ PHFinset ε H,
    (star (g1 p) * star (g2 p) / (p : ℂ)) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (p : ℂ))
def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ (a : ℕ) (b h : ℤ), 1 ≤ a → h ≠ 0 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, 1 < H →
      ∀ g1 g2 : ℕ → ℂ,
        (∀ n : ℕ, ‖g1 n‖ = 1) → (∀ n : ℕ, ‖g2 n‖ = 1) →
        IsCompleteMult g1 → IsCompleteMult g2 →
        (∑ k ∈ Finset.range (a * H),
          ‖SH ε H g1 g2 ((k : ℝ) / ((a : ℝ) * (H : ℝ)))‖ ^ 4) ≤
          C * (1 / (Real.log (H : ℝ)) ^ 4)

end Audit.A3478s21
