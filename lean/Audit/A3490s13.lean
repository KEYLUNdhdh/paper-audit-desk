import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s13

def diffFinset {N : ℕ} (B : Finset (Fin N → ZMod 3)) : Finset (Fin N → ZMod 3) :=
  (B ×ˢ B).image (fun p => p.1 - p.2)

def MuAdditivelyClosed (N : ℕ) (μ : ℝ) (B : Finset (Fin N → ZMod 3)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ((diffFinset B).card : ℝ) ≤ C * (N : ℝ) ^ (C * μ) * (B.card : ℝ)

def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) (μ : ℝ) (B : Finset (Fin N → ZMod 3)),
      MuAdditivelyClosed N μ B →
      ∃ H : Submodule (ZMod 3) (Fin N → ZMod 3),
        (∀ b ∈ B, b ∈ H) ∧
        (Module.finrank (ZMod 3) H : ℝ) ≤ (N : ℝ) ^ (C * μ)

end Audit.A3490s13
