import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3464s1

noncomputable def colL2Norm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) : ℝ :=
  Real.sqrt (∑ j : Fin m, (M j i) ^ 2)

noncomputable def l21Norm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, colL2Norm M i

def frobeniusNormSq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ j : Fin m, ∑ i : Fin n, (M j i) ^ 2

def claim_1 : Prop :=
  ∀ (m n : ℕ) (α : ℝ) (Q : Matrix (Fin m) (Fin n) ℝ), 0 < α →
    ∀ (Wstar : Matrix (Fin m) (Fin n) ℝ),
      (∀ (W : Matrix (Fin m) (Fin n) ℝ),
        α * l21Norm Wstar + (1 / 2) * frobeniusNormSq (Wstar - Q) ≤
          α * l21Norm W + (1 / 2) * frobeniusNormSq (W - Q)) →
      ∀ (i : Fin n),
        (α < colL2Norm Q i →
          ∀ (j : Fin m), Wstar j i = ((colL2Norm Q i - α) / colL2Norm Q i) * Q j i) ∧
        (colL2Norm Q i ≤ α → ∀ (j : Fin m), Wstar j i = 0)

end Audit.A3464s1
