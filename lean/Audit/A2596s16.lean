import Mathlib

set_option autoImplicit false

namespace Audit.A2596s16

def IsWeighingMatrix (n k : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1) ∧
    W * W.transpose = (k : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)

def IsWeighingMatrixReal (n k : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1) ∧
    W * W.transpose = (k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)

def AreUnbiasedWeighingMatrices (n k : ℕ)
    (W₁ W₂ : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  IsWeighingMatrix n k W₁ ∧ IsWeighingMatrix n k W₂ ∧
    IsWeighingMatrixReal n k
      ((Real.sqrt (k : ℝ))⁻¹ • Matrix.of fun i j =>
        ((W₁ * W₂.transpose) i j : ℝ))

def claim_1 : Prop :=
  (∃ W₁ W₂ : Matrix (Fin 13) (Fin 13) ℤ,
    AreUnbiasedWeighingMatrices 13 9 W₁ W₂) ∧
  (∀ n : ℕ, (n ≤ 9 ∧ n = 11) →
    ¬ ∃ W : Matrix (Fin n) (Fin n) ℤ, IsWeighingMatrix n 9 W)

end Audit.A2596s16
