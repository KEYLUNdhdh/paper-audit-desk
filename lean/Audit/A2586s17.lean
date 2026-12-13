import Mathlib

set_option autoImplicit false

namespace Audit.A2586s17

def IsWeighingMatrix (n k : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1) ∧
    W * W.transpose = (k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)

def AreUnbiasedWeighingMatrices (n k : ℕ) (W₁ W₂ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsWeighingMatrix n k W₁ ∧ IsWeighingMatrix n k W₂ ∧
    IsWeighingMatrix n k ((1 / Real.sqrt (k : ℝ)) • (W₁ * W₂.transpose))

def claim_1 : Prop :=
  (∃ W₁ W₂ : Matrix (Fin 13) (Fin 13) ℝ, AreUnbiasedWeighingMatrices 13 9 W₁ W₂) ∧
    ∀ m : ℕ, 0 < m → m < 13 →
      ¬ ∃ W₁ W₂ : Matrix (Fin m) (Fin m) ℝ, AreUnbiasedWeighingMatrices m 9 W₁ W₂

end Audit.A2586s17
