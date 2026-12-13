import Mathlib

set_option autoImplicit false

namespace Audit.A2586s16

def IsWeighingMatrix (R : Type*) [Ring R] (n k : ℕ) (W : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1) ∧
    W * Matrix.transpose W = (k : R) • (1 : Matrix (Fin n) (Fin n) R)

def castToRealMatrix (n : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (W i j : ℝ)

def AreUnbiased (n k : ℕ) (W1 W2 : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  IsWeighingMatrix ℝ n k
    (((Real.sqrt (k : ℝ))⁻¹) •
      (castToRealMatrix n W1 * Matrix.transpose (castToRealMatrix n W2)))

def claim_1 : Prop :=
  (∃ W1 W2 : Matrix (Fin 13) (Fin 13) ℤ,
    IsWeighingMatrix ℤ 13 9 W1 ∧ IsWeighingMatrix ℤ 13 9 W2 ∧ AreUnbiased 13 9 W1 W2) ∧
  (∀ n : ℕ, (n ≤ 9 ∧ n = 11) →
    ¬ ∃ W : Matrix (Fin n) (Fin n) ℤ, IsWeighingMatrix ℤ n 9 W)

end Audit.A2586s16
