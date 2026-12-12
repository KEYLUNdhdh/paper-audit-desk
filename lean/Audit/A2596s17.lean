import Mathlib

set_option autoImplicit false

namespace Audit.A2596s17

def IsWeighingMatrix (n k : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, W i j = 1 ∨ W i j = -1 ∨ W i j = 0) ∧
  W * Matrix.transpose W = (k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)

def AreUnbiased (n k : ℕ) (W1 W2 : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsWeighingMatrix n k W1 ∧ IsWeighingMatrix n k W2 ∧
  IsWeighingMatrix n k ((1 / Real.sqrt (k : ℝ)) • (W1 * Matrix.transpose W2))

def ExistsPairUnbiasedWeightNine (n : ℕ) : Prop :=
  ∃ W1 W2 : Matrix (Fin n) (Fin n) ℝ, AreUnbiased n 9 W1 W2

def claim_1 : Prop :=
  ExistsPairUnbiasedWeightNine 13 ∧
  ∀ n : ℕ, 0 < n → ExistsPairUnbiasedWeightNine n → 13 ≤ n

end Audit.A2596s17
