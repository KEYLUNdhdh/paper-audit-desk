import Mathlib

set_option autoImplicit false

namespace Audit.A2596s1

def IsWeighingInt (n k : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, W i j = 1 ∨ W i j = -1 ∨ W i j = 0) ∧
    W * W.transpose = (k : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)

def IsWeighingReal (n k : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, W i j = 1 ∨ W i j = -1 ∨ W i j = 0) ∧
    W * W.transpose = (k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)

def realOfIntMat (n : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  W.map fun x => (x : ℝ)

def UnbiasedWeighing (n k : ℕ) (W1 W2 : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  IsWeighingInt n k W1 ∧ IsWeighingInt n k W2 ∧
    IsWeighingReal n k ((1 / Real.sqrt (k : ℝ)) • (realOfIntMat n W1 * (realOfIntMat n W2).transpose))

def IsMutuallyUnbiasedWeighing (f n k : ℕ) (W : Fin f → Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i, IsWeighingInt n k (W i)) ∧ ∀ i j, i ≠ j → UnbiasedWeighing n k (W i) (W j)

def IsLatinSquare (n : ℕ) (L : Matrix (Fin n) (Fin n) (Fin n)) : Prop :=
  (∀ i a, ∃! j, L i j = a) ∧ ∀ j a, ∃! i, L i j = a

def SuitableLatinSquares (n : ℕ) (L1 L2 : Matrix (Fin n) (Fin n) (Fin n)) : Prop :=
  ∀ i1 i2, ∃! j, L1 i1 j = L2 i2 j

def IsMutuallySuitableLatinSquares (f n : ℕ) (L : Fin f → Matrix (Fin n) (Fin n) (Fin n)) : Prop :=
  (∀ t, IsLatinSquare n (L t)) ∧ ∀ s t, s ≠ t → SuitableLatinSquares n (L s) (L t)

def claim_1 : Prop :=
  ∀ n k f : ℕ,
    ((∃ W : Matrix (Fin n) (Fin n) ℤ, IsWeighingInt n k W) ∧
      (∃ L : Fin f → Matrix (Fin n) (Fin n) (Fin n), IsMutuallySuitableLatinSquares f n L)) →
    ∃ W : Fin (f + 1) → Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℤ,
      IsMutuallyUnbiasedWeighing (f + 1) (n ^ 2) (k ^ 2) W

end Audit.A2596s1
