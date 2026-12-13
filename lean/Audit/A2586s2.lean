import Mathlib

set_option autoImplicit false

namespace Audit.A2586s2

def IsWeighingMatrix (n k : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ a b : Fin n, W a b = 0 ∨ W a b = 1 ∨ W a b = -1) ∧
  W * Matrix.transpose W = (k : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)

def colOuter {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun a b => W a i * W b i

def claim_1 : Prop :=
  ∀ (n k : ℕ) (W : Matrix (Fin n) (Fin n) ℤ),
    IsWeighingMatrix n k W →
    (∀ i : Fin n, Matrix.transpose (colOuter W i) = colOuter W i) ∧
    (∀ i j : Fin n, i ≠ j → colOuter W i * colOuter W j = 0) ∧
    (∀ i : Fin n, (colOuter W i) ^ 2 = (k : ℤ) • colOuter W i) ∧
    (∑ i : Fin n, colOuter W i) = (k : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)

end Audit.A2586s2
