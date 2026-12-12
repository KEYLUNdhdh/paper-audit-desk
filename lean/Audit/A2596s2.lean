import Mathlib

set_option autoImplicit false

namespace Audit.A2596s2

def Cmat (n : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : Matrix (Fin n) (Fin n) ℤ :=
  fun a b => W a i * W b i

def claim_1 : Prop :=
  ∀ (n k : ℕ) (W : Matrix (Fin n) (Fin n) ℤ),
    (∀ a b, W a b = 1 ∨ W a b = -1 ∨ W a b = 0) →
    W * Matrix.transpose W = (k : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) →
    (∀ i, Matrix.transpose (Cmat n W i) = Cmat n W i) ∧
    (∀ i j, i ≠ j → Cmat n W i * Cmat n W j = 0) ∧
    (∀ i, (Cmat n W i) ^ 2 = (k : ℤ) • Cmat n W i) ∧
    (Finset.sum Finset.univ (fun i => Cmat n W i) = (k : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ))

end Audit.A2596s2
