import Mathlib

set_option autoImplicit false

namespace Audit.A2586s3

def IsWeighingMatrix {m : ℕ} (k : ℕ) (W : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  (∀ a b, W a b = 0 ∨ W a b = 1 ∨ W a b = -1) ∧
    W * Matrix.transpose W = Matrix.diagonal (fun _ => (k : ℤ))

def IsLatinSquare {t : ℕ} (l : Fin t → Fin t → Fin t) : Prop :=
  (∀ i, Function.Bijective (l i)) ∧
    (∀ j, Function.Bijective (fun i => l i j))

def colOuter {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    Matrix (Fin n) (Fin n) ℤ :=
  fun a b => W a i * W b i

def extendedColumns {n t : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) :
    Fin t → Matrix (Fin n) (Fin n) ℤ :=
  fun i => if h : i.val < n then colOuter W ⟨i.val, h⟩ else 0

def blockMatrix {n t : ℕ} (C : Fin t → Matrix (Fin n) (Fin n) ℤ)
    (l : Fin t → Fin t → Fin t) : Matrix (Fin (t * n)) (Fin (t * n)) ℤ :=
  fun a b =>
    (C (l ((@finProdFinEquiv t n).symm a).1 ((@finProdFinEquiv t n).symm b).1))
      ((@finProdFinEquiv t n).symm a).2 ((@finProdFinEquiv t n).symm b).2

def claim_1 : Prop :=
  ∀ (n k t : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) (l : Fin t → Fin t → Fin t),
    t ≥ n →
    IsWeighingMatrix k W →
    IsLatinSquare l →
    IsWeighingMatrix (k ^ 2) (blockMatrix (extendedColumns W) l)

end Audit.A2586s3
