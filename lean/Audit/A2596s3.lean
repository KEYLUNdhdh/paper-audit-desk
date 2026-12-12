import Mathlib

set_option autoImplicit false

namespace Audit.A2596s3

def IsWeighingMatrix {ι : Type} [Fintype ι] [DecidableEq ι] (k : ℕ)
    (A : Matrix ι ι ℤ) : Prop :=
  (∀ i j, A i j = 1 ∨ A i j = (-1 : ℤ) ∨ A i j = 0) ∧
    A * Matrix.transpose A = (k : ℤ) • 1

def IsWeighingOfOrder {ι : Type} [Fintype ι] [DecidableEq ι] (m k : ℕ)
    (A : Matrix ι ι ℤ) : Prop :=
  Fintype.card ι = m ∧ IsWeighingMatrix k A

def ColumnOuter {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    Matrix (Fin n) (Fin n) ℤ :=
  fun a b => W a i * W b i

def ExtendedC {n t : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) :
    Fin t → Matrix (Fin n) (Fin n) ℤ :=
  fun s => if h : s.val < n then ColumnOuter W ⟨s.val, h⟩ else 0

def IsLatinSquare {t : ℕ} (L : Fin t → Fin t → Fin t) : Prop :=
  (∀ i, Function.Bijective (L i)) ∧
    ∀ j, Function.Bijective fun i => L i j

def BlockMatrix {n t : ℕ}
    (C : Fin t → Matrix (Fin n) (Fin n) ℤ)
    (L : Fin t → Fin t → Fin t) :
    Matrix (Fin t × Fin n) (Fin t × Fin n) ℤ :=
  fun p q => (C (L p.1 q.1)) p.2 q.2

def claim_1 : Prop :=
  ∀ (n k t : ℕ) (W : Matrix (Fin n) (Fin n) ℤ)
    (L : Fin t → Fin t → Fin t),
    n ≤ t →
    IsWeighingOfOrder n k W →
    IsLatinSquare L →
    IsWeighingOfOrder (t * n) (k ^ 2) (BlockMatrix (ExtendedC W) L)

end Audit.A2596s3
