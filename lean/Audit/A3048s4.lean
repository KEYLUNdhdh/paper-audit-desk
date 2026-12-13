import Mathlib

set_option autoImplicit false

namespace Audit.A3048s4

def CyclicGroup (m : ℕ) : Type := Fin m

def ToeplitzMatrix (n : ℕ) : Type :=
  {T : Matrix (Fin n) (Fin n) ℂ //
    ∀ i j i' j' : Fin n,
      i.val - j.val = i'.val - j'.val → T i j = T i' j'}

def LInfty (m : ℕ) : Type := CyclicGroup m → ℂ

def MinimalTensorProduct (m n : ℕ) : Type :=
  CyclicGroup m → ToeplitzMatrix n

def PositiveMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ v : Fin n → ℂ,
    0 ≤ (∑ i : Fin n, ∑ j : Fin n, star (v i) * A i j * v j).re

def PositiveToeplitzMatrix (n : ℕ) (T : ToeplitzMatrix n) : Prop :=
  PositiveMatrix T.1

def EmbeddedToeplitzMatrix
    (n m : ℕ) (T : ToeplitzMatrix n) : Matrix (Fin m) (Fin m) ℂ :=
  fun i j =>
    if h : i.val < n ∧ j.val < n then
      T.1 ⟨i.val, h.1⟩ ⟨j.val, h.2⟩
    else
      0

def ShiftPower (m : ℕ) (k : Fin m) : Matrix (Fin m) (Fin m) ℂ :=
  fun i j =>
    if i.val = (j.val + k.val) % m then 1 else 0

def ShiftInversePower (m : ℕ) (k : Fin m) : Matrix (Fin m) (Fin m) ℂ :=
  fun i j =>
    if (i.val + k.val) % m = j.val then 1 else 0

def ShiftedToeplitzMatrix
    (m n : ℕ) (k : Fin m) (T : ToeplitzMatrix n) :
    Matrix (Fin m) (Fin m) ℂ :=
  ShiftPower m k * EmbeddedToeplitzMatrix n m T * ShiftInversePower m k

def TensorPhi (m n : ℕ) :
    MinimalTensorProduct m n → Matrix (Fin m) (Fin m) ℂ :=
  fun x => ∑ k : Fin m, ShiftedToeplitzMatrix m n k (x k)

def PositiveTensorElement
    (m n : ℕ) (x : MinimalTensorProduct m n) : Prop :=
  ∀ k : Fin m, PositiveToeplitzMatrix n (x k)

def CompletelyPositiveMap
    (m n : ℕ) (φ : MinimalTensorProduct m n → Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∀ x : MinimalTensorProduct m n,
    PositiveTensorElement m n x →
    PositiveMatrix (φ x)

def claim_1 : Prop :=
  ∀ n : ℕ,
    Nat.Prime (2 * n - 1) →
    CompletelyPositiveMap (2 * n - 1) n (TensorPhi (2 * n - 1) n) ∧
    Function.Bijective (TensorPhi (2 * n - 1) n) ∧
    Nonempty
      (Equiv
        (MinimalTensorProduct (2 * n - 1) n)
        (Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) ℂ))

end Audit.A3048s4
