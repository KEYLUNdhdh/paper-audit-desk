import Mathlib

set_option autoImplicit false

namespace Audit.A2586s7

def IsWeighingInt {α : Type} [Fintype α] [DecidableEq α] (k : ℤ) (M : Matrix α α ℤ) : Prop :=
  (∀ i j, M i j = 1 ∨ M i j = -1 ∨ M i j = 0) ∧ M * M.transpose = k • (1 : Matrix α α ℤ)

def IsWeighingReal {α : Type} [Fintype α] [DecidableEq α] (k : ℝ) (M : Matrix α α ℝ) : Prop :=
  (∀ i j, M i j = 1 ∨ M i j = -1 ∨ M i j = 0) ∧ M * M.transpose = k • (1 : Matrix α α ℝ)

def IsUnbiased {α : Type} [Fintype α] [DecidableEq α] (k : ℕ) (A B : Matrix α α ℤ) : Prop :=
  IsWeighingReal (k : ℝ)
    (((Real.sqrt (k : ℝ))⁻¹) •
      ((Matrix.map A fun x : ℤ => (x : ℝ)) *
        (Matrix.map B fun x : ℤ => (x : ℝ)).transpose))

def IsLatinSquare {n : ℕ} (L : Matrix (Fin n) (Fin n) (Fin n)) : Prop :=
  (∀ i, Function.Bijective fun j => L i j) ∧
  (∀ j, Function.Bijective fun i => L i j)

def Suitable {n : ℕ} (L1 L2 : Matrix (Fin n) (Fin n) (Fin n)) : Prop :=
  ∀ i1 i2, ∃! m, L1 i1 m = L2 i2 m

def Wprime {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℤ :=
  fun a b => W a.2 b.1 * W b.2 a.1

def TildeW {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ)
    (L : Matrix (Fin n) (Fin n) (Fin n)) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℤ :=
  fun a b => W a.2 (L a.1 b.1) * W b.2 (L a.1 b.1)

def claim_1 : Prop :=
  ∀ (n k f : ℕ) (W : Matrix (Fin n) (Fin n) ℤ)
    (L : Fin f → Matrix (Fin n) (Fin n) (Fin n)),
    IsWeighingInt (k : ℤ) W →
    (∀ r, IsLatinSquare (L r)) →
    (∀ r s, r ≠ s → Suitable (L r) (L s)) →
    IsWeighingInt (k : ℤ) (Wprime W) ∧
    (∀ r, IsWeighingInt ((k : ℤ) ^ 2) (TildeW W (L r))) ∧
    (∀ r, IsUnbiased (k ^ 2) (Wprime W) (TildeW W (L r))) ∧
    ∃ S : Fin (f + 1) → Matrix (Fin n × Fin n) (Fin n × Fin n) ℤ,
      (∀ s, IsWeighingInt ((k : ℤ) ^ 2) (S s)) ∧
      ∀ s t, s ≠ t → IsUnbiased (k ^ 2) (S s) (S t)

end Audit.A2586s7
