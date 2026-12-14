import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s1

def ConnQ {ι : Type} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) : Prop :=
  ∀ i j : ι, Relation.ReflTransGen (fun a b : ι => Q a b < 0) i j

def IsLoopyLaplacian {ι : Type} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) : Prop :=
  ∃ A : Matrix ι ι ℝ,
    A.IsSymm ∧ Q.IsSymm ∧ (∀ i j : ι, 0 ≤ A i j) ∧ ConnQ Q ∧
    (∀ i j : ι, i ≠ j → Q i j = - A i j) ∧
    (∀ i : ι, Q i i = ∑ j : ι, A i j)

def IsSymmetricIrreducibleLoopyLaplacian {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Q.IsSymm ∧ ConnQ Q ∧ IsLoopyLaplacian Q

def IsStrictlyLoopyLaplacian {ι : Type} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) : Prop :=
  IsLoopyLaplacian Q ∧ ∃ i : ι, 0 < ∑ j : ι, Q i j

def IsLoopLessLaplacian {ι : Type} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) : Prop :=
  IsLoopyLaplacian Q ∧ ∀ i : ι, ∑ j : ι, Q i j = 0

def blockAA {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (α : Finset (Fin n)) :
    Matrix {x : Fin n // x ∈ α} {x : Fin n // x ∈ α} ℝ :=
  Q.submatrix Subtype.val Subtype.val

def blockAB {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (α : Finset (Fin n)) :
    Matrix {x : Fin n // x ∈ α} {x : Fin n // x ∉ α} ℝ :=
  Q.submatrix Subtype.val Subtype.val

def blockBA {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (α : Finset (Fin n)) :
    Matrix {x : Fin n // x ∉ α} {x : Fin n // x ∈ α} ℝ :=
  Q.submatrix Subtype.val Subtype.val

def blockBB {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (α : Finset (Fin n)) :
    Matrix {x : Fin n // x ∉ α} {x : Fin n // x ∉ α} ℝ :=
  Q.submatrix Subtype.val Subtype.val

noncomputable def QredDef {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (α : Finset (Fin n)) :
    Matrix {x : Fin n // x ∈ α} {x : Fin n // x ∈ α} ℝ :=
  blockAA Q α - blockAB Q α * (blockBB Q α)⁻¹ * blockBA Q α

noncomputable def QacDef {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (α : Finset (Fin n)) :
    Matrix {x : Fin n // x ∈ α} {x : Fin n // x ∉ α} ℝ :=
  - blockAB Q α * (blockBB Q α)⁻¹

noncomputable def LacDef {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (α : Finset (Fin n)) :
    Matrix {x : Fin n // x ∈ α} {x : Fin n // x ∉ α} ℝ :=
  - blockAB L α * (blockBB L α)⁻¹

def InteriorConnected {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (α : Finset (Fin n)) : Prop :=
  ∀ i j : Fin n, i ∉ α → j ∉ α →
    Relation.ReflTransGen (fun a b : Fin n => a ∉ α ∧ b ∉ α ∧ Q a b < 0) i j

def BoundaryAdjacentInterior {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (α : Finset (Fin n)) : Prop :=
  ∀ i : Fin n, i ∈ α → ∃ j : Fin n, j ∉ α ∧ Q i j < 0

def claim_1 : Prop :=
  ∀ (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) (α : Finset (Fin n)),
    α ⊂ Finset.univ →
    2 ≤ α.card →
    IsSymmetricIrreducibleLoopyLaplacian Q →
    (IsUnit (blockBB Q α).det ∧
    ((IsLoopyLaplacian Q → IsLoopyLaplacian (QredDef Q α)) ∧
     (IsStrictlyLoopyLaplacian Q → IsStrictlyLoopyLaplacian (QredDef Q α)) ∧
     (IsLoopLessLaplacian Q → IsLoopLessLaplacian (QredDef Q α))) ∧
    ((∀ i : {x : Fin n // x ∈ α}, ∀ j : {x : Fin n // x ∉ α}, 0 ≤ QacDef Q α i j) ∧
     (InteriorConnected Q α → BoundaryAdjacentInterior Q α →
      ∀ i : {x : Fin n // x ∈ α}, ∀ j : {x : Fin n // x ∉ α}, 0 < QacDef Q α i j) ∧
     (IsLoopLessLaplacian Q →
      QacDef Q α = LacDef Q α ∧
      ∀ j : {x : Fin n // x ∉ α},
        ∑ i : {x : Fin n // x ∈ α}, QacDef Q α i j = 1)))

end Audit.A3629s1
