import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s9

def quadForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (i j : ι) : ℝ :=
  ∑ a, ∑ b, (((if a = i then (1 : ℝ) else 0) - (if a = j then (1 : ℝ) else 0)) * M a b * ((if b = i then (1 : ℝ) else 0) - (if b = j then (1 : ℝ) else 0)))

def lapL {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => ∑ j, A i j) - A

def loopyQ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  lapL A + Matrix.diagonal (fun i => A i i)

def augQ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Option (Fin n)) (Option (Fin n)) ℝ :=
  fun i j => match i, j with
    | some x, some y => loopyQ A x y
    | some x, none => - A x x
    | none, some y => - A y y
    | none, none => ∑ k, A k k

noncomputable def kronRed {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (α : Finset (Fin n)) :
    Matrix α α ℝ :=
  Q.submatrix Subtype.val Subtype.val
    - (Q.submatrix Subtype.val (fun x : {x : Fin n // x ∉ α} => x.val))
      * (Q.submatrix (fun x : {x : Fin n // x ∉ α} => x.val) (fun x : {x : Fin n // x ∉ α} => x.val))⁻¹
      * (Q.submatrix (fun x : {x : Fin n // x ∉ α} => x.val) Subtype.val)

def IsPinverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M P : Matrix ι ι ℝ) : Prop :=
  M * P * M = M ∧ P * M * P = P ∧ Matrix.transpose (M * P) = M * P ∧ Matrix.transpose (P * M) = P * M

def ConnectedAdj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, Relation.ReflTransGen (fun x y => x ≠ y ∧ 0 < A x y) i j

def claim_1 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (α : Finset (Fin n))
    (Qdag : Matrix (Fin n) (Fin n) ℝ)
    (QredDag : Matrix α α ℝ)
    (QhatDag : Matrix (Option (Fin n)) (Option (Fin n)) ℝ)
    (Ldag : Matrix (Fin n) (Fin n) ℝ),
    Matrix.transpose A = A →
    (∀ i j, 0 ≤ A i j) →
    ConnectedAdj A →
    α ⊂ Finset.univ →
    2 ≤ α.card →
    (∀ i : Fin n, i ∈ α ↔ i.val < α.card) →
    IsPinverse (loopyQ A) Qdag →
    IsPinverse (kronRed (loopyQ A) α) QredDag →
    IsPinverse (augQ A) QhatDag →
    IsPinverse (lapL A) Ldag →
    ((∀ i j : α,
        quadForm Qdag i.val j.val =
          quadForm QredDag i j)
      ∧
      ((∃ i, 0 < A i i) →
        (∀ i j,
          quadForm (loopyQ A)⁻¹ i j =
            quadForm QhatDag (some i) (some j))
        ∧
        (∀ i j, quadForm Qdag i j ≤ quadForm Ldag i j)))

end Audit.A3629s9
