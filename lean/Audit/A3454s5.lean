import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s5

def EuclidLCD {F : Type*} [Field F] {n : ℕ} (C : Submodule F (Fin n → F)) : Prop :=
  ∀ x : Fin n → F, x ∈ C → (∀ c : Fin n → F, c ∈ C → ∑ i, x i * c i = 0) → x = 0

def BlockMat {F : Type*} [Field F] {k t : ℕ} (P : Matrix (Fin k) (Fin t) F) : Matrix (Fin k) (Fin (k + t)) F :=
  fun i j => if h : j.val < k then (1 : Matrix (Fin k) (Fin k) F) i ⟨j.val, h⟩ else P i ⟨j.val - k, by have hj := j.isLt; omega⟩

def ScaleMat {F : Type*} [Field F] {a b : ℕ} (α : F) (P : Matrix (Fin a) (Fin b) F) : Matrix (Fin a) (Fin b) F :=
  fun i j => α * P i j

def claim_1 : Prop :=
  ∀ (p m q : ℕ), Nat.Prime p → 0 < m → q = p ^ m →
  ∀ (Fq : Type*) [Field Fq] [Fintype Fq], Fintype.card Fq = q →
  ∀ (k t d : ℕ) (P : Matrix (Fin k) (Fin t) Fq),
    (((p = 2 ∧ 0 ≤ k ∧ k ≤ q - 2) ∨ (Odd p ∧ 0 ≤ k ∧ k ≤ (q - 3) / 2))) →
    ∃ α : Fq, α ≠ 0 ∧
    EuclidLCD (Submodule.span Fq (Set.range fun i => BlockMat (ScaleMat α P) i))

end Audit.A3454s5
