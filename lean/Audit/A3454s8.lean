import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s8

def weightF {F : Type*} [Zero F] [DecidableEq F] {n : ℕ} (v : Fin n → F) : ℕ :=
  (Finset.univ.filter (fun i => v i ≠ 0)).card

def euclDual {F : Type*} [Field F] {n : ℕ} (C : Submodule F (Fin n → F)) :
    Submodule F (Fin n → F) where
  carrier := {b | ∀ c ∈ C, ∑ i, b i * c i = 0}
  add_mem' := by
    intro a b ha hb c hc
    have h : ∑ i, (a + b) i * c i = (∑ i, a i * c i) + ∑ i, b i * c i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp [Pi.add_apply, add_mul]
    rw [h, ha c hc, hb c hc, add_zero]
  zero_mem' := by
    intro c _
    simp
  smul_mem' := by
    intro r a ha c hc
    have h : ∑ i, (r • a) i * c i = r * ∑ i, a i * c i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [Pi.smul_apply, mul_assoc]
    rw [h, ha c hc, mul_zero]

def blockGen {F : Type*} [Field F] {n k : ℕ}
    (P : Matrix (Fin k) (Fin (n - k)) F) (alpha : F) :
    Matrix (Fin k) (Fin n) F :=
  fun i j =>
    if h : j.val < k then
      if i.val = j.val then 1 else 0
    else
      alpha * P i ⟨j.val - k, by have hj := j.isLt; omega⟩

def genOf {F : Type*} [Field F] {n k : ℕ}
    (G : Matrix (Fin k) (Fin n) F) : Submodule F (Fin n → F) :=
  Submodule.span F (Set.range (fun i => fun j => G i j))

def isLCD {F : Type*} [Field F] {n : ℕ} (C : Submodule F (Fin n → F)) : Prop :=
  C ⊓ euclDual C = ⊥

def hasParams {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (k d : ℕ) : Prop :=
  Module.finrank F C = k ∧ ∀ c ∈ C, c ≠ 0 → d ≤ weightF c

def claim_1 : Prop :=
  ∀ (p m : ℕ), Nat.Prime p → 0 < m →
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p],
      Fintype.card F = p ^ m →
      ∀ (n k d : ℕ), k ≤ n →
        ∀ (P : Matrix (Fin k) (Fin (n - k)) F),
          genOf (blockGen P 1) ≤ euclDual (genOf (blockGen P 1)) →
          ∀ alpha : F, alpha ∉ ({0, 1, -1} : Set F) →
            hasParams (genOf (blockGen P alpha)) k d ∧
              isLCD (genOf (blockGen P alpha))

end Audit.A3454s8
