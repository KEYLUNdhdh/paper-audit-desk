import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4007

open Finset

def ASMEntry (z : ℤ) : Prop := z = -1 ∨ z = 0 ∨ z = 1

def RowAlternating {n : ℕ} (a : Fin n → Fin n → ℤ) : Prop :=
  ∀ i j k : Fin n, j < k → a i j ≠ 0 → a i k ≠ 0 →
    (∀ l : Fin n, j < l → l < k → a i l = 0) → a i j + a i k = 0

def ColAlternating {n : ℕ} (a : Fin n → Fin n → ℤ) : Prop :=
  ∀ i j k : Fin n, i < k → a i j ≠ 0 → a k j ≠ 0 →
    (∀ l : Fin n, i < l → l < k → a l j = 0) → a i j + a k j = 0

def IsASM (n : ℕ) (a : Fin n → Fin n → ℤ) : Prop :=
  (∀ i j, ASMEntry (a i j)) ∧
  (∀ i, ∑ j, a i j = 1) ∧
  (∀ j, ∑ i, a i j = 1) ∧
  RowAlternating a ∧ ColAlternating a

def Npos {n : ℕ} (a : Fin n → Fin n → ℤ) : ℤ :=
  ∑ i, ∑ j, if a i j = 1 then 1 else 0

def Nneg {n : ℕ} (a : Fin n → Fin n → ℤ) : ℤ :=
  ∑ i, ∑ j, if a i j = -1 then 1 else 0

/-- Section 3: for every n-by-n alternating sign matrix A, N_+(A) = N_-(A) + n. -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (a : Fin n → Fin n → ℤ), IsASM n a → Npos a = Nneg a + n

theorem prove_claim_1 : claim_1 := by
  intro n a ha
  obtain ⟨hentry, hrow, hcol, hrowalt, hcolalt⟩ := ha
  have hsum : ∑ i : Fin n, ∑ j : Fin n, a i j = (n : ℤ) := by
    calc ∑ i : Fin n, ∑ j : Fin n, a i j = ∑ i : Fin n, (1 : ℤ) := by
          apply Finset.sum_congr rfl
          intro i _
          exact hrow i
      _ = (n : ℤ) := by simp
  have hpt : ∀ i j : Fin n,
      a i j = (if a i j = 1 then 1 else 0) - (if a i j = -1 then 1 else 0) := by
    intro i j
    rcases hentry i j with h | h | h <;> simp [h]
  have hsplit : ∑ i : Fin n, ∑ j : Fin n, a i j = Npos a - Nneg a := by
    rw [Npos, Nneg, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact hpt i j
  linarith

end Audit.A4007
