import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s5

def dualCode {F : Type*} [Field F] {n : ℕ} (C : Submodule F (Fin n → F)) :
    Submodule F (Fin n → F) where
  carrier := {v | ∀ u ∈ C, ∑ i, v i * u i = 0}
  add_mem' := by
    intro a b ha hb u hu
    have ha' := ha u hu
    have hb' := hb u hu
    have hsum : (∑ i, (a + b) i * u i) = (∑ i, a i * u i) + (∑ i, b i * u i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp [Pi.add_apply, add_mul]
    rw [hsum, ha', hb', add_zero]
  zero_mem' := by
    intro u hu
    simp
  smul_mem' := by
    intro a v hv u hu
    have h := hv u hu
    have hsum : (∑ i, (a • v) i * u i) = a * (∑ i, v i * u i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsum, h, mul_zero]

def rowSpan {F : Type*} [Field F] {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) :
    Submodule F (Fin n → F) :=
  Submodule.span F (Set.range fun i => G i)

def isLCDCode {F : Type*} [Field F] {n : ℕ} (C : Submodule F (Fin n → F)) : Prop :=
  C ⊓ dualCode C = ⊥

def stdForm {F : Type*} [Field F] {k n : ℕ}
    (G P : Matrix (Fin k) (Fin n) F) : Prop :=
  ∀ i j,
    (j.val < k → G i j = if j.val = i.val then 1 else 0) ∧
    (¬ j.val < k → G i j = P i j)

def scaledGenerator {F : Type*} [Field F] {k n : ℕ}
    (α : F) (P : Matrix (Fin k) (Fin n) F) : Matrix (Fin k) (Fin n) F :=
  fun i j => if j.val < k then (if j.val = i.val then 1 else 0) else α * P i j

def claim_1 : Prop :=
  ∀ (p m : ℕ) (F : Type*) [Field F] [Fintype F],
    Nat.Prime p →
    0 < m →
    Fintype.card F = p ^ m →
    ∀ (k n d : ℕ) (C : Submodule F (Fin n → F))
      (G P : Matrix (Fin k) (Fin n) F),
      (0 : ℤ) ≤ (k : ℤ) →
      ((p = 2 ∧ (k : ℤ) ≤ (Fintype.card F : ℤ) - 2) ∨
        (Odd p ∧ (k : ℤ) ≤ ((Fintype.card F : ℤ) - 3) / 2)) →
      stdForm G P →
      rowSpan G = C →
      Module.finrank F C = k →
      ∃ α : F, α ≠ 0 ∧ isLCDCode (rowSpan (scaledGenerator α P))

end Audit.A3454s5
