import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s1

noncomputable def weightOf (n : ℕ) {F : Type} [Field F] (c : Fin n → F) : ℕ :=
  Nat.card {i : Fin n // c i ≠ 0}

def euclDual (n : ℕ) {F : Type} [Field F] (C : Submodule F (Fin n → F)) : Submodule F (Fin n → F) where
  carrier := {v | ∀ c ∈ C, ∑ i, v i * c i = 0}
  add_mem' := by
    intro a b ha hb c hc
    simp only [Set.mem_setOf_eq, Pi.add_apply, add_mul, Finset.sum_add_distrib, ha c hc, hb c hc, add_zero]
  zero_mem' := by
    intro c _
    simp
  smul_mem' := by
    intro r a ha c hc
    simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ha c hc, mul_zero]

def hermDual (n q : ℕ) {F : Type} [Field F] (C : Submodule F (Fin n → F)) : Submodule F (Fin n → F) where
  carrier := {v | ∀ c ∈ C, ∑ i, v i * (c i) ^ q = 0}
  add_mem' := by
    intro a b ha hb c hc
    simp only [Set.mem_setOf_eq, Pi.add_apply, add_mul, Finset.sum_add_distrib, ha c hc, hb c hc, add_zero]
  zero_mem' := by
    intro c _
    simp
  smul_mem' := by
    intro r a ha c hc
    simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ha c hc, mul_zero]

def isCodeParams (n k d : ℕ) {F : Type} [Field F] (C : Submodule F (Fin n → F)) : Prop :=
  Module.finrank F C = k ∧
  (∀ c ∈ C, c ≠ 0 → d ≤ weightOf n c) ∧
  ((∃ c ∈ C, c ≠ 0) → ∃ c ∈ C, c ≠ 0 ∧ weightOf n c = d)

def isMDS (n : ℕ) {F : Type} [Field F] (S : Submodule F (Fin n → F)) : Prop :=
  ∀ c ∈ S, c ≠ 0 → n + 1 ≤ Module.finrank F S + weightOf n c

def isGeneratorMatrix (n k : ℕ) {F : Type} [Field F] (G : Matrix (Fin k) (Fin n) F) (C : Submodule F (Fin n → F)) : Prop :=
  ∀ v, v ∈ C ↔ ∃ a : Fin k → F, v = fun j => ∑ i, a i * G i j

def columnsIndependent (n k : ℕ) {F : Type} [Field F] (G : Matrix (Fin k) (Fin n) F) : Prop :=
  ∀ s : Finset (Fin n), s.card = k → LinearIndependent F (fun j : {x // x ∈ s} => fun i : Fin k => G i j.val)

def claim_1 : Prop :=
  ∀ (p m q n k d : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F],
    Nat.Prime p → 0 < m → q = p ^ m → Nat.card F = q →
    ∀ (C : Submodule F (Fin n → F)), isCodeParams n k d C →
    ∀ (G : Matrix (Fin k) (Fin n) F), isGeneratorMatrix n k G C →
      ((isMDS n C ↔ isMDS n (euclDual n C)) ∧
      (isMDS n (euclDual n C) ↔ isMDS n (hermDual n q C)) ∧
      (isMDS n (hermDual n q C) ↔ columnsIndependent n k G))

end Audit.A3454s1
