import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3104s19

def IsPrimePower (q : ℤ) : Prop :=
  2 < q ∧ ∃ p e : ℕ, Nat.Prime p ∧ e ≠ 0 ∧ q = (p : ℤ) ^ e

def HammingWeight {F : Type*} [Zero F] [DecidableEq F] {n : ℕ} (v : Fin n → F) : ℕ :=
  (Finset.univ.filter fun i => v i ≠ 0).card

def CodeParams {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (k d : ℤ) : Prop :=
  (Module.finrank F C : ℤ) = k ∧
  (∀ v ∈ C, v ≠ 0 → d ≤ (HammingWeight v : ℤ)) ∧
  ∃ v ∈ C, v ≠ 0 ∧ (HammingWeight v : ℤ) = d

def HermitianHull {F : Type*} [Field F] {n : ℕ} (σ : F ≃+* F)
    (C : Submodule F (Fin n → F)) : Submodule F (Fin n → F) where
  carrier := {v | v ∈ C ∧ ∀ w ∈ C, ∑ i, v i * σ (w i) = 0}
  add_mem' := by
    rintro a b ⟨ha, ha0⟩ ⟨hb, hb0⟩
    refine ⟨C.add_mem ha hb, ?_⟩
    intro w hw
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha0 w hw, hb0 w hw, add_zero]
  zero_mem' := ⟨C.zero_mem, by intro w _; simp⟩
  smul_mem' := by
    intro a b hb
    obtain ⟨hbC, hb0⟩ := hb
    refine ⟨C.smul_mem a hbC, ?_⟩
    intro w hw
    have hsum : ∑ i, (a • b) i * σ (w i) = a * ∑ i, b i * σ (w i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [hsum, hb0 w hw, mul_zero]

structure EAQECCParams where
  len : ℤ
  dim : ℤ
  dist : ℤ
  ent : ℤ
  base : ℤ

def MDS_EAQECCExists (q n kk d c : ℤ) : Prop :=
  ∃ Q : EAQECCParams, Q.len = n ∧ Q.dim = kk ∧ Q.dist = d ∧ Q.ent = c ∧
    Q.base = q ∧ n + c - kk = 2 * (d - 1)

def MDSCodeExists (q n k d hull : ℤ) : Prop :=
  ∃ (F : Type) (fieldF : Field F) (fintypeF : Fintype F) (decEqF : DecidableEq F),
    letI := fieldF
    letI := fintypeF
    letI := decEqF
    (Fintype.card F : ℤ) = q ^ 2 ∧
    ∃ σ : F ≃+* F, (∀ x : F, σ x = x ^ q.toNat) ∧
      ∃ C D : Submodule F (Fin n.toNat → F),
        CodeParams C k d ∧ CodeParams D (n - k) (k + 1) ∧
        (Module.finrank F (HermitianHull σ C) : ℤ) = hull

def claim_1 : Prop :=
  ∀ q n k : ℤ,
    IsPrimePower q →
    (∃ r : ℤ, 1 ≤ r ∧ r ≤ q + 1 ∧ Int.gcd n q = 1 ∧
      (n = (q - 1) * r ∨ n = (q - 1) * r + 1)) →
    q - 1 ≤ k → k < 2 * (q - 1) →
    MDSCodeExists q n k (n - k + 1) (k - 2) ∧
    MDS_EAQECCExists q n 2 (n - k + 1) (n - 2 * k + 2) ∧
    MDS_EAQECCExists q n (n - 2 * k + 2) (k + 1) 2

end Audit.A3104s19
