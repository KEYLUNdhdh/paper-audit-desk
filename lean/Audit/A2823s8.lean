import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2823s8

def traceProd (F : Type) [Field F] (k m : ℕ) (M N : Matrix (Fin k) (Fin m) F) : F :=
  Matrix.trace (M * N.transpose)

def innerVec (F : Type) [Field F] (k : ℕ) (x y : Fin k → F) : F :=
  ∑ i, x i * y i

lemma traceProd_add_right (F : Type) [Field F] (k m : ℕ)
    (M N₁ N₂ : Matrix (Fin k) (Fin m) F) :
    traceProd F k m M (N₁ + N₂) = traceProd F k m M N₁ + traceProd F k m M N₂ := by
  simp [traceProd, Matrix.transpose_add, Matrix.mul_add, Matrix.trace_add]

lemma traceProd_smul_right (F : Type) [Field F] (k m : ℕ) (c : F)
    (M N : Matrix (Fin k) (Fin m) F) :
    traceProd F k m M (c • N) = c • traceProd F k m M N := by
  simp [traceProd, Matrix.transpose_smul, Matrix.mul_smul, Matrix.trace_smul]

lemma traceProd_zero_right (F : Type) [Field F] (k m : ℕ)
    (M : Matrix (Fin k) (Fin m) F) :
    traceProd F k m M 0 = 0 := by
  simp [traceProd]

lemma innerVec_add_right (F : Type) [Field F] (k : ℕ)
    (x y z : Fin k → F) :
    innerVec F k x (y + z) = innerVec F k x y + innerVec F k x z := by
  simp [innerVec, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma innerVec_smul_right (F : Type) [Field F] (k : ℕ) (c : F)
    (x y : Fin k → F) :
    innerVec F k x (c • y) = c • innerVec F k x y := by
  unfold innerVec
  rw [smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Pi.smul_apply, smul_eq_mul]
  ring

lemma innerVec_zero_right (F : Type) [Field F] (k : ℕ)
    (x : Fin k → F) :
    innerVec F k x 0 = 0 := by
  simp [innerVec]

def matSub (F : Type) [Field F] (k m : ℕ) (U : Submodule F (Fin k → F)) :
    Submodule F (Matrix (Fin k) (Fin m) F) where
  carrier := {M | ∀ i, (fun r => M r i) ∈ U}
  add_mem' := by
    intro M N hM hN i
    have h : (fun r => (M + N) r i) = (fun r => M r i) + (fun r => N r i) := by
      funext r
      simp [Matrix.add_apply, Pi.add_apply]
    rw [h]
    exact U.add_mem (hM i) (hN i)
  zero_mem' := by
    intro i
    have h : (fun r => (0 : Matrix (Fin k) (Fin m) F) r i) = 0 := by
      funext r
      simp
    rw [h]
    exact U.zero_mem
  smul_mem' := by
    intro c M hM i
    have h : (fun r => (c • M) r i) = c • (fun r => M r i) := by
      funext r
      simp [Matrix.smul_apply, Pi.smul_apply]
    rw [h]
    exact U.smul_mem c (hM i)

def dualVec (F : Type) [Field F] (k : ℕ) (U : Submodule F (Fin k → F)) :
    Submodule F (Fin k → F) where
  carrier := {x | ∀ u ∈ U, innerVec F k u x = 0}
  add_mem' := by
    intro x y hx hy u hu
    rw [innerVec_add_right, hx u hu, hy u hu, add_zero]
  zero_mem' := by
    intro u hu
    rw [innerVec_zero_right]
  smul_mem' := by
    intro c x hx u hu
    rw [innerVec_smul_right, hx u hu, smul_zero]

def dualMat (F : Type) [Field F] (k m : ℕ)
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    Submodule F (Matrix (Fin k) (Fin m) F) where
  carrier := {N | ∀ M ∈ C, traceProd F k m M N = 0}
  add_mem' := by
    intro N₁ N₂ h₁ h₂ M hM
    rw [traceProd_add_right, h₁ M hM, h₂ M hM, add_zero]
  zero_mem' := by
    intro M hM
    rw [traceProd_zero_right]
  smul_mem' := by
    intro c N hN M hM
    rw [traceProd_smul_right, hN M hM, smul_zero]

def claim_1 : Prop :=
  ∀ (q : ℕ) (F : Type) [Field F] [Fintype F], IsPrimePow q → Fintype.card F = q →
    ∀ (k m : ℕ), 0 < k → 0 < m →
      ∀ U : Submodule F (Fin k → F),
        dualMat F k m (matSub F k m U) = matSub F k m (dualVec F k U)

end Audit.A2823s8
