import Mathlib

set_option autoImplicit false

namespace Audit.A2823s8

def colspSub (F : Type) [Field F] (k m : ℕ) (M : Matrix (Fin k) (Fin m) F) : Submodule F (Fin k → F) :=
  Submodule.span F (Set.range fun j i => M i j)

def matUSet (F : Type) [Field F] (k m : ℕ) (U : Submodule F (Fin k → F)) : Set (Matrix (Fin k) (Fin m) F) :=
  {M | colspSub F k m M ≤ U}

def traceProd (F : Type) [Field F] (k m : ℕ) (M N : Matrix (Fin k) (Fin m) F) : F :=
  Matrix.trace (M * N.transpose)

def matDualSet (F : Type) [Field F] (k m : ℕ) (S : Set (Matrix (Fin k) (Fin m) F)) : Set (Matrix (Fin k) (Fin m) F) :=
  {N | ∀ M ∈ S, traceProd F k m M N = 0}

def vecOrth (F : Type) [Field F] (k : ℕ) (U : Submodule F (Fin k → F)) : Submodule F (Fin k → F) where
  carrier := {x | ∀ u ∈ U, ∑ i, u i * x i = 0}
  zero_mem' := by
    intro u hu
    simp
  add_mem' := by
    intro x y hx hy u hu
    have hx' := hx u hu
    have hy' := hy u hu
    have hsum : ∑ i, u i * (x + y) i = ∑ i, u i * x i + ∑ i, u i * y i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp [mul_add]
    rw [hsum, hx', hy', add_zero]
  smul_mem' := by
    intro c x hx u hu
    have hx' := hx u hu
    have hsum : ∑ i, u i * (c • x) i = c * ∑ i, u i * x i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsum, hx', mul_zero]

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F],
    (∃ p n : ℕ, Nat.Prime p ∧ 0 < n ∧ Fintype.card F = p ^ n) →
    ∀ (k m : ℕ), 0 < k → 0 < m →
    ∀ U : Submodule F (Fin k → F),
      matDualSet F k m (matUSet F k m U) = matUSet F k m (vecOrth F k U)

end Audit.A2823s8
