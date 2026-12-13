import Mathlib

set_option autoImplicit false

namespace Audit.A2823s22

def traceProd {K : Type} [Field K] {k m : ℕ}
    (M N : Matrix (Fin k) (Fin m) K) : K :=
  ∑ i : Fin k, ∑ j : Fin m, M i j * N i j

def dualSub {K : Type} [Field K] {k m : ℕ}
    (C : Submodule K (Matrix (Fin k) (Fin m) K)) :
    Submodule K (Matrix (Fin k) (Fin m) K) where
  carrier := {N | ∀ M ∈ C, traceProd M N = 0}
  add_mem' := by
    intro N1 N2 h1 h2 M hM
    have e1 := h1 M hM
    have e2 := h2 M hM
    have h : traceProd M (N1 + N2) = traceProd M N1 + traceProd M N2 := by
      simp [traceProd, mul_add, Finset.sum_add_distrib]
    rw [h, e1, e2, add_zero]
  zero_mem' := by
    intro M hM
    simp [traceProd]
  smul_mem' := by
    intro a N hN M hM
    have e := hN M hM
    have h : traceProd M (a • N) = a * traceProd M N := by
      simp [traceProd, Finset.mul_sum, mul_assoc, mul_left_comm]
    rw [h, e, mul_zero]

def IsOptimalAnticode {K : Type} [Field K] {k m : ℕ}
    (S : Submodule K (Matrix (Fin k) (Fin m) K)) : Prop :=
  ∃ D : ℕ,
    Module.finrank K S = max k m * D ∧
    (∀ M ∈ S, Matrix.rank M ≤ D) ∧
    ∃ M ∈ S, Matrix.rank M = D

def claim_1 : Prop :=
  ∀ (k m : ℕ), 0 < k → 0 < m →
    ∀ (K : Type) [Field K] [Fintype K],
      (∃ p : ℕ, ∃ e : ℕ, Nat.Prime p ∧ 0 < e ∧ p ^ e = Fintype.card K) →
      ∀ C : Submodule K (Matrix (Fin k) (Fin m) K),
        IsOptimalAnticode C → IsOptimalAnticode (dualSub C)

end Audit.A2823s22
