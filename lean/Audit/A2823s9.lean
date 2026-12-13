import Mathlib

set_option autoImplicit false

namespace Audit.A2823s9

def traceProd {F : Type} [Field F] {k m : ℕ} (M N : Matrix (Fin k) (Fin m) F) : F :=
  ∑ i : Fin k, ∑ j : Fin m, M i j * N i j

def dotProd {F : Type} [Field F] {k : ℕ} (u x : Fin k → F) : F :=
  ∑ i : Fin k, u i * x i

def dualCode {F : Type} [Field F] {k m : ℕ} (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    Submodule F (Matrix (Fin k) (Fin m) F) where
  carrier := {N | ∀ M ∈ C, traceProd M N = 0}
  add_mem' := by
    intro N N' hN hN' M hM
    have h1 := hN M hM
    have h2 := hN' M hM
    unfold traceProd at *
    have hsum : (∑ i : Fin k, ∑ j : Fin m, M i j * (N + N') i j) =
        (∑ i : Fin k, ∑ j : Fin m, M i j * N i j) +
          (∑ i : Fin k, ∑ j : Fin m, M i j * N' i j) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      show M i j * (N i j + N' i j) = M i j * N i j + M i j * N' i j
      ring
    rw [hsum, h1, h2, add_zero]
  zero_mem' := by
    intro M _
    unfold traceProd
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    show M i j * (0 : F) = 0
    rw [mul_zero]
  smul_mem' := by
    intro a N hN M hM
    have h := hN M hM
    unfold traceProd at *
    have hsum : (∑ i : Fin k, ∑ j : Fin m, M i j * (a • N) i j) =
        a * (∑ i : Fin k, ∑ j : Fin m, M i j * N i j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      show M i j * (a * N i j) = a * (M i j * N i j)
      ring
    rw [hsum, h, mul_zero]

def dualVec {F : Type} [Field F] {k : ℕ} (U : Submodule F (Fin k → F)) :
    Submodule F (Fin k → F) where
  carrier := {x | ∀ u ∈ U, dotProd u x = 0}
  add_mem' := by
    intro x x' hx hx' u hu
    have h1 := hx u hu
    have h2 := hx' u hu
    unfold dotProd at *
    have hsum : (∑ i : Fin k, u i * (x + x') i) =
        (∑ i : Fin k, u i * x i) + (∑ i : Fin k, u i * x' i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      show u i * (x i + x' i) = u i * x i + u i * x' i
      ring
    rw [hsum, h1, h2, add_zero]
  zero_mem' := by
    intro u _
    unfold dotProd
    apply Finset.sum_eq_zero
    intro i _
    show u i * (0 : F) = 0
    rw [mul_zero]
  smul_mem' := by
    intro a x hx u hu
    have h := hx u hu
    unfold dotProd at *
    have hsum : (∑ i : Fin k, u i * (a • x) i) =
        a * (∑ i : Fin k, u i * x i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      show u i * (a * x i) = a * (u i * x i)
      ring
    rw [hsum, h, mul_zero]

def colMap {F : Type} [Field F] {k m : ℕ} (j : Fin m) :
    Matrix (Fin k) (Fin m) F →ₗ[F] (Fin k → F) where
  toFun := fun M i => M i j
  map_add' := fun M N => rfl
  map_smul' := fun a M => rfl

def matU {F : Type} [Field F] {k m : ℕ} (U : Submodule F (Fin k → F)) :
    Submodule F (Matrix (Fin k) (Fin m) F) :=
  ⨅ j : Fin m, Submodule.comap (colMap j) U

def claim_1 : Prop :=
  ∀ {F : Type} [Field F] [Fintype F] {k m : ℕ}, 0 < k → 0 < m →
    (∃ p n : ℕ, Nat.Prime p ∧ 0 < n ∧ Fintype.card F = p ^ n) →
    ∀ (C : Submodule F (Matrix (Fin k) (Fin m) F)) (U : Submodule F (Fin k → F)),
      let s := Module.finrank F U
      (Nat.card ↥(C ⊓ matU U) : ℚ) =
        (Nat.card ↥C : ℚ) / (Fintype.card F : ℚ) ^ (m * (k - s)) *
          (Nat.card ↥(dualCode C ⊓ matU (dualVec U)) : ℚ)

end Audit.A2823s9
