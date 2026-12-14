import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3508s14

noncomputable def basisVec (F : Type*) [Field F] (n k : ℕ) : Fin n → F :=
  fun i => if i.val = k then 1 else 0

noncomputable def vecV (F : Type*) [Field F] (n : ℕ) (α β : F) : Fin n → F :=
  (α - 1) • basisVec F n 0 + β • basisVec F n 1

noncomputable def vecW (F : Type*) [Field F] (n : ℕ) (α β : F) : Fin n → F :=
  (-β) • basisVec F n 0 + (α - 1) • basisVec F n 1

noncomputable def vecU (F : Type*) [Field F] (n : ℕ) : Fin n → F :=
  basisVec F n 0 + basisVec F n 1 + basisVec F n 2 + basisVec F n 3

noncomputable def thetaScalar (F : Type*) [Field F] [Fintype F] : F :=
  if ringChar F = 2 then 1 else (((ringChar F - 1) / 2 : ℕ) : F)

noncomputable def matTuTheta (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Matrix (Fin n) (Fin n) F :=
  fun i j => thetaScalar F * vecU F n i * vecU F n j

noncomputable def matTAlphaBeta (F : Type*) [Field F] (n : ℕ) (α β : F) :
    Matrix (Fin n) (Fin n) F :=
  fun i j => (if i = j then 1 else 0)
    + (if i.val = 0 then vecV F n α β j else 0)
    + (if i.val = 1 then vecW F n α β j else 0)

def orthGroup (F : Type*) [Field F] (n : ℕ) :
    Set (Matrix (Fin n) (Fin n) F)ˣ :=
  {A | A.val * A.val.transpose = 1}

def genSet (F : Type*) [Field F] [Fintype F] (n : ℕ) (α β : F) :
    Set (Matrix (Fin n) (Fin n) F)ˣ :=
  {A | (∃ σ : Equiv.Perm (Fin n), A.val = σ.permMatrix F)
    ∨ A.val = matTAlphaBeta F n α β
    ∨ A.val = matTuTheta F n}

def calT (F : Type*) [Field F] [Fintype F] (n : ℕ) (α β : F) :
    Set (Matrix (Fin n) (Fin n) F)ˣ :=
  Subgroup.closure (genSet F n α β)

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F], ∀ (n : ℕ), 5 ≤ n →
    ∀ (α β : F), α ≠ 0 → β ≠ 0 → α ^ 2 + β ^ 2 = 1 →
      orthGroup F n = calT F n α β

end Audit.A3508s14
