import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s4

def RowSpace (F : Type) (ι : Type) (k : ℕ) [Field F] (M : Matrix (Fin k) ι F) : Submodule F (ι → F) :=
  Submodule.span F (Set.range fun i j => M i j)
def Wt (F : Type) (ι : Type) [Zero F] [DecidableEq F] [Fintype ι] (c : ι → F) : ℕ :=
  (Finset.univ.filter fun j => c j ≠ 0).card
def HasMinDist (F : Type) (ι : Type) [Field F] [DecidableEq F] [Fintype ι] (C : Submodule F (ι → F)) (d : ℕ) : Prop :=
  (∀ c, c ∈ C → c ≠ 0 → d ≤ Wt F ι c) ∧ ∃ c, c ∈ C ∧ c ≠ 0 ∧ Wt F ι c = d
def IsLCD (F : Type) (ι : Type) [Field F] [Fintype ι] (C : Submodule F (ι → F)) : Prop :=
  ∀ x, x ∈ C → (∀ c, c ∈ C → ∑ j, x j * c j = 0) → x = 0
def SpecSet (F : Type) (k : ℕ) [Field F] (A : Matrix (Fin k) (Fin k) F) : Set F :=
  { lam | ∃ v : Fin k → F, v ≠ 0 ∧ Matrix.mulVec A v = lam • v }
def claim_1 : Prop :=
  ∀ (p m q n k d r : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F],
    Nat.Prime p → 0 < m → q = p ^ m → Fintype.card F = q →
    n = k + r →
    ∀ (P : Matrix (Fin k) (Fin r) F) (alpha : F), alpha ≠ 0 →
      (Module.finrank F (RowSpace F (Fin k ⊕ Fin r) k (Matrix.fromCols 1 P)) = k ∧
        HasMinDist F (Fin k ⊕ Fin r) (RowSpace F (Fin k ⊕ Fin r) k (Matrix.fromCols 1 P)) d) →
      ((Module.finrank F (RowSpace F (Fin k ⊕ Fin r) k (Matrix.fromCols 1 (alpha • P))) = k ∧
        HasMinDist F (Fin k ⊕ Fin r) (RowSpace F (Fin k ⊕ Fin r) k (Matrix.fromCols 1 (alpha • P))) d ∧
        IsLCD F (Fin k ⊕ Fin r) (RowSpace F (Fin k ⊕ Fin r) k (Matrix.fromCols 1 (alpha • P)))) ↔
        (-1 / alpha ^ 2) ∉ SpecSet F k (P * Matrix.transpose P))

end Audit.A3454s4
