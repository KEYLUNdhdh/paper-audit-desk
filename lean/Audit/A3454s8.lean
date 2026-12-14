import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s8

def RowSpace (F : Type) (ι : Type) (k : ℕ) [Field F] (M : Matrix (Fin k) ι F) : Submodule F (ι → F) :=
  Submodule.span F (Set.range fun i j => M i j)
def Wt (F : Type) (ι : Type) [Zero F] [DecidableEq F] [Fintype ι] (c : ι → F) : ℕ :=
  (Finset.univ.filter fun j => c j ≠ 0).card
def HasMinDist (F : Type) (ι : Type) [Field F] [DecidableEq F] [Fintype ι] (C : Submodule F (ι → F)) (d : ℕ) : Prop :=
  (∀ c, c ∈ C → c ≠ 0 → d ≤ Wt F ι c) ∧ ∃ c, c ∈ C ∧ c ≠ 0 ∧ Wt F ι c = d
def IsLCD (F : Type) (ι : Type) [Field F] [Fintype ι] (C : Submodule F (ι → F)) : Prop :=
  ∀ x, x ∈ C → (∀ c, c ∈ C → ∑ j, x j * c j = 0) → x = 0
def IsSelfOrth (F : Type) (ι : Type) [Field F] [Fintype ι] (C : Submodule F (ι → F)) : Prop :=
  ∀ c, c ∈ C → ∀ e, e ∈ C → ∑ j, c j * e j = 0
def claim_1 : Prop :=
  ∀ (p m q n k d r : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F],
    Nat.Prime p → 0 < m → q = p ^ m → Fintype.card F = q →
    n = k + r →
    ∀ (P : Matrix (Fin k) (Fin r) F),
      (Module.finrank F (RowSpace F (Fin k ⊕ Fin r) k (Matrix.fromCols 1 P)) = k ∧
        HasMinDist F (Fin k ⊕ Fin r) (RowSpace F (Fin k ⊕ Fin r) k (Matrix.fromCols 1 P)) d ∧
        IsSelfOrth F (Fin k ⊕ Fin r) (RowSpace F (Fin k ⊕ Fin r) k (Matrix.fromCols 1 P))) →
      ∀ alpha : F, alpha ≠ 0 → alpha ≠ 1 → alpha ≠ -1 →
        Module.finrank F (RowSpace F (Fin k ⊕ Fin r) k (Matrix.fromCols 1 (alpha • P))) = k ∧
        HasMinDist F (Fin k ⊕ Fin r) (RowSpace F (Fin k ⊕ Fin r) k (Matrix.fromCols 1 (alpha • P))) d ∧
        IsLCD F (Fin k ⊕ Fin r) (RowSpace F (Fin k ⊕ Fin r) k (Matrix.fromCols 1 (alpha • P)))

end Audit.A3454s8
