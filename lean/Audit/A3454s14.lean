import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s14

def hamWeight {ι : Type*} {F : Type*} [Zero F] [DecidableEq F] [Fintype ι] (v : ι → F) : ℕ :=
  (Finset.univ.filter fun i => v i ≠ 0).card
def isEuclLCD {ι : Type*} {F : Type*} [Field F] [Fintype ι] (C : Submodule F (ι → F)) : Prop :=
  ∀ v ∈ C, (∀ c ∈ C, ∑ i, v i * c i = 0) → v = 0
def existsLCDMDS {F : Type*} [Field F] [Fintype F] [DecidableEq F] (n k d : ℕ) : Prop :=
  ∃ C : Submodule F (Fin n → F), Module.finrank F C = k ∧
    (∀ v ∈ C, v ≠ 0 → d ≤ hamWeight v) ∧ isEuclLCD C
def claim_1 : Prop :=
  ∀ (p m : ℕ), Nat.Prime p → 0 < m → 3 < p ^ m →
  ∀ F : Type*, ∀ (_ : Field F) (_ : Fintype F) (_ : DecidableEq F),
    Fintype.card F = p ^ m →
  ∀ k n : ℤ, 0 ≤ k → k ≤ n →
    (n ≤ (p ^ m : ℤ) ∨
      (∃ mm : ℕ, 0 < mm ∧ (p ^ m : ℤ) = 2 ^ mm ∧ n = (p ^ m : ℤ) + 2 ∧
        (k = 3 ∨ k = (p ^ m : ℤ) - 1))) →
    ∃ kk nn : ℕ, (kk : ℤ) = k ∧ (nn : ℤ) = n ∧
      existsLCDMDS (F := F) nn kk (nn + 1 - kk)

end Audit.A3454s14
