import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s9

def Wt (F : Type) (ι : Type) [Zero F] [DecidableEq F] [Fintype ι] (c : ι → F) : ℕ :=
  (Finset.univ.filter fun j => c j ≠ 0).card
def HasMinDist (F : Type) (ι : Type) [Field F] [DecidableEq F] [Fintype ι] (C : Submodule F (ι → F)) (d : ℕ) : Prop :=
  (∀ c, c ∈ C → c ≠ 0 → d ≤ Wt F ι c) ∧ ∃ c, c ∈ C ∧ c ≠ 0 ∧ Wt F ι c = d
def IsLCD (F : Type) (ι : Type) [Field F] [Fintype ι] (C : Submodule F (ι → F)) : Prop :=
  ∀ x, x ∈ C → (∀ c, c ∈ C → ∑ j, x j * c j = 0) → x = 0
def claim_1 : Prop :=
  ∀ (p m q : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F],
    Nat.Prime p → 0 < m → q = p ^ m → Fintype.card F = q →
    ∀ n k : ℕ, 0 ≤ k → k ≤ n → n ≤ q + 1 →
      (p = 2 → 0 ≤ k ∧ k ≤ q - 2) →
      (Nat.Prime p → p ≠ 2 → 0 ≤ k ∧ k ≤ (q - 3) / 2) →
      (∃ C : Submodule F (Fin n → F),
        Module.finrank F C = k ∧ HasMinDist F (Fin n) C (n - k + 1) ∧ IsLCD F (Fin n) C) ∧
      (∃ C : Submodule F (Fin n → F),
        Module.finrank F C = n - k ∧ HasMinDist F (Fin n) C (k + 1) ∧ IsLCD F (Fin n) C)

end Audit.A3454s9
