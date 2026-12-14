import Mathlib

set_option autoImplicit false

namespace Audit.A3348s95

def fallingQ (x : ℚ) (k : ℕ) : ℚ :=
  ∏ i ∈ Finset.range k, (x - (i : ℚ))
def Mcount {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (D : Finset F) (k : ℕ) (b : F) : ℕ :=
  (Finset.univ.filter (fun x : Fin k → F =>
    (∀ i, x i ∈ D) ∧ (∀ i j, i ≠ j → x i ≠ x j) ∧ (∑ i, x i) = b)).card
def starFinset {F : Type} [Field F] [Fintype F] [DecidableEq F] : Finset F :=
  Finset.univ.erase 0
def dFun {F : Type} [Field F] [Fintype F] [DecidableEq F] (k : ℕ) : ℚ :=
  if k = 0 then -1 else
    (Mcount starFinset k (1 : F) : ℚ) - (Mcount starFinset k (0 : F) : ℚ)
def claim_1 : Prop :=
  ∀ (p q k : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F],
    Nat.Prime p → CharP F p → Fintype.card F = q → q = p →
    1 ≤ k → k ≤ q - 1 →
    dFun (F := F) k = (-1 : ℚ) ^ (k - 1) * (Nat.factorial k : ℚ) ∧
    fallingQ 0 0 = 1

end Audit.A3348s95
