import Mathlib

set_option autoImplicit false

namespace Audit.A3348s94

def fallingQ (x : ℚ) (k : ℕ) : ℚ :=
  ∏ i ∈ Finset.range k, (x - (i : ℚ))
def genBinom (x : ℚ) (k : ℕ) : ℚ :=
  fallingQ x k / (Nat.factorial k : ℚ)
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
  ∀ (p q k n m : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F],
    Nat.Prime p → CharP F p → Fintype.card F = q → 2 ≤ k →
    k = n * p + m → m < p →
    dFun (F := F) k / (Nat.factorial k : ℚ) =
      (-1 : ℚ) ^ (n * (p - 1) + m + 1) *
        ∏ i ∈ Finset.Icc 1 n, (((q : ℚ) - (i : ℚ) * (p : ℚ)) / ((i : ℚ) * (p : ℚ))) ∧
    (-1 : ℚ) ^ (n * (p - 1) + m + 1) *
        ∏ i ∈ Finset.Icc 1 n, (((q : ℚ) - (i : ℚ) * (p : ℚ)) / ((i : ℚ) * (p : ℚ))) =
      (-1 : ℚ) ^ (n * (p - 1) + m + 1) *
        ((∏ i ∈ Finset.Icc 1 n, ((q : ℚ) / (p : ℚ) - (i : ℚ))) /
          (Nat.factorial n : ℚ)) ∧
    (-1 : ℚ) ^ (n * (p - 1) + m + 1) *
        ((∏ i ∈ Finset.Icc 1 n, ((q : ℚ) / (p : ℚ) - (i : ℚ))) /
          (Nat.factorial n : ℚ)) =
      -(-1 : ℚ) ^ (k + n) * genBinom ((q : ℚ) / (p : ℚ) - 1) n

end Audit.A3348s94
