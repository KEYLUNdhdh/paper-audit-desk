import Mathlib

set_option autoImplicit false

namespace Audit.A3348s99

def vQ {F : Type} [Zero F] [DecidableEq F] (qN : ℕ) (b : F) : ℚ :=
  if b = 0 then (qN : ℚ) - 1 else -1

def R1Q (qN p k : ℕ) : ℚ :=
  - ((-1 : ℚ) ^ (k / p)) * (Nat.choose (qN / p - 1) (k / p) : ℚ)

def NQ {F : Type} [Field F] [DecidableEq F] (D : Finset F) (k : ℕ) (b : F) : ℚ :=
  ((D.powersetCard k).filter (fun S => ∑ x ∈ S, x = b)).card

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (p k : ℕ) [CharP F p]
    (b a2 : F),
    Nat.Prime p →
    2 < Fintype.card F →
    a2 ≠ 0 →
    (∀ (D : Finset F), D.Nonempty → ∀ bb : F,
      NQ D 0 bb = if bb = 0 then 1 else 0) ∧
    NQ (Finset.univ \ {0, a2}) k b =
      ∑ i ∈ Finset.range (k + 1),
        ((-1 : ℚ) ^ i) * NQ (Finset.univ \ {0}) (k - i)
          (b - (i : F) * a2) ∧
    (∑ i ∈ Finset.range (k + 1),
        ((-1 : ℚ) ^ i) * NQ (Finset.univ \ {0}) (k - i)
          (b - (i : F) * a2)) =
      ∑ i ∈ Finset.range (k + 1),
        ((-1 : ℚ) ^ i) *
          ((1 / (Fintype.card F : ℚ)) *
              (Nat.choose (Fintype.card F - 1) (k - i) : ℚ) -
            (1 / (Fintype.card F : ℚ)) *
              ((-1 : ℚ) ^ (k - i)) *
              vQ (Fintype.card F) (b - (i : F) * a2) *
              R1Q (Fintype.card F) p (k - i)) ∧
    (∑ i ∈ Finset.range (k + 1),
        ((-1 : ℚ) ^ i) *
          ((1 / (Fintype.card F : ℚ)) *
              (Nat.choose (Fintype.card F - 1) (k - i) : ℚ) -
            (1 / (Fintype.card F : ℚ)) *
              ((-1 : ℚ) ^ (k - i)) *
              vQ (Fintype.card F) (b - (i : F) * a2) *
              R1Q (Fintype.card F) p (k - i))) =
      (1 / (Fintype.card F : ℚ)) *
        (((-1 : ℚ) ^ k) *
            (∑ i ∈ Finset.range (k + 1),
              ((-1 : ℚ) ^ (k - i)) *
                (Nat.choose (Fintype.card F - 1) (k - i) : ℚ)) -
          ((-1 : ℚ) ^ k) *
            (∑ i ∈ Finset.range (k + 1),
              vQ (Fintype.card F) (b - (i : F) * a2) *
                R1Q (Fintype.card F) p (k - i))) ∧
    ((1 / (Fintype.card F : ℚ)) *
        (((-1 : ℚ) ^ k) *
            (∑ i ∈ Finset.range (k + 1),
              ((-1 : ℚ) ^ (k - i)) *
                (Nat.choose (Fintype.card F - 1) (k - i) : ℚ)) -
          ((-1 : ℚ) ^ k) *
            (∑ i ∈ Finset.range (k + 1),
              vQ (Fintype.card F) (b - (i : F) * a2) *
                R1Q (Fintype.card F) p (k - i)))) =
      (1 / (Fintype.card F : ℚ)) *
        (((-1 : ℚ) ^ k) *
            (∑ j ∈ Finset.range (k + 1),
              ((-1 : ℚ) ^ j) *
                (Nat.choose (Fintype.card F - 1) j : ℚ)) -
          ((-1 : ℚ) ^ k) *
            (∑ j ∈ Finset.range (k + 1),
              vQ (Fintype.card F)
                  (b - (k : F) * a2 + (j : F) * a2) *
                R1Q (Fintype.card F) p j)) ∧
    ((1 / (Fintype.card F : ℚ)) *
        (((-1 : ℚ) ^ k) *
            (∑ j ∈ Finset.range (k + 1),
              ((-1 : ℚ) ^ j) *
                (Nat.choose (Fintype.card F - 1) j : ℚ)) -
          ((-1 : ℚ) ^ k) *
            (∑ j ∈ Finset.range (k + 1),
              vQ (Fintype.card F)
                  (b - (k : F) * a2 + (j : F) * a2) *
                R1Q (Fintype.card F) p j))) =
      (1 / (Fintype.card F : ℚ)) *
        ((Nat.choose (Fintype.card F - 2) k : ℚ) -
          ((-1 : ℚ) ^ k) *
            (∑ j ∈ Finset.range (k + 1),
              vQ (Fintype.card F)
                  (b - (k : F) * a2 + (j : F) * a2) *
                R1Q (Fintype.card F) p j))

end Audit.A3348s99
