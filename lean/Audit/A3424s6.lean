import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3424s6

def delta2 (q m : Nat) : Nat :=
  (q - 1) * q ^ (m - 1) - 1 - q ^ ((m - 1) / 2)

structure TheoremData (q m : Nat) where
  K : Type
  field : Field K
  finite : Fintype K
  char : CharP K q
  card : Fintype.card K = q ^ m
  trace : K → ZMod q
  eta : ZMod q → ZMod q
  etaPrime : K → ZMod q
  iota : ZMod q
  minimumWeight : Nat
  minimumWeightCodewords : Set (K × K)

def oddEquation (q m : Nat) (D : TheoremData q m) (a b x : D.K) : Prop :=
  letI : Field D.K := D.field
  a ^ (q ^ ((m + 1) / 2)) * x ^ q + a * x +
      b ^ (q ^ ((m + 1) / 2)) = 0

def uniqueOddSolution (q m : Nat) (D : TheoremData q m) (a b : D.K) : Prop :=
  ∃! x : D.K, oddEquation q m D a b x

def oddCodewordsOne (q m : Nat) (D : TheoremData q m) : Set (D.K × D.K) :=
  letI : Field D.K := D.field
  {w : D.K × D.K |
    ∃ a b : D.K,
      w = (a, b) ∧
      a * b ≠ 0 ∧
      uniqueOddSolution q m D a b ∧
      ∃ x : D.K,
        oddEquation q m D a b x ∧
        D.etaPrime (-a) *
            D.eta (D.trace (a * x ^ (1 + q ^ ((m + 1) / 2)))) = 1}

def oddCodewordsThree (q m : Nat) (D : TheoremData q m) : Set (D.K × D.K) :=
  letI : Field D.K := D.field
  {w : D.K × D.K |
    ∃ a b : D.K,
      w = (a, b) ∧
      a * b ≠ 0 ∧
      uniqueOddSolution q m D a b ∧
      ∃ x : D.K,
        oddEquation q m D a b x ∧
        D.iota ^ (3 * m + 1) *
            D.etaPrime (-a) *
            D.eta (D.trace (a * x ^ (1 + q ^ ((m + 1) / 2)))) = 1}

def evenCodewords (q m : Nat) (D : TheoremData q m) : Set (D.K × D.K) :=
  letI : Field D.K := D.field
  {w : D.K × D.K |
    ∃ a b : D.K,
      w = (a, b) ∧
      a ^ (q ^ (m / 2)) + a ≠ 0 ∧
      b ≠ 0 ∧
      D.trace (a * b ^ (1 + q ^ (m / 2)) /
        (a ^ (q ^ (m / 2)) + a) ^ 2) ≠ 0}

def claim_1 : Prop :=
  ∀ q m : Nat,
    q.Prime ∧
    q % 2 = 1 ∧
    4 ≤ m →
    ∀ D : TheoremData q m,
      D.minimumWeight = delta2 q m + 1 ∧
      (m % 2 = 1 →
        (q % 4 = 1 →
          D.minimumWeightCodewords = oddCodewordsOne q m D) ∧
        (q % 4 = 3 →
          D.minimumWeightCodewords = oddCodewordsThree q m D)) ∧
      (m % 2 = 0 →
        D.minimumWeightCodewords = evenCodewords q m D)

end Audit.A3424s6
