import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3385s1

def natPowRat (a m : ℕ) : ℚ := (a : ℚ) ^ m

def factorialRat (m : ℕ) : ℚ := (Nat.factorial m : ℚ)

def bijectionProbability (m : ℕ) : ℚ :=
  factorialRat m / natPowRat m m

def multinomial (m : ℕ) (s : ℕ) (ks : Fin s → ℕ) : ℚ :=
  factorialRat m / ∏ i : Fin s, factorialRat (ks i)

def splitProbability (m s : ℕ) (ks : Fin s → ℕ) : ℚ :=
  (1 / natPowRat m m) * multinomial m s ks *
    ∏ i : Fin s, natPowRat (ks i) (ks i)

def partBijectionProbability (s : ℕ) (ks : Fin s → ℕ) : ℚ :=
  ∏ i : Fin s,
    factorialRat (ks i) / natPowRat (ks i) (ks i)

def claim_1 : Prop :=
  ∀ (m s : ℕ) (X : Finset ℕ) (ks : Fin s → ℕ),
    0 < m ∧ 0 < s ∧ X.card = m ∧
      (∀ i : Fin s, 0 < ks i) ∧ (∑ i : Fin s, ks i = m) →
      bijectionProbability m =
        splitProbability m s ks * partBijectionProbability s ks

end Audit.A3385s1
