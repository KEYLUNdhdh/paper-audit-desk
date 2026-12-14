import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3485s8

def sigmaK (k t : ℕ) : ℕ :=
  Finset.sum t.divisors fun e => e ^ k

def bigGcdB {k : ℕ} (b : Fin k → ℕ) (m : ℕ) : ℕ :=
  ((List.finRange k).map b).foldr Nat.gcd m

def bigGcdW {k : ℕ} (w : Fin k → ℤ) (m : ℕ) : ℕ :=
  ((List.finRange k).map fun i => Int.natAbs (w i)).foldr Nat.gcd m

def IsDirichletCharModConductor (n d : ℕ) (χ : ℕ → ℂ) : Prop :=
  d ∣ n ∧
  (∀ a b : ℕ, χ (a * b) = χ a * χ b) ∧
  (∀ a : ℕ, ¬ Nat.Coprime a n → χ a = 0) ∧
  (∀ a b : ℕ, a % n = b % n → χ a = χ b) ∧
  (∀ a b : ℕ, Nat.Coprime a n → Nat.Coprime b n → a % d = b % d → χ a = χ b) ∧
  (∀ d' : ℕ, 0 < d' → d' ∣ n →
    (∀ a b : ℕ, Nat.Coprime a n → Nat.Coprime b n → a % d' = b % d' → χ a = χ b) → d ≤ d')

def claim_1 : Prop :=
  ∀ (n k d : ℕ) (χ : ℕ → ℂ) (w : Fin k → ℤ),
    0 < n →
    d ∣ n →
    IsDirichletCharModConductor n d χ →
    (Finset.sum (Finset.Icc 1 n) fun a =>
      Finset.sum (Fintype.piFinset fun _ => Finset.Icc 1 n) fun b =>
        ((Nat.gcd (a - 1) (bigGcdB b n) : ℕ) : ℂ) * χ a *
          Finset.prod Finset.univ fun i =>
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (w i : ℂ) * ((b i : ℕ) : ℂ) / (n : ℂ)))
    =
    (Nat.totient n : ℂ) *
      ((sigmaK k (bigGcdW w (n / d)) : ℕ) : ℂ)

end Audit.A3485s8
