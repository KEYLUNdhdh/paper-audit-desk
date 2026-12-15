import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3077s4

def MenonTuples (k n : ℕ) : Finset (Fin k → Fin (n + 1)) :=
  Finset.univ.filter fun a =>
    (∀ i, 1 ≤ (a i).val) ∧
    Nat.gcd (∏ i, (a i).val) n = 1 ∧
    Nat.gcd (∑ i, (a i).val) n = 1

def phiK (k n : ℕ) : ℕ :=
  (MenonTuples k n).card

def mobiusQ (n : ℕ) : ℚ :=
  (ArithmeticFunction.moebius n : ℚ)

def convMuF (f : ℕ → ℚ) (d : ℕ) : ℚ :=
  ∑ e ∈ d.divisors, mobiusQ e * f (d / e)

def claim_1 : Prop :=
  ∀ (f : ℕ → ℚ) (k n : ℕ),
    (∑ a ∈ MenonTuples k n, f (Nat.gcd ((∑ i, (a i).val) - 1) n)) =
      (phiK k n : ℚ) * ∑ d ∈ n.divisors, convMuF f d / (Nat.totient d : ℚ)

end Audit.A3077s4
