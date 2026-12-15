import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3077s5

def MenonTuples (k n : ℕ) : Finset (Fin k → Fin (n + 1)) :=
  Finset.univ.filter fun a =>
    (∀ i, 1 ≤ (a i).val) ∧
    Nat.gcd (∏ i, (a i).val) n = 1 ∧
    Nat.gcd (∑ i, (a i).val) n = 1

def phiK (k n : ℕ) : ℕ :=
  (MenonTuples k n).card

def tauN (n : ℕ) : ℕ :=
  n.divisors.card

def claim_1 : Prop :=
  ∀ (k n : ℕ),
    (∑ a ∈ MenonTuples k n, Nat.gcd ((∑ i, (a i).val) - 1) n) =
      phiK k n * tauN n

end Audit.A3077s5
