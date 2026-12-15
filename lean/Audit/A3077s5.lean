import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3077s5

def tuplesK (k n : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 n)).filter
    (fun a => Nat.Coprime (∏ i, a i) n ∧ Nat.Coprime (∑ i, a i) n)

def phiK (k n : ℕ) : ℕ :=
  (tuplesK k n).card

def tauN (n : ℕ) : ℕ :=
  n.divisors.card

def claim_1 : Prop :=
  ∀ (k n : ℕ),
    ∑ a ∈ tuplesK k n,
        Nat.gcd (((∑ i, (a i : ℤ)) - 1).natAbs) n
      = phiK k n * tauN n

end Audit.A3077s5
