import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3077s4

def tuplesK (k n : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 n)).filter
    (fun a => Nat.Coprime (∏ i, a i) n ∧ Nat.Coprime (∑ i, a i) n)

def phiK (k n : ℕ) : ℕ :=
  (tuplesK k n).card

def muQ (n : ℕ) : ℚ :=
  ((ArithmeticFunction.moebius n : ℤ) : ℚ)

def muConv (f : ℕ → ℚ) (d : ℕ) : ℚ :=
  ∑ e ∈ d.divisors, muQ e * f (d / e)

def claim_1 : Prop :=
  ∀ (k n : ℕ) (f : ℕ → ℚ),
    ∑ a ∈ tuplesK k n,
        f (Nat.gcd (((∑ i, (a i : ℤ)) - 1).natAbs) n)
      = (phiK k n : ℚ) *
          ∑ d ∈ n.divisors, muConv f d / (Nat.totient d : ℚ)

end Audit.A3077s4
