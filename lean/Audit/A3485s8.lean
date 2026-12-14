import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3485s8

def multiGcd : (k : ℕ) → (Fin k → ℕ) → ℕ
  | 0, _ => 0
  | k + 1, b => Nat.gcd (b 0) (multiGcd k (fun i => b i.succ))

def sigmaK (k t : ℕ) : ℕ :=
  ∑ e ∈ t.divisors, e ^ k

def claim_1 : Prop :=
  ∀ (n k : ℕ) (χ : DirichletCharacter ℂ n) (d : ℕ),
    d = χ.conductor → d ∣ n → ∀ (w : Fin k → ℤ),
    (∑ a ∈ Finset.Icc 1 n,
      ∑ b ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 n),
        ((Nat.gcd (Nat.gcd (a - 1) n) (multiGcd k b) : ℕ) : ℂ) * χ (a : ZMod n) *
          ∏ l : Fin k, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (w l : ℂ) * (b l : ℂ) / (n : ℂ)))
    = (Nat.totient n : ℂ) *
        (sigmaK k (Nat.gcd (n / d) (multiGcd k (fun l => Int.natAbs (w l)))) : ℂ)

end Audit.A3485s8
