import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3485s15

def muZ (n : ℕ) : ℤ := if Squarefree n then (-1 : ℤ) ^ n.primeFactors.card else 0
def claim_1 : Prop := ∀ (n d e : ℕ) (r s : ℤ), d ∣ n → e ∣ n →
  (∑ a ∈ (Finset.Icc 1 n).filter (fun a : ℕ => ((a : ℤ) ≡ r [ZMOD (d : ℤ)]) ∧ ((a : ℤ) ≡ s [ZMOD (e : ℤ)])), ∑ δ ∈ (Nat.gcd a n).divisors, muZ δ) =
  ∑ δ ∈ n.divisors, muZ δ * (((Finset.Icc 1 (n / δ)).filter (fun j : ℕ => (((δ : ℤ) * (j : ℤ)) ≡ r [ZMOD (d : ℤ)]) ∧ (((δ : ℤ) * (j : ℤ)) ≡ s [ZMOD (e : ℤ)]))).card : ℤ)

end Audit.A3485s15
