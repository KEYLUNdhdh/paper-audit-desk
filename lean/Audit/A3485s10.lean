import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3485s10

def claim_1 : Prop :=
  ∀ n : ℕ,
    (∑ a ∈ (Finset.Icc 1 n).filter (fun a => Nat.Coprime a n), Nat.gcd (a - 1) n)
      = Nat.totient n * (∑ d ∈ n.divisors, 1)

end Audit.A3485s10
