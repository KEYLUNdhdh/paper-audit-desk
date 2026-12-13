import Mathlib

set_option autoImplicit false

namespace Audit.A2883s1

def claim_1 : Prop :=
  ∀ n : ℕ, ∀ k : ℤ,
    Int.ofNat (Nat.choose n k.toNat) =
      Int.ofNat (Nat.choose n (n - k).toNat)

end Audit.A2883s1
