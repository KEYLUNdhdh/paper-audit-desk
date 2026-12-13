import Mathlib

set_option autoImplicit false

namespace Audit.A2706s17

def claim_1 : Prop :=
  ∀ (n a : ℕ) (modulus : ℕ) (modulus_pos : 0 < modulus),
    let representations : Finset ℕ :=
      (Finset.range (2 ^ n - 1)).filter
        (fun i => ((a + i) % modulus - i % modulus) % modulus = a % modulus)
    representations.card = 2 ^ n - 1

end Audit.A2706s17
