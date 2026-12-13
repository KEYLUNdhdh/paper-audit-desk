import Mathlib

set_option autoImplicit false

namespace Audit.A2706s13

def claim_1 : Prop :=
  ∀ (q n m : ℕ) (modulus : ℕ) (modulus_pos : 0 < modulus)
    (shift : Fin modulus → Fin modulus) (x : Fin modulus),
    (x.val + 1) % modulus = (shift x).val

end Audit.A2706s13
