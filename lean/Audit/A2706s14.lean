import Mathlib

set_option autoImplicit false

namespace Audit.A2706s14

def claim_1 : Prop :=
  ∀ (q n m : ℕ) (modulus : ℕ) (modulus_pos : 0 < modulus)
    (multiply : Fin modulus → Fin modulus) (x : Fin modulus),
    (q * x.val) % modulus = (multiply x).val

end Audit.A2706s14
