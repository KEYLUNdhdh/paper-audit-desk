import Mathlib

set_option autoImplicit false

namespace Audit.A2892s80

def claim_1 : Prop :=
  ∀ (n n' h a b c d : ℤ),
    0 < h →
    n = h * n' →
    a * d - n' * b * c = 1 →
    ((a * c ≡ b * d [ZMOD h]) ↔
      ∃ ell : ℤ,
        IsCoprime ell h ∧
        a ≡ ell * d [ZMOD h] ∧
        b ≡ ell [ZMOD h])

end Audit.A2892s80
