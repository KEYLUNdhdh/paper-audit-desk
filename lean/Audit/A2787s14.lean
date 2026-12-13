import Mathlib

set_option autoImplicit false

namespace Audit.A2787s14

def denum (a b n : ℕ) : ℕ :=
  (Finset.filter (fun xy : ℕ × ℕ => xy.1 * a + xy.2 * b = n)
    (Finset.range (n + 1) ×ˢ Finset.range (n + 1))).card

noncomputable def weighted (z : ℂ) (p a b : ℕ) : ℂ :=
  ∑' n : ℕ, if denum a b n ≤ p then z ^ n * (n : ℂ) else 0

def claim_1 : Prop :=
  ∀ z : ℂ, IsPrimitiveRoot z 5 →
    weighted z 2 7 5 =
      784 * z + 555 * z ^ 2 + 912 * z ^ 3 + 664 * z ^ 4 + 455

end Audit.A2787s14
