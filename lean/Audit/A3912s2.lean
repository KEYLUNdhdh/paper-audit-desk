import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3912s2

def claim_1 : Prop :=
  ∀ p : ℕ,
    Nat.Prime p →
    Odd p →
    p % 3 = 2 →
    ∃ x : ZMod p,
      x ^ 2 =
        2 * Matrix.det (Matrix.of fun i j : Fin (p - 1) =>
          (((i.val + 1 : ℕ) : ZMod p) ^ 2
            - ((i.val + 1 : ℕ) : ZMod p) * ((j.val + 1 : ℕ) : ZMod p)
            + ((j.val + 1 : ℕ) : ZMod p) ^ 2)⁻¹)

end Audit.A3912s2
