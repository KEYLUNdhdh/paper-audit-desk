import Mathlib

set_option autoImplicit false

namespace Audit.A2883s7

abbrev BlockIdx (r : ℕ) : Type := Σ a : Fin r, Fin (r - a.1)
def claim_1 : Prop := ∀ r : ℕ, 1 ≤ r → Nat.card (BlockIdx r) = Nat.choose (r + 1) 2

end Audit.A2883s7
