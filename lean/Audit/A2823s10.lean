import Mathlib

set_option autoImplicit false

namespace Audit.A2823s10

def gauss (q : ℕ) (s t : ℤ) : ℚ :=
  if s < 0 ∨ t < 0 ∨ t > s then 0
  else ∏ i ∈ Finset.range t.toNat, (((q : ℚ) ^ (s - i + 1).toNat - 1) / ((q : ℚ) ^ (i + 1) - 1))
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (q k : ℕ),
    Fintype.card F = q →
    (∃ p n : ℕ, Nat.Prime p ∧ 0 < n ∧ q = p ^ n) →
    0 < k →
    ∀ t s : ℕ, t ≤ k → s ≤ k →
    ∀ X : Submodule F (Fin k → F), Module.finrank F X = t →
      ((Nat.card {U : Submodule F (Fin k → F) // X ≤ U ∧ Module.finrank F U = s} : ℕ) : ℚ) =
        gauss q ((k : ℤ) - t) ((s : ℤ) - t)

end Audit.A2823s10
