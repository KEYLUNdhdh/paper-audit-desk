import Mathlib

set_option autoImplicit false

namespace Audit.A2823s24

def qbin (q s t : ℕ) : ℚ :=
  if t ≤ s then ∏ i ∈ Finset.range t, ((q : ℚ) ^ (s - i) - 1) / ((q : ℚ) ^ (i + 1) - 1) else 0
def claim_1 : Prop :=
  ∀ (q k m r : ℕ) (F : Type) [Field F] [Fintype F],
    (∃ p n : ℕ, Nat.Prime p ∧ n ≠ 0 ∧ q = p ^ n) → Fintype.card F = q →
    1 ≤ k → k ≤ m → 0 ≤ r → r ≤ k →
    (((Finset.univ.filter fun M : Matrix (Fin k) (Fin m) F => Matrix.rank M = r).card : ℚ)
      = qbin q m r * ∏ i ∈ Finset.range r, ((q : ℚ) ^ k - (q : ℚ) ^ i))

end Audit.A2823s24
