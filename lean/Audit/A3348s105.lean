import Mathlib

set_option autoImplicit false

namespace Audit.A3348s105

noncomputable def genChoose (x : ℚ) (k : ℕ) : ℚ :=
  (∏ i ∈ Finset.range k, (x - (i : ℚ))) / (Nat.factorial k : ℚ)
def claim_1 : Prop :=
  ∀ (p q k : ℕ), Nat.Prime p → p ∣ k → k ≠ 0 → (p : ℚ) ≠ 0 →
    ((q : ℚ) - 2 * (k : ℚ)) / (k : ℚ) * ((Nat.choose (q - 1) (k - 1) : ℕ) : ℚ)
      - ((q : ℚ) - 1) * (((q : ℚ) / (p : ℚ) - (2 * (k : ℚ)) / (p : ℚ)) / ((k : ℚ) / (p : ℚ)))
        * genChoose ((q : ℚ) / (p : ℚ) - 1) (k / p - 1)
    = ((q : ℚ) - 2 * (k : ℚ)) / (k : ℚ)
      * (((Nat.choose (q - 1) (k - 1) : ℕ) : ℚ)
        - ((q : ℚ) - 1) * genChoose ((q : ℚ) / (p : ℚ) - 1) (k / p - 1))

end Audit.A3348s105
