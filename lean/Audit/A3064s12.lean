import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s12

noncomputable def y2fn (n k : ℕ) (lam : ℂ) : ℂ :=
  iteratedDeriv n (fun t : ℂ => (lam * Complex.exp t + lam⁻¹ * Complex.exp (-t) + 2) ^ k / (Nat.factorial (2 * k) : ℂ)) 0
def claim_1 : Prop :=
  ∀ n k : ℕ,
    y2fn n k 1 =
      (1 / (Nat.factorial (2 * k) : ℂ)) *
        ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℂ) * (2 : ℂ) ^ (k - j) *
            ∑ l ∈ Finset.range (j + 1),
              (Nat.choose j l : ℂ) * (((2 * (l : ℤ) - (j : ℤ)) : ℂ) ^ n)

end Audit.A3064s12
