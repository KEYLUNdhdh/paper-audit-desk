import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s2

noncomputable def y1 : ℕ → ℕ → ℂ → ℂ :=
  fun n k lam => ((Nat.factorial k : ℂ))⁻¹ *
    ∑ j ∈ Finset.range (k + 1),
      (Nat.choose k j : ℂ) * (j : ℂ) ^ n * lam ^ j

def claim_1 : Prop :=
  ∀ n k : ℕ, ∀ lam : ℂ,
    (k : ℂ) ^ n * lam ^ k =
      ∑ l ∈ Finset.range (k + 1),
        (-1 : ℂ) ^ (k - l) * (Nat.choose k l : ℂ) * (Nat.factorial l : ℂ) * y1 n l lam

end Audit.A3064s2
