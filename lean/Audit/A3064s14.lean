import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s14

noncomputable def y1v : ℕ → ℕ → ℂ → ℂ := fun n k lam => (1 / (Nat.factorial k : ℂ)) * ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) * (j : ℂ) ^ n * lam ^ j
noncomputable def claim_1 : Prop := ∀ (n k : ℕ) (lam : ℂ), ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℂ) * (-(k : ℂ)) ^ (n - j) * y1v j (2 * k) 1 = ((Nat.factorial k : ℂ) / (Nat.factorial (2 * k) : ℂ)) * ∑ j ∈ Finset.range (n + 1), (-1 : ℂ) ^ (n - j) * (Nat.choose n j : ℂ) * ∑ v ∈ Finset.range (k + 1), y1v j v 1 * y1v (n - j) (k - v) 1

end Audit.A3064s14
