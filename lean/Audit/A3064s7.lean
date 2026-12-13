import Mathlib

set_option autoImplicit false

namespace Audit.A3064s7

noncomputable def y1 (n k : ℕ) (lam : ℂ) : ℂ := iteratedDeriv n (fun t : ℂ => (lam * Complex.exp t + 1) ^ k / (Nat.factorial k : ℂ)) 0
def claim_1 : Prop := ∀ n : ℕ, ∀ k : ℕ, 0 < k → ∀ lam : ℂ, lam ≠ 0 → deriv (fun z : ℂ => y1 n k z) lam = ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℂ) * y1 j (k - 1) lam

end Audit.A3064s7
