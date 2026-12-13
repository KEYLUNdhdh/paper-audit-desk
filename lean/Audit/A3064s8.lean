import Mathlib

set_option autoImplicit false

namespace Audit.A3064s8

noncomputable def y1 (n k : ℕ) (lam : ℂ) : ℂ := iteratedDeriv n (fun t : ℂ => (lam * Complex.exp t + 1) ^ k / (Nat.factorial k : ℂ)) 0
def claim_1 : Prop := ∀ n : ℕ, ∀ k : ℕ, 0 < k → ∀ lam : ℂ, lam ≠ 0 → lam * deriv (fun z : ℂ => y1 n k z) lam = (k : ℂ) * y1 n k lam - y1 n (k - 1) lam

end Audit.A3064s8
