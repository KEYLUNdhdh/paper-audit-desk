import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s8

noncomputable def y1v : ℕ → ℕ → ℂ → ℂ := fun n k lam => (1 / (Nat.factorial k : ℂ)) * ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) * (j : ℂ) ^ n * lam ^ j
noncomputable def claim_1 : Prop := ∀ (n k : ℕ) (lam : ℂ), 1 ≤ k → lam * deriv (fun z => y1v n k z) lam = (k : ℂ) * y1v n k lam - y1v n (k - 1) lam

end Audit.A3064s8
