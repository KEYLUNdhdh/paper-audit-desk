import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s4

noncomputable def y1v : ℕ → ℕ → ℂ → ℂ := fun n k lam => (1 / (Nat.factorial k : ℂ)) * ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) * (j : ℂ) ^ n * lam ^ j
noncomputable def S2lam : ℕ → ℕ → ℂ → ℂ := fun n v lam => (1 / (Nat.factorial v : ℂ)) * ∑ j ∈ Finset.range (v + 1), (Nat.choose v j : ℂ) * (-1 : ℂ) ^ (v - j) * lam ^ j * (j : ℂ) ^ n
noncomputable def arrLam : ℕ → ℕ → ℂ → ℂ → ℂ := fun n v x lam => (1 / (Nat.factorial v : ℂ)) * ∑ j ∈ Finset.range (v + 1), (Nat.choose v j : ℂ) * (-1 : ℂ) ^ (v - j) * lam ^ j * (x + (j : ℂ)) ^ n
noncomputable def claim_1 : Prop := ∀ (n k : ℕ) (lam : ℂ), S2lam n k (lam ^ 3) = ∑ l ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1), (Nat.choose n l : ℂ) * (Nat.choose k j : ℂ) * (lam ^ (2 * k - 2 * j) * (Nat.factorial j : ℂ) / (3 : ℂ) ^ n) * y1v l j lam * arrLam (n - l) k ((2 * k - 2 * j : ℕ) : ℂ) lam

end Audit.A3064s4
