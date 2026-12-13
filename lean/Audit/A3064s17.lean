import Mathlib

set_option autoImplicit false

namespace Audit.A3064s17

noncomputable def y2 : ℕ → ℕ → ℝ := fun n k => (1 / ((Nat.factorial (2 * k) : ℝ))) * ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℝ) * (2 : ℝ) ^ (k - j) * ∑ l ∈ Finset.range (j + 1), ((j.choose l : ℝ) * ((2 * (l : ℝ) - (j : ℝ)) ^ n)))
noncomputable def lucasOrd : ℝ → ℝ → ℕ → ℕ → ℝ := fun a b n k => ∑ p ∈ Finset.range (k + 1), ((k.choose p : ℝ) * (((p : ℝ) * a + ((k : ℝ) - (p : ℝ)) * b) ^ n))
def claim_1 : Prop := ∀ (n k : ℕ) (a b c : ℝ), a + b = 1 → a * b = -1 → (a - b) / 2 = c → c = Real.sqrt 5 / 2 → lucasOrd a b n k = ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℝ) * ((Nat.factorial (2 * j) : ℝ)) * (-2 : ℝ) ^ (k - j) * ∑ m ∈ Finset.range (n / 2 + 1), ((n.choose (2 * m) : ℝ) * c ^ (2 * m) * y2 m j * ((k : ℝ) / 2) ^ (n - 2 * m)))

end Audit.A3064s17
