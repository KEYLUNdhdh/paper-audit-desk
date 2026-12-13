import Mathlib

set_option autoImplicit false

namespace Audit.A2601s12

def PsiB (B : ℝ) : Set ℕ := {b | 0 < b ∧ (Nat.totient b : ℝ) ≤ B}
def FB (B : ℝ) : Set ℚ := {q | ∃ a b : ℕ, b ∈ PsiB B ∧ 1 ≤ a ∧ a ≤ b ∧ Nat.gcd a b = 1 ∧ q = (a : ℚ) / (b : ℚ)}
def claim_1 : Prop := ∀ B : ℝ, 0 < B → ∀ b : ℕ, b ∈ PsiB B → {x : ℚ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ b ∧ x = (k : ℚ) / (b : ℚ)} ⊆ FB B

end Audit.A2601s12
