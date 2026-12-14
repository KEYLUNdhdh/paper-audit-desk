import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774s10

def claim_1 : Prop :=
  ∀ (p : ℕ) (n : ℕ) (F : Type*) [Field F] [Fintype F],
  Nat.Prime p → Odd p → n ≥ 1 → Nat.card F = p ^ n →
  let d : ℕ := (p ^ n + 1) / 2
  let q : ℕ := p ^ n
  ∀ (c : F),
  c ≠ 0 → c ≠ 1 → c ≠ (-1 : F) →
  (¬ ∃ y : F, y ≠ 0 ∧ y ^ 2 = (-1 : F)) →
  (∃ y : F, y ≠ 0 ∧ y ^ 2 = (1 : F) - c ^ 2) →
  let a : ℤ := (Nat.card {xy : F × F // xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - c ^ 2)} : ℤ) - (q : ℤ)
  let ω₀ : ℕ := Nat.card {b : F // Nat.card {x : F // (x + 1) ^ d - c * x ^ d = b} = 0}
  let ω₁ : ℕ := Nat.card {b : F // Nat.card {x : F // (x + 1) ^ d - c * x ^ d = b} = 1}
  let ω₂ : ℕ := Nat.card {b : F // Nat.card {x : F // (x + 1) ^ d - c * x ^ d = b} = 2}
  ((ω₀ : ℚ) * 8 = (3 * q : ℚ) + (a : ℚ) - 3) ∧
  ((ω₁ : ℚ) * 4 = (q : ℚ) - (a : ℚ) + 1) ∧
  ((ω₂ : ℚ) * 8 = (3 * q : ℚ) + (a : ℚ) + 1)

end Audit.A3774s10
