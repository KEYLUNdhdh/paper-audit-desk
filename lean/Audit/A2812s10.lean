import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2812s10

def denumerant2 (n a b : ℕ) : ℕ :=
  (Finset.filter (fun xy : ℕ × ℕ => xy.1 * a + xy.2 * b = n)
    ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)))).card

noncomputable def weightedSum2 (lam : ℂ) (p a b : ℕ) : ℂ :=
  ∑' n : ℕ, if denumerant2 n a b ≤ p then lam ^ n * (n : ℂ) else 0

noncomputable def zeta5 : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 5)

def claim_1 : Prop :=
  (∀ (a b p : ℕ) (lam : ℂ),
    0 < a → 0 < b → Nat.gcd a b = 1 → lam ≠ 1 → lam ^ a ≠ 1 → lam ^ b = 1 →
    weightedSum2 lam p a b =
      (1 / (lam ^ a - 1) *
        ∑ i ∈ Finset.range a, (b * (p * a + i) : ℂ) * lam ^ (b * (p * a + i)) -
       a * lam ^ a / (lam ^ a - 1) ^ 2 *
        ∑ i ∈ Finset.range a, lam ^ (b * (p * a + i))) +
      lam / (lam - 1) ^ 2 ∧
    weightedSum2 lam p a b =
      (1 / (lam ^ a - 1) *
        ∑ i ∈ Finset.range a, (b * (p * a + i) : ℂ) -
       (a : ℂ) ^ 2 * lam ^ a / (lam ^ a - 1) ^ 2) +
      lam / (lam - 1) ^ 2 ∧
    weightedSum2 lam p a b =
      (a : ℂ) * b * ((2 * (p : ℂ) + 1) * a - 1) / (2 * (lam ^ a - 1)) -
       (a : ℂ) ^ 2 * lam ^ a / (lam ^ a - 1) ^ 2 +
       lam / (lam - 1) ^ 2) ∧
  weightedSum2 zeta5 0 7 5 =
    34 * zeta5 + 2 * zeta5 ^ 2 + 65 * zeta5 ^ 3 + 13 * zeta5 ^ 4 ∧
  weightedSum2 zeta5 1 7 5 =
    286 * zeta5 + 156 * zeta5 ^ 2 + 366 * zeta5 ^ 3 + 216 * zeta5 ^ 4 + 105 ∧
  weightedSum2 zeta5 2 7 5 =
    784 * zeta5 + 555 * zeta5 ^ 2 + 912 * zeta5 ^ 3 + 664 * zeta5 ^ 4 + 455 ∧
  weightedSum2 zeta5 3 7 5 =
    1525 * zeta5 + 1199 * zeta5 ^ 2 + 1703 * zeta5 ^ 3 + 1357 * zeta5 ^ 4 + 1050 ∧
  weightedSum2 zeta5 4 7 5 =
    2512 * zeta5 + 2088 * zeta5 ^ 2 + 2739 * zeta5 ^ 3 + 2295 * zeta5 ^ 4 + 1890 ∧
  weightedSum2 zeta5 5 7 5 =
    3744 * zeta5 + 3222 * zeta5 ^ 2 + 4020 * zeta5 ^ 3 + 3478 * zeta5 ^ 4 + 2975

end Audit.A2812s10
