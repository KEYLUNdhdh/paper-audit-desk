import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3538s12

def lenZ (n : ℕ) : ℤ := (Nat.digits 10 n).length
def rev10 (n : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 n).reverse
def iotaZ (a : ℕ) : ℤ := if 1 < a then (a : ℤ) else 0
def vZ (n : ℕ) : ℤ := ∑ d ∈ n.factorization.support, ((d : ℤ) + iotaZ (n.factorization d))
def claim_1 : Prop :=
  ∀ (m p f q β ℓ : ℕ),
    4 ≤ m →
    Nat.Prime p →
    ¬ 10 ∣ p →
    p ≠ rev10 p →
    vZ p = vZ (rev10 p) →
    (p : ℤ) = vZ p →
    lenZ p = (m : ℤ) + 1 →
    10 ^ m + 3 ≤ p →
    p ≤ 10 ^ (m + 1) - 3 →
    p < rev10 p →
    ¬ Nat.Prime (rev10 p) →
    1 < rev10 p →
    rev10 p = f * q ^ β →
    Nat.Prime q →
    1 ≤ β →
    1 ≤ f →
    q ^ β ∣ rev10 p →
    ¬ q ^ (β + 1) ∣ rev10 p →
    (∀ d : ℕ, Nat.Prime d → d ∣ rev10 p → d ≤ q) →
    lenZ q = (ℓ : ℤ) →
    ((β : ℝ) ≤ Real.logb 2 ((10 ^ (m + 1) - 1 : ℕ) : ℝ) ∧
      Real.logb 2 ((10 ^ (m + 1) - 1 : ℕ) : ℝ) < (10 ^ (m - 1) : ℕ))

end Audit.A3538s12
