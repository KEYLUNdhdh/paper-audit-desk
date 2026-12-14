import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s16

def chainSum (n : ℕ) (x : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.range n, x i * x (i + 1)
def inFixedRange (lo hi v : ℤ) : Prop :=
  lo ≤ v ∧ v ≤ hi ∧ (v - lo) % 4 = 0
def attainBoth (n : ℕ) (a b lo hi : ℤ) : Prop :=
  (∀ x : ℕ → ℤ,
    (∀ i : ℕ, i ≤ n → x i = 1 ∨ x i = -1) → x 0 = a → x n = b →
    inFixedRange lo hi (chainSum n x)) ∧
  (∀ v : ℤ, inFixedRange lo hi v →
    ∃ x : ℕ → ℤ,
      (∀ i : ℕ, i ≤ n → x i = 1 ∨ x i = -1) ∧ x 0 = a ∧ x n = b ∧ chainSum n x = v)
def claim_1 : Prop :=
  ∀ (n : ℕ) (a b : ℤ),
    1 ≤ n → (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
    ((a = b ∧ Even n → attainBoth n a b (-(n : ℤ)) (n : ℤ)) ∧
     (a = b ∧ Odd n → attainBoth n a b (-((n : ℤ) - 2)) (n : ℤ)) ∧
     (a ≠ b ∧ Even n → attainBoth n a b (-((n : ℤ) - 2)) ((n : ℤ) - 2)) ∧
     (a ≠ b ∧ Odd n → attainBoth n a b (-(n : ℤ)) ((n : ℤ) - 2)))

end Audit.A3489s16
