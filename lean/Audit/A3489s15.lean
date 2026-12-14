import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s15

def chainSum (n : ℕ) (x : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.range n, x i * x (i + 1)
def inFreeRange (n : ℕ) (v : ℤ) : Prop :=
  -(n : ℤ) ≤ v ∧ v ≤ (n : ℤ) ∧ (v + (n : ℤ)) % 2 = 0
def claim_1 : Prop :=
  ∀ (n : ℕ) (a b : ℤ) (fa fb : Prop),
    1 ≤ n → (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → (fa ∨ fb) →
    (∀ v : ℤ, inFreeRange n v →
      ∃ x : ℕ → ℤ,
        (∀ i : ℕ, i ≤ n → x i = 1 ∨ x i = -1) ∧
        (fa ∨ x 0 = a) ∧ (fb ∨ x n = b) ∧ chainSum n x = v) ∧
    (∀ x : ℕ → ℤ,
      (∀ i : ℕ, i ≤ n → x i = 1 ∨ x i = -1) →
      (fa ∨ x 0 = a) → (fb ∨ x n = b) →
      inFreeRange n (chainSum n x))

end Audit.A3489s15
