import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3913s15

def numOnes (b : ℕ → Bool) (i : ℕ) : ℕ :=
  ((Finset.Icc 1 i).filter (fun k => b k = true)).card

def claim_1 : Prop :=
  ∀ n : ℕ, ∀ b : ℕ → Bool, ∀ a : ℕ → Bool, ∀ c : ℕ → ℕ → Bool,
    (∀ i j : ℕ, i ≤ n → j ≤ n → (c i j = true ↔ j ≤ numOnes b i)) →
    numOnes a n = numOnes b n →
    (∀ i : ℕ, 0 < i → i < n → (a (i + 1) = true → a i = true)) →
    ∀ i : ℕ, 1 ≤ i → i ≤ n → a i = c i n

end Audit.A3913s15
