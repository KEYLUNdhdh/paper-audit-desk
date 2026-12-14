import Mathlib

set_option autoImplicit false

namespace Audit.A3348s55

def FirstSeq (k c j : ℕ) : ℝ :=
  (Nat.choose (k + c - 2 - j) (c - 2) : ℝ)
def SecondSeq (q p j : ℕ) : ℝ :=
  (Nat.choose (q / p - 1) (j / p) : ℝ)
def ProductSeq (q p k c j : ℕ) : ℝ :=
  FirstSeq k c j * SecondSeq q p j
def LogConcaveOn (f : ℕ → ℝ) (k : ℕ) : Prop :=
  ∀ i, 0 < i → i < k → f (i - 1) * f (i + 1) ≤ (f i) ^ 2
def claim_1 : Prop :=
  ∀ (q p k c : ℕ),
    0 < p → p ≤ q → 2 ≤ c →
    LogConcaveOn (fun j => FirstSeq k c j) k ∧
    LogConcaveOn (fun j => SecondSeq q p j) k ∧
    LogConcaveOn (fun j => ProductSeq q p k c j) k

end Audit.A3348s55
