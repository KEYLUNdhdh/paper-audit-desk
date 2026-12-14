import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s11

def corr (n : ℕ) (s : Nat → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n - k), s i * s (i + k)

def bParity (n k : ℕ) : ℤ := ((n - k) % 2 : ℤ)

def residue4 (x : ℤ) : ℤ :=
  match x % 4 with
  | 0 => -1
  | 1 => 1
  | 2 => 2
  | _ => 0

def claim_1 : Prop :=
  ∀ (n m k : ℕ) (s : Nat → ℤ),
    0 < n ∧ m ≤ n ∧ k < n →
      (k ≤ m →
        |corr n s k| ≥ |residue4 ((n : ℤ) - corr n s (n - k))|) ∧
      (m < k → k < n - m →
        |corr n s k| ≥ bParity n k)

end Audit.A3489s11
