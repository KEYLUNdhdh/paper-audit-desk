import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2866s5

def maxOver (T : Nat → Real) (p k : Nat) : Real :=
  match k with
  | 0 => 0
  | k + 1 => max (maxOver T p k) ((k + 1 : Real) * T (p - k))

def recurrenceMax (T : Nat → Real) (p : Nat) : Real :=
  maxOver T p p

def exponentialBigO (T : Nat → Real) : Prop :=
  ∃ C : Real, ∃ p₀ : Nat,
    0 < C ∧ ∀ p : Nat, p₀ ≤ p → T p ≤ C * (3 : Real) ^ ((p : Real) / 3)

def claim_1 : Prop :=
  ∀ d e : Real, ∀ T : Nat → Real,
    0 < d →
    0 < e →
    ((∀ p : Nat, p = 0 → T p ≤ e) ∧
      (∀ p : Nat, 0 < p → T p ≤ recurrenceMax T p + d * (p : Real) ^ 2)) →
    exponentialBigO T

end Audit.A2866s5
