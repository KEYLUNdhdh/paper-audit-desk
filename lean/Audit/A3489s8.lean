import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s8

def fixedSpin (N m : Nat) (i : Int) : Bool :=
  decide (1 ≤ i ∧ i ≤ (N : Int) ∧
    (i ≤ (m : Int) ∨ (N : Int) + 1 - i ≤ (m : Int)))

def correlation (N k : Nat) (s : Int → Int) : Int :=
  ∑ i ∈ Finset.range N,
    s ((i : Int) + 1) * s ((i : Int) + 1 + (k : Int))

def fixedCorrelation (N m k : Nat) (s : Int → Int) : Int :=
  ∑ i ∈ Finset.range N,
    if fixedSpin N m ((i : Int) + 1) &&
        fixedSpin N m ((i : Int) + 1 + (k : Int))
    then s ((i : Int) + 1) * s ((i : Int) + 1 + (k : Int))
    else 0

def parityBound (N k : Nat) : Int :=
  ((N : Int) - (k : Int)) % 2

def freeProductBound (N m k : Nat) : Int :=
  ((N : Int) - (k : Int)) -
    2 * max ((m : Int) - (k : Int)) 0 -
    max ((k : Int) - (N : Int) + 2 * (m : Int)) 0

def claim_1 : Prop :=
  ∀ (N m k : Nat) (s t : Int → Int),
    0 < k ∧ k < N ∧ 2 * m ≤ N →
    (∀ i : Int, 1 ≤ i ∧ i ≤ (N : Int) → s i = 1 ∨ s i = -1) →
    (∀ i : Int, 1 ≤ i ∧ i ≤ (N : Int) → t i = 1 ∨ t i = -1) →
    (∀ i : Int, fixedSpin N m i = true → t i = s i) →
    ((N : Int) - (m : Int) ≤ (k : Int) →
      fixedCorrelation N m k s = correlation N k t) ∧
    |correlation N k t| ≥
      max (parityBound N k)
        (|fixedCorrelation N m k s| - freeProductBound N m k)

end Audit.A3489s8
