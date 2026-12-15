import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s15

def spinValue (s : Nat → Bool) (i : Nat) : Int :=
  if s i then 1 else -1

def chainValue (s : Nat → Bool) (a k n : Nat) : Int :=
  ∑ i : Fin n,
    spinValue s (a + i.val * k) * spinValue s (a + (i.val + 1) * k)

def possibleChainValues
    (free fixed : Nat → Bool) (a k n : Nat) : Set Int :=
  {u | ∃ s : Nat → Bool,
    (∀ i, i < a + n * k → free i = false → s i = fixed i) ∧
    chainValue s a k n = u}

def evenRange (n : Nat) : Set Int :=
  {u | ∃ j : Fin (n + 1), u = -(n : Int) + (2 : Int) * j.val}

def claim_1 : Prop :=
  ∀ (N k n a : Nat) (free fixed : Nat → Bool),
    0 < n →
    0 < k →
    a + n * k < N →
    (∀ j : Fin (n - 1), free (a + (j.val + 1) * k) = true) →
    (free a = true ∨ free (a + n * k) = true) →
    possibleChainValues free fixed a k n = evenRange n

end Audit.A3489s15
