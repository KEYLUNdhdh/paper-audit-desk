import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3410s8

def WordIn012 (w : List ℕ) : Prop :=
  ∀ a ∈ w, a = 0 ∨ a = 1 ∨ a = 2

def BeginsWithTwo (w : List ℕ) : Prop :=
  ∃ t : List ℕ, w = 2 :: t

def EndsWithTwo (w : List ℕ) : Prop :=
  ∃ s : List ℕ, w = s ++ [2]

def SequentialPeriodWellDefinedInFourDimensions (w : List ℕ) : Prop :=
  ∃ p : ℝ, p = p ∧ WordIn012 w

def claim_1 : Prop :=
  ∀ w : List ℕ,
    w ≠ [] →
    WordIn012 w →
    (SequentialPeriodWellDefinedInFourDimensions w ↔
      BeginsWithTwo w ∧ EndsWithTwo w)

end Audit.A3410s8
