import Mathlib

set_option autoImplicit false

namespace Audit.A2708s17

structure OpeningProcess (α : Type) where
  edge : Nat → α → α → Prop
  largest : Nat → Nat
  exactCount : Nat → Nat → Nat
  geCount : Nat → Nat → Nat

def EmptyAt {α : Type} (P : OpeningProcess α) : Prop :=
  ∀ x y, ¬ P.edge 0 x y

def COne {α : Type} (P : OpeningProcess α) (ell n : Nat) : Prop :=
  ∀ (m k : Nat),
    m ≤ n ^ 2 →
    1 ≤ k →
    (k : ℝ) ≤ (n : ℝ) / (16 * Real.log (n : ℝ)) →
    P.geCount m k ≥ n →
    (P.largest (m + Nat.ceil (4 * (n : ℝ) / (k : ℝ))) : ℝ)
      > (n : ℝ) / (ell : ℝ) ^ 2

def claim_1 : Prop :=
  ∀ (ell n : Nat),
    2 ≤ ell →
    1 ≤ n →
    ∀ {α : Type} (P : OpeningProcess α),
      EmptyAt P →
      P.exactCount 0 1 = n →
      P.geCount 0 1 = n →
      COne P ell n →
      (P.largest (4 * n) : ℝ) ≥ (n : ℝ) / (ell : ℝ) ^ 2

end Audit.A2708s17
