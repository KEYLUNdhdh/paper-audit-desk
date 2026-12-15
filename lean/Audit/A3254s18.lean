import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3254s18

def polyF {F : Type*} [Field F] (q : F × F) : F :=
  q.1 ^ 2 + q.1 * q.2

def imageSet {F : Type*} [Field F] (A B : Set F) : Set F :=
  polyF '' (A ×ˢ B)

def energySet {F : Type*} [Field F] (A B : Set F) : Set (F × F × F × F) :=
  {q | q.1 ∈ A ∧ q.2.1 ∈ B ∧ q.2.2.1 ∈ A ∧ q.2.2.2 ∈ B ∧ polyF (q.1, q.2.1) = polyF (q.2.2.1, q.2.2.2)}

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] (A B : Set F),
    A.Finite →
    B.Finite →
    A ≠ {0} →
    (∀ p : ℕ, Nat.Prime p → CharP F p →
      ∃ c : ℝ, 0 < c ∧ ((Nat.card A : ℝ) ^ 2 * (Nat.card B : ℝ)) ≤ c * (p : ℝ) ^ 2) →
    ((Nat.card A : ℝ) * (Nat.card B : ℝ)) ≤
      ((Nat.card (imageSet A B) : ℝ) ^ ((1 : ℝ) / 2)) *
        ((Nat.card (energySet A B) : ℝ) ^ ((1 : ℝ) / 2))

end Audit.A3254s18
