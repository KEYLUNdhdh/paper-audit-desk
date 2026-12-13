import Mathlib

set_option autoImplicit false

namespace Audit.A2974s12

def IsUnionClosed (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F
def Deg (F : Finset (Finset ℕ)) (x : ℕ) : ℕ :=
  (F.filter (fun A => x ∈ A)).card
def Hypotheses (m : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  2 ≤ m ∧ (∀ A ∈ F, A ⊆ Finset.Icc 1 m) ∧
    F.biUnion (fun A => A) = Finset.Icc 1 m ∧ IsUnionClosed F
def FranklConjecture : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset ℕ)), Hypotheses m F → F ≠ {∅} →
    ∃ x ∈ Finset.Icc 1 m, (Deg F x : ℚ) ≥ (1 / 2 : ℚ) * (F.card : ℚ)
def NagelConjecture : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset ℕ)), Hypotheses m F →
    (∀ k : ℕ, 1 ≤ k → k < m → Deg F (k + 1) ≤ Deg F k) →
    ∀ k : ℕ, 1 ≤ k → k ≤ m →
      (Deg F k : ℚ) ≥ (1 / ((2 : ℚ) ^ (k - 1) + 1)) * (F.card : ℚ)
def claim_1 : Prop :=
  FranklConjecture ↔ NagelConjecture

end Audit.A2974s12
