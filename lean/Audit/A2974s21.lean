import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2974s21

def groundSet (m : ℕ) : Finset ℕ := Finset.Icc 1 m

def subfamily (F : Finset (Finset ℕ)) (j : ℕ) : Finset (Finset ℕ) :=
  F.filter (fun A => j ∈ A)

def claim_1 : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ F : Finset (Finset ℕ),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    F.biUnion id = groundSet m →
    ∃ i ∈ groundSet m, ∃ j ∈ groundSet m, i ≠ j ∧
      ((subfamily F i).card : ℝ) / (F.card : ℝ) ≥ 0.38234 ∧
      ((subfamily F j).card : ℝ) / (F.card : ℝ) ≥ 1 / (1 + 2 * (1 - 0.38234) / 0.38234)

end Audit.A2974s21
