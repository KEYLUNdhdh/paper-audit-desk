import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2974s17

def M (m : ℕ) : Finset ℕ := Finset.Icc 1 m

def noSingletons (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, A.card ≠ 1

def frankl (m : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∃ x ∈ M m, 2 * (F.filter fun A => x ∈ A).card ≥ F.card

def s2Version (m : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  2 ≤ m ∧ noSingletons F ∧
  ∃ x ∈ M m, ∃ y ∈ M m, x ≠ y ∧
    2 * (F.filter fun A => x ∈ A).card ≥ F.card ∧
    2 * (F.filter fun A => y ∈ A).card ≥ F.card

def claim_1 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset ℕ)),
    F.biUnion id = M m →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    s2Version m F → frankl m F

end Audit.A2974s17
