import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2974s12

def Ground (m : ℕ) : Finset ℕ :=
  (Finset.range (m + 1)).erase 0

def Admissible (m : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  (∀ A ∈ F, A ⊆ Ground m) ∧
  (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) ∧
  F.sup (fun A : Finset ℕ => A) = Ground m

def CountAt (F : Finset (Finset ℕ)) (k : ℕ) : ℕ :=
  (F.filter (fun A => k ∈ A)).card

def FranklAt (m : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∃ x : ℕ, x ∈ Ground m ∧ 2 * CountAt F x ≥ F.card

def NagelAt (m : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ k : ℕ, k ∈ Ground m →
    (2 ^ (k - 1) + 1) * CountAt F k ≥ F.card

def FranklConjecture (m : ℕ) : Prop :=
  m ≥ 1 →
  ∀ F : Finset (Finset ℕ), Admissible m F → FranklAt m F

def NagelConjecture (m : ℕ) : Prop :=
  m ≥ 1 →
  ∀ F : Finset (Finset ℕ), Admissible m F → NagelAt m F

def claim_1 : Prop :=
  (∀ m : ℕ, FranklConjecture m) ↔
    (∀ m : ℕ, NagelConjecture m)

end Audit.A2974s12
