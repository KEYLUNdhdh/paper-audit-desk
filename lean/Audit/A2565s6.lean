import Mathlib

set_option autoImplicit false

namespace Audit.A2565s6

def PythTriple (a b c : ℕ) : Prop :=
  a ^ 2 + b ^ 2 = c ^ 2

def SatisfiesFn (n : ℕ) (x : ℕ → Bool) : Prop :=
  ∀ a b c : ℕ,
    (1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ n ∧ 1 ≤ c ∧ c ≤ n ∧ PythTriple a b c) →
    (x a = true ∨ x b = true ∨ x c = true) ∧
    (¬ (x a = true) ∨ ¬ (x b = true) ∨ ¬ (x c = true))

def NoPythInPart (S : Set ℕ) : Prop :=
  ∀ a b c : ℕ, PythTriple a b c → ¬ (a ∈ S ∧ b ∈ S ∧ c ∈ S)

def PartitionWithoutPyth (n : ℕ) : Prop :=
  ∃ P Q : Set ℕ,
    (∀ i : ℕ, (i ∈ P ∨ i ∈ Q) ↔ (1 ≤ i ∧ i ≤ n)) ∧
    (∀ i : ℕ, ¬ (i ∈ P ∧ i ∈ Q)) ∧
    NoPythInPart P ∧ NoPythInPart Q

def PosPart (n : ℕ) (x : ℕ → Bool) : Set ℕ :=
  { i | 1 ≤ i ∧ i ≤ n ∧ x i = true }

def NegPart (n : ℕ) (x : ℕ → Bool) : Set ℕ :=
  { i | 1 ≤ i ∧ i ≤ n ∧ x i = false }

def claim_1 : Prop :=
  ∀ n : ℕ,
    ((∃ x : ℕ → Bool, SatisfiesFn n x) ↔ PartitionWithoutPyth n) ∧
    (∀ x : ℕ → Bool,
      SatisfiesFn n x ↔
        (NoPythInPart (PosPart n x) ∧ NoPythInPart (NegPart n x))) ∧
    (∀ x : ℕ → Bool, ∀ i : ℕ, 1 ≤ i ∧ i ≤ n →
      ((i ∈ PosPart n x ↔ x i = true) ∧ (i ∈ NegPart n x ↔ x i = false)))

end Audit.A2565s6
