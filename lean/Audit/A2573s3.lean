import Mathlib

set_option autoImplicit false

namespace Audit.A2573s3

def ContainsPythagoreanTriple (S : Set Nat) : Prop :=
  ∃ a b c : Nat, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a ^ 2 + b ^ 2 = c ^ 2

def EveryTwoPartPartitionContainsPythagoreanTriple (n : Nat) : Prop :=
  ∀ S : Set Nat, S ⊆ Set.Icc 1 n →
    ContainsPythagoreanTriple S ∨ ContainsPythagoreanTriple (Set.Icc 1 n \ S)

def claim_1 : Prop :=
  ∀ n : Nat, 2 < n → EveryTwoPartPartitionContainsPythagoreanTriple n →
    ∀ m : Nat, n ≤ m → EveryTwoPartPartitionContainsPythagoreanTriple m

end Audit.A2573s3
