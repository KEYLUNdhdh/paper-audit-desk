import Mathlib

set_option autoImplicit false

namespace Audit.A2573s9

def PythagTriple (a b c : ℕ) : Prop :=
  a ^ 2 + b ^ 2 = c ^ 2

def PositivePart (n : ℕ) (x : ℕ → Bool) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun i => x i = true)

def SatisfiesFn (n : ℕ) (x : ℕ → Bool) : Prop :=
  ∀ a b c : ℕ, 1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ n ∧ 1 ≤ c ∧ c ≤ n →
    PythagTriple a b c →
    (x a || x b || x c) = true ∧ ((!(x a)) || (!(x b)) || (!(x c))) = true

def Flipped (x : ℕ → Bool) : ℕ → Bool :=
  fun j => !(x j)

def claim_1 : Prop :=
  ∀ (n i : ℕ), 1 ≤ i → i ≤ n →
    (∀ x : ℕ → Bool, SatisfiesFn n x ↔ SatisfiesFn n (Flipped x)) ∧
    (∀ x : ℕ → Bool, x i = true ↔ i ∈ PositivePart n x) ∧
    (∀ x : ℕ → Bool, SatisfiesFn n x →
      ∃ y : ℕ → Bool, SatisfiesFn n y ∧ y i = true ∧
        i ∈ PositivePart n y ∧ (y = x ∨ y = Flipped x))

end Audit.A2573s9
