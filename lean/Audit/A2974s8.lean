import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2974s8

def fam : Finset (Finset ℕ) := {∅, {1}, {3}, {1, 2}, {1, 3}, {1, 2, 3}}

def Gfam : Finset (Finset ℕ) := fam.image (fun A => A.erase 1)

def Gj : Finset (Finset ℕ) := Gfam.filter (fun A => decide (2 ∈ A))

def Fj : Finset (Finset ℕ) := fam.filter (fun A => decide (2 ∈ A))

def claim_1 : Prop :=
  ∃ c : ℚ, c ∈ Set.Ioc 0 1 ∧
    (Gj.card : ℚ) / Gfam.card = c ∧
    (Fj.card : ℚ) / fam.card = 1 / (1 + 2 * (1 - c) / c)

end Audit.A2974s8
