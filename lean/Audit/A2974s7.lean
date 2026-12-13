import Mathlib

set_option autoImplicit false

namespace Audit.A2974s7

def exF : Finset (Finset ℕ) := {∅, {1}, {3}, {1, 2}, {1, 3}, {1, 2, 3}}
def exG : Finset (Finset ℕ) := exF.image (fun A => A \ {1})
noncomputable def claim_1 : Prop :=
  exG = {∅, {2}, {3}, {2, 3}} ∧
  exG.filter (fun A => 2 ∈ A) = {{2}, {2, 3}} ∧
  exF.filter (fun A => 2 ∈ A) = {{1, 2}, {1, 2, 3}} ∧
  ∃ c : ℝ,
    c = ((exG.filter (fun A => 2 ∈ A)).card : ℝ) / (exG.card : ℝ) ∧
    c = 1 / 2 ∧
    ((exF.filter (fun A => 2 ∈ A)).card : ℝ) / (exF.card : ℝ) = 1 / 3 ∧
    ((exF.filter (fun A => 2 ∈ A)).card : ℝ) / (exF.card : ℝ) = 1 / (1 + 2 * (1 - c) / c)

end Audit.A2974s7
