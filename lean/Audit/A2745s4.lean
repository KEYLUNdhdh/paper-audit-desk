import Mathlib

set_option autoImplicit false

namespace Audit.A2745s4

abbrev Point := ℝ × ℝ

abbrev Line := Set Point

def lineThrough (p q : Point) : Line :=
  {x | ∃ t : ℝ, x = p + t • (q - p)}

def determinedLines (P : Set Point) : Set Line :=
  {L | ∃ p q : Point, p ∈ P ∧ q ∈ P ∧ p ≠ q ∧ L = lineThrough p q}

noncomputable def incidentLineNumber (P : Set Point) (p : Point) : ℕ :=
  (determinedLines P ∩ {L | p ∈ L}).ncard

def NonCollinear (P : Set Point) : Prop :=
  ¬ ∃ L : Line, ∀ p ∈ P, p ∈ L

def claim_1 : Prop :=
  ∀ n : ℕ, ∀ P : Set Point,
    P.ncard = n →
    NonCollinear P →
    ∃ p : Point,
      p ∈ P ∧ incidentLineNumber P p ≥ Nat.ceil ((n : ℚ) / 3) + 1

end Audit.A2745s4
