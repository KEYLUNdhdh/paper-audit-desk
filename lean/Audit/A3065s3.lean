import Mathlib

set_option autoImplicit false

namespace Audit.A3065s3

def trW3 (n : ℕ) (p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) : ℂ := Matrix.trace (p.1 * (p.2.1 * p.2.2 - p.2.2 * p.2.1))
def critSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) := {p | fderiv ℂ (trW3 n) p = 0}
def claim_1 : Prop := ∀ n : ℕ, critSet n = {p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ | (p.1 * p.2.1 - p.2.1 * p.1 = 0) ∧ (p.2.1 * p.2.2 - p.2.2 * p.2.1 = 0) ∧ (p.1 * p.2.2 - p.2.2 * p.1 = 0)}

end Audit.A3065s3
