import Mathlib

set_option autoImplicit false

namespace Audit.A2924s14

def MonoCol {n : ℕ} (colour : Fin n → Fin n → ℕ) (col : ℕ) : List (Fin n) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => colour a b = col ∧ MonoCol colour col (b :: rest)

def claim_1 : Prop :=
  ∀ (n : ℕ) (colour : Fin n → Fin n → ℕ),
    (∀ u v : Fin n, u ≠ v → colour u v = colour v u) →
    (∀ col : ℕ,
      ((Finset.univ.filter
        (fun p : {p : Fin n × Fin n // p.1 < p.2} => colour p.1.1 p.1.2 = col)).card : ℝ)
        ≤ (n : ℝ) / 2 - 1) →
    ∃ (path : List (Fin n)) (col : ℕ),
      path.length = n ∧ path.Nodup ∧ MonoCol colour col path

end Audit.A2924s14
