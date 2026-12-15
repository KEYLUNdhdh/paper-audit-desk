import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3267s7

def epsilonMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i.val = j.val then
      if i.val = 0 then -1 else 1
    else 0

def epsilonAction (n : ℕ) (m : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if (i.val = 0 ∧ j.val ≠ 0) ∨ (j.val = 0 ∧ i.val ≠ 0) then
      -m i j
    else
      m i j

def claim_1 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ m : Matrix (Fin n) (Fin n) ℝ,
      m.transpose = m →
      Matrix.trace m = 0 →
      ∀ i j : Fin n,
        epsilonAction n m i j =
          if (i.val = 0 ∧ j.val ≠ 0) ∨ (j.val = 0 ∧ i.val ≠ 0) then
            -m i j
          else
            m i j

end Audit.A3267s7
