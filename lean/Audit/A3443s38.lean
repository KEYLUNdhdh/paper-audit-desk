import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s38

abbrev q_val : ℕ := 4
abbrev m_val : ℕ := 3
abbrev r_val : ℕ := 64
abbrev N_val : ℕ := 9
abbrev n_val : ℕ := 7

abbrev A0 : ℕ := 1
abbrev A4 : ℕ := 21
abbrev A6 : ℕ := 42

def claim_1 : Prop :=
  r_val = q_val ^ m_val ∧
  N_val = 3 * (q_val - 1) ∧
  n_val = (r_val - 1) / N_val ∧
  q_val = 2 ^ 2 ∧
  r_val = 2 ^ 6 ∧
  A0 + A4 + A6 = r_val ∧
  A4 + A6 = r_val - 1 ∧
  (∀ i : ℕ, i ≠ 0 ∧ i ≠ 4 ∧ i ≠ 6 ∧ i ≤ n_val →
    (if i = 0 then A0 else if i = 4 then A4 else if i = 6 then A6 else 0) = 0 ∨
    i > n_val)

end Audit.A3443s38
