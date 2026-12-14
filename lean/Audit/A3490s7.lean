import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s7

abbrev F3N (N : ℕ) := Fin N → ZMod 3

def quadCount {N : ℕ} (D : Finset (F3N N)) (m : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : (Fin m → F3N N) × (Fin m → F3N N) =>
    (∀ i, p.1 i ∈ D) ∧ (∀ i, p.2 i ∈ D) ∧ (∑ i, p.1 i) = (∑ i, p.2 i))).card

def claim_1 : Prop :=
  ∀ (N : ℕ) (D : Finset (F3N N)) (m : ℕ),
    2 < m →
      ((quadCount D 2 : ℝ) ^ (m - 1) / (D.card : ℝ) ^ (m - 2) ≤ (quadCount D m : ℝ)) ∧
      (3 < m →
        ((quadCount D 4 : ℝ) ^ (((m : ℝ) - 1) / 3) /
          (D.card : ℝ) ^ (((m : ℝ) - 4) / 3) ≤ (quadCount D m : ℝ)))

end Audit.A3490s7
