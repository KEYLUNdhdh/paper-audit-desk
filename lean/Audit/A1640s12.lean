import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1640s12

def descentCount {N : ℕ} (w : Equiv.Perm (Fin N)) : ℕ :=
  ∑ i : Fin N,
    if h : i.val + 1 < N then (if w i > w ⟨i.val + 1, h⟩ then 1 else 0) else 0
def eulerian (N k : ℕ) : ℕ :=
  Finset.card (Finset.filter
    (fun w : Equiv.Perm (Fin N) => descentCount w = k - 1) Finset.univ)
def claim_1 : Prop :=
  ∀ (n a b : ℕ), 1 ≤ a → 1 ≤ b →
    ∀ (Mat : Type) (vol : Mat → ℝ) (CatalanPolytope : Mat),
      vol CatalanPolytope =
        (1 / ((n : ℝ) * (((2 * n - 1).factorial : ℕ) : ℝ))) *
          (eulerian (n * (a + b) - 1) (n * b) : ℝ)

end Audit.A1640s12
