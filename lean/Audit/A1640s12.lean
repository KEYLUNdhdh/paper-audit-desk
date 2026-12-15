import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1640s12

def catalanS (a b j : ℕ) : ℕ :=
  ((j - 1) / b) * (a + b) + a + ((j - 1) % b + 1)

def catalanPolytope (a b n : ℕ) : Set (Fin (n * (a + b)) → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i = ((n * b : ℕ) : ℝ)) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ n * b →
      (j : ℝ) ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (n * (a + b)) => i.val < catalanS a b j), x i)}

def descentCount {N : ℕ} (p : Equiv.Perm (Fin N)) : ℕ :=
  ∑ i : Fin N, if h : i.val + 1 < N then (if p ⟨i.val + 1, h⟩ < p i then 1 else 0) else 0

def eulerianA (N k : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Equiv.Perm (Fin N) => descentCount p = k - 1)).card

def claim_1 : Prop :=
  ∀ n a b : ℕ, 1 ≤ n → 1 ≤ a → 1 ≤ b →
    (MeasureTheory.volume (catalanPolytope a b n)).toReal =
      (1 / ((n : ℝ) * (((2 * n - 1).factorial : ℕ) : ℝ))) *
        ((eulerianA (n * (a + b) - 1) (n * b) : ℕ) : ℝ)

end Audit.A1640s12
