import Mathlib

set_option autoImplicit false

namespace Audit.A2878s5

def edgeSet {n : ℕ} (c : Fin n → ℕ) : Finset (Fin n × Fin n) :=
  Finset.filter
    (fun uv => uv.1.val < uv.2.val ∧ c uv.1 ≠ c uv.2)
    (Finset.univ ×ˢ Finset.univ)

def edgeCount {n : ℕ} (c : Fin n → ℕ) : ℕ :=
  (edgeSet c).card

def editDistance {n : ℕ} (c d : Fin n → ℕ) : ℕ :=
  ((edgeSet c) \ (edgeSet d)).card + ((edgeSet d) \ (edgeSet c)).card

def turanColor (n p : ℕ) (i : Fin n) : ℕ :=
  i.val * p / n

def turanPartition (n p : ℕ) : Fin n → ℕ :=
  turanColor n p

def claim_1 : Prop :=
  ∀ (n p : ℕ) (t : ℝ),
    1 ≤ n →
    1 ≤ p →
    0 ≤ t →
    ∀ c : Fin n → ℕ,
      (∀ x : Fin n, c x < p) →
      (edgeCount c : ℝ) ≥ (edgeCount (turanPartition n p) : ℝ) - 2 * t →
      (editDistance c (turanPartition n p) : ℝ) ≤ (n : ℝ) * Real.sqrt (t / (p : ℝ))

end Audit.A2878s5
