import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2600s1

def pairDist (p : ℕ) (n : ℕ) (x y : Polynomial (ZMod p)) : ℕ :=
  ((Finset.range n).filter (fun i =>
    (x.coeff i, x.coeff ((i + 1) % n)) ≠ (y.coeff i, y.coeff ((i + 1) % n)))).card

def code421 (p : ℕ) (ω : ZMod p) : Set (Polynomial (ZMod p)) :=
  {c | c.natDegree < 3 * p ∧
    ((Polynomial.X - 1) ^ 4 * (Polynomial.X - Polynomial.C ω) ^ 2 *
      (Polynomial.X - Polynomial.C (ω ^ 2))) ∣ c}

def isMDS421 (p : ℕ) (ω : ZMod p) : Prop :=
  (code421 p ω).ncard = p ^ (3 * p - 9 + 2) ∧
    (∀ x ∈ code421 p ω, ∀ y ∈ code421 p ω, x ≠ y → 9 ≤ pairDist p (3 * p) x y) ∧
    (∃ x ∈ code421 p ω, ∃ y ∈ code421 p ω, x ≠ y ∧ pairDist p (3 * p) x y = 9)

def claim_1 : Prop :=
  ∀ (p : ℕ) (ω : ZMod p), Nat.Prime p → Odd p → 4 ≤ p - 1 →
    ω ^ 3 = 1 → ω ≠ 1 → ω ^ 2 ≠ 1 → ω ≠ 0 →
    isMDS421 p ω

end Audit.A2600s1
