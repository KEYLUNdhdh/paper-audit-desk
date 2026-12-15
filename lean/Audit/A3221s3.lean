import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3221s3

noncomputable def VectorNorm {p : ℕ} (x : Fin p → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin p, x i ^ 2)

def claim_1 : Prop :=
  ∀ (D : Type) (n p : ℕ)
    (f : D → Fin n → Fin p → ℝ)
    (sigma q : ℝ)
    (sampleProb : Finset (Fin n) → ℝ)
    (J : Finset (Fin n))
    (output : D → Finset (Fin n) → Fin p → ℝ)
    (noise : Fin p → ℝ),
    (∀ d : D, ∀ i : Fin n, VectorNorm (f d i) ≤ 1) →
    sigma ≥ 1 →
    0 ≤ q →
    q < 1 / (16 * sigma) →
    (∀ J' : Finset (Fin n), 0 ≤ sampleProb J') →
    (∑ J' : Finset (Fin n), sampleProb J') = 1 →
    (∀ i : Fin n,
      (∑ J' : Finset (Fin n),
        if i ∈ J' then sampleProb J' else 0) = q) →
    (∀ i j : Fin n, i ≠ j →
      (∑ J' : Finset (Fin n),
        if i ∈ J' ∧ j ∈ J' then sampleProb J' else 0) = q ^ 2) →
    (∀ d : D, ∀ j : Fin p,
      output d J j = (∑ i ∈ J, f d i j) + noise j) →
    ∀ lambda : ℕ,
      0 < lambda →
      (lambda : ℝ) ≤ sigma ^ 2 * Real.log (1 / (q * sigma)) →
      ∃ alpha : ℝ → ℝ, ∃ C : ℝ,
        0 ≤ C ∧
        ∀ lambda' : ℕ,
          0 < lambda' →
          (lambda' : ℝ) ≤ sigma ^ 2 * Real.log (1 / (q * sigma)) →
          alpha (lambda' : ℝ) ≤
            q ^ 2 * (lambda' : ℝ) * ((lambda' : ℝ) + 1) / ((1 - q) * sigma ^ 2) +
              C * (q ^ 3 * (lambda' : ℝ) ^ 3 / sigma ^ 3)

end Audit.A3221s3
