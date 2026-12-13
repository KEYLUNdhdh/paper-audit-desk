import Mathlib

set_option autoImplicit false

namespace Audit.A2916s23

def hyperEdges3 (k : ℕ) : Finset (Finset (Fin (3 * (k - 1)))) :=
  {Finset.univ.filter (fun i => i.val < k),
   Finset.univ.filter (fun i => k - 1 ≤ i.val ∧ i.val < 2 * k - 1),
   Finset.univ.filter (fun i => 2 * k - 2 ≤ i.val ∨ i.val = 0)}

def laplacianHEigenvalue (k : ℕ) (lam : ℝ) : Prop :=
  ∃ x : Fin (3 * (k - 1)) → ℝ,
    x ≠ 0 ∧
    ∀ i : Fin (3 * (k - 1)),
      lam * (x i) ^ (k - 1) =
        (((hyperEdges3 k).filter (fun e => i ∈ e)).card : ℝ) * (x i) ^ (k - 1) -
          ∑ e ∈ (hyperEdges3 k).filter (fun e => i ∈ e),
            ∏ j ∈ e.filter (fun j => j ≠ i), x j

def claim_1 : Prop :=
  ∀ (k : ℕ) (lam : ℝ),
    Odd k →
    3 ≤ k →
    lam ≠ 1 →
    (laplacianHEigenvalue k lam ↔
      lam = 2 ∨
      (0 < lam ∧ lam < 1 ∧
        (lam - 2) ^ 2 * (1 - lam) ^ (k - 2) - 1 = 0 ∧
        ∀ mu : ℝ, 0 < mu → mu < 1 →
          (mu - 2) ^ 2 * (1 - mu) ^ (k - 2) - 1 = 0 → mu = lam) ∨
      (0 < lam ∧ lam < 1 ∧
        (lam - 2) ^ 2 * (1 - lam) ^ (k - 2) -
          2 * (4 : ℝ) ^ ((k : ℝ)⁻¹) = 0 ∧
        ∀ mu : ℝ, 0 < mu → mu < 1 →
          (mu - 2) ^ 2 * (1 - mu) ^ (k - 2) -
            2 * (4 : ℝ) ^ ((k : ℝ)⁻¹) = 0 → mu = lam) ∨
      (0 ≤ lam ∧ lam < 1 ∧
        ∃ eps : ℝ, (eps = 1 ∨ eps = -1) ∧
          ((lam - 2) + (eps * Real.sqrt (1 - lam)) ^ (k - 2)) *
            (2 - lam) + 2 = 0))

end Audit.A2916s23
