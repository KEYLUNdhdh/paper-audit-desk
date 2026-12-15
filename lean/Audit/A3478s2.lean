import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s2

noncomputable def entropy {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, if p i = 0 then 0 else -p i * Real.log (p i)

noncomputable def jointEntropy {n m : ℕ} (p : Fin n × Fin m → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin m,
    if p (i, j) = 0 then 0 else -p (i, j) * Real.log (p (i, j))

noncomputable def marginalX {n m : ℕ} (p : Fin n × Fin m → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin m, p (i, j)

noncomputable def marginalY {n m : ℕ} (p : Fin n × Fin m → ℝ) (j : Fin m) : ℝ :=
  ∑ i : Fin n, p (i, j)

noncomputable def mutualInformation {n m : ℕ} (X : Fin n → ℂ) (Y : Fin m → ℕ)
    (p : Fin n × Fin m → ℝ) : ℝ :=
  jointEntropy p - entropy (fun i => marginalX p i) - entropy (fun j => marginalY p j)

def gaussianLattice (eps : ℝ) (z : ℂ) : Prop :=
  ∃ r s : ℤ, z = ((r : ℂ) + (s : ℂ) * Complex.I) * eps

def claim_1 : Prop :=
  ∀ (a H_minus H_plus : ℕ) (eps : ℝ) (n m : ℕ)
    (X_H : Fin n → ℂ) (Y_H : Fin m → ℕ)
    (p : Fin n × Fin m → ℝ),
    0 < a ∧ H_minus ≤ H_plus ∧ 16 ≤ H_minus ∧ 0 < eps ∧
    (∀ i : Fin n, gaussianLattice (eps ^ 2) (X_H i)) ∧
    (∀ i : Fin n, ∀ j : Fin m, 0 ≤ p (i, j)) ∧
    (∑ i : Fin n, ∑ j : Fin m, p (i, j) = 1) ∧
    ∃ H : ℕ,
      H_minus ≤ H ∧ H ≤ H_plus ∧ a ∣ H ∧
      mutualInformation X_H Y_H p ≤
        H / (Real.log H * Real.log (Real.log (Real.log H)))

end Audit.A3478s2
