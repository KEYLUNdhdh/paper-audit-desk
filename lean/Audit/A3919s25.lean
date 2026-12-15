import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3919s25

noncomputable def fRatio (m n : ℕ) (lam : Fin m → Fin n → ℝ) (alpha : Fin m → ℝ) (beta : Fin n → ℝ) (rho : ℝ) (t : ℝ) : ℝ :=
  ((∏ i : Fin m, Real.Gamma (1 + alpha i * t)) * (∏ j : Fin n, Real.Gamma (1 + beta j * t))) / ((∏ i : Fin m, ∏ j : Fin n, Real.Gamma (1 + lam i j * t)) ^ rho)
def CompletelyMonotonicOnPos (g : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ x : ℝ, 0 < x → 0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k g x
def BernsteinOnPos (g : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 < x → 0 ≤ g x) ∧ CompletelyMonotonicOnPos (deriv g)
def claim_1 : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
  ∀ (lam : Fin m → Fin n → ℝ) (alpha : Fin m → ℝ) (beta : Fin n → ℝ) (rho : ℝ),
  (∀ i : Fin m, ∀ j : Fin n, 0 < lam i j) →
  (∀ i : Fin m, alpha i = ∑ j : Fin n, lam i j) →
  (∀ j : Fin n, beta j = ∑ i : Fin m, lam i j) →
  BernsteinOnPos (fun t : ℝ => deriv (fun s : ℝ => Real.log (fRatio m n lam alpha beta rho s)) t)

end Audit.A3919s25
