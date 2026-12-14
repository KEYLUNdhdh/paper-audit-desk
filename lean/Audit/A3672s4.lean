import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s4

def IsSingularValues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (s : Fin n → ℝ) : Prop :=
  Antitone s ∧ (∀ i, 0 ≤ s i) ∧
    ∃ p : Equiv.Perm (Fin n), ∃ h : (A * A.conjTranspose).IsHermitian,
      ∀ i, s i ^ 2 = h.eigenvalues (p i)

def claim_1 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian),
    ∃ μ s : Fin n → ℝ,
      Antitone μ ∧
      (∃ p : Equiv.Perm (Fin n), ∀ i, μ i = hA.eigenvalues (p i)) ∧
      IsSingularValues A s ∧
      ∃ q : Equiv.Perm (Fin n), ∀ i, s i = |μ (q i)|

end Audit.A3672s4
