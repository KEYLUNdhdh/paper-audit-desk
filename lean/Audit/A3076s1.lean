import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3076s1

noncomputable def relEnt {X : Type*} [Fintype X] (mu nu : X → ℝ) : ℝ :=
  ∑ x, (Real.log (mu x) - Real.log (nu x)) * mu x

def IsProb {X : Type*} [Fintype X] (m : X → ℝ) : Prop :=
  (∀ x, 0 ≤ m x) ∧ ∑ x, m x = 1

def IsMP {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (psi : X → Y) (mx : X → ℝ) (my : Y → ℝ) : Prop :=
  ∀ y, ∑ x ∈ Finset.univ.filter (fun x => psi x = y), mx x = my y

def IsCoupling {X1 X2 : Type*} [Fintype X1] [Fintype X2]
    (m : X1 × X2 → ℝ) (m1 : X1 → ℝ) (m2 : X2 → ℝ) : Prop :=
  (∀ x1, ∑ x2, m (x1, x2) = m1 x1) ∧ (∀ x2, ∑ x1, m (x1, x2) = m2 x2)

noncomputable def condIndepMu {X1 X2 X3 : Type*} [DecidableEq X3]
    (mu1 : X1 → ℝ) (mu2 : X2 → ℝ) (mu3 : X3 → ℝ)
    (psi1 : X1 → X3) (psi2 : X2 → X3) : X1 × X2 → ℝ :=
  fun p => if psi1 p.1 = psi2 p.2 then mu1 p.1 * mu2 p.2 / mu3 (psi1 p.1) else 0

def claim_1 : Prop :=
  ∀ (X1 X2 X3 : Type) [Fintype X1] [Fintype X2] [Fintype X3]
    [DecidableEq X1] [DecidableEq X2] [DecidableEq X3]
    (mu1 : X1 → ℝ) (mu2 : X2 → ℝ) (mu3 : X3 → ℝ)
    (nu1 : X1 → ℝ) (nu2 : X2 → ℝ) (nu3 : X3 → ℝ) (nu4 : X1 × X2 → ℝ)
    (psi1 : X1 → X3) (psi2 : X2 → X3),
    IsProb mu1 → IsProb mu2 → IsProb mu3 →
    IsProb nu1 → IsProb nu2 → IsProb nu3 → IsProb nu4 →
    IsMP psi1 mu1 mu3 → IsMP psi2 mu2 mu3 →
    IsMP psi1 nu1 nu3 → IsMP psi2 nu2 nu3 →
    (∀ p : X1 × X2,
      psi1 p.1 = psi2 p.2 → mu3 (psi1 p.1) ≠ 0 →
      nu4 p = nu1 p.1 * nu2 p.2 / nu3 (psi1 p.1)) →
    (∀ p : X1 × X2,
      psi1 p.1 ≠ psi2 p.2 ∨ mu3 (psi1 p.1) = 0 → nu4 p = 0) →
    IsCoupling nu4 nu1 nu2 →
    ∀ (mu : X1 × X2 → ℝ),
      IsProb mu →
      IsCoupling mu mu1 mu2 →
      (∀ p : X1 × X2, psi1 p.1 ≠ psi2 p.2 ∨ mu3 (psi1 p.1) = 0 → mu p = 0) →
      relEnt mu nu4 ≥
        relEnt (condIndepMu mu1 mu2 mu3 psi1 psi2) nu4

end Audit.A3076s1
