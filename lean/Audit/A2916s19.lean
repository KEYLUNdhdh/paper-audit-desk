import Mathlib

set_option autoImplicit false

namespace Audit.A2916s19

def hyperpathEdge1 (k : ℕ) : Finset (Fin (3 * k - 2)) :=
  Finset.univ.filter fun i => (i : ℕ) < k

def hyperpathEdge2 (k : ℕ) : Finset (Fin (3 * k - 2)) :=
  Finset.univ.filter fun i => k - 1 ≤ (i : ℕ) ∧ (i : ℕ) < 2 * k - 1

def hyperpathEdge3 (k : ℕ) : Finset (Fin (3 * k - 2)) :=
  Finset.univ.filter fun i => 2 * k - 2 ≤ (i : ℕ)

def hyperpathEdges (k : ℕ) : Finset (Finset (Fin (3 * k - 2))) :=
  {hyperpathEdge1 k, hyperpathEdge2 k, hyperpathEdge3 k}

def hyperpathDegree (k : ℕ) (i : Fin (3 * k - 2)) : ℝ :=
  (((hyperpathEdges k).filter fun e => i ∈ e).card : ℝ)

def hyperpathLapAction (k : ℕ) (x : Fin (3 * k - 2) → ℝ) (i : Fin (3 * k - 2)) : ℝ :=
  hyperpathDegree k i * (x i) ^ (k - 1)
    - ∑ e ∈ (hyperpathEdges k).filter fun e => i ∈ e, ∏ s ∈ e.erase i, x s

def IsHEigenvalueHyperpath3 (k : ℕ) (lam : ℝ) : Prop :=
  ∃ x : Fin (3 * k - 2) → ℝ, (∃ i, x i ≠ 0)
    ∧ ∀ i, lam * (x i) ^ (k - 1) = hyperpathLapAction k x i

def CaseII (k : ℕ) (lam : ℝ) : Prop :=
  (lam - 2) * (1 - lam) ^ (k - 1) + 1 = 0 ∧ 0 < lam ∧ lam < 1
    ∧ ∀ y : ℝ, (y - 2) * (1 - y) ^ (k - 1) + 1 = 0 → 0 < y → y < 1 → y = lam

def CaseIII (k : ℕ) (lam : ℝ) : Prop :=
  (lam - 2) ^ 2 * (1 - lam) ^ (k - 2) - 1 = 0 ∧ 0 < lam ∧ lam < 1
    ∧ ∀ y : ℝ, (y - 2) ^ 2 * (1 - y) ^ (k - 2) - 1 = 0 → 0 < y → y < 1 → y = lam

def CaseIV (k : ℕ) (lam : ℝ) : Prop :=
  (lam - 2) ^ 2 * (1 - lam) ^ (k - 1) + 2 * lam - 3 = 0 ∧ 0 < lam ∧ lam < 2

def claim_1 : Prop :=
  ∀ (k : ℕ) (lam : ℝ), Odd k → 3 ≤ k → lam ≠ 1 →
    (IsHEigenvalueHyperpath3 k lam ↔
      (lam = 2 ∨ lam = 0) ∨ CaseII k lam ∨ CaseIII k lam ∨ CaseIV k lam)

end Audit.A2916s19
