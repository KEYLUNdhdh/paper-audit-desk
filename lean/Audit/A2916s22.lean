import Mathlib

set_option autoImplicit false

namespace Audit.A2916s22

def hyperpathEdges (k s n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.image
    (fun t : Fin s =>
      Finset.univ.filter
        (fun v : Fin n => t.val * (k - 1) ≤ v.val ∧ v.val ≤ t.val * (k - 1) + (k - 1)))
    Finset.univ

def laplacianAction {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n)))
    (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ((Finset.filter (fun e => i ∈ e) E).card : ℝ) * x i ^ (k - 1)
    - ∑ e ∈ Finset.filter (fun e => i ∈ e) E, ∏ j ∈ e \ {i}, x j

def isOneHEigenvalue {n : ℕ} (k : ℕ) (E : Finset (Finset (Fin n))) : Prop :=
  ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∀ i : Fin n, x i ^ (k - 1) = laplacianAction k E x i

def claim_1 : Prop :=
  ∀ (k s n : ℕ) (E : Finset (Finset (Fin n))),
    3 ≤ k →
    3 ≤ s →
    k ≤ n →
    n = s * (k - 1) + 1 →
    E = hyperpathEdges k s n →
    (∀ e ∈ E, e.card = k) →
    E.Nonempty →
    isOneHEigenvalue k E

end Audit.A2916s22
