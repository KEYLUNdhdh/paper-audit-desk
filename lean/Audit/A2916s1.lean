import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2916s1

def degree (n : ℕ) (E : Finset (Finset (Fin n))) (i : Fin n) : ℕ :=
  (E.filter (fun e => i ∈ e)).card

def isCoredVertex (n : ℕ) (E : Finset (Finset (Fin n))) (i : Fin n) : Prop :=
  degree n E i = 1

def isCoredHypergraph (n : ℕ) (E : Finset (Finset (Fin n))) : Prop :=
  ∀ e, e ∈ E → ∃ i, i ∈ e ∧ isCoredVertex n E i

def laplacianAction (k n : ℕ) (E : Finset (Finset (Fin n)))
    (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i =>
    (degree n E i : ℝ) * x i ^ (k - 1) -
      E.sum (fun e =>
        if i ∈ e then
          Finset.prod (e.erase i) (fun j => x j)
        else
          0)

def laplacianHEigenvector (k n : ℕ) (E : Finset (Finset (Fin n)))
    (x : Fin n → ℝ) (mu : ℝ) : Prop :=
  x ≠ 0 ∧ ∀ i : Fin n,
    mu * x i ^ (k - 1) = laplacianAction k n E x i

def claim_1 : Prop :=
  ∀ (k n : ℕ) (E : Finset (Finset (Fin n))),
    k ≥ 3 →
    n ≥ k →
    E ≠ ∅ →
    (∀ e, e ∈ E → e.card = k) →
    isCoredHypergraph n E →
    ∀ (x : Fin n → ℝ) (mu : ℝ),
      laplacianHEigenvector k n E x mu →
      mu ≠ 1 →
      ∀ (e : Finset (Fin n)),
        e ∈ E →
        ∀ (i j : Fin n),
          i ∈ e →
          j ∈ e →
          i ≠ j →
          isCoredVertex n E i →
          isCoredVertex n E j →
          |x i| = |x j| ∧ (Odd k → x i = x j)

end Audit.A2916s1
