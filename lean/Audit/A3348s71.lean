import Mathlib

set_option autoImplicit false

namespace Audit.A3348s71

def hamDist {n : ℕ} {F : Type*} [DecidableEq F] (a b : Fin n → F) : ℕ :=
  (Finset.univ.filter (fun i => a i ≠ b i)).card

def rsCodeword {n : ℕ} {F : Type*} [Semiring F] (x : Fin n → F) (f : Polynomial F) : Fin n → F :=
  fun i => Polynomial.eval (x i) f

def claim_1 : Prop :=
  ∀ (n : ℕ) (F : Type) [Field F] [DecidableEq F] [Finite F] (x : Fin n → F),
    Function.Injective x → n > 0 →
    ∀ k : ℕ, 1 ≤ k → k ≤ n →
      (∀ f : Polynomial F,
        f.natDegree ≤ k - 1 → f ≠ 0 →
        (Finset.univ.filter (fun i => Polynomial.eval (x i) f = 0)).card ≤ k - 1) ∧
      (∀ f g : Polynomial F,
        f.natDegree ≤ k - 1 → g.natDegree ≤ k - 1 →
        rsCodeword x f ≠ rsCodeword x g →
        n - k + 1 ≤ hamDist (rsCodeword x f) (rsCodeword x g)) ∧
      (∃ f g : Polynomial F,
        f.natDegree ≤ k - 1 ∧ g.natDegree ≤ k - 1 ∧
        rsCodeword x f ≠ rsCodeword x g ∧
        hamDist (rsCodeword x f) (rsCodeword x g) = n - k + 1)

end Audit.A3348s71
