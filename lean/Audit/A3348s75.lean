import Mathlib

set_option autoImplicit false

namespace Audit.A3348s75

noncomputable def hamDist {F : Type} [DecidableEq F] {n : ℕ} (u v : Fin n → F) : ℕ :=
  (Finset.univ.filter fun i => u i ≠ v i).card
noncomputable def agreeCount {F : Type} [DecidableEq F] {n : ℕ} (u v : Fin n → F) : ℕ :=
  (Finset.univ.filter fun i => u i = v i).card
def isCodeWord {F : Type} [Field F] {n : ℕ} (x : Fin n → F) (k : ℕ) (v : Fin n → F) : Prop :=
  ∃ f : Polynomial F, f.natDegree ≤ k - 1 ∧ ∀ i, Polynomial.eval (x i) f = v i
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n k : ℕ) (x : Fin n → F),
    Function.Injective x → 0 < n → 1 ≤ k → k ≤ n →
    ∀ (u : Fin n → F) (U : Polynomial F),
      (∀ i, Polynomial.eval (x i) U = u i) → U.natDegree ≤ n - 1 →
      k ≤ U.natDegree → U.natDegree ≤ n - 1 →
      ∀ s : Finset (Fin n), s.card = k →
      ∃ (h : Polynomial F) (vp : Polynomial F),
        U = (∏ i ∈ s, (Polynomial.X - Polynomial.C (x i))) * h + vp ∧
        vp.natDegree ≤ k - 1 ∧
        k ≤ agreeCount u (fun i => Polynomial.eval (x i) vp) ∧
        hamDist u (fun i => Polynomial.eval (x i) vp) ≤ n - k ∧
        isCodeWord x k (fun i => Polynomial.eval (x i) vp)

end Audit.A3348s75
