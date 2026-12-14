import Mathlib

set_option autoImplicit false

namespace Audit.A3348s74

noncomputable def hamDist {F : Type} [DecidableEq F] {n : ℕ} (u v : Fin n → F) : ℕ :=
  (Finset.univ.filter fun i => u i ≠ v i).card
noncomputable def zeroCount {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    (x : Fin n → F) (P : Polynomial F) : ℕ :=
  (Finset.univ.filter fun i => Polynomial.eval (x i) P = 0).card
def isCodeWord {F : Type} [Field F] {n : ℕ} (x : Fin n → F) (k : ℕ) (v : Fin n → F) : Prop :=
  ∃ f : Polynomial F, f.natDegree ≤ k - 1 ∧ ∀ i, Polynomial.eval (x i) f = v i
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n k : ℕ) (x : Fin n → F),
    Function.Injective x → 0 < n → 1 ≤ k → k ≤ n →
    ∀ (u : Fin n → F) (U : Polynomial F),
      (∀ i, Polynomial.eval (x i) U = u i) → U.natDegree ≤ n - 1 →
      k ≤ U.natDegree → U.natDegree ≤ n - 1 →
      (∀ vf : Polynomial F, vf.natDegree ≤ k - 1 →
        (U - vf).natDegree = U.natDegree ∧ zeroCount x (U - vf) ≤ U.natDegree) ∧
      (∀ v : Fin n → F, isCodeWord x k v → n - U.natDegree ≤ hamDist u v) ∧
      (∃ v : Fin n → F, isCodeWord x k v ∧ hamDist u v ≤ n - k)

end Audit.A3348s74
