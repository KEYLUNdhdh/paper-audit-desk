import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s76

noncomputable def hamDist {F : Type} [DecidableEq F] {n : ℕ} (u v : Fin n → F) : ℕ :=
  (Finset.univ.filter fun i => u i ≠ v i).card
noncomputable def agreeCount {F : Type} [DecidableEq F] {n : ℕ} (u v : Fin n → F) : ℕ :=
  (Finset.univ.filter fun i => u i = v i).card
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
      (∀ vf : Polynomial F, vf.natDegree ≤ k - 1 →
        hamDist u (fun i => Polynomial.eval (x i) vf) = n - zeroCount x (U - vf)) ∧
      (∃ v0 : Fin n → F, isCodeWord x k v0 ∧
        (∀ v : Fin n → F, isCodeWord x k v → agreeCount u v ≤ agreeCount u v0) ∧
        hamDist u v0 = n - agreeCount u v0)

end Audit.A3348s76
