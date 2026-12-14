import Mathlib

set_option autoImplicit false

namespace Audit.A3348s84

def HammingDist {n : ℕ} {F : Type*} [DecidableEq F] (u v : Fin n → F) : ℕ :=
  (Finset.univ.filter (fun i => u i ≠ v i)).card

def IsCodeword {p n : ℕ} (k : ℕ) (x v : Fin n → ZMod p) : Prop :=
  ∃ f : Polynomial (ZMod p), f.natDegree ≤ k - 1 ∧
    ∀ i : Fin n, Polynomial.eval (x i) f = v i

def HasDegreeWord {p n : ℕ} (k : ℕ) (x u : Fin n → ZMod p) : Prop :=
  ∃ f : Polynomial (ZMod p), f.natDegree = k ∧
    ∀ i : Fin n, Polynomial.eval (x i) f = u i

def IsDeepHole {p n : ℕ} (k : ℕ) (x u : Fin n → ZMod p) : Prop :=
  (∀ v : Fin n → ZMod p, IsCodeword k x v →
    n - k ≤ HammingDist u v) ∧
  ∃ v : Fin n → ZMod p, IsCodeword k x v ∧ HammingDist u v = n - k

def claim_1 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, ∀ p : ℕ, Nat.Prime p → B < p → 1 ≤ k → k ≤ p - 1 →
    ∀ x : Fin (p - 1) → ZMod p, Function.Injective x →
      (∀ a : ZMod p, a ≠ 0 → ∃ i : Fin (p - 1), x i = a) →
      ∀ u : Fin (p - 1) → ZMod p,
        (HasDegreeWord k x u ↔ IsDeepHole k x u)

end Audit.A3348s84
