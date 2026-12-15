import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2897s9

def IsMatching {V : Type*} [DecidableEq V] (M : Finset (V × V)) : Prop :=
  ∀ e ∈ M, e.1 ≠ e.2 ∧
    ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

def IsPartialTransvAssign {V : Type*} (s : Nat) (M : Finset (V × V)) (φ : V × V → Fin s) : Prop :=
  ∀ e₁ e₂, e₁ ∈ M → e₂ ∈ M → e₁ ≠ e₂ → φ e₁ ≠ φ e₂

def ColorCondition {V : Type*} (s : Nat) (G : Fin s → V → V → Prop) (M : Finset (V × V)) (φ : V × V → Fin s) : Prop :=
  ∀ e ∈ M, G (φ e) e.1 e.2

def claim_1 : Prop :=
  ∀ (V : Type*) [DecidableEq V] [Fintype V] (s : Nat) (G : Fin s → V → V → Prop),
    ∀ (M : Finset (V × V)) (φ : V × V → Fin s) (j k : Fin s) (x x' y y' : V),
      IsMatching M →
      IsPartialTransvAssign s M φ →
      ColorCondition s G M φ →
      (∀ e ∈ M, e.1 ≠ x ∧ e.2 ≠ x ∧ e.1 ≠ x' ∧ e.2 ≠ x') →
      (y, y') ∈ M →
      (∀ e ∈ M, φ e ≠ j) →
      (∀ e ∈ M, φ e ≠ k) →
      j ≠ k →
      G j x y →
      G k x' y' →
      ∃ (M' : Finset (V × V)) (φ' : V × V → Fin s),
        M' = (M.erase (y, y')) ∪ {(x, y), (x', y')} ∧
        IsMatching M' ∧
        IsPartialTransvAssign s M' φ' ∧
        ColorCondition s G M' φ' ∧
        M'.card = M.card + 1

end Audit.A2897s9
