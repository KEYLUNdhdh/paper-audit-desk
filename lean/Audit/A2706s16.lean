import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2706s16

def imageAct {F : Type*} {V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (g : V ≃ₗ[F] V) (S : Set (Submodule F V)) : Set (Submodule F V) :=
  (fun U : Submodule F V => U.map g.toLinearMap) '' S

def isAutOf {F : Type*} {V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (g : V ≃ₗ[F] V) (S : Set (Submodule F V)) : Prop :=
  imageAct g S = S

def isQSteinerSystem {p n t k : ℕ} [Fact p.Prime]
    (S : Set (Submodule (ZMod p) (Fin n → ZMod p))) : Prop :=
  (∀ U ∈ S, Module.rank (ZMod p) U = (k : Cardinal)) ∧
    (∀ T : Submodule (ZMod p) (Fin n → ZMod p), Module.rank (ZMod p) T = (t : Cardinal) →
      ∃! B : Submodule (ZMod p) (Fin n → ZMod p), B ∈ S ∧ T ≤ B)

def claim_1 : Prop :=
  ∀ (p n t k : ℕ) [Fact p.Prime],
    ∀ (S₁ S₂ : Set (Submodule (ZMod p) (Fin n → ZMod p)))
      (g a : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p)),
      Nat.Prime n →
      3 ≤ n →
      2 ≤ t →
      t < k →
      k < n →
      isQSteinerSystem (t := t) (k := k) (n := n) (p := p) S₁ →
      isQSteinerSystem (t := t) (k := k) (n := n) (p := p) S₂ →
      S₁ ≠ S₂ →
      isAutOf a S₁ →
      S₂ = imageAct g S₁ →
      imageAct ((g.symm.trans a).trans g) S₂ = imageAct (a.trans g) S₁ ∧
        imageAct (a.trans g) S₁ = imageAct g S₁ ∧
        imageAct g S₁ = S₂ ∧
        isAutOf ((g.symm.trans a).trans g) S₂

end Audit.A2706s16
