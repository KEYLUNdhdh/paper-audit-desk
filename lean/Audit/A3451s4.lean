import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451s4

structure RightMonoidalData where
  X : Type
  E : Type
  gamma : X → X
  eta : X → X
  epsilon : X → X
  mu : X → X
  delta : X → X
  lambda1 : E → X → X
  lambda2 : E → X → X
  lambda3 : E → X → X
  rho1 : E → X → X
  rho2 : E → X → X
  EObject : X → Prop
  right_monoidal : Prop
  canonical_mu : ∀ x, mu x = Function.comp epsilon gamma x
  canonical_delta : ∀ x, delta x = Function.comp gamma eta x

def claim_1 : Prop :=
  ∀ (D : RightMonoidalData)
      (L M N : D.X) (r : D.E),
    D.EObject L → D.EObject M → D.EObject N →
      (Function.comp (D.lambda1 r) (D.gamma) =
        Function.comp (D.gamma) (D.lambda1 r)) ∧
      (Function.comp (D.lambda2 r) (D.gamma) =
        Function.comp (D.gamma) (D.lambda2 r)) ∧
      (Function.comp (D.lambda3 r) (D.gamma) =
        Function.comp (D.gamma) (D.lambda3 r)) ∧
      (Function.comp (D.lambda2 r) (D.eta) =
        Function.comp (D.eta) (D.lambda1 r)) ∧
      (Function.comp (D.lambda1 r) (D.epsilon) =
        Function.comp (D.epsilon) (D.lambda1 r)) ∧
      (Function.comp (D.lambda1 r) (D.mu) =
        Function.comp (D.mu) (D.lambda1 r)) ∧
      (Function.comp (D.lambda2 r) (D.mu) =
        Function.comp (D.mu) (D.lambda3 r)) ∧
      (Function.comp (D.lambda3 r) (D.delta) =
        Function.comp (D.delta) (D.lambda2 r)) ∧
      (Function.comp (D.lambda1 r) (D.delta) =
        Function.comp (D.delta) (D.lambda1 r)) ∧
      (Function.comp (D.rho1 r) (D.gamma) =
        Function.comp (D.gamma) (D.rho1 r)) ∧
      (Function.comp (D.rho2 r) (D.gamma) =
        Function.comp (D.gamma) (D.rho2 r)) ∧
      (Function.comp (D.rho1 r) (D.eta) =
        Function.comp (D.lambda1 r) (D.eta)) ∧
      (Function.comp (D.epsilon) (D.rho1 r) =
        Function.comp (D.epsilon) (D.lambda2 r)) ∧
      (Function.comp (D.rho1 r) (D.mu) =
        Function.comp (D.mu) (D.rho2 r)) ∧
      (Function.comp (D.rho1 r) (D.delta) =
        Function.comp (D.delta) (D.rho1 r)) ∧
      (Function.comp (D.mu) (D.rho1 r) =
        Function.comp (D.mu) (D.lambda2 r)) ∧
      (Function.comp (D.rho2 r) (D.delta) =
        Function.comp (D.lambda2 r) (D.delta))

end Audit.A3451s4
