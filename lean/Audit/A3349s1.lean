import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3349s1

structure CAlgebraEndomorphism (A : Type) [CommRing A] [Algebra ℂ A] where
  toFun : A → A
  map_one : toFun 1 = 1
  map_mul : ∀ a b : A, toFun (a * b) = toFun a * toFun b
  map_smul : ∀ (r : ℂ) (a : A), toFun (r • a) = r • toFun a

structure SigmaTauDerivation (A : Type) [CommRing A] [Algebra ℂ A]
    (σ τ : CAlgebraEndomorphism A) where
  toFun : A → A
  map_add : ∀ a b : A, toFun (a + b) = toFun a + toFun b
  map_smul : ∀ (r : ℂ) (a : A), toFun (r • a) = r • toFun a
  derivation : ∀ a b : A,
    toFun (a * b) = toFun a * τ.toFun b + σ.toFun a * toFun b

def differenceKernel {A : Type} [CommRing A] [Algebra ℂ A]
    (σ τ : CAlgebraEndomorphism A) : Set A :=
  {x | τ.toFun x = σ.toFun x}

def claim_1 : Prop :=
  ∀ {A : Type} [CommRing A] [Algebra ℂ A]
    (σ τ : CAlgebraEndomorphism A) (D : SigmaTauDerivation A σ τ),
    (∀ x ∈ differenceKernel σ τ, ∀ y : A,
      D.toFun x * (τ.toFun y - σ.toFun y) = 0) ∧
    (IsDomain A → σ ≠ τ →
      differenceKernel σ τ ⊆ {x | D.toFun x = 0})

end Audit.A3349s1
