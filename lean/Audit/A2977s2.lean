import Mathlib

set_option autoImplicit false

namespace Audit.A2977s2

def CAlgebraHom {A : Type} [CommRing A] [Algebra ℂ A]
    (f : A → A) : Prop :=
  f 1 = 1 ∧
  (∀ x y : A, f (x + y) = f x + f y) ∧
  (∀ x y : A, f (x * y) = f x * f y) ∧
  (∀ r : ℂ, ∀ x : A, f (r • x) = r • f x)

def TwistedDerivation {A : Type} [CommRing A] [Algebra ℂ A]
    (σ τ : A → A) (D : A → A) : Prop :=
  (∀ x y : A, D (x + y) = D x + D y) ∧
  D 0 = 0 ∧
  (∀ r : ℂ, ∀ x : A, D (r • x) = r • D x) ∧
  (∀ x y : A, D (x * y) = D x * τ y + σ x * D y)

def claim_1 : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A]
    (σ τ : A → A) (D : A → A),
    CAlgebraHom σ ∧
    CAlgebraHom τ ∧
    TwistedDerivation σ τ D ∧
    (∀ a b : A, a * b = 0 → a = 0 ∨ b = 0) ∧
    σ ≠ τ ∧
    ∀ x : A, τ x - σ x = 0 → D x = 0

end Audit.A2977s2
