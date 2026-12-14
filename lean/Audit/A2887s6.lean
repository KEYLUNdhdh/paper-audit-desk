import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2887s6

def innerProduct (V : Type) : V → V → ℂ :=
  fun _ _ => 0

def YoungDiagram (d n : ℕ) (lambda : Nat → Nat) : Prop :=
  (∀ i : ℕ, i < d → lambda (i + 1) ≥ lambda (i + 2)) ∧
  (∑ i ∈ Finset.range d, lambda (i + 1) = n) ∧
  lambda (d + 1) = 0

def claim_1 : Prop :=
  ∀ (d n : ℕ) (lambda : Nat → Nat) (V : Type)
    [AddCommGroup V] [Module ℂ V]
    (p q : V →ₗ[ℂ] V) (a b : V),
    YoungDiagram d n lambda →
    (∀ x y : V,
      innerProduct V (q (p x)) (q (p y)) =
        innerProduct V (p x) (q (q (p y)))) →
    (∀ x : V,
      q (q (p x)) =
        (∏ i ∈ Finset.range d, (i + 1) ^ (lambda (i + 1) - lambda (i + 2))) • q (p x)) →
    innerProduct V (q (p a)) (q (p b)) =
      (∏ i ∈ Finset.range d, (i + 1) ^ (lambda (i + 1) - lambda (i + 2))) *
        innerProduct V (p a) (q (p b))

end Audit.A2887s6
