import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2697s2

structure Holomorph (A : Type) where
  add : A → A → A
  zero : A
  neg : A → A
  mul : A → A → A
  one : A
  inv : A → A

def holMul {A : Type} (add : A → A → A)
    (x y : A × (A → A)) : A × (A → A) :=
  (add x.1 (x.2 y.1), fun z => x.2 (y.2 z))

structure LeftBrace where
  carrier : Type
  add : carrier → carrier → carrier
  zero : carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  one : carrier
  inv : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_one : ∀ a, mul a one = a
  one_mul : ∀ a, mul one a = a
  mul_inv : ∀ a, mul a (inv a) = one
  inv_mul : ∀ a, mul (inv a) a = one
  brace_law : ∀ a b c, add (mul a (add b c)) a = add (mul a b) (mul a c)
  lam : carrier → (carrier → carrier)
  lam_zero : ∀ g, lam g zero = zero
  lam_add : ∀ g a b, lam g (add a b) = add (lam g a) (lam g b)
  lam_neg : ∀ g a, lam g (neg a) = neg (lam g a)
  lam_mul : ∀ g h, lam (mul g h) = fun x => lam g (lam h x)

def claim_1 : Prop :=
  ∀ B : LeftBrace,
    Function.Injective (fun g : B.carrier => (g, B.lam g)) ∧
    ∀ g h : B.carrier,
      holMul B.add (g, B.lam g) (h, B.lam h) =
        (B.mul g h, B.lam (B.mul g h))

end Audit.A2697s2
