import Mathlib

set_option autoImplicit false

namespace Audit.A2697s9

structure LeftBrace where
  carrier : Type
  add : carrier → carrier → carrier
  mul : carrier → carrier → carrier
  zero : carrier
  neg : carrier → carrier
  one : carrier
  inv : carrier → carrier
  add_assoc : ∀ a b c : carrier, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : carrier, add a b = add b a
  add_zero : ∀ a : carrier, add a zero = a
  zero_add : ∀ a : carrier, add zero a = a
  neg_add_cancel : ∀ a : carrier, add (neg a) a = zero
  mul_assoc : ∀ a b c : carrier, mul (mul a b) c = mul a (mul b c)
  mul_one : ∀ a : carrier, mul a one = a
  one_mul : ∀ a : carrier, mul one a = a
  mul_inv : ∀ a : carrier, mul a (inv a) = one
  inv_mul : ∀ a : carrier, mul (inv a) a = one
  mul_left_distrib : ∀ a b c : carrier,
    add (mul a (add b c)) a = add (mul a b) (mul a c)

def leftTranslation (B : LeftBrace) (g : B.carrier) : B.carrier → B.carrier :=
  fun h => B.add (B.mul g h) (B.neg h)

def HolPair (B : LeftBrace) : Type :=
  B.carrier × (B.carrier → B.carrier)

def holMul (B : LeftBrace) (x y : HolPair B) : HolPair B :=
  (B.add x.1 (x.2 y.1), fun z => x.2 (y.2 z))

def gamma (B : LeftBrace) (g : B.carrier) : HolPair B :=
  (g, leftTranslation B g)

def claim_1 : Prop :=
  ∀ (B : LeftBrace) (g h : B.carrier),
    holMul B (gamma B g) (gamma B h) = gamma B (B.mul g h)

end Audit.A2697s9
