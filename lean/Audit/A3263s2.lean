import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3263s2

def IsLeftBraceMul {B : Type*} [AddCommGroup B] (mul : B → B → B) : Prop :=
  (∀ a b c, mul a (mul b c) = mul (mul a b) c) ∧
  (∀ a, mul a 0 = a ∧ mul 0 a = a) ∧
  (∀ a, ∃ b, mul a b = 0 ∧ mul b a = 0) ∧
  (∀ a b c, mul a (b + c) + a = mul a b + mul a c)

def IsoToStd {B S : Type*} [AddCommGroup B] [AddCommGroup S]
    (mulB : B → B → B) (formula : S → S → S) : Prop :=
  ∃ e : B → S, Function.Bijective e ∧
    (∀ x y, e (x + y) = e x + e y) ∧
    (∀ x y, e (mulB x y) = formula (e x) (e y))

def MultIsoTo {B T : Type*} [AddCommGroup B] [AddCommGroup T]
    (mulB : B → B → B) : Prop :=
  ∃ f : B → Multiplicative T, Function.Bijective f ∧
    ∀ x y, f (mulB x y) = f x * f y

def claim_1 : Prop :=
  ∀ (p : ℕ), p.Prime →
  ((∀ (B : Type*) [AddCommGroup B] (mulB : B → B → B),
      IsLeftBraceMul mulB → Nat.card B = p →
      IsoToStd mulB (fun x y : ZMod p => x + y) ∧
      MultIsoTo (T := ZMod p) mulB) ∧
  IsLeftBraceMul (fun x y : ZMod p => x + y) ∧
  MultIsoTo (T := ZMod p) (fun x y : ZMod p => x + y) ∧
  (∀ (B : Type*) [AddCommGroup B] (mulB : B → B → B),
      IsLeftBraceMul mulB →
      (∃ e : B → ZMod (p ^ 2), Function.Bijective e ∧
        ∀ x y, e (x + y) = e x + e y) →
      (IsoToStd mulB (fun x y : ZMod (p ^ 2) => x + y) ∧
        MultIsoTo (T := ZMod (p ^ 2)) mulB) ∨
      (IsoToStd mulB (fun x y : ZMod (p ^ 2) => x + y + (p : ZMod (p ^ 2)) * x * y) ∧
        ((p = 2 → MultIsoTo (T := ZMod 2 × ZMod 2) mulB) ∧
         (p ≠ 2 → MultIsoTo (T := ZMod (p ^ 2)) mulB)))) ∧
  IsLeftBraceMul (fun x y : ZMod (p ^ 2) => x + y) ∧
  MultIsoTo (T := ZMod (p ^ 2)) (fun x y : ZMod (p ^ 2) => x + y) ∧
  IsLeftBraceMul (fun x y : ZMod (p ^ 2) => x + y + (p : ZMod (p ^ 2)) * x * y) ∧
  ((p = 2 → MultIsoTo (T := ZMod 2 × ZMod 2)
      (fun x y : ZMod (p ^ 2) => x + y + (p : ZMod (p ^ 2)) * x * y)) ∧
   (p ≠ 2 → MultIsoTo (T := ZMod (p ^ 2))
      (fun x y : ZMod (p ^ 2) => x + y + (p : ZMod (p ^ 2)) * x * y))) ∧
  (∀ (B : Type*) [AddCommGroup B] (mulB : B → B → B),
      IsLeftBraceMul mulB →
      (∃ e : B → ZMod p × ZMod p, Function.Bijective e ∧
        ∀ x y, e (x + y) = e x + e y) →
      (IsoToStd mulB (fun x y : ZMod p × ZMod p => x + y) ∧
        MultIsoTo (T := ZMod p × ZMod p) mulB) ∨
      (IsoToStd mulB
          (fun a b : ZMod p × ZMod p => (a.1 + b.1 + a.2 * b.2, a.2 + b.2)) ∧
        ((p = 2 → MultIsoTo (T := ZMod 4) mulB) ∧
         (p ≠ 2 → MultIsoTo (T := ZMod p × ZMod p) mulB)))) ∧
  IsLeftBraceMul (fun x y : ZMod p × ZMod p => x + y) ∧
  MultIsoTo (T := ZMod p × ZMod p) (fun x y : ZMod p × ZMod p => x + y) ∧
  IsLeftBraceMul
    (fun a b : ZMod p × ZMod p => (a.1 + b.1 + a.2 * b.2, a.2 + b.2)) ∧
  ((p = 2 → MultIsoTo (T := ZMod 4)
      (fun a b : ZMod p × ZMod p => (a.1 + b.1 + a.2 * b.2, a.2 + b.2))) ∧
   (p ≠ 2 → MultIsoTo (T := ZMod p × ZMod p)
      (fun a b : ZMod p × ZMod p => (a.1 + b.1 + a.2 * b.2, a.2 + b.2)))))

end Audit.A3263s2
