import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3263s1

def IsLeftBraceMul {B : Type*} [AddCommGroup B] (mul : B → B → B) : Prop :=
  (∀ a b c, mul a (mul b c) = mul (mul a b) c) ∧
  (∀ a, mul a 0 = a ∧ mul 0 a = a) ∧
  (∀ a, ∃ b, mul a b = 0 ∧ mul b a = 0) ∧
  (∀ a b c, mul a (b + c) + a = mul a b + mul a c)

def IsAddAutFun {H : Type*} [AddCommGroup H] (f : H → H) : Prop :=
  Function.Bijective f ∧ ∀ x y, f (x + y) = f x + f y

def IsSigma {B H : Type*} [AddCommGroup B] [AddCommGroup H]
    (mulB : B → B → B) (σ : B → H → H) : Prop :=
  Function.Injective σ ∧
  (∀ g, IsAddAutFun (σ g)) ∧
  (∀ x, σ 0 x = x) ∧
  (∀ g₁ g₂ x, σ (mulB g₁ g₂) x = σ g₁ (σ g₂ x))

def claim_1 : Prop :=
  ∀ (H B : Type*) [AddCommGroup H] [AddCommGroup B]
    (mulB : B → B → B), IsLeftBraceMul mulB →
  ∀ (σ : B → H → H) (h : H →+ B),
    IsSigma mulB σ → Function.Surjective h →
    (∀ g m, h (σ g m) = mulB g (h m) - g) →
  ∀ (mulH : H → H → H), mulH = (fun x y => x + σ (h x) y) →
  (IsLeftBraceMul mulH ∧
    (∀ x y, h (mulH x y) = mulB (h x) (h y)) ∧
    (∀ a, (∀ b, mulH a b - a = b) ↔ h a = 0) ∧
    (∃ e : (H ⧸ AddMonoidHom.ker h) → B,
      Function.Bijective e ∧
      (∀ x, e (QuotientAddGroup.mk x : H ⧸ AddMonoidHom.ker h) = h x) ∧
      (∀ x y, e (QuotientAddGroup.mk (x + y) : H ⧸ AddMonoidHom.ker h) =
        e (QuotientAddGroup.mk x : H ⧸ AddMonoidHom.ker h) +
        e (QuotientAddGroup.mk y : H ⧸ AddMonoidHom.ker h)) ∧
      (∀ x y, e (QuotientAddGroup.mk (mulH x y) : H ⧸ AddMonoidHom.ker h) =
        mulB (e (QuotientAddGroup.mk x : H ⧸ AddMonoidHom.ker h))
          (e (QuotientAddGroup.mk y : H ⧸ AddMonoidHom.ker h))))) ∧
  (∀ (σ' : B → H → H) (h' : H →+ B),
    IsSigma mulB σ' → Function.Surjective h' →
    (∀ g m, h' (σ' g m) = mulB g (h' m) - g) →
    ∀ (mulH' : H → H → H), mulH' = (fun x y => x + σ' (h' x) y) →
    ((∃ (F : H → H) (Finv : H → H),
        IsAddAutFun F ∧ IsAddAutFun Finv ∧
        (∀ x, Finv (F x) = x ∧ F (Finv x) = x) ∧
        (∀ x y, F (mulH x y) = mulH' (F x) (F y))) ↔
     (∃ (F : H → H) (Finv : H → H),
        IsAddAutFun F ∧ IsAddAutFun Finv ∧
        (∀ x, Finv (F x) = x ∧ F (Finv x) = x) ∧
        (∀ m x, σ' (h' m) x = Finv (σ (h (F m)) (F x)))))) ∧
  (∀ (G : Type*) [AddCommGroup G] (mulG : G → G → G), IsLeftBraceMul mulG →
    ∃ σq : (G ⧸ AddSubgroup.closure {a | ∀ b, mulG a b - a = b}) → G → G,
      Function.Injective σq ∧
      (∀ q, IsAddAutFun (σq q)) ∧
      (∀ g x, σq (QuotientAddGroup.mk g) x = mulG g x - g) ∧
      (∀ g₁ g₂ x, σq (QuotientAddGroup.mk (mulG g₁ g₂)) x =
        σq (QuotientAddGroup.mk g₁) (σq (QuotientAddGroup.mk g₂) x)) ∧
      Function.Surjective
        (fun g : G => (QuotientAddGroup.mk g :
          G ⧸ AddSubgroup.closure {a | ∀ b, mulG a b - a = b})) ∧
      (∀ g m, (QuotientAddGroup.mk (σq (QuotientAddGroup.mk g) m) :
          G ⧸ AddSubgroup.closure {a | ∀ b, mulG a b - a = b}) =
        (QuotientAddGroup.mk (mulG g m) :
          G ⧸ AddSubgroup.closure {a | ∀ b, mulG a b - a = b}) -
        (QuotientAddGroup.mk m :
          G ⧸ AddSubgroup.closure {a | ∀ b, mulG a b - a = b})))

end Audit.A3263s1
