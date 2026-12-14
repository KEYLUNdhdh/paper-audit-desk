import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s24

def HasPerfectMatching {k h : Nat} (E : Fin k -> Fin h -> Prop)
    (I : Finset (Fin h)) (J : Finset (Fin k)) : Prop :=
  ∃ f : Fin h -> Fin k,
    (∀ j ∈ I, f j ∈ J ∧ E (f j) j) ∧
    Set.InjOn f I ∧
    ∀ i ∈ J, ∃ j ∈ I, f j = i

def SubsMatching {k h : Nat} {F : Type} [Field F] (E : Fin k -> Fin h -> Prop)
    (c : Fin h -> Fin k -> F) : Prop :=
  ∀ j i, (c j i ≠ 0 ↔ E i j)

def SubmatrixInvertible {k h : Nat} {F : Type} [Field F]
    (c : Fin h -> Fin k -> F) (I : Finset (Fin h)) (J : Finset (Fin k)) : Prop :=
  ∃ B : Matrix I J F,
    (Matrix.of (fun a b => c b.1 a.1) : Matrix J I F) * B = 1 ∧
    B * (Matrix.of (fun a b => c b.1 a.1) : Matrix J I F) = 1

def InGeneralPosition {k h : Nat} {F : Type} [Field F] (E : Fin k -> Fin h -> Prop)
    (c : Fin h -> Fin k -> F) : Prop :=
  SubsMatching E c ∧
  ∀ I : Finset (Fin h), ∀ J : Finset (Fin k),
    HasPerfectMatching E I J -> SubmatrixInvertible c I J

def HallCondition {k h : Nat} (E : Fin k -> Fin h -> Prop)
    (S : Finset (Fin k)) (T : Finset (Fin h)) : Prop :=
  ∃ f : Fin k -> Fin h,
    (∀ i ∈ S, f i ∉ T ∧ E i (f i)) ∧ Set.InjOn f S

def Correctable {k h : Nat} {F : Type} [Field F]
    (c : Fin h -> Fin k -> F) (S : Finset (Fin k)) (T : Finset (Fin h)) : Prop :=
  ∀ i ∈ S, Pi.single i (1 : F) ∈ Submodule.span F
    ({x : Fin k -> F | ∃ i' : Fin k, i' ∉ S ∧ x = Pi.single i' (1 : F)} ∪
     {x : Fin k -> F | ∃ j : Fin h, j ∉ T ∧ x = c j})

def IsGeneralizedPyramidCode {k h : Nat} {F : Type} [Field F]
    (E : Fin k -> Fin h -> Prop) (c : Fin h -> Fin k -> F) : Prop :=
  ∀ S : Finset (Fin k), ∀ T : Finset (Fin h),
    HallCondition E S T -> Correctable c S T

def claim_1 : Prop :=
  ∀ {F : Type} [Field F] (k h : Nat) (c : Fin h -> Fin k -> F)
    (E : Fin k -> Fin h -> Prop),
    (∀ i j, E i j ↔ c j i ≠ 0) ->
    (IsGeneralizedPyramidCode E c ↔ InGeneralPosition E c)

end Audit.A3759s24
