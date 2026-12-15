import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3262s3

noncomputable def indOf {A : Type} (C : Set A) (a : A) : ℤ :=
  Set.indicator C (fun _ => (1 : ℤ)) a

inductive DAr {V A : Type} (s e : A → V) : V → V → Type where
  | fwd {x y : V} (a : A) (hs : s a = x) (he : e a = y) : DAr s e x y
  | inv {x y : V} (a : A) (hs : e a = x) (he : s a = y) : DAr s e x y

inductive Walk {V A : Type} (s e : A → V) : V → V → Type where
  | nil (x : V) : Walk s e x x
  | cons {x y z : V} (d : DAr s e x y) (p : Walk s e y z) : Walk s e x z

noncomputable def gradeDAr {V A : Type} {s e : A → V} {x y : V} (C : Set A) : DAr s e x y → ℤ
  | .fwd a _ _ => indOf C a
  | .inv a _ _ => -indOf C a

noncomputable def gradeWalk {V A : Type} {s e : A → V} {x y : V} (C : Set A) : Walk s e x y → ℤ
  | .nil _ => 0
  | .cons d p => gradeDAr C d + gradeWalk C p

def Compatible {V A : Type} (s e : A → V) (C C' : Set A) : Prop :=
  ∀ (x : V) (p : Walk s e x x), gradeWalk C p = gradeWalk C' p

def sourceZ {V A : Type} (s : A → V) (d : A × ℤ) : V × ℤ :=
  (s d.1, d.2)

noncomputable def targetZ {V A : Type} (e : A → V) (C : Set A) (d : A × ℤ) : V × ℤ :=
  (e d.1, d.2 - indOf C d.1)

def claim_1 : Prop :=
  ∀ (V A : Type) (s e : A → V) (C C' : Set A),
    Compatible s e C C' ↔
      ∃ (fv : V × ℤ → V × ℤ) (fa : A × ℤ → A × ℤ),
        Function.Bijective fv ∧
        Function.Bijective fa ∧
        (∀ d : A × ℤ, fv (sourceZ s d) = sourceZ s (fa d)) ∧
        (∀ d : A × ℤ, fv (targetZ e C d) = targetZ e C' (fa d)) ∧
        (∀ v : V × ℤ, (fv v).1 = v.1) ∧
        (∀ d : A × ℤ, (fa d).1 = d.1) ∧
        (∀ v : V × ℤ, fv (v.1, v.2 + 1) = ((fv v).1, (fv v).2 + 1)) ∧
        (∀ d : A × ℤ, fa (d.1, d.2 + 1) = ((fa d).1, (fa d).2 + 1))

end Audit.A3262s3
