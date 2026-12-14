import Mathlib

set_option autoImplicit false

namespace Audit.A3262s1

open Classical
def delta {A : Type*} [DecidableEq A] (C : Finset A) (a : A) : Int := if a ∈ C then 1 else 0
def claim_1 : Prop := ∀ {V A : Type*} [DecidableEq A] (src tgt : A → V) (C : Finset A) (x : V) (xt : V × Int), xt.1 = x → (∃ f : {e : A × Int // (src e.1, e.2) = xt} → {a : A // src a = x}, Function.Bijective f ∧ ∀ e : {e : A × Int // (src e.1, e.2) = xt}, (f e).1 = e.1.1) ∧ (∃ f : {e : A × Int // (tgt e.1, e.2 - delta C e.1) = xt} → {a : A // tgt a = x}, Function.Bijective f ∧ ∀ e : {e : A × Int // (tgt e.1, e.2 - delta C e.1) = xt}, (f e).1 = e.1.1)

end Audit.A3262s1
