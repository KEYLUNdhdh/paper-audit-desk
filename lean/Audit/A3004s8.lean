import Mathlib

set_option autoImplicit false

namespace Audit.A3004s8

structure RatFun (k : Nat) where
  eval : (Fin k → ℚ) → ℚ

def permSign (k : Nat) (π : Equiv.Perm (Fin k)) : ℚ :=
  if (Finset.univ.filter fun p : Fin k × Fin k =>
      p.1 < p.2 ∧ π p.1 > π p.2).card % 2 = 0 then
    (1 : ℚ)
  else
    (-1 : ℚ)

def permAction (k : Nat) (π : Equiv.Perm (Fin k))
    (f : RatFun k) : RatFun k where
  eval := fun x => f.eval (fun i => x (π i))

def symAntisymmetrizer (k : Nat) (f : RatFun k) : RatFun k where
  eval := fun x =>
    ∑ π : Equiv.Perm (Fin k),
      permSign k π * (permAction k π f).eval x

def symAntisymmetric (k : Nat) (f : RatFun k) : Prop :=
  ∀ π : Equiv.Perm (Fin k), ∀ x : Fin k → ℚ,
    f.eval x = permSign k π * f.eval (fun i => x (π i))

def claim_1 : Prop :=
  ∀ k : Nat, ∀ f : RatFun k,
    symAntisymmetric k (symAntisymmetrizer k f)

end Audit.A3004s8
