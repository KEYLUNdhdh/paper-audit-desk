import Mathlib

set_option autoImplicit false

namespace Audit.A3004s9

structure RatFun (k : Nat) where
  eval : (Fin k → ℚ) → ℚ

structure SignedPerm (k : Nat) where
  perm : Equiv.Perm (Fin k)
  epsilon : Fin k → Bool
deriving DecidableEq, Fintype

def permSign (k : Nat) (π : Equiv.Perm (Fin k)) : ℚ :=
  if (Finset.univ.filter fun p : Fin k × Fin k =>
      p.1 < p.2 ∧ π p.1 > π p.2).card % 2 = 0 then
    (1 : ℚ)
  else
    (-1 : ℚ)

def epsilonSign (k : Nat) (g : SignedPerm k) : ℚ :=
  ∏ i : Fin k, if g.epsilon i then (1 : ℚ) else (-1 : ℚ)

def permAction (k : Nat) (π : Equiv.Perm (Fin k))
    (f : RatFun k) : RatFun k where
  eval := fun x => f.eval (fun i => x (π i))

def signAction (k : Nat) (epsilon : Fin k → Bool)
    (f : RatFun k) : RatFun k where
  eval := fun x =>
    f.eval (fun i => if epsilon i then x i else 1 - x i)

def signedAction (k : Nat) (g : SignedPerm k)
    (f : RatFun k) : RatFun k :=
  signAction k g.epsilon (permAction k g.perm f)

def signedSign (k : Nat) (g : SignedPerm k) : ℚ :=
  permSign k g.perm * epsilonSign k g

def signedAntisymmetrizer (k : Nat) (f : RatFun k) : RatFun k where
  eval := fun x =>
    ∑ g : SignedPerm k,
      signedSign k g * (signedAction k g f).eval x

def signedAntisymmetric (k : Nat) (f : RatFun k) : Prop :=
  ∀ g : SignedPerm k, ∀ x : Fin k → ℚ,
    f.eval x = signedSign k g * (signedAction k g f).eval x

def claim_1 : Prop :=
  ∀ k : Nat, ∀ f : RatFun k,
    signedAntisymmetric k (signedAntisymmetrizer k f)

end Audit.A3004s9
