import Mathlib

set_option autoImplicit false

namespace Audit.A2706s16

abbrev Vec := Fin 13 → Fin 2
abbrev Subspace := Set Vec
abbrev SubspaceFamily := Set Subspace

structure GLVec where
  toFun : Vec → Vec
  inv : Vec → Vec
  leftInverse : ∀ x, inv (toFun x) = x
  rightInverse : ∀ x, toFun (inv x) = x
  zeroPreserved : toFun 0 = 0
  additionPreserved : ∀ x y, toFun (x + y) = toFun x + toFun y

def act (S : SubspaceFamily) (f : Vec → Vec) : SubspaceFamily :=
  Set.image (fun W : Subspace => f '' W) S

def isAutomorphism (S : SubspaceFamily) (f : Vec → Vec) : Prop :=
  (∃ finv : Vec → Vec,
    (∀ x, finv (f x) = x) ∧
    (∀ x, f (finv x) = x)) ∧
  act S f = S

def claim_1 : Prop :=
  ∀ (S1 S2 : SubspaceFamily) (a g : GLVec),
    act S1 a.toFun = S1 →
    act S1 g.toFun = S2 →
    let conjugated : Vec → Vec :=
      fun x => g.inv (a.toFun (g.toFun x))
    let conjugatedInverse : Vec → Vec :=
      fun x => g.inv (a.inv (g.toFun x))
    act S2 conjugated = act S1 (fun x => a.toFun (g.toFun x)) ∧
    act S1 (fun x => a.toFun (g.toFun x)) = act S1 g.toFun ∧
    act S1 g.toFun = S2 ∧
    isAutomorphism S2 conjugated

end Audit.A2706s16
