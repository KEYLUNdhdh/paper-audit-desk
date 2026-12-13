import Mathlib

set_option autoImplicit false

namespace Audit.A3024s2

def Vtx := Option (ZMod 6)

def adjH : Vtx → Vtx → Prop
  | none, some _ => True
  | some _, none => True
  | some i, some j => j = i + 1 ∨ i = j + 1
  | none, none => False

def properH (c : Vtx → Fin 4) : Prop :=
  ∀ u v : Vtx, adjH u v → c u ≠ c v

def tripleH (c : Vtx → Fin 4) : Prop :=
  ∃ u v w : Vtx, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ c u = c v ∧ c v = c w

def equivH (c d : Vtx → Fin 4) : Prop :=
  ∃ a b : ZMod 6, (a = 1 ∨ a = -1) ∧ ∃ p : Fin 4 → Fin 4,
    Function.Bijective p ∧ d none = p (c none) ∧
    ∀ i : ZMod 6, d (some i) = p (c (some (a * i + b)))

noncomputable def repA : Vtx → Fin 4
  | none => 0
  | some i => if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 1 else if i = 3 then 2 else if i = 4 then 1 else 2

noncomputable def repB : Vtx → Fin 4
  | none => 0
  | some i => if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 1 else if i = 3 then 3 else if i = 4 then 1 else 2

noncomputable def repC : Vtx → Fin 4
  | none => 0
  | some i => if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 3 else if i = 3 then 1 else if i = 4 then 2 else 3

noncomputable def repD : Vtx → Fin 4
  | none => 0
  | some i => if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 3 else if i = 3 then 1 else if i = 4 then 3 else 2

def claim_1 : Prop :=
  properH repA ∧ properH repB ∧ properH repC ∧ properH repD ∧
  tripleH repA ∧ tripleH repB ∧ ¬ tripleH repC ∧ ¬ tripleH repD ∧
  ¬ equivH repA repB ∧ ¬ equivH repA repC ∧ ¬ equivH repA repD ∧
  ¬ equivH repB repC ∧ ¬ equivH repB repD ∧ ¬ equivH repC repD ∧
  ∀ c : Vtx → Fin 4, properH c →
    equivH c repA ∨ equivH c repB ∨ equivH c repC ∨ equivH c repD

end Audit.A3024s2
