import Mathlib

set_option autoImplicit false

namespace Audit.A2573s5

abbrev Lit := Fin 4 × Bool

def negLit (l : Lit) : Lit := (l.1, !l.2)

def va : Lit := (0, true)
def vb : Lit := (1, true)
def vc : Lit := (2, true)
def vd : Lit := (3, true)

def Ftext : List (Finset Lit) :=
  [{va, vb, negLit vc},
   {negLit va, negLit vb, vc},
   {vb, vc, negLit vd},
   {negLit vb, negLit vc, vd},
   {va, vc, vd},
   {negLit va, negLit vc, negLit vd},
   {negLit va, vb, vd},
   {va, negLit vb, negLit vd}]

def Ffig : List (Finset Lit) :=
  [{va, vb, negLit vc},
   {negLit va, negLit vb, vc},
   {vb, vc, negLit vd},
   {negLit vb, negLit vc, vd},
   {negLit va, negLit vc, negLit vd},
   {va, vc, vd},
   {negLit va, vb, vd},
   {va, negLit vb, negLit vd}]

def dimacsInts : List (List Int) :=
  [[1, 2, -3], [-1, -2, 3], [2, 3, -4], [-2, -3, 4],
   [-1, -3, -4], [1, 3, 4], [-1, 2, 4], [1, -2, -4]]

def dimacsHeader : Nat × Nat := (4, 8)

def dratSteps : List (List Int × Bool) :=
  [([-1], false), ([-1, 2, 4], true), ([2], false), ([], false)]

def repLit (n : Int) : Lit :=
  if n = 1 then va
  else if n = 2 then vb
  else if n = 3 then vc
  else if n = 4 then vd
  else if n = -1 then negLit va
  else if n = -2 then negLit vb
  else if n = -3 then negLit vc
  else if n = -4 then negLit vd
  else va

def upStep (F : List (Finset Lit)) (l : Lit) : List (Finset Lit) :=
  F.filterMap (fun C => if l ∈ C then none else some (C.erase (negLit l)))

inductive UpConf : List (Finset Lit) → Prop where
  | emptyClause {F : List (Finset Lit)} : (∅ : Finset Lit) ∈ F → UpConf F
  | complementary {F : List (Finset Lit)} {l : Lit} :
      ({l} : Finset Lit) ∈ F → ({negLit l} : Finset Lit) ∈ F → UpConf F
  | step {F : List (Finset Lit)} {l : Lit} :
      ({l} : Finset Lit) ∈ F → UpConf (upStep F l) → UpConf F

def IsAt (F : List (Finset Lit)) (C : Finset Lit) : Prop :=
  ∃ Ls : List (Finset Lit),
    (∀ l : Lit, l ∈ C → ({negLit l} : Finset Lit) ∈ Ls) ∧
    (∀ D : Finset Lit, D ∈ Ls → ∃ l : Lit, l ∈ C ∧ D = {negLit l}) ∧
    UpConf (F ++ Ls)

def RatOn (F : List (Finset Lit)) (C : Finset Lit) (x : Lit) : Prop :=
  x ∈ C ∧ ∀ D ∈ F, negLit x ∈ D → IsAt F (C ∪ D.erase (negLit x))

def FafterFirst : List (Finset Lit) := Ffig ++ [{negLit va}]

def FafterDelete : List (Finset Lit) := FafterFirst.erase {negLit va, vb, vd}

def FafterSecond : List (Finset Lit) := FafterDelete ++ [{vb}]

def claim_1 : Prop :=
  Ftext =
    [{va, vb, negLit vc},
     {negLit va, negLit vb, vc},
     {vb, vc, negLit vd},
     {negLit vb, negLit vc, vd},
     {va, vc, vd},
     {negLit va, negLit vc, negLit vd},
     {negLit va, vb, vd},
     {va, negLit vb, negLit vd}] ∧
  Ffig =
    [{va, vb, negLit vc},
     {negLit va, negLit vb, vc},
     {vb, vc, negLit vd},
     {negLit vb, negLit vc, vd},
     {negLit va, negLit vc, negLit vd},
     {va, vc, vd},
     {negLit va, vb, vd},
     {va, negLit vb, negLit vd}] ∧
  dimacsInts =
    [[1, 2, -3], [-1, -2, 3], [2, 3, -4], [-2, -3, 4],
     [-1, -3, -4], [1, 3, 4], [-1, 2, 4], [1, -2, -4]] ∧
  dimacsHeader = (4, 8) ∧
  repLit 1 = va ∧ repLit 2 = vb ∧ repLit 3 = vc ∧ repLit 4 = vd ∧
  repLit (-1) = negLit va ∧ repLit (-2) = negLit vb ∧
  repLit (-3) = negLit vc ∧ repLit (-4) = negLit vd ∧
  dratSteps = [([-1], false), ([-1, 2, 4], true), ([2], false), ([], false)] ∧
  (∀ D ∈ Ftext, va ∈ D → IsAt Ftext ({negLit va} ∪ D.erase va)) ∧
  RatOn Ftext {negLit va} (negLit va) ∧
  UpConf (Ftext ++ [{va}, {negLit vb}, {vc}]) ∧
  {va, vb, negLit vc} ∈ Ftext ∧
  UpConf (Ftext ++ [{va}, {negLit vc}, {negLit vd}]) ∧
  {va, vc, vd} ∈ Ftext ∧
  UpConf (Ftext ++ [{va}, {vb}, {vd}]) ∧
  {va, negLit vb, negLit vd} ∈ Ftext ∧
  {negLit va, vb, vd} ∈ FafterFirst ∧
  RatOn Ffig {negLit va} (negLit va) ∧
  RatOn FafterDelete {vb} vb ∧
  UpConf FafterSecond ∧
  (∅ : Finset Lit) ∈ FafterSecond ++ [∅]

end Audit.A2573s5
