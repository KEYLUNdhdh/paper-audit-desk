import Mathlib

set_option autoImplicit false

namespace Audit.A2565s5

inductive Vv where
  | a
  | b
  | c
  | d
deriving DecidableEq

inductive Lit where
  | pos (v : Vv)
  | neg (v : Vv)
deriving DecidableEq

def complLit : Lit -> Lit
  | .pos v => .neg v
  | .neg v => .pos v

def pa : Lit := .pos .a
def na : Lit := .neg .a
def pb : Lit := .pos .b
def nb : Lit := .neg .b
def pc : Lit := .pos .c
def nc : Lit := .neg .c
def pd : Lit := .pos .d
def nd : Lit := .neg .d

def allLits : List Lit := [pa, pb, pc, pd, na, nb, nc, nd]

def unitSimplify (F : List (Finset Lit)) (l : Lit) : List (Finset Lit) :=
  (F.filter (fun C => l ∉ C)).map (fun C => C.erase (complLit l))

inductive UpConflict : List (Finset Lit) -> Prop where
  | emptyMem {F : List (Finset Lit)} (h : (∅ : Finset Lit) ∈ F) : UpConflict F
  | complementary {F : List (Finset Lit)} {l : Lit} (h1 : ({l} : Finset Lit) ∈ F) (h2 : ({complLit l} : Finset Lit) ∈ F) : UpConflict F
  | step {F : List (Finset Lit)} {l : Lit} (h : ({l} : Finset Lit) ∈ F) (hc : UpConflict (unitSimplify F l)) : UpConflict F

def negUnits (C : Finset Lit) : List (Finset Lit) :=
  (allLits.filter (fun l => l ∈ C)).map (fun l => ({complLit l} : Finset Lit))

def IsAsymTaut (F : List (Finset Lit)) (C : Finset Lit) : Prop :=
  UpConflict (F ++ negUnits C)

def IsRAT (F : List (Finset Lit)) (C : Finset Lit) (x : Lit) : Prop :=
  x ∈ C ∧ ∀ D ∈ F, complLit x ∈ D -> UpConflict (F ++ negUnits (C ∪ D.erase (complLit x)))

def exampleFormula : List (Finset Lit) :=
  [({pa, pb, nc} : Finset Lit), ({na, nb, pc} : Finset Lit), ({pb, pc, nd} : Finset Lit), ({nb, nc, pd} : Finset Lit), ({pa, pc, pd} : Finset Lit), ({na, nc, nd} : Finset Lit), ({na, pb, pd} : Finset Lit), ({pa, nb, nd} : Finset Lit)]

def figureFormula : List (Finset Lit) :=
  [({pa, pb, nc} : Finset Lit), ({na, nb, pc} : Finset Lit), ({pb, pc, nd} : Finset Lit), ({nb, nc, pd} : Finset Lit), ({na, nc, nd} : Finset Lit), ({pa, pc, pd} : Finset Lit), ({na, pb, pd} : Finset Lit), ({pa, nb, nd} : Finset Lit)]

def afterFirst : List (Finset Lit) :=
  figureFormula ++ [({na} : Finset Lit)]

def afterDeletion : List (Finset Lit) :=
  afterFirst.erase ({na, pb, pd} : Finset Lit)

def afterSecond : List (Finset Lit) :=
  afterDeletion ++ [({pb} : Finset Lit)]

def afterEmpty : List (Finset Lit) :=
  afterSecond ++ [(∅ : Finset Lit)]

def litOfInt (n : Int) : Lit :=
  if n = 1 then pa
  else if n = -1 then na
  else if n = 2 then pb
  else if n = -2 then nb
  else if n = 3 then pc
  else if n = -3 then nc
  else if n = 4 then pd
  else if n = -4 then nd
  else pa

def dimacsHeader : Nat × Nat := (4, 8)

def dimacsLines : List (List Int) :=
  [[1, 2, -3], [-1, -2, 3], [2, 3, -4], [-2, -3, 4], [-1, -3, -4], [1, 3, 4], [-1, 2, 4], [1, -2, -4]]

def dratProofLines : List (Bool × List Int) :=
  [(false, [-1]), (true, [-1, 2, 4]), (false, [2]), (false, [])]

def decodedFigureFormula : List (Finset Lit) :=
  dimacsLines.map (fun line => (line.map litOfInt).toFinset)

def claim_1 : Prop :=
  exampleFormula = [({pa, pb, nc} : Finset Lit), ({na, nb, pc} : Finset Lit), ({pb, pc, nd} : Finset Lit), ({nb, nc, pd} : Finset Lit), ({pa, pc, pd} : Finset Lit), ({na, nc, nd} : Finset Lit), ({na, pb, pd} : Finset Lit), ({pa, nb, nd} : Finset Lit)] ∧
  figureFormula = [({pa, pb, nc} : Finset Lit), ({na, nb, pc} : Finset Lit), ({pb, pc, nd} : Finset Lit), ({nb, nc, pd} : Finset Lit), ({na, nc, nd} : Finset Lit), ({pa, pc, pd} : Finset Lit), ({na, pb, pd} : Finset Lit), ({pa, nb, nd} : Finset Lit)] ∧
  List.Perm figureFormula exampleFormula ∧
  dimacsHeader = (4, 8) ∧
  dimacsLines = [[1, 2, -3], [-1, -2, 3], [2, 3, -4], [-2, -3, 4], [-1, -3, -4], [1, 3, 4], [-1, 2, 4], [1, -2, -4]] ∧
  decodedFigureFormula = figureFormula ∧
  litOfInt 1 = pa ∧ litOfInt 2 = pb ∧ litOfInt 3 = pc ∧ litOfInt 4 = pd ∧
  litOfInt (-1) = na ∧ litOfInt (-2) = nb ∧ litOfInt (-3) = nc ∧ litOfInt (-4) = nd ∧
  dratProofLines = [(false, [-1]), (true, [-1, 2, 4]), (false, [2]), (false, ([] : List Int))] ∧
  ([-1].map litOfInt).toFinset = ({na} : Finset Lit) ∧
  ([-1, 2, 4].map litOfInt).toFinset = ({na, pb, pd} : Finset Lit) ∧
  ([2].map litOfInt).toFinset = ({pb} : Finset Lit) ∧
  (([] : List Int).map litOfInt).toFinset = (∅ : Finset Lit) ∧
  ({pa, pb, nc} : Finset Lit) ∈ exampleFormula ∧
  ({pa, pc, pd} : Finset Lit) ∈ exampleFormula ∧
  ({pa, nb, nd} : Finset Lit) ∈ exampleFormula ∧
  IsRAT exampleFormula ({na} : Finset Lit) na ∧
  (∀ D ∈ exampleFormula, pa ∈ D -> IsAsymTaut exampleFormula (({na} : Finset Lit) ∪ D.erase pa)) ∧
  UpConflict (exampleFormula ++ [({pa} : Finset Lit), ({nb} : Finset Lit), ({pc} : Finset Lit)]) ∧
  UpConflict (exampleFormula ++ [({pa} : Finset Lit), ({nc} : Finset Lit), ({nd} : Finset Lit)]) ∧
  UpConflict (exampleFormula ++ [({pa} : Finset Lit), ({pb} : Finset Lit), ({pd} : Finset Lit)]) ∧
  IsRAT figureFormula ({na} : Finset Lit) na ∧
  afterFirst = figureFormula ++ [({na} : Finset Lit)] ∧
  ({na, pb, pd} : Finset Lit) ∈ afterFirst ∧
  afterDeletion = afterFirst.erase ({na, pb, pd} : Finset Lit) ∧
  IsRAT afterDeletion ({pb} : Finset Lit) pb ∧
  afterSecond = afterDeletion ++ [({pb} : Finset Lit)] ∧
  IsAsymTaut afterSecond (∅ : Finset Lit) ∧
  UpConflict afterSecond ∧
  afterEmpty = afterSecond ++ [(∅ : Finset Lit)] ∧
  (∅ : Finset Lit) ∈ afterEmpty

end Audit.A2565s5
