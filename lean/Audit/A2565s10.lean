import Mathlib

set_option autoImplicit false

namespace Audit.A2565s10

inductive BTree : Type where
  | leaf : BTree
  | node : Nat → BTree → BTree → BTree

inductive CubeLine : Type where
  | assumption : List Int → CubeLine

def figureTree : BTree :=
  BTree.node 5
    (BTree.node 2
      (BTree.node 3
        (BTree.node 6 BTree.leaf BTree.leaf)
        BTree.leaf)
      BTree.leaf)
    (BTree.node 3 BTree.leaf (BTree.node 7 BTree.leaf BTree.leaf))

def leafCount : BTree → Nat
  | BTree.leaf => 1
  | BTree.node _ falseBranch trueBranch => leafCount falseBranch + leafCount trueBranch

def leafCubes : BTree → List Int → List (List Int)
  | BTree.leaf, acc => [acc.reverse]
  | BTree.node var falseBranch trueBranch, acc =>
      leafCubes falseBranch ((-(var : Int)) :: acc) ++
        leafCubes trueBranch (((var : Int)) :: acc)

def cubeFile : List CubeLine :=
  [ CubeLine.assumption [5, -3, 0],
    CubeLine.assumption [5, 3, 7, 0],
    CubeLine.assumption [5, 3, -7, 0],
    CubeLine.assumption [-5, 2, 0],
    CubeLine.assumption [-5, -2, 3, -6, 0],
    CubeLine.assumption [-5, -2, 3, 6, 0],
    CubeLine.assumption [-5, -2, -3, 0] ]

def cubeLiterals : List (List Int) :=
  [[5, -3], [5, 3, 7], [5, 3, -7], [-5, 2], [-5, -2, 3, -6], [-5, -2, 3, 6], [-5, -2, -3]]

def lineLits : CubeLine → List Int
  | CubeLine.assumption lits => lits

def litTrue (assignment : Nat → Bool) (lit : Int) : Prop :=
  (0 < lit ∧ assignment lit.toNat = true) ∨ (lit < 0 ∧ assignment lit.natAbs = false)

def cubeTrue (assignment : Nat → Bool) (cube : List Int) : Prop :=
  ∀ lit ∈ cube, litTrue assignment lit

def claim_1 : Prop :=
  figureTree =
    BTree.node 5
      (BTree.node 2
        (BTree.node 3 (BTree.node 6 BTree.leaf BTree.leaf) BTree.leaf)
        BTree.leaf)
      (BTree.node 3 BTree.leaf (BTree.node 7 BTree.leaf BTree.leaf)) ∧
  leafCount figureTree = 7 ∧
  cubeFile =
    [ CubeLine.assumption [5, -3, 0],
      CubeLine.assumption [5, 3, 7, 0],
      CubeLine.assumption [5, 3, -7, 0],
      CubeLine.assumption [-5, 2, 0],
      CubeLine.assumption [-5, -2, 3, -6, 0],
      CubeLine.assumption [-5, -2, 3, 6, 0],
      CubeLine.assumption [-5, -2, -3, 0] ] ∧
  cubeFile.length = 7 ∧
  cubeLiterals =
    [[5, -3], [5, 3, 7], [5, 3, -7], [-5, 2], [-5, -2, 3, -6], [-5, -2, 3, 6], [-5, -2, -3]] ∧
  cubeLiterals.length = 7 ∧
  cubeFile.map lineLits = cubeLiterals.map (fun cube => cube ++ [0]) ∧
  (∀ cube, cube ∈ leafCubes figureTree [] ↔ cube ∈ cubeLiterals) ∧
  (∀ assignment : Nat → Bool, ∃! cube, cube ∈ cubeLiterals ∧ cubeTrue assignment cube)

end Audit.A2565s10
