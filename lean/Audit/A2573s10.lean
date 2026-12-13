import Mathlib

set_option autoImplicit false

namespace Audit.A2573s10

inductive Literal where
| pos : Nat -> Literal
| neg : Nat -> Literal
deriving DecidableEq, Repr
inductive BTree where
| leaf : BTree
| node : Nat -> BTree -> BTree -> BTree
deriving DecidableEq, Repr
inductive Prefix where
| assumption : Prefix
deriving DecidableEq, Repr
def holds (assign : Nat -> Bool) : Literal -> Prop
| .pos v => assign v = true
| .neg v => assign v = false
def cubeHolds (assign : Nat -> Bool) (cube : List Literal) : Prop :=
  ∀ lit ∈ cube, holds assign lit
def leafPaths : BTree -> List (List Literal)
| .leaf => [[]]
| .node v tBranch fBranch =>
    (leafPaths tBranch).map (fun p => Literal.pos v :: p) ++
    (leafPaths fBranch).map (fun p => Literal.neg v :: p)
def leafCount : BTree -> Nat
| .leaf => 1
| .node _ tBranch fBranch => leafCount tBranch + leafCount fBranch
def treeFig3 : BTree :=
  BTree.node 5
    (BTree.node 3 (BTree.node 7 BTree.leaf BTree.leaf) BTree.leaf)
    (BTree.node 2 BTree.leaf (BTree.node 3 (BTree.node 6 BTree.leaf BTree.leaf) BTree.leaf))
def literalCubes : List (List Literal) :=
  [ [Literal.pos 5, Literal.neg 3],
    [Literal.pos 5, Literal.pos 3, Literal.pos 7],
    [Literal.pos 5, Literal.pos 3, Literal.neg 7],
    [Literal.neg 5, Literal.pos 2],
    [Literal.neg 5, Literal.neg 2, Literal.pos 3, Literal.neg 6],
    [Literal.neg 5, Literal.neg 2, Literal.pos 3, Literal.pos 6],
    [Literal.neg 5, Literal.neg 2, Literal.neg 3] ]
def litCode : Literal -> Int
| .pos v => (v : Int)
| .neg v => -(v : Int)
def cubeFile : List (Prefix × List Int) :=
  literalCubes.map (fun c => (Prefix.assumption, (c.map litCode) ++ [0]))
def claim_1 : Prop :=
  treeFig3 =
    BTree.node 5
      (BTree.node 3 (BTree.node 7 BTree.leaf BTree.leaf) BTree.leaf)
      (BTree.node 2 BTree.leaf (BTree.node 3 (BTree.node 6 BTree.leaf BTree.leaf) BTree.leaf)) ∧
  leafCount treeFig3 = 7 ∧
  literalCubes.length = 7 ∧
  (∀ c, c ∈ leafPaths treeFig3 ↔ c ∈ literalCubes) ∧
  cubeFile =
    [ (Prefix.assumption, [5, -3, 0]),
      (Prefix.assumption, [5, 3, 7, 0]),
      (Prefix.assumption, [5, 3, -7, 0]),
      (Prefix.assumption, [-5, 2, 0]),
      (Prefix.assumption, [-5, -2, 3, -6, 0]),
      (Prefix.assumption, [-5, -2, 3, 6, 0]),
      (Prefix.assumption, [-5, -2, -3, 0]) ] ∧
  cubeFile.length = 7 ∧
  (∀ assign c, c ∈ literalCubes -> (cubeHolds assign c ↔ ∀ lit ∈ c, holds assign lit))

end Audit.A2573s10
