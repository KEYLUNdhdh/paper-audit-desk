import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s3

structure CoverGraph where
  Vertex : Type
  Adj : Vertex → Vertex → Prop
  n : ℕ
  c : ℤ
  distanceRegular : Prop
  twoFoldCover : Prop

def CoverGraph.distanceTwo (X : CoverGraph) : CoverGraph where
  Vertex := X.Vertex
  Adj := fun x y => ∃ z, X.Adj x z ∧ X.Adj z y ∧ ¬ X.Adj x y
  n := X.n
  c := (X.n : ℤ) - 2 - X.c
  distanceRegular := X.distanceRegular
  twoFoldCover := X.twoFoldCover

def IsDistanceRegular2FoldCover (X : CoverGraph) : Prop :=
  X.distanceRegular ∧ X.twoFoldCover ∧
    0 ≤ X.c ∧ X.c ≤ (X.n : ℤ) - 2

def CoverGraph.delta (X : CoverGraph) : ℤ :=
  (X.n : ℤ) - 2 * X.c - 2

def claim_1 : Prop :=
  ∀ (X : CoverGraph),
    IsDistanceRegular2FoldCover X →
      IsDistanceRegular2FoldCover X.distanceTwo ∧
        X.distanceTwo.delta = -X.delta

end Audit.A3528s3
