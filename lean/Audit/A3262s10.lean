import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3262s10

structure TruncatedQuiver where
  Vertex : Type
  Arrow : Type
  Slice : Type
  arrows : Set Arrow
  compatible : Set Arrow → Set Arrow → Prop
  strictSource : Set Arrow → Vertex → Prop
  strictSink : Set Arrow → Vertex → Prop
  cutPlus : Set Arrow → Vertex → Set Arrow
  cutMinus : Set Arrow → Vertex → Set Arrow
  grade : Set Arrow → Int → Int
  cycleContains : Arrow → Int → Prop
  slices : Set Slice
  isSlice : Slice → Prop
  sliceStrictSource : Slice → Vertex → Prop
  sliceStrictSink : Slice → Vertex → Prop
  slicePlus : Slice → Vertex → Slice
  sliceMinus : Slice → Vertex → Slice

inductive CutStep (Q : TruncatedQuiver) :
    Set Q.Arrow → Set Q.Arrow → Prop
  | plus {C : Set Q.Arrow} {x : Q.Vertex}
      (h : Q.strictSource C x) : CutStep Q C (Q.cutPlus C x)
  | minus {C : Set Q.Arrow} {x : Q.Vertex}
      (h : Q.strictSink C x) : CutStep Q C (Q.cutMinus C x)

inductive SliceStep (Q : TruncatedQuiver) :
    Q.Slice → Q.Slice → Prop
  | plus {S : Q.Slice} {x : Q.Vertex}
      (h : Q.sliceStrictSource S x) : SliceStep Q S (Q.slicePlus S x)
  | minus {S : Q.Slice} {x : Q.Vertex}
      (h : Q.sliceStrictSink S x) : SliceStep Q S (Q.sliceMinus S x)

def TruncatedQuiver.EnoughCompatibles
    (Q : TruncatedQuiver) (C : Set Q.Arrow) : Prop :=
  ∀ a ∈ Q.arrows, ∃ C' : Set Q.Arrow,
    Q.compatible C C' ∧ a ∈ C'

def TruncatedQuiver.SufficientlyCyclic
    (Q : TruncatedQuiver) (C : Set Q.Arrow) : Prop :=
  ∀ a ∈ Q.arrows, ∃ p : Int,
    Q.cycleContains a p ∧ Q.grade C p ≤ 1

def claim_1 : Prop :=
  ∀ (Q : TruncatedQuiver) (C : Set Q.Arrow),
    Q.EnoughCompatibles C → Q.SufficientlyCyclic C →
    (∀ C' C'' : Set Q.Arrow,
      Q.compatible C C' → Q.compatible C C'' →
      Relation.ReflTransGen (CutStep Q) C' C'') ∧
    (∀ S T : Q.Slice,
      S ∈ Q.slices → T ∈ Q.slices →
      Relation.ReflTransGen (SliceStep Q) S T)

end Audit.A3262s10
