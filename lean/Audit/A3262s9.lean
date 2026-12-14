import Mathlib

set_option autoImplicit false

namespace Audit.A3262s9

structure TruncatedQuiver where
  Vertex : Type
  Arrow : Type
  Src : Arrow → Vertex
  Tgt : Arrow → Vertex
  Cut : Arrow → Bool
  Cycle : List Arrow → Prop

def IsSufficientlyCyclic (q : TruncatedQuiver) : Prop :=
  ∀ a : q.Arrow,
    ∃ p : List q.Arrow,
      q.Cycle p ∧ a ∈ p ∧
        (p.filter (fun b : q.Arrow => q.Cut b = true)).length ≤ 1

def IsSource (q : TruncatedQuiver) (x : q.Vertex) : Prop :=
  ∀ a : q.Arrow, q.Tgt a = x → q.Cut a = false

def IsSink (q : TruncatedQuiver) (x : q.Vertex) : Prop :=
  ∀ a : q.Arrow, q.Src a = x → q.Cut a = false

def IsStrictSource (q : TruncatedQuiver) (x : q.Vertex) : Prop :=
  (∀ a : q.Arrow, q.Tgt a = x → q.Cut a = true) ∧
    (∀ a : q.Arrow, q.Src a = x → q.Cut a = false)

def IsStrictSink (q : TruncatedQuiver) (x : q.Vertex) : Prop :=
  (∀ a : q.Arrow, q.Src a = x → q.Cut a = true) ∧
    (∀ a : q.Arrow, q.Tgt a = x → q.Cut a = false)

def claim_1 : Prop :=
  ∀ q : TruncatedQuiver,
    IsSufficientlyCyclic q →
      (∀ x : q.Vertex, IsSource q x → IsStrictSource q x) ∧
      (∀ x : q.Vertex, IsSink q x → IsStrictSink q x)

end Audit.A3262s9
