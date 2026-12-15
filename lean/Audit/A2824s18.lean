import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2824s18

def bw {X : Type*} [MetricSpace X] (x y : X) : Set X :=
  {v | dist x v + dist v y = dist x y}

def co {X : Type*} [MetricSpace X] (x v : X) : Set X :=
  {y | v ∈ bw x y}

def DeltaX (X : Type*) [MetricSpace X] : Set (X → ℝ) :=
  {f | ∀ x y : X, f x + f y ≥ dist x y}

def EdgeSet {X : Type*} [MetricSpace X] (f : X → ℝ) : Set (X × X) :=
  {p | f p.1 + f p.2 = dist p.1 p.2}

def inEdgeSet {X : Type*} [MetricSpace X] (f : X → ℝ) (x y : X) : Prop :=
  f x + f y = dist x y

def claim_1 : Prop :=
  ∀ (X : Type*) [MetricSpace X] (f : X → ℝ), f ∈ DeltaX X →
  ∀ x y xb yb : X,
  inEdgeSet f x y → inEdgeSet f xb yb →
  ((dist x y + dist xb yb ≤ dist x yb + dist xb y →
    inEdgeSet f x yb ∧ inEdgeSet f xb y) ∧
   ((co x y ∩ co xb yb).Nonempty →
    inEdgeSet f x yb ∧ inEdgeSet f xb y) ∧
   ((bw x yb ∩ bw xb y).Nonempty →
    inEdgeSet f x yb ∧ inEdgeSet f xb y) ∧
   ((bw x y ∩ bw xb yb).Nonempty →
    ∃ v ∈ bw x y ∩ bw xb yb, co x v = co xb v →
    inEdgeSet f x yb ∧ inEdgeSet f xb y))

end Audit.A2824s18
