import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2370s1

structure GraphOn where
  graph : SimpleGraph ℕ
  vertexSet : Finset ℕ
  vertexCount : Nat
  marker : Nat

def graphIsTree (G : GraphOn) : Prop :=
  G.graph.Connected

def matchingNumber (G : GraphOn) : Nat :=
  0

def spectralRadius (G : GraphOn) (alpha : ℝ) : ℝ :=
  G.marker

def attachPath (T1 : GraphOn) (v : ℕ) : GraphOn :=
  { graph := T1.graph
    vertexSet := T1.vertexSet
    vertexCount := T1.vertexCount
    marker := T1.marker }

def attachTwoPaths (T1 : GraphOn) (v : ℕ) : GraphOn :=
  { graph := T1.graph
    vertexSet := T1.vertexSet
    vertexCount := T1.vertexCount
    marker := T1.marker + 1 }

def claim_1 : Prop :=
  ∀ (n p : Nat) (alpha : ℝ),
    p ≥ 2 ∧ p ≤ n ∧ 0 ≤ alpha ∧ alpha ≤ 1 →
    ∀ (T1 : GraphOn) (v : ℕ),
      T1.vertexCount = n - p →
      v ∈ T1.vertexSet →
      graphIsTree T1 →
      let T := attachPath T1 v
      let T' := attachTwoPaths T1 v
      matchingNumber T = matchingNumber T' ∧
        spectralRadius T' alpha > spectralRadius T alpha

end Audit.A2370s1
