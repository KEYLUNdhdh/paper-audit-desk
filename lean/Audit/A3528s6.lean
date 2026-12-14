import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s6

structure CoverOfCompleteGraph where
  vertexCount : Nat
  completeGraphOrder : Nat
  coverParameter : Nat
  commonNeighbourParameter : Nat
  delta : ℤ
  transferMatrix : ℝ → Fin vertexCount → Fin vertexCount → ℂ

def perfectStateTransferOccurs (X : CoverOfCompleteGraph) : Prop :=
  ∃ (t : ℝ) (u v : Fin X.vertexCount) (z : ℂ),
    ∀ i j : Fin X.vertexCount,
      X.transferMatrix t i j = z * (if i = v then (if j = u then 1 else 0) else (if j = v then 1 else 0))

def claim_1 : Prop :=
  ∀ X : CoverOfCompleteGraph,
    X.delta = 0 →
    ¬ perfectStateTransferOccurs X

end Audit.A3528s6
