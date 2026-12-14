import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s2

structure AssociationScheme where
  vertexCount : Nat
  classCount : Nat
  classes : Fin (classCount + 1) → Fin vertexCount → Fin vertexCount → ℂ

structure GraphWithScheme where
  scheme : AssociationScheme
  adjacency : Fin scheme.vertexCount → Fin scheme.vertexCount → ℂ
  transferMatrix : ℝ → Fin scheme.vertexCount → Fin scheme.vertexCount → ℂ
  transferRelation : Fin (scheme.classCount + 1)
  distanceRegular : Bool
  diameter : Nat
  antipodal : Bool
  fibreSize : Nat

def perfectStateTransferAt (X : GraphWithScheme) (t : ℝ) (u v : Fin X.scheme.vertexCount) : Prop :=
  ∃ z : ℂ, ∀ i j : Fin X.scheme.vertexCount,
    X.transferMatrix t i j = z * (if i = v then (if j = u then 1 else 0) else (if j = v then 1 else 0))

def claim_1 : Prop :=
  ∀ (X : GraphWithScheme) (t : ℝ) (u v : Fin X.scheme.vertexCount),
    perfectStateTransferAt X t u v →
    (∃ (T : Fin (X.scheme.classCount + 1)) (z : ℂ),
      (∀ i j : Fin X.scheme.vertexCount,
        X.scheme.classes T i j =
          z * (if i = v then (if j = u then 1 else 0) else (if j = v then 1 else 0))) ∧
      (∀ i : Fin X.scheme.vertexCount, X.scheme.classes T i i = 0) ∧
      (∀ i : Fin X.scheme.vertexCount,
        ∃ j : Fin X.scheme.vertexCount, j ≠ i ∧ X.scheme.classes T i j ≠ 0) ∧
      (X.scheme.classes T * X.scheme.classes T = X.scheme.classes T)) ∧
    (X.distanceRegular = true →
      X.diameter = X.scheme.classCount ∧
      X.antipodal = true ∧
      X.fibreSize = 2 ∧
      X.transferRelation = X.scheme.classCount)

end Audit.A3528s2
