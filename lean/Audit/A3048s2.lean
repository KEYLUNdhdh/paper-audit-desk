import Mathlib

set_option autoImplicit false

namespace Audit.A3048s2

def IsConeE {E : Type*} [AddCommGroup E] [Module ℝ E] (K : Set E) : Prop :=
  (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) ∧ ∀ r : ℝ, 0 ≤ r → ∀ x ∈ K, r • x ∈ K

def IsFaceE {E : Type*} [AddCommGroup E] [Module ℝ E] (K F : Set E) : Prop :=
  F ⊆ K ∧ ∀ x ∈ F, ∀ y ∈ K, x - y ∈ K → y ∈ F

def IsExtremeRayE {E : Type*} [AddCommGroup E] [Module ℝ E] (K : Set E) (x : E) : Prop :=
  x ∈ K ∧ x ≠ 0 ∧ ∀ y ∈ K, ∀ z ∈ K, x = y + z → ∃ r : ℝ, 0 ≤ r ∧ y = r • x

def claim_1 : Prop := ∀ {E : Type*} [AddCommGroup E] [Module ℝ E] (K F : Set E), IsConeE K → IsFaceE K F → ∀ x : E, IsExtremeRayE F x → IsExtremeRayE K x

end Audit.A3048s2
