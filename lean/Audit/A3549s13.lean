import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s13

def claim_1 : Prop :=
  ∀ (R : Type*) [CommRing R] (I J : Ideal R),
  let RI : Set (R × R) := {p | p.2 - p.1 ∈ I}
  let 𝒥₁ : Set (R × R) := {p | p ∈ RI ∧ p.1 ∈ (J : Set R)}
  let 𝒥₂ : Set (R × R) := {p | p ∈ RI ∧ p.2 ∈ (J : Set R)}
  let 𝒥₀ : Set (R × R) := {p | ∃ j ∈ (J : Set R), ∃ x ∈ ((J * I : Ideal R) : Set R), p = (j, j + x)}
  let 𝒥 : Set (R × R) := 𝒥₁ ∩ 𝒥₂
  -- (a)
  (𝒥₁ = {p : R × R | ∃ j ∈ (J : Set R), ∃ i ∈ (I : Set R), p = (j, j + i)}) ∧
  (J = I → (𝒥₁ : Set (R × R)) = (I : Set R) ×ˢ (I : Set R)) ∧
  -- (b)
  (𝒥₂ = {p : R × R | ∃ j ∈ (J : Set R), ∃ i ∈ (I : Set R), p = (j + i, j)}) ∧
  -- (c)
  (𝒥 = {p : R × R | ∃ j ∈ (J : Set R), ∃ i ∈ ((I ⊓ J : Ideal R) : Set R), p = (j, j + i)}) ∧
  (𝒥 = {p : R × R | p.1 ∈ (J : Set R) ∧ p.2 ∈ (J : Set R) ∧ p.2 - p.1 ∈ (I : Set R)}) ∧
  -- (d)
  (𝒥₀ = {p : R × R | ∃ j ∈ (J : Set R), ∃ x ∈ ((J * I : Ideal R) : Set R), p = (j, j + x)}) ∧
  -- (e)
  (𝒥₀ ⊆ 𝒥₁ ∩ 𝒥₂) ∧
  -- (f)
  (𝒥₁ = 𝒥₂ ↔ I ≤ J) ∧
  -- (g)
  (I + J = ⊤ → 𝒥₀ = 𝒥₁ ∩ 𝒥₂) ∧
  -- (h)
  ({r : R | (r, r) ∈ 𝒥₁} = (J : Set R)) ∧
  ({r : R | (r, r) ∈ 𝒥₂} = (J : Set R)) ∧
  ({r : R | (r, r) ∈ 𝒥₀} = (J : Set R)) ∧
  ({r : R | (r, r) ∈ 𝒥} = (J : Set R))

end Audit.A3549s13
