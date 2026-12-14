import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s37

def claim_1 : Prop :=
  ∀ (m l t : ℕ), m ≥ t * l →
  ∀ (G : Finset (Finset (Fin m))),
    (∀ B ∈ G, B.card = l) →
    ∀ (β : ℝ), β > 0 →
    let α : ℝ := (G.card : ℝ) / (Nat.choose m l : ℝ)
    let allLSubsets : Finset (Finset (Fin m)) := Finset.powersetCard l Finset.univ
    let allMatchings : Finset (Finset (Finset (Fin m))) :=
      (allLSubsets.powersetCard t).filter
        (fun 𝓑 => ∀ B₁ ∈ 𝓑, ∀ B₂ ∈ 𝓑, B₁ ≠ B₂ → Disjoint B₁ B₂)
    let favorable : Finset (Finset (Finset (Fin m))) :=
      allMatchings.filter
        (fun 𝓑 => |((G ∩ 𝓑).card : ℝ) - α * (t : ℝ)| ≥ 2 * β * Real.sqrt (t : ℝ))
    (favorable.card : ℝ) / (allMatchings.card : ℝ) ≤ 2 * Real.exp (-β ^ 2 / 2)

end Audit.A3526s37
