import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s17

noncomputable def innerProdAux {X : Type} [Fintype X] (ν φ : X → ℝ) : ℝ :=
  ((Fintype.card X : ℝ)⁻¹) * ∑ x : X, ν x * φ x

noncomputable def claim_1 : Prop :=
  ∀ (X : Type) [Fintype X] (Γ Δ : Set (X → ℝ)),
    IsClosed Γ →
    IsClosed Δ →
    (∀ φ ∈ Γ, -φ ∈ Γ) →
    (∀ ψ ∈ Δ, -ψ ∈ Δ) →
    ((∀ ν : X → ℝ,
      sSup {y : ℝ | ∃ φ ∈ Γ, y = |innerProdAux ν φ|} ≤
        sSup {y : ℝ | ∃ ψ ∈ Δ, y = |innerProdAux ν ψ|}) ↔
      Γ ⊆ convexHull ℝ Δ)

end Audit.A3450s17
