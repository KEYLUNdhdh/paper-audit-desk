import Mathlib

set_option autoImplicit false

namespace Audit.A3070s5

def claim_1 : Prop :=
  ∀ (G : Type) [CommGroup G] [Finite G] (H K : Subgroup G),
    (∀ h1 ∈ H, ∀ h2 ∈ H, ∀ k1 ∈ K, ∀ k2 ∈ K,
      (∀ x : G, x ∈ (fun k => h1 * k) '' (K : Set G) ↔ x ∈ (fun k => h2 * k) '' (K : Set G)) ↔
      (∀ x : G, x ∈ (fun k => h1 * k) '' ((H ⊓ K : Subgroup G) : Set G) ↔ x ∈ (fun k => h2 * k) '' ((H ⊓ K : Subgroup G) : Set G)))
    ∧ (∃ φ : (↥(H ⊔ K) ⧸ (K.subgroupOf (H ⊔ K))) ≃* (↥H ⧸ ((H ⊓ K).subgroupOf H)), True)
    ∧ ((K.subgroupOf (H ⊔ K)).index = ((H ⊓ K).subgroupOf H).index)
    ∧ (∃ Δ : Subgroup (↥H × ↥K),
        (∀ p : ↥H × ↥K, p ∈ Δ ↔ ∃ h : G, ∃ hh : h ∈ H, ∃ hk : h ∈ K, ∃ hhi : h⁻¹ ∈ K, p = (⟨h, hh⟩, ⟨h⁻¹, hhi⟩))
        ∧ (∃ φ : ((↥H × ↥K) ⧸ Δ) ≃* ↥(H ⊔ K), True)
        ∧ (Nat.card ↥H * Nat.card ↥K = Nat.card ↥(H ⊔ K) * Nat.card ↥(H ⊓ K)))

end Audit.A3070s5
