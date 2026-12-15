import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3070s5

def prodMulHom {G : Type*} [CommGroup G] (H K : Subgroup G) : (↥H × ↥K) →* G where
  toFun p := (p.1 : G) * (p.2 : G)
  map_one' := by simp
  map_mul' x y := by simp [mul_mul_mul_comm]

def deltaSubgroup {G : Type*} [CommGroup G] (H K : Subgroup G) : Subgroup (↥H × ↥K) :=
  MonoidHom.ker (prodMulHom H K)

def claim_1 : Prop :=
  ∀ {G : Type*} [CommGroup G] [Fintype G] (H K : Subgroup G),
    (∀ h₁ h₂ : G, h₁ ∈ H → h₂ ∈ H →
      (((fun x : G => h₁ * x) '' (K : Set G) =
        (fun x : G => h₂ * x) '' (K : Set G)) ↔
       ((fun x : G => h₁ * x) '' (((H ⊓ K) : Subgroup G) : Set G) =
        (fun x : G => h₂ * x) '' (((H ⊓ K) : Subgroup G) : Set G)))) ∧
    Nonempty ((↥(H ⊔ K) ⧸ K.subgroupOf (H ⊔ K)) ≃* (↥H ⧸ (H ⊓ K).subgroupOf H)) ∧
    (K.subgroupOf (H ⊔ K)).index = ((H ⊓ K).subgroupOf H).index ∧
    Nonempty (((↥H × ↥K) ⧸ deltaSubgroup H K) ≃* ↥(H ⊔ K)) ∧
    Nat.card ↥H * Nat.card ↥K = Nat.card ↥(H ⊔ K) * Nat.card ↥(H ⊓ K)

end Audit.A3070s5
