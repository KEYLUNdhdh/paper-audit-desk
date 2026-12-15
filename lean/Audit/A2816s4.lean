import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2816s4

def IsDiscreteSubgroup {G : Type*} [Group G] [TopologicalSpace G] (Γ : Subgroup G) : Prop :=
  ∃ U ∈ nhds (1 : G), ∀ γ : G, γ ∈ Γ → γ ∈ U → γ = 1

def ProperlyDiscontinuousAction {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
    (Γ : Subgroup G) (C : Set X) : Prop :=
  ∀ K : Set X, K ⊆ C → IsCompact K →
    Set.Finite {γ : G | γ ∈ Γ ∧ (K ∩ (fun x : X => γ • x) '' K).Nonempty}

def CocompactAction {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
    (Γ : Subgroup G) (C : Set X) : Prop :=
  ∃ D : Set X, D ⊆ C ∧ IsCompact D ∧
    ∀ x : X, x ∈ C → ∃ γ : G, γ ∈ Γ ∧ ∃ d : X, d ∈ D ∧ γ • d = x

def claim_1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (G : Type*) [Group G] [TopologicalSpace G]
      [MulAction G (Projectivization ℝ (Fin n → ℝ))]
      [TopologicalSpace (Projectivization ℝ (Fin n → ℝ))],
      ∀ (Γ : Subgroup G), IsDiscreteSubgroup Γ →
        ∀ (ConvexProj : Set (Projectivization ℝ (Fin n → ℝ)) → Prop),
          ∀ C : Set (Projectivization ℝ (Fin n → ℝ)),
            ConvexProj C →
            (∀ γ : G, γ ∈ Γ → (fun x : Projectivization ℝ (Fin n → ℝ) => γ • x) '' C = C) →
            ProperlyDiscontinuousAction Γ C →
            CocompactAction Γ C →
            IsClosed (closure C \ C)

end Audit.A2816s4
